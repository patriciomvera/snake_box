import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31915 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98964972404780) (lf 1044916484390240276) (lf 155653)) (node (lf 2751782949) (lf 1035930175722176540) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 8412634130898297126964) (lf 1761491) (lf 1761491)) (node (lf 2056379) (lf 846764697520144416) (lf 2056379) (lf 2056379))) (node (node (lf 10403045515) (lf 837768490630152197) (lf 990893083426488346) (lf 10403045515)) (node (lf 30239992635415) (lf 9297969747952281223198) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699514015) (lf 1144052852273938486) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244321) (lf 124807723647038) (lf 3244321) (lf 3244321))) (node (node (lf 118208171532435) (lf 1035940071326973957) (lf 999902482375606308) (lf 118208171532435)) (node (lf 13624713411) (lf 1008905279020367916) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 9298167932724164952142) (lf 15638241481) (lf 15638241481)) (node (lf 3473751) (lf 6051252709085342334988) (lf 3473751) (lf 3473751))) (node (node (lf 88521357615255) (lf 1144052852877934716) (lf 1044949469739286608) (lf 88521357615255)) (node (lf 1679437) (lf 102258474139694) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1044959917515800588) (lf 958563) (lf 958563)) (node (lf 9060073477) (lf 999887087736193038) (lf 9060073477) (lf 9060073477)))) (node (node (node (lf 1335443) (lf 125351036813317) (lf 6936696430122569564182) (lf 1335443)) (node (lf 11068532865973856059428) (lf 1135020364117164060) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1098999269451923604) (lf 1117015864970575924) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1148555360443678942) (lf 846766896543399972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 43432789794827) (lf 1135006071070359604) (lf 999913476820959258) (lf 43432789794827)) (node (lf 34638710399003) (lf 7600977379558972555294) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709958095056) (lf 8412679170193105797178) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 124809335324742) (lf 3457327) (lf 3457327))) (node (node (lf 5973155865) (lf 1135020364117164037) (lf 122056931262502) (lf 5973155865)) (node (lf 15369609413) (lf 963872580610506796) (lf 15369609413) (lf 15369609413)) (node (lf 2056429) (lf 9371972927815693402198) (lf 2056429) (lf 2056429)) (node (lf 3375461) (lf 747674508118507532) (lf 3375461) (lf 3375461))) (node (node (lf 1318945) (lf 98959536521244) (lf 1318945) (lf 1318945)) (node (lf 121510062301325) (lf 136351924568110) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 1022401787740766228) (lf 2023651) (lf 2023651)) (node (lf 9060139036) (lf 6789077440436839301140) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1171591) (lf 98964972404782) (lf 999890386807996438) (lf 1171591)) (node (lf 12148170915) (lf 136354877718556) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1035930175722176566) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 1022431475763118118) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 126450682740741) (lf 828750298272432160) (lf 1204243)) (node (lf 33539064504365) (lf 9298122870339612098590) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 1135043458022473786) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 6051171644292049518604) (lf 3440955) (lf 3440955))) (node (node (lf 102815008776331) (lf 1035951066443415557) (lf 936852081955291196) (lf 102815008776331)) (node (lf 8486430125394151096454) (lf 136353266909228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 9372081019704308629600) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 990899679556829196) (lf 3391851) (lf 3391851))) (node (node (lf 11208532131) (lf 113254932529180) (lf 11208532131) (lf 11208532131)) (node (lf 114912858300615) (lf 1144031961552699438) (lf 114912858300615) (lf 114912858300615)) (node (lf 2040053) (lf 1130491477466808342) (lf 2040053) (lf 2040053)) (node (lf 16643227653) (lf 6125039689778361270292) (lf 16643227653) (lf 16643227653)))) (node (node (node (lf 1106053) (lf 125351036829701) (lf 6125039693076896153626) (lf 1106053)) (node (lf 101716973740181) (lf 837756396002197534) (lf 101716973740181) (lf 101716973740181)) (node (lf 190221015138330) (lf 1035945568885194806) (lf 190221015138330) (lf 190221015138330)) (node (lf 3227925) (lf 891816086956720188) (lf 3227925) (lf 3227925))) (node (node (lf 10182728842672787832836) (lf 1026922978548154426) (lf 891800693055733792) (lf 10182728842672787832836)) (node (lf 34638576148511) (lf 9372080983420424912926) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 8486529206778466173004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391821) (lf 6124994649384040972300) (lf 3391821) (lf 3391821))) (node (node (lf 33537050976269) (lf 136354877718533) (lf 122059078811710) (lf 33537050976269)) (node (lf 14027399367) (lf 136354877718572) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 1022405085738827788) (lf 7449731119) (lf 7449731119)) (node (lf 3391869) (lf 675618013592076302) (lf 3391869) (lf 3391869))) (node (node (lf 1026919682161262724) (lf 136351521865756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 101553310987325458780586000) (lf 927840484519755828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 1130491477735243802) (lf 16712130791) (lf 16712130791)) (node (lf 918821194462494750) (lf 999890386673778708) (lf 918821194462494750) (lf 918821194462494750))))) (node (node (node (node (lf 548899) (lf 9060139052) (lf 990906277163565076) (lf 548899)) (node (lf 7046766629) (lf 927853678659469340) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 9371864822732938641460) (lf 14430134419) (lf 14430134419)) (node (lf 1139548161054703836) (lf 137999447212064) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13624369291) (lf 918833288956182580) (lf 990895282449776666) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 963857187447685150) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1144037465621381278) (lf 8412634134196832010298) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309861) (lf 16846127166) (lf 3309861) (lf 3309861))) (node (node (lf 963857191877664902) (lf 136353133142092) (lf 1044956070835716132) (lf 963857191877664902)) (node (lf 8338874188302428700867) (lf 1135006070465789996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 1117019165250338894) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 720652910354235404) (lf 3227993) (lf 3227993))) (node (node (lf 122606352326807) (lf 86865042718748) (lf 122606352326807) (lf 122606352326807)) (node (lf 12248998395249496195084) (lf 123151745204270) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974931) (lf 1130488178395004942) (lf 974931) (lf 974931)) (node (lf 16644104197) (lf 7305658328797149446158) (lf 16644104197) (lf 16644104197)))) (node (node (node (lf 106501) (lf 126452763508780) (lf 720658409657204758) (lf 106501)) (node (lf 11068532865973856010252) (lf 136353803845660) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48934106488855) (lf 9371972909123995729972) (lf 48934106488855) (lf 48934106488855)) (node (lf 211114689265760) (lf 1022425978070679588) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 81605370723237347941498886) (lf 102263641554998) (lf 738678303980027936) (lf 81605370723237347941498886)) (node (lf 11584834534455803985946) (lf 1117004868377739294) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709957996704) (lf 9371909862027747311674) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473717) (lf 124809335406672) (lf 3473717) (lf 3473717))) (node (node (lf 10805780629) (lf 1026938369496236037) (lf 120957419847718) (lf 10805780629)) (node (lf 98530627489893313900199942) (lf 136351924568108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 1135043459901522006) (lf 2056431) (lf 2056431)) (node (lf 3539301) (lf 828739303156154380) (lf 3539301) (lf 3539301))) (node (node (lf 53328528777241) (lf 113254932512796) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306960629901) (lf 1008918473160097838) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056403) (lf 1022408384810631188) (lf 2056403) (lf 2056403)) (node (lf 112159112134684) (lf 675621313871790100) (lf 112159112134684) (lf 112159112134684)))) (node (node (node (lf 139271) (lf 102258474074117) (lf 990893083158052886) (lf 139271)) (node (lf 837768498751226002) (lf 139654620758044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108003719927611542) (lf 927853678659469366) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 846777891659677752) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 16644104246) (lf 7674692299359418548256) (lf 10134659219)) (node (lf 68723570860077) (lf 1117015863494180894) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 1117005970976391244) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))) (node (node (lf 102265185853578) (lf 1135030259721961477) (lf 1044938474622795836) (lf 102265185853578)) (node (lf 1646665) (lf 1026938369496236076) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 1135043460841046116) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 122060555780108) (lf 3285391) (lf 3285391))) (node (node (lf 12013854883) (lf 126450682675228) (lf 12013854883) (lf 12013854883)) (node (lf 122609573945487) (lf 1135030259721961518) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980549813) (lf 846759199962005526) (lf 16980549813) (lf 16980549813)) (node (lf 138547391594524) (lf 7674566191972782178324) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 1646725) (lf 126452897726510) (lf 7674566195271317061658) (lf 1646725)) (node (lf 101716973625493) (lf 1026907583170330654) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218701) (lf 1026943867054456886) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211543) (lf 1022431477239513148) (lf 3211543) (lf 3211543))) (node (node (lf 12147925139) (lf 136351925182522) (lf 999913477223612448) (lf 12147925139)) (node (lf 69823216705567) (lf 112155286683692) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870067985174806694) (lf 9298194953222417596492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539277) (lf 990874390789013516) (lf 3539277) (lf 3539277))) (node (node (lf 10478020867438799912972) (lf 1135033558995271782) (lf 14898888766) (lf 10478020867438799912972)) (node (lf 15638077641) (lf 139654620758060) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 846753702403866636) (lf 17114718439) (lf 17114718439)) (node (lf 3506557) (lf 999881590177972238) (lf 3506557) (lf 3506557))) (node (node (lf 56628003282983) (lf 112155286749212) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448525) (lf 136351521882164) (lf 14027448525) (lf 14027448525)) (node (lf 16577781975) (lf 137999044558874) (lf 16577781975) (lf 16577781975)) (node (lf 1026907583170199557) (lf 828743701202665492) (lf 1026907583170199557) (lf 1026907583170199557))))) (node (node (node (node (lf 1335429) (lf 102263641554988) (lf 6936669408524805292054) (lf 1335429)) (node (lf 3959791659) (lf 1035940071326973980) (lf 3959791659) (lf 3959791659)) (node (lf 16443482309) (lf 9371873829932193398836) (lf 16443482309) (lf 16443482309)) (node (lf 9335178535360133824700) (lf 124805307891744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 80999653353768227677749252) (lf 1026919680013271092) (lf 936833390257618970) (lf 80999653353768227677749252)) (node (lf 11511025036863824265240) (lf 1144001175226859550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288977) (lf 9371864826031473524794) (lf 6510288977) (lf 6510288977)) (node (lf 3309867) (lf 1022425980218163268) (lf 3309867) (lf 3309867))) (node (node (lf 2214797335) (lf 1144026463994478597) (lf 990893084231794726) (lf 2214797335)) (node (lf 11953940561512800755716) (lf 117653515976748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909387) (lf 1144050658619408462) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 990879888347234316) (lf 3359067) (lf 3359067))) (node (node (lf 122606218076303) (lf 963857187447488540) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912724082885) (lf 138546787041326) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1022420479036063758) (lf 679987) (lf 679987)) (node (lf 2953019397) (lf 846754799432466446) (lf 2953019397) (lf 2953019397)))) (node (node (node (lf 1155205) (lf 16644104236) (lf 6125057705276382412822) (lf 1155205)) (node (lf 11142328850567594852390) (lf 1035951066443415580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104419557713690646) (lf 1135043457619820596) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195139) (lf 1022418281623388198) (lf 3195139) (lf 3195139))) (node (node (lf 113259295359110) (lf 113254932594693) (lf 747685503234785312) (lf 113259295359110)) (node (lf 103916399648923) (lf 8265069173412979130398) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 9298167921729048674362) (lf 811075) (lf 811075)) (node (lf 3473719) (lf 15235530840) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 136353804230742) (lf 999902483717783608) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 963882476215304236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859755) (lf 1117018066946654304) (lf 1859755) (lf 1859755)) (node (lf 3457383) (lf 846753701665669132) (lf 3457383) (lf 3457383))) (node (node (lf 10625756950164884619280) (lf 126450682658844) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8707854107422429315212) (lf 963883575726948398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1130506870495608852) (lf 1728691) (lf 1728691)) (node (lf 123151744991237) (lf 6789095454835348815892) (lf 123151744991237) (lf 123151744991237)))) (node (node (node (lf 598021) (lf 112159112134702) (lf 936831191234363414) (lf 598021)) (node (lf 33538930286613) (lf 963857187447603230) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438467608) (lf 136353132675126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 1022424879901212728) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 139646903238710) (lf 891800691847708704) (lf 10403111059)) (node (lf 68723570810909) (lf 1117018062517469214) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 8486466156383682871372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 6789068428839538032652) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236557) (lf 136354743484421) (lf 936852082492309564) (lf 18143888236557)) (node (lf 7047028807) (lf 1144031961552699436) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 1144050660230021222) (lf 15906676941) (lf 15906676941)) (node (lf 3424627) (lf 666610814337318926) (lf 3424627) (lf 3424627))) (node (node (lf 55528357437477) (lf 98959670804508) (lf 55528357437477) (lf 55528357437477)) (node (lf 131406606491791) (lf 1144039658134208558) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023543) (lf 1022424877619511318) (lf 2023543) (lf 2023543)) (node (lf 139647037456412) (lf 8560009907512451268628) (lf 139647037456412) (lf 139647037456412)))) (node (node (node (lf 1006739467) (lf 138546786975749) (lf 8560009910810986151962) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 1144001175226794014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862871) (lf 136354743484470) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326231) (lf 138001326473276) (lf 3326231) (lf 3326231))) (node (node (lf 47832447049751) (lf 1135009369739460666) (lf 6789149506826970382372) (lf 47832447049751)) (node (lf 69823216607263) (lf 16643375148) (lf 69823216607263) (lf 69823216607263)) (node (lf 1621353597059530792) (lf 8265105228598277226574) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3457359) (lf 6789095450437302304780) (lf 3457359) (lf 3457359))) (node (node (lf 34636831121435) (lf 138555109113861) (lf 936856480538820676) (lf 34636831121435)) (node (lf 630859) (lf 927840484519739438) (lf 630859) (lf 630859)) (node (lf 1958121) (lf 1022424876948422668) (lf 1958121) (lf 1958121)) (node (lf 3408255) (lf 990876589946519566) (lf 3408255) (lf 3408255))) (node (node (lf 88859811084653856798556166) (lf 16643440668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432137) (lf 7896044232040197341236) (lf 14027432137) (lf 14027432137)) (node (lf 136905708437736) (lf 124804905238554) (lf 136905708437736) (lf 136905708437736)) (node (lf 136350046150686) (lf 846758099712180244) (lf 136350046150686) (lf 136350046150686))))) (node (node (node (node (lf 1597575) (lf 113254932512773) (lf 990876590483390486) (lf 1597575)) (node (lf 12550758539) (lf 963883575726948380) (lf 12550758539) (lf 12550758539)) (node (lf 134155184259268) (lf 9298122882434240004148) (lf 134155184259268) (lf 134155184259268)) (node (lf 1148555360443678942) (lf 138003608764448) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 13691363460) (lf 1035926879402246196) (lf 1044919782925123610) (lf 13691363460)) (node (lf 16711622837) (lf 8486340030305348829214) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212113) (lf 1117005969768431674) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506477) (lf 124809469526084) (lf 3506477) (lf 3506477))) (node (node (lf 3825410069) (lf 1035941170838618117) (lf 882796790993633318) (lf 3825410069)) (node (lf 15369543875) (lf 138546787041324) (lf 15369543875) (lf 15369543875)) (node (lf 614443) (lf 9298167937122211463254) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 6936714439023520940044) (lf 3490139) (lf 3490139))) (node (node (lf 999887088878043286) (lf 136350045290524) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 112713566560397) (lf 963872580610506798) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1022431474152505358) (lf 2007267) (lf 2007267)) (node (lf 98964972404764) (lf 122055320649742) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 122887) (lf 139646432804869) (lf 747680005676646422) (lf 122887)) (node (lf 3691421747) (lf 1035953265466703900) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 927843783054671926) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 124805710331942) (lf 3482023) (lf 3482023))) (node (node (lf 5435957263) (lf 123151745204229) (lf 990883188224344096) (lf 5435957263)) (node (lf 1126003273486385306) (lf 9371873817837565493278) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1859779) (lf 9371972912422530613306) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 15235530972) (lf 3277113) (lf 3277113))) (node (node (lf 1946378251) (lf 1135024762902249558) (lf 936849883469054008) (lf 1946378251)) (node (lf 127008023060679) (lf 136353132675116) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 9298194964217533874272) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260777) (lf 76971720032268) (lf 3260777) (lf 3260777))) (node (node (lf 15100813471) (lf 98959536537628) (lf 15100813471) (lf 15100813471)) (node (lf 12322920481182758551622) (lf 1144027563506122798) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566517) (lf 124804502585364) (lf 8389566517) (lf 8389566517)) (node (lf 125353386082332) (lf 693635712381304852) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 335897) (lf 117653515911173) (lf 1044917583901868054) (lf 335897)) (node (lf 93089501971846011145191444) (lf 1134993975837818910) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054346862616) (lf 136353266909238) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3244303) (lf 103360737296444) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 927843786880041018) (lf 122056528609312) (lf 14161240211)) (node (lf 139100906021045) (lf 9298194927933650157598) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 8412724216084984234060) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 666609716570521612) (lf 3260743) (lf 3260743))) (node (node (lf 33537051025421) (lf 1135032459483644004) (lf 122058407870524) (lf 33537051025421)) (node (lf 5973352521) (lf 1144037459110920236) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 1022395190134030348) (lf 7449927759) (lf 7449927759)) (node (lf 3449251) (lf 5903633721598635327502) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436579) (lf 963869282075574300) (lf 125906229436579) (lf 125906229436579)) (node (lf 8781650092566125297806) (lf 139654620758062) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798679) (lf 124809334931478) (lf 7986798679) (lf 7986798679)) (node (lf 86870478667806) (lf 6936723450620822208532) (lf 86870478667806) (lf 86870478667806)))) (node (node (node (lf 9597722763) (lf 139646903238702) (lf 747682204699901978) (lf 9597722763)) (node (lf 34638441930791) (lf 7896017198347805163550) (lf 34638441930791) (lf 34638441930791)) (node (lf 140202833862815) (lf 1135033558256894006) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490077) (lf 122058407960636) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279848181766) (lf 927853682484691020) (lf 8560036937906308562980) (lf 84023517546408279848181766)) (node (lf 1515681) (lf 837768490630152236) (lf 1515681) (lf 1515681)) (node (lf 16712016103) (lf 9298122896727891165262) (lf 16712016103) (lf 16712016103)) (node (lf 3260753) (lf 693631314334793740) (lf 3260753) (lf 3260753))) (node (node (lf 17044242358287) (lf 139654620815486) (lf 936857580050448454) (lf 17044242358287)) (node (lf 13758980235) (lf 1035926877187244078) (lf 13758980235) (lf 13758980235)) (node (lf 1941713) (lf 120955675107340) (lf 1941713) (lf 1941713)) (node (lf 3539327) (lf 720654009865863182) (lf 3539327) (lf 3539327))) (node (node (lf 126455045701766) (lf 927843783054671900) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 1116994974249336884) (lf 1728595) (lf 1728595)) (node (lf 136905708339384) (lf 138003608715290) (lf 136905708339384) (lf 136905708339384)) (node (lf 1144001175831429150) (lf 936830091722735636) (lf 1144001175831429150) (lf 1144001175831429150)))))) (node (node (node (node (node (lf 155659) (lf 98965106622508) (lf 7305793440084505690132) (lf 155659)) (node (lf 3825541159) (lf 136351924568092) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 8486421107193269551156) (lf 1728707) (lf 1728707)) (node (lf 2072701) (lf 1022420480244023328) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 846761396502233114) (lf 11476787339)) (node (lf 34638307581975) (lf 9371756724247253647390) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621446862) (lf 7600977394952135344186) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277089) (lf 124808529051710) (lf 3277089) (lf 3277089))) (node (node (lf 711652314142883974) (lf 1035940073407561804) (lf 120957285416996) (lf 711652314142883974)) (node (lf 13624729795) (lf 1026919677798285356) (lf 13624729795) (lf 13624729795)) (node (lf 16712016073) (lf 9371954909019137376334) (lf 16712016073) (lf 16712016073)) (node (lf 3490135) (lf 6125039685380314759180) (lf 3490135) (lf 3490135))) (node (node (lf 88521357615247) (lf 86864371630108) (lf 14899970136) (lf 88521357615247)) (node (lf 42336231399437) (lf 112155286749230) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 675618016075104270) (lf 958547) (lf 958547)) (node (lf 9060139013) (lf 738668408375377934) (lf 9060139013) (lf 9060139013)))) (node (node (node (lf 1597587) (lf 125353251864620) (lf 720658407912374294) (lf 1597587)) (node (lf 11068532857727317475340) (lf 1144027563506122780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134155184144532) (lf 9298167918430513791028) (lf 134155184144532) (lf 134155184144532)) (node (lf 8523849825) (lf 1022420480512458788) (lf 8523849825) (lf 8523849825))) (node (node (lf 43433863667727) (lf 1144013269854748677) (lf 122056126169114) (lf 43433863667727)) (node (lf 34638576050203) (lf 7896125284738862252062) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714698912) (lf 8486466146488078221370) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522863) (lf 124809469542470) (lf 3522863) (lf 3522863))) (node (node (lf 10268893333) (lf 1135020364855738446) (lf 1044926379994890278) (lf 10268893333)) (node (lf 8412634141899923931268) (lf 1008908577555300396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 1117019165787209814) (lf 1941707) (lf 1941707)) (node (lf 3424613) (lf 747674509863337996) (lf 3424613) (lf 3424613))) (node (node (lf 18144022470681) (lf 3624239132) (lf 18144022470681) (lf 18144022470681)) (node (lf 130306155323533) (lf 1135009369000722478) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 1022405086275698708) (lf 2023635) (lf 2023635)) (node (lf 102258473926661) (lf 6936651393026784149524) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 1237127) (lf 3624255493) (lf 6936804516513626652694) (lf 1237127)) (node (lf 12148170899) (lf 1135033558256893980) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 136351924568118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211529) (lf 124805710544934) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 126452897726518) (lf 990893083829141536) (lf 1543675923)) (node (lf 33539064504349) (lf 9371909846634584522782) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280612) (lf 1144050657277231162) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 6124958620587021942796) (lf 3473723) (lf 3473723))) (node (node (lf 837756402512576650) (lf 1035951068523839584) (lf 103359999098940) (lf 837756402512576650)) (node (lf 8486466154191170060422) (lf 1135020364117164076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 1117019166726733924) (lf 8389501005) (lf 8389501005)) (node (lf 3457387) (lf 936825694213242892) (lf 3457387) (lf 3457387))) (node (node (lf 11476967587) (lf 117653515911196) (lf 11476967587) (lf 11476967587)) (node (lf 122609573945547) (lf 1026943867054456878) (lf 122609573945547) (lf 122609573945547)) (node (lf 16712114357) (lf 1022407285433204758) (lf 16712114357) (lf 16712114357)) (node (lf 16644087836) (lf 6789122476433113088020) (lf 16644087836) (lf 16644087836)))) (node (node (node (lf 1253511) (lf 125353251864622) (lf 6789122479731647971354) (lf 1253511)) (node (lf 103915996995749) (lf 918821190502826014) (lf 103915996995749) (lf 103915996995749)) (node (lf 190221015138330) (lf 136353803845686) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293461) (lf 1022425979681292348) (lf 3293461) (lf 3293461))) (node (node (lf 10182836929063844724740) (lf 1026922978682372154) (lf 990900780410650656) (lf 10182836929063844724740)) (node (lf 69823216705591) (lf 98959536537644) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 1117018065604477004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 6936651388628737638412) (lf 3440973) (lf 3440973))) (node (node (lf 10478020867438799962132) (lf 136354877988966) (lf 114355115524158) (lf 10478020867438799962132)) (node (lf 15638012103) (lf 1135033558256893996) (lf 15638012103) (lf 15638012103)) (node (lf 1958119) (lf 1022407284762116108) (lf 1958119) (lf 1958119)) (node (lf 3416479) (lf 7305586271203111387150) (lf 3416479) (lf 3416479))) (node (node (lf 125356406513796) (lf 1135006070465789980) (lf 125356406513796) (lf 125356406513796)) (node (lf 12396644407632502259728) (lf 963869282075590708) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 846761398985261082) (lf 16712130775) (lf 16712130775)) (node (lf 927828393717252126) (lf 6936804515414115024916) (lf 927828393717252126) (lf 927828393717252126))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474057733) (lf 120956211888148) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 963882476215304220) (lf 7046897705) (lf 7046897705)) (node (lf 14832787653) (lf 7896134304032744914996) (lf 14832787653) (lf 14832787653)) (node (lf 1139548161054703804) (lf 1022424878290599968) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7453250302387237781643) (lf 963869285229969460) (lf 999902481704517658) (lf 7453250302387237781643)) (node (lf 93696104730988573316399126) (lf 1008893184392478750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9371954918370892693662) (lf 8486421110491804434490) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162407) (lf 15235530814) (lf 3162407) (lf 3162407))) (node (node (lf 963857191810515078) (lf 1135019264605519877) (lf 6936804525309719674918) (lf 963857191810515078)) (node (lf 1613893) (lf 1144013269854748716) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 9298194954321929224270) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 7305631306099873546252) (lf 3277145) (lf 3277145))) (node (node (lf 122606352326799) (lf 837756396002066460) (lf 122606352326799) (lf 122606352326799)) (node (lf 12249124497688531386380) (lf 125351036895278) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974899) (lf 1022405085873045518) (lf 974899) (lf 974899)) (node (lf 138547525812229) (lf 747675609374965774) (lf 138547525812229) (lf 138547525812229)))) (node (node (node (lf 172037) (lf 126452897726508) (lf 990879889018322966) (lf 172037)) (node (lf 34637770743847) (lf 1135024762163740700) (lf 34637770743847) (lf 34637770743847)) (node (lf 47834326425623) (lf 1117019163505508404) (lf 47834326425623) (lf 47834326425623)) (node (lf 25770836064) (lf 1022431475628900388) (lf 25770836064) (lf 25770836064))) (node (node (lf 81605370723245044522893318) (lf 112155286749189) (lf 738678305724858400) (lf 81605370723245044522893318)) (node (lf 11584825526706189451290) (lf 9298077834343338311710) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709823778976) (lf 8412724206189379584058) (lf 123709823778976) (lf 123709823778976)) (node (lf 3522869) (lf 124809469624400) (lf 3522869) (lf 3522869))) (node (node (lf 12416393365) (lf 1026938371710943318) (lf 122060555993126) (lf 12416393365)) (node (lf 98531217785703672605851654) (lf 1135009369000722476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 1144050659156279382) (lf 1958091) (lf 1958091)) (node (lf 3359079) (lf 990893082486964236) (lf 3359079) (lf 3359079))) (node (node (lf 53328528777233) (lf 117653515894812) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707854109071898132676) (lf 136353132675118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 1022418280415428628) (lf 2056371) (lf 2056371)) (node (lf 113254932381701) (lf 990874391325884436) (lf 113254932381701) (lf 113254932381701)))) (node (node (node (lf 139269) (lf 102263507337262) (lf 846759197478977558) (lf 139269)) (node (lf 1482805) (lf 1144052852273938460) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 963882476215304246) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326217) (lf 1022420481854636088) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 138546787041285) (lf 846764696781946912) (lf 10403094675)) (node (lf 68723570860061) (lf 9298167906335885885470) (lf 68723570860061) (lf 68723570860061)) (node (lf 134705812644005) (lf 9298086866831360507980) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 1035953265466703877) (lf 882808886963765308) (lf 102264984453258)) (node (lf 4899528773) (lf 1035945568885194796) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 1144050660095803492) (lf 2072813) (lf 2072813)) (node (lf 3482023) (lf 5534689832924518449166) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 16643375132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609439695047) (lf 1144037459110920238) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007269) (lf 1022420479572934678) (lf 2007269) (lf 2007269)) (node (lf 138547525812252) (lf 720657310145576980) (lf 138547525812252) (lf 138547525812252)))) (node (node (node (lf 1646745) (lf 16643375109) (lf 720660608680460314) (lf 1646745)) (node (lf 103915996881045) (lf 1035914782559289374) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353229) (lf 136354475016246) (lf 16980353229) (lf 16980353229)) (node (lf 3227927) (lf 1130517868296405052) (lf 3227927) (lf 3227927))) (node (node (lf 12147957909) (lf 136351925198906) (lf 120957017194528) (lf 12147957909)) (node (lf 34638307647519) (lf 117653515911212) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908841) (lf 1135043459230433356) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 5903651734897633214476) (lf 3359055) (lf 3359055))) (node (node (lf 1302559) (lf 1144040757645852677) (lf 14899970110) (lf 1302559)) (node (lf 1044949476249747652) (lf 1144052852273938476) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911055) (lf 1022420478901846028) (lf 16040911055) (lf 16040911055)) (node (lf 3539325) (lf 5903651735997144842254) (lf 3539325) (lf 3539325))) (node (node (lf 56628540153895) (lf 113254932594716) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085573321) (lf 1135006070465806388) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144050661371723990) (lf 1022424877887946778) (lf 1144050661371723990) (lf 1144050661371723990)) (node (lf 1026907585519583262) (lf 990893083023835156) (lf 1026907585519583262) (lf 1026907585519583262))))) (node (node (node (node (lf 1138823) (lf 112155286667269) (lf 693636810148102166) (lf 1138823)) (node (lf 3959808043) (lf 136353132675100) (lf 3959808043) (lf 3959808043)) (node (lf 14832672917) (lf 8412679166894570913844) (lf 14832672917) (lf 14832672917)) (node (lf 2089087) (lf 124809335013408) (lf 2089087) (lf 2089087))) (node (node (lf 81000833945388945089052676) (lf 1026919680147488820) (lf 84668301426714) (lf 81000833945388945089052676)) (node (lf 1405154423445192728) (lf 7527109338470707314718) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332287299617) (lf 7896134307331279798330) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 1022431477776384068) (lf 3375405) (lf 3375405))) (node (node (lf 3825410071) (lf 1144026464464650316) (lf 846767993571999782) (lf 3825410071)) (node (lf 112713432342723) (lf 123151745204268) (lf 112713432342723) (lf 112713432342723)) (node (lf 909355) (lf 9372081009808703979598) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 999887087601975308) (lf 3391835) (lf 3391835))) (node (node (lf 122606218043535) (lf 1008893184392282140) (lf 122606218043535) (lf 122606218043535)) (node (lf 121510062301387) (lf 139646432886830) (lf 121510062301387) (lf 121510062301387)) (node (lf 13651122103079349665842) (lf 1130506870092955662) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 8925839388) (lf 990895281644470286) (lf 8925839388) (lf 8925839388)))) (node (node (node (lf 1220741) (lf 138546786959365) (lf 6936714444521079078934) (lf 1220741)) (node (lf 11142328850567594852366) (lf 136354475016220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104419007622332438) (lf 1144050656874577972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293443) (lf 846767996055027750) (lf 3293443) (lf 3293443))) (node (node (lf 113260302033030) (lf 113258757996598) (lf 7231871362397781671968) (lf 113260302033030)) (node (lf 103916399583387) (lf 8412643126002923978782) (lf 103916399583387) (lf 103916399583387)) (node (lf 811043) (lf 9371954898024021098554) (lf 811043) (lf 811043)) (node (lf 3178809) (lf 16846143576) (lf 3178809) (lf 3178809))) (node (node (lf 17044376608787) (lf 136353804247126) (lf 936849882932035640) (lf 17044376608787)) (node (lf 118210990497987) (lf 1008918473160097836) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056395) (lf 9298185957018279116896) (lf 2056395) (lf 2056395)) (node (lf 3506535) (lf 990895281510252556) (lf 3506535) (lf 3506535))) (node (node (lf 10625756950164750401552) (lf 16643358748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8707854109071898083468) (lf 1008919572671741998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056518695862450) (lf 137998641905684) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123154362794012) (lf 6936669407425293664276) (lf 123154362794012) (lf 123154362794012)))) (node (node (node (lf 204817) (lf 112159246352430) (lf 82469278171158) (lf 204817)) (node (lf 31339638464533) (lf 1008893184392396830) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977304) (lf 1135019264605519926) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3326221) (lf 1022431476971077688) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 139647037456438) (lf 936836688792502304) (lf 12013723795)) (node (lf 68723570745373) (lf 9298185920734395400222) (lf 68723570745373) (lf 68723570745373)) (node (lf 8707908163813707907236) (lf 1117010369022967884) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162439) (lf 6936642381429482881036) (lf 3162439) (lf 3162439))) (node (node (lf 33537319477275) (lf 136354743754852) (lf 990906279847919676) (lf 33537319477275)) (node (lf 5436416069) (lf 1026943867054456876) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 9372081023002843512934) (lf 16980484301) (lf 16980484301)) (node (lf 3473779) (lf 7674512145478718750734) (lf 3473779) (lf 3473779))) (node (node (lf 55528894341157) (lf 837768490630152220) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 136354877718574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 1022425977131155478) (lf 8523800679) (lf 8523800679)) (node (lf 86870478651422) (lf 6125057704176870785044) (lf 86870478651422) (lf 86870478651422)))) (node (node (node (lf 1812045835) (lf 138547391594542) (lf 6125057707475405668378) (lf 1812045835)) (node (lf 9002839869819446395028) (lf 810734797969588254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025162911) (lf 1135032458745249846) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375389) (lf 120958896332860) (lf 3375389) (lf 3375389))) (node (node (lf 84022336846697872777953286) (lf 1144016568860000314) (lf 6936723459416915230756) (lf 84022336846697872777953286)) (node (lf 1548473) (lf 138546786975788) (lf 1548473) (lf 1548473)) (node (lf 1621353596925313064) (lf 8412679181188222074958) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3490127) (lf 6936669403027247153164) (lf 3490127) (lf 3490127))) (node (node (lf 18144022421519) (lf 138555109187708) (lf 8560226106682844512324) (lf 18144022421519)) (node (lf 647243) (lf 963869282075574318) (lf 647243) (lf 647243)) (node (lf 1958097) (lf 1022425976460066828) (lf 1958097) (lf 1958097)) (node (lf 3441023) (lf 999883789201260558) (lf 3441023) (lf 3441023))) (node (node (lf 88859811120682653817520134) (lf 138546787041308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101206733) (lf 8264979113515059462196) (lf 15101206733) (lf 15101206733)) (node (lf 1121531563521933496) (lf 124809334964250) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 1134993975837704197) (lf 990895282047123476) (lf 1134993975837704197) (lf 1134993975837704197))))) (node (node (node (node (lf 1204363) (lf 117653515894789) (lf 999883789738131478) (lf 1204363)) (node (lf 102266058326154) (lf 1008919572671741980) (lf 102266058326154) (lf 102266058326154)) (node (lf 120960373522580) (lf 9371909858729212428340) (lf 120960373522580) (lf 120960373522580)) (node (lf 140204511772910) (lf 1044959918857977888) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1171471) (lf 136351522529332) (lf 990899680496353306) (lf 1171471)) (node (lf 16711622809) (lf 1116994972772941854) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 9298086856935755857978) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 1044959921273897028) (lf 3522861) (lf 3522861))) (node (node (lf 5972893717) (lf 1035941173053407310) (lf 936839987327385638) (lf 5972893717)) (node (lf 13758963909) (lf 139646432886828) (lf 13758963909) (lf 13758963909)) (node (lf 13355938164704931299370) (lf 9371954913417183887446) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3539291) (lf 738667308863750156) (lf 3539291) (lf 3539291))) (node (node (lf 999887088878043278) (lf 1134993975837704220) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 121509793849485) (lf 1008908577555300398) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 124804099932174) (lf 2007251) (lf 2007251)) (node (lf 98959536390151) (lf 5903633724897170210836) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 188423) (lf 139646903238700) (lf 7305658333195195957270) (lf 188423)) (node (lf 3959857203) (lf 136354743484444) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 963872580610506806) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 137999849865254) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 123154362794038) (lf 8560036935707285307424) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 8265105202209998159902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 1117019163908161594) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 127558584336488) (lf 3309881) (lf 3309881))) (node (node (lf 3959660571) (lf 1144031962157006934) (lf 1044956072177893432) (lf 3959660571)) (node (lf 118211393151171) (lf 1135019264605519916) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 9371981940512506298464) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 120955674804236) (lf 3309929) (lf 3309929))) (node (node (lf 15100813465) (lf 3624255516) (lf 15100813465) (lf 15100813465)) (node (lf 12322920481182758551566) (lf 1008923970718318638) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852564533) (lf 1022401787874983958) (lf 7852564533) (lf 7852564533)) (node (lf 126450682527749) (lf 990876590349172756) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 598041) (lf 117656670355502) (lf 999907978994302998) (lf 598041)) (node (lf 93091568025198314593337380) (lf 1144001175226777630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 23220338762) (lf 1135020364117164086) (lf 23220338762) (lf 23220338762)) (node (lf 3326223) (lf 138001326260284) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 963872580610506757) (lf 1044923081460006944) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 9371981904228622581790) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798886) (lf 1117015866581188684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 990873291277369356) (lf 3293511) (lf 3293511))) (node (node (lf 18143888187405) (lf 1144039658134208517) (lf 122060556173372) (lf 18143888187405)) (node (lf 7047094345) (lf 136354743484460) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 1022398488668962828) (lf 7449927727) (lf 7449927727)) (node (lf 3187075) (lf 6124994650483552600078) (lf 3187075) (lf 3187075))) (node (node (lf 98967120789636) (lf 1008905279020367900) (lf 98967120789636) (lf 98967120789636)) (node (lf 8781650092566125265038) (lf 1144052852273938478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 124809469149206) (lf 7986798647) (lf 7986798647)) (node (lf 86865042718725) (lf 747678906165018644) (lf 86865042718725) (lf 86865042718725)))) (node (node (node (lf 10403029131) (lf 139647037456430) (lf 747682206444732442) (lf 10403029131)) (node (lf 34638441930775) (lf 8264952079822667284510) (lf 34638441930775) (lf 34638441930775)) (node (lf 140202699579599) (lf 1144040757645852726) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522845) (lf 124809469460540) (lf 3522845) (lf 3522845))) (node (node (lf 87421443301523) (lf 1008918473160097797) (lf 828752495550857252) (lf 87421443301523)) (node (lf 12617973920) (lf 918833285130780716) (lf 12617973920) (lf 12617973920)) (node (lf 15638257865) (lf 9371909873022863589454) (lf 15638257865) (lf 15638257865)) (node (lf 3342673) (lf 990876589812301836) (lf 3342673) (lf 3342673))) (node (node (lf 34636696870935) (lf 139654620831870) (lf 1044943972181147718) (lf 34636696870935)) (node (lf 13893198019) (lf 136351521865774) (lf 13893198019) (lf 13893198019)) (node (lf 1908945) (lf 124809334849548) (lf 1908945) (lf 1908945)) (node (lf 3178881) (lf 7674566188674247294990) (lf 3178881) (lf 3178881))) (node (node (lf 126455045701766) (lf 963872580610506780) (lf 126455045701766) (lf 126455045701766)) (node (lf 712787) (lf 9297996781644673400884) (lf 712787) (lf 712787)) (node (lf 136905574121656) (lf 1022407286104293408) (lf 136905574121656) (lf 136905574121656)) (node (lf 3087368197) (lf 81369766543380) (lf 3087368197) (lf 3087368197)))))) (node (node (node (node (node (lf 286739) (lf 3624239109) (lf 8560172037099036901396) (lf 286739)) (node (lf 7046766631) (lf 1135009369000722460) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 1117004869854134324) (lf 1728659) (lf 1728659)) (node (lf 8389566525) (lf 1130506871300915232) (lf 8389566525) (lf 8389566525))) (node (node (lf 13624270987) (lf 837768495797583924) (lf 7674692296060883664922) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 837756396002263070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008928926440472734) (lf 7896125300132025040954) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326241) (lf 15234433086) (lf 3326241) (lf 3326241))) (node (node (lf 7895918115861830975622) (lf 1035940073541779532) (lf 122056797044772) (lf 7895918115861830975622)) (node (lf 14161600707) (lf 1035926877187244076) (lf 14161600707) (lf 14161600707)) (node (lf 1117020816129425608) (lf 9298185947122674466894) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178841) (lf 6789122472035066576908) (lf 3178841) (lf 3178841))) (node (node (lf 122606352326811) (lf 86864505847836) (lf 127558113624152) (lf 122606352326811)) (node (lf 44535388872717) (lf 113254932594734) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 1022399588314824718) (lf 958515) (lf 958515)) (node (lf 113258757996549) (lf 6936723447322287325198) (lf 113258757996549) (lf 113258757996549)))) (node (node (node (lf 1597603) (lf 125353386082348) (lf 7305631311597431685142) (lf 1597603)) (node (lf 11068532865973856059404) (lf 1008923970718318620) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 9371954894725486215220) (lf 1761367) (lf 1761367)) (node (lf 211114689265760) (lf 124805576114212) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 81604190059559036492267526) (lf 1144013270325116980) (lf 122060555894810) (lf 81604190059559036492267526)) (node (lf 11584834534455804051498) (lf 8265060166213724373022) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709958095008) (lf 1117010367815008314) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375413) (lf 1044959921408114758) (lf 3375413) (lf 3375413))) (node (node (lf 10805780631) (lf 1144027563506122757) (lf 8560181054193896308774) (lf 10805780631)) (node (lf 1630279) (lf 1026922976333217836) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 9298194958719975735382) (lf 1941675) (lf 1941675)) (node (lf 3457381) (lf 990883186882166796) (lf 3457381) (lf 3457381))) (node (node (lf 18144022470673) (lf 102258474057756) (lf 18144022470673) (lf 18144022470673)) (node (lf 121509793800333) (lf 1144016568389681198) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1022407285298987028) (lf 2023603) (lf 2023603)) (node (lf 102263507337244) (lf 675621312126959636) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1368199) (lf 8925921326) (lf 828744798969462806) (lf 1368199)) (node (lf 12550824099) (lf 1144040757645852700) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 1135009369000722486) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227913) (lf 124809335062566) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 16643440645) (lf 8560118000500578123808) (lf 1812111379)) (node (lf 68723570860085) (lf 8412724190796216795166) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598382910851810972958756) (lf 9372080998813587701818) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506491) (lf 7674485122781442850828) (lf 3506491) (lf 3506491))) (node (node (lf 86871821664394) (lf 136354475319392) (lf 120958896029756) (lf 86871821664394)) (node (lf 8486466157489772093574) (lf 1144027563506122796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 9298194966416557129828) (lf 8389500973) (lf 8389500973)) (node (lf 3506539) (lf 990906276626694156) (lf 3506539) (lf 3506539))) (node (node (lf 12013838499) (lf 123151745138716) (lf 12013838499) (lf 12013838499)) (node (lf 122609573945543) (lf 1035951066443415598) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980549861) (lf 1022408384944848918) (lf 16980549861) (lf 16980549861)) (node (lf 16644104220) (lf 6936696429023057936404) (lf 16644104220) (lf 16644104220)))) (node (node (node (lf 1646727) (lf 125353386082350) (lf 6936696432321592819738) (lf 1646727)) (node (lf 103915996995733) (lf 963857187447619614) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101305037) (lf 1135024762163740726) (lf 15101305037) (lf 15101305037)) (node (lf 3326229) (lf 1130512370738184252) (lf 3326229) (lf 3326229))) (node (node (lf 10182836931263069331460) (lf 1035930177802911802) (lf 936836689329520672) (lf 10182836931263069331460)) (node (lf 34638576082975) (lf 3624255532) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 9371972922318135263308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 675616914080448524) (lf 3457357) (lf 3457357))) (node (node (lf 10478020867438799962124) (lf 1135033558256893957) (lf 120960238354494) (lf 10478020867438799962124)) (node (lf 14027399365) (lf 1144040757645852716) (lf 14027399365) (lf 14027399365)) (node (lf 2089199) (lf 1022408384273760268) (lf 2089199) (lf 2089199)) (node (lf 3441021) (lf 675618015336906766) (lf 3441021) (lf 3441021))) (node (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 12396644407632368042000) (lf 1008905279020384308) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783975) (lf 1022420479841370138) (lf 17114783975) (lf 17114783975)) (node (lf 963857190736281630) (lf 828743699457835028) (lf 963857190736281630) (lf 963857190736281630))))) (node (node (node (node (lf 1138821) (lf 102263507337260) (lf 5903651740395191353366) (lf 1138821)) (node (lf 1400875) (lf 1008918473160097820) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 1117005969365778484) (lf 14832787605) (lf 14832787605)) (node (lf 1139548161054572732) (lf 1022425977802244128) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 24740957921293) (lf 1008905279020367877) (lf 882790193923866650) (lf 24740957921293)) (node (lf 1515577) (lf 136350045487134) (lf 1515577) (lf 1515577)) (node (lf 1144036915261587614) (lf 1117004870256787514) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211559) (lf 16846143550) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 1135019265209892940) (lf 828753595062485030) (lf 1253401)) (node (lf 11953832472922519257092) (lf 102258474139692) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 9371981930616901648462) (lf 892971) (lf 892971)) (node (lf 3293529) (lf 7674566187574735667212) (lf 3293529) (lf 3293529))) (node (node (lf 87421577519247) (lf 918821190502694940) (lf 87421577519247) (lf 87421577519247)) (node (lf 12249124496039062568972) (lf 126450682740782) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811091) (lf 1130491476929937422) (lf 811091) (lf 811091)) (node (lf 139647037456389) (lf 6936804512115580141582) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 303109) (lf 16643358725) (lf 999887088273063958) (lf 303109)) (node (lf 34637770711055) (lf 1144031961552699420) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104419557713788998) (lf 9298194940028278063156) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25770819680) (lf 124805576327204) (lf 25770819680) (lf 25770819680))) (node (node (lf 86871016292486) (lf 112159112134710) (lf 6789149504627947126816) (lf 86871016292486)) (node (lf 11584834533905444192282) (lf 9371864810638310735902) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 827491) (lf 8486511182484352008250) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 138003609157712) (lf 3408183) (lf 3408183))) (node (node (lf 12416458905) (lf 1035945571099918422) (lf 846777889176649784) (lf 12416458905)) (node (lf 98531217821732469624815622) (lf 1144016568389681196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 9372081014206750490710) (lf 1958059) (lf 1958059)) (node (lf 3408231) (lf 846753699920838668) (lf 3408231) (lf 3408231))) (node (node (lf 10625473221738958618640) (lf 123151745122332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8707800064226900869260) (lf 1135019264605519918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 846758100450377748) (lf 1859795) (lf 1859795)) (node (lf 113258757996572) (lf 5903651739295679725588) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 204805) (lf 102263641554990) (lf 990895282181341206) (lf 204805)) (node (lf 29140480991253) (lf 810734797835304990) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1008918473160097846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 1130506872911527992) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 138547391594550) (lf 990895282852429856) (lf 12013707411)) (node (lf 33538661785629) (lf 9371954882630858309662) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474179749) (lf 9371873843126332932172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 6051198665889813790732) (lf 3178821) (lf 3178821))) (node (node (lf 837756402512576650) (lf 1035953267547095140) (lf 990900782289698876) (lf 837756402512576650)) (node (lf 5436416071) (lf 136353803845676) (lf 5436416071) (lf 5436416071)) (node (lf 1941709) (lf 9372081021903331885156) (lf 1941709) (lf 1941709)) (node (lf 3359091) (lf 5903624714399380570126) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 138546786975772) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 1035953265466703918) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 1130506870629826582) (lf 16443547829) (lf 16443547829)) (node (lf 139646432673797) (lf 990879888884105236) (lf 139646432673797) (lf 139646432673797)))) (node (node (node (lf 109961364422788) (lf 16644087854) (lf 990879889286758426) (lf 109961364422788)) (node (lf 6936804533563976614036) (lf 136350045421598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 138553499295948) (lf 1135030259721961526) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277079) (lf 103360737509436) (lf 3277079) (lf 3277079))) (node (node (lf 810731505810817156) (lf 1135009369000722437) (lf 122056528822304) (lf 810731505810817156)) (node (lf 69823216672815) (lf 123151745138732) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498665) (lf 1144050658485190732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408207) (lf 6051225687487578062860) (lf 3408207) (lf 3408207))) (node (node (lf 18144022454295) (lf 1144040758115811430) (lf 7674737355146901635140) (lf 18144022454295)) (node (lf 1663051) (lf 98959670804526) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1130506869958737932) (lf 17114718415) (lf 17114718415)) (node (lf 3359103) (lf 693632412101591054) (lf 3359103) (lf 3359103))) (node (node (lf 56628540203047) (lf 123151745204252) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448521) (lf 1144013269854765108) (lf 14027448521) (lf 14027448521)) (node (lf 136905775456441) (lf 1022425977399590938) (lf 136905775456441) (lf 136905775456441)) (node (lf 1035914784774340638) (lf 999900282278576148) (lf 1035914784774340638) (lf 1035914784774340638))))) (node (node (node (node (lf 1204359) (lf 112159112134700) (lf 7674539171474529533974) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1135019264605519900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16443482261) (lf 8486466143189543338036) (lf 16443482261) (lf 16443482261)) (node (lf 8523735103) (lf 138003474546720) (lf 8523735103) (lf 8523735103))) (node (node (lf 9463480452) (lf 1035926877187244037) (lf 120956614328346) (lf 9463480452)) (node (lf 1405154423310975000) (lf 7600896314765679738910) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288929) (lf 8265069188806141919290) (lf 6510288929) (lf 6510288929)) (node (lf 3440941) (lf 124807723810884) (lf 3440941) (lf 3440941))) (node (node (lf 5972893719) (lf 963883579015348302) (lf 990895283255083046) (lf 5972893719)) (node (lf 13490495683) (lf 125351036895276) (lf 13490495683) (lf 13490495683)) (node (lf 811083) (lf 8486511197877514797142) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 8560009903114404757516) (lf 3440987) (lf 3440987))) (node (node (lf 720663361889681550) (lf 1026907583170199580) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 114912724082829) (lf 918836583665713198) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 1022424877082640398) (lf 2023669) (lf 2023669)) (node (lf 8925855772) (lf 78071231660046) (lf 8925855772) (lf 8925855772)))) (node (node (node (lf 1351813) (lf 138547391594540) (lf 738672806421889046) (lf 1351813)) (node (lf 91277957943849737030778894) (lf 1135030259721961500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609976631495) (lf 9372080995515052818484) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326211) (lf 1022420480646676518) (lf 3326211) (lf 3326211))) (node (node (lf 1140973581) (lf 117653515976709) (lf 7305658338692754096160) (lf 1140973581)) (node (lf 1126003273486450858) (lf 1117005967889383454) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876195) (lf 8486529196882861523002) (lf 1876195) (lf 1876195)) (node (lf 3211577) (lf 127558583386200) (lf 3211577) (lf 3211577))) (node (node (lf 32437673631771) (lf 1135024762163740677) (lf 101160975843384) (lf 32437673631771)) (node (lf 118211393167559) (lf 1026932871938015276) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056363) (lf 9371972933313251541088) (lf 2056363) (lf 2056363)) (node (lf 3178857) (lf 999902480764993548) (lf 3178857) (lf 3178857))) (node (node (lf 10805829785) (lf 138546786959388) (lf 10805829785) (lf 10805829785)) (node (lf 1695823) (lf 136353266909230) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1022424877485293588) (lf 2007157) (lf 2007157)) (node (lf 125351036682245) (lf 693635710636474388) (lf 125351036682245) (lf 125351036682245)))) (node (node (node (lf 335889) (lf 113254932529157) (lf 120956345892886) (lf 335889)) (node (lf 33538661720085) (lf 1026907583170314270) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 1144026463994478646) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162383) (lf 124806918504504) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 918836583665713157) (lf 87966836310048) (lf 14161207443)) (node (lf 12685107381) (lf 9371972897029367824414) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 9298122895628379537484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 666609714825691148) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 1135032458745249797) (lf 999913479102660668) (lf 15944730714125)) (node (lf 5973286981) (lf 136354475016236) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 1144052860461236348) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 999880490666328078) (lf 3506547) (lf 3506547))) (node (node (lf 88253503491431971867082756) (lf 918833285130780700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8191291231262545068174) (lf 1135033558256893998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 1022431474689376278) (lf 8523800663) (lf 8523800663)) (node (lf 86864505847813) (lf 738671706910261268) (lf 86864505847813) (lf 86864505847813)))) (node (node (node (lf 1812062219) (lf 138547525812270) (lf 738675005445144602) (lf 1812062219)) (node (lf 9002857884217955877012) (lf 6862999530218191224862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202833862863) (lf 1144039658134208566) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440925) (lf 124809335242812) (lf 3440925) (lf 3440925))) (node (node (lf 84023517438318590189256710) (lf 1144016568994218042) (lf 747687702258040868) (lf 84023517438318590189256710)) (node (lf 12685090977) (lf 139646432821292) (lf 12685090977) (lf 12685090977)) (node (lf 15638257893) (lf 8486466157483194499150) (lf 15638257893) (lf 15638257893)) (node (lf 3178833) (lf 693631312589963276) (lf 3178833) (lf 3178833))) (node (node (lf 34636831121431) (lf 138555109204092) (lf 120959433113668) (lf 34636831121431)) (node (lf 13893214411) (lf 1008905279020367918) (lf 13893214411) (lf 13893214411)) (node (lf 15906709713) (lf 1022431474018287628) (lf 15906709713) (lf 15906709713)) (node (lf 3473791) (lf 6125039686479826386958) (lf 3473791) (lf 3473791))) (node (node (lf 88859811120685952419553286) (lf 139646432886812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101206729) (lf 8412553066105004310580) (lf 15101206729) (lf 15101206729)) (node (lf 136905708437688) (lf 138003474497562) (lf 136905708437688) (lf 136905708437688)) (node (lf 1134993976576671774) (lf 999902481301864468) (lf 1134993976576671774) (lf 1134993976576671774))))) (node (node (node (node (lf 1335435) (lf 117656670355500) (lf 6125039690877872898070) (lf 1335435)) (node (lf 33538124849165) (lf 1035941170838618140) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184259220) (lf 8412724202890844700724) (lf 134155184259220) (lf 134155184259220)) (node (lf 140204511772894) (lf 1022408385884373028) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 25840603766799) (lf 136351522545716) (lf 936833390794637338) (lf 25840603766799)) (node (lf 136351858458776) (lf 9297996769550045495326) (lf 136351858458776) (lf 136351858458776)) (node (lf 123710025113761) (lf 9371873833230728282170) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408175) (lf 1022431477910601798) (lf 3408175) (lf 3408175))) (node (node (lf 3825475609) (lf 136353266909189) (lf 91265371193382) (lf 3825475609)) (node (lf 125907840344261) (lf 918836583665713196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958125) (lf 1117018066275565654) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 7231862344203410636812) (lf 3318163) (lf 3318163))) (node (node (lf 999887088878010510) (lf 1144001175226662940) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 121510062301381) (lf 1026922976333217838) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 124809334865934) (lf 2007219) (lf 2007219)) (node (lf 98965106622492) (lf 6051207677487115059220) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 319495) (lf 139647037456428) (lf 7674593214670058078230) (lf 319495)) (node (lf 3959873587) (lf 1135032458745249820) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1008908577555300406) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 1022424878693253158) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 125351036895237) (lf 828750296527601696) (lf 5435957261)) (node (lf 1126002723126591642) (lf 8486466131094915432478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 9298194943326812946490) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 5460875833932270125068) (lf 3359035) (lf 3359035))) (node (node (lf 3959676955) (lf 1026943867054456837) (lf 882808885621538876) (lf 3959676955)) (node (lf 127008023109831) (lf 1144026463994478636) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1135043460572610656) (lf 8389501029) (lf 8389501029)) (node (lf 3342697) (lf 122055186432012) (lf 3342697) (lf 3342697))) (node (node (lf 123156108132504) (lf 102258474074140) (lf 123156108132504) (lf 123156108132504)) (node (lf 12322920481182758518798) (lf 136353803845678) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980582645) (lf 1130488178931875862) (lf 16980582645) (lf 16980582645)) (node (lf 126452763508764) (lf 999883789603913748) (lf 126452763508764) (lf 126452763508764)))) (node (node (node (lf 598057) (lf 117656804573230) (lf 936831191771381782) (lf 598057)) (node (lf 93091568007182266614972436) (lf 810734797835321374) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 23220338714) (lf 1144027563506122806) (lf 23220338714) (lf 23220338714)) (node (lf 3178773) (lf 882808887701962812) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 963872583899070522) (lf 7674728328156437577760) (lf 1220629)) (node (lf 138551150198964) (lf 1135043456143425566) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 9298167931624653324364) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 999880490532110348) (lf 3342663) (lf 3342663))) (node (node (lf 33537319477269) (lf 1144039658604183652) (lf 1044956072446328892) (lf 33537319477269)) (node (lf 7047159881) (lf 1135032458745249836) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 1022399588180606988) (lf 8523735119) (lf 8523735119)) (node (lf 3219847) (lf 6789077437138304417806) (lf 3219847) (lf 3219847))) (node (node (lf 125355399856260) (lf 1026919677798285340) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 837768490630168628) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1044959918186889238) (lf 7986667575) (lf 7986667575)) (node (lf 86870478733342) (lf 7231871355800711905300) (lf 86870478733342) (lf 86870478733342)))) (node (node (node (lf 11476770955) (lf 98964972421172) (lf 828746997992718362) (lf 11476770955)) (node (lf 31339772698647) (lf 8412526032412612132894) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976598687) (lf 138555109113910) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178785) (lf 1044938474623098940) (lf 3178785) (lf 3178785))) (node (node (lf 118207768879251) (lf 1026932871938015237) (lf 990893084097576996) (lf 118207768879251)) (node (lf 4765294659) (lf 927840484519739436) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 8412724217184495861838) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408215) (lf 999883789067042828) (lf 3408215) (lf 3408215))) (node (node (lf 34636696870927) (lf 1144052852273938437) (lf 120960238420048) (lf 34636696870927)) (node (lf 13893197963) (lf 1135006070465789998) (lf 13893197963) (lf 13893197963)) (node (lf 130857723298000) (lf 138003474382860) (lf 130857723298000) (lf 130857723298000)) (node (lf 3244417) (lf 720654011610693646) (lf 3244417) (lf 3244417))) (node (node (lf 15436406918) (lf 1008908577555300380) (lf 15436406918) (lf 15436406918)) (node (lf 680003) (lf 9371783757939645825076) (lf 680003) (lf 680003)) (node (lf 2072827) (lf 1022408385615937568) (lf 2072827) (lf 2072827)) (node (lf 8925855788) (lf 120956211675156) (lf 8925855788) (lf 8925855788)))))) (node (node (node (node (node (lf 548883) (lf 8925921324) (lf 936830092259754004) (lf 548883)) (node (lf 3825541157) (lf 1144016568389681180) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 9298077846437966217268) (lf 14430134467) (lf 14430134467)) (node (lf 1711436585663037500) (lf 124805307678752) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11476885643) (lf 918833285130780677) (lf 846761398247063578) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 918821190502891550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1144037465621446814) (lf 8265060181606887161914) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195173) (lf 15235514430) (lf 3195173) (lf 3195173))) (node (node (lf 963853893275631750) (lf 136353132675077) (lf 120957285629988) (lf 963853893275631750)) (node (lf 14161633475) (lf 136351521865772) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 9371972923417646891086) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 6936696424625011425292) (lf 3211609) (lf 3211609))) (node (node (lf 88521357582479) (lf 810734797835190300) (lf 88521357582479) (lf 88521357582479)) (node (lf 12249124497688531386436) (lf 117653515976750) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 1130485979371716622) (lf 974947) (lf 974947)) (node (lf 117656804573189) (lf 747675607630135310) (lf 117656804573189) (lf 117656804573189)))) (node (node (node (lf 7158066364012550996100) (lf 126450682658821) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 1035945568885194780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106587159) (lf 1117018063993864244) (lf 48934106587159) (lf 48934106587159)) (node (lf 25770836092) (lf 1022424878559035428) (lf 25770836092) (lf 25770836092))) (node (node (lf 81605370651179753903570950) (lf 102263507337270) (lf 6125057710773940551712) (lf 81605370651179753903570950)) (node (lf 11584834534455804051482) (lf 8486421095098641645598) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1013431976714698912) (lf 9298122885732774887482) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 124808529117264) (lf 3424565) (lf 3424565))) (node (node (lf 12416393367) (lf 1144027564110495822) (lf 936839987864404006) (lf 12416393367)) (node (lf 56630687948871) (lf 1035930175722176556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 9371981935014948159574) (lf 1958115) (lf 1958115)) (node (lf 3506533) (lf 828739301411323916) (lf 3506533) (lf 3506533))) (node (node (lf 53328528793629) (lf 112155286667292) (lf 53328528793629) (lf 53328528793629)) (node (lf 130305886822541) (lf 963882476215304238) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 1130493676355878932) (lf 2056419) (lf 2056419)) (node (lf 112155286536197) (lf 7674521155976508391444) (lf 112155286536197) (lf 112155286536197)))) (node (node (node (lf 1630343) (lf 9060139054) (lf 7674674279463350894614) (lf 1630343)) (node (lf 12550824083) (lf 138555109113884) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 1144016568389681206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 1044959919260631078) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 16644087862) (lf 846764695037116448) (lf 1812127763)) (node (lf 33539064438813) (lf 8486511167091189219358) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 7896134317226884448332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 999877191997177868) (lf 3522875) (lf 3522875))) (node (node (lf 102265185853586) (lf 136354475335776) (lf 122058407657532) (lf 102265185853586)) (node (lf 8486466157489704943750) (lf 1008923970718318636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 9371981942711529554020) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 120955675017228) (lf 3539307) (lf 3539307))) (node (node (lf 11476983971) (lf 125351036829724) (lf 11476983971) (lf 11476983971)) (node (lf 114912858267791) (lf 136354475016238) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072821) (lf 1022418280549646358) (lf 2072821) (lf 2072821)) (node (lf 138546786828293) (lf 720657308400746516) (lf 138546786828293) (lf 138546786828293)))) (node (node (node (lf 1253509) (lf 126450682675205) (lf 720660606935629850) (lf 1253509)) (node (lf 103916265447573) (lf 1008893184392413214) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980386013) (lf 1144031961552699446) (lf 16980386013) (lf 16980386013)) (node (lf 3162391) (lf 936852083230507068) (lf 3162391) (lf 3162391))) (node (node (lf 10268876947) (lf 1035930177937129530) (lf 990906277968871456) (lf 10268876947)) (node (lf 69823216705583) (lf 102258474074156) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 1117019165116121164) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 675616915825278988) (lf 3490125) (lf 3490125))) (node (node (lf 10478020865789331144716) (lf 1135033558861054054) (lf 14764671038) (lf 10478020865789331144716)) (node (lf 15638012101) (lf 138555109113900) (lf 15638012101) (lf 15638012101)) (node (lf 1958095) (lf 1022418279878557708) (lf 1958095) (lf 1958095)) (node (lf 3473789) (lf 990874390923231246) (lf 3473789) (lf 3473789))) (node (node (lf 30239724216359) (lf 102258474139676) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573325) (lf 1035926877187260468) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783959) (lf 1130506870898262042) (lf 17114783959) (lf 17114783959)) (node (lf 1008893187010068510) (lf 7674674278363839266836) (lf 1008893187010068510) (lf 1008893187010068510))))) (node (node (node (node (lf 1204357) (lf 102258474057735) (lf 6125012669280108625942) (lf 1204357)) (node (lf 3154485291) (lf 1026932871938015260) (lf 3154485291) (lf 3154485291)) (node (lf 14161584277) (lf 9298086853637220974644) (lf 14161584277) (lf 14161584277)) (node (lf 1139548160517701820) (lf 1022431475360464928) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 42334217805837) (lf 1026919677798285317) (lf 891797393312825370) (lf 42334217805837)) (node (lf 11511025036863824265240) (lf 1134993975837900830) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 9298077849736501100602) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 127558583386174) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 1135019265344110668) (lf 7674674288259443916838) (lf 1677910037)) (node (lf 11953940559313576148996) (lf 112155286749228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 1135043459364651086) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 720652912099065868) (lf 3342681) (lf 3342681))) (node (node (lf 122606218076311) (lf 927828389891653660) (lf 122606218076311) (lf 122606218076311)) (node (lf 12249124497688531337228) (lf 16643440686) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811059) (lf 846754801915494414) (lf 811059) (lf 811059)) (node (lf 86870478536732) (lf 828740400922951694) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 565253) (lf 16644087852) (lf 8560009908611962896406) (lf 565253)) (node (lf 61027123585039) (lf 1026943867054456860) (lf 61027123585039) (lf 61027123585039)) (node (lf 12618104419557713788950) (lf 9371981916323250487348) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162371) (lf 1044959919126413348) (lf 3162371) (lf 3162371))) (node (node (lf 927828394254614662) (lf 112159246352438) (lf 6936723457217891975200) (lf 927828394254614662)) (node (lf 103916399648939) (lf 7896134291938117009438) (lf 103916399648939) (lf 103916399648939)) (node (lf 843875) (lf 1117015865373229114) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 15235514456) (lf 3424567) (lf 3424567))) (node (node (lf 828750302635278484) (lf 136353803845637) (lf 990895284463042616) (lf 828750302635278484)) (node (lf 98531217821735768226848774) (lf 927853678659469356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859787) (lf 8486529217773582450784) (lf 1859787) (lf 1859787)) (node (lf 3424615) (lf 7674692288364302270476) (lf 3424615) (lf 3424615))) (node (node (lf 87046200935750735069642768) (lf 125351036813340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8707854109071898132620) (lf 1144026463994478638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 1022420479438716948) (lf 1859763) (lf 1859763)) (node (lf 117656804573212) (lf 6125012668180596998164) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 335877) (lf 112155286683653) (lf 999902481436082198) (lf 335877)) (node (lf 33538930286629) (lf 837756396002181150) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549291054346977352) (lf 1035940071326974006) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195149) (lf 124806918291512) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 138547525812278) (lf 999902482107170848) (lf 14161191059)) (node (lf 68723570810925) (lf 8486529181489698734110) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 8265105227498765598796) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 6124985642184786214924) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236565) (lf 1035953267681312868) (lf 999907981544439868) (lf 18143888236565)) (node (lf 5973286983) (lf 1135024762163740716) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 1135043460975263846) (lf 16980484325) (lf 16980484325)) (node (lf 3391859) (lf 6789068429939049660430) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275619) (lf 139646432821276) (lf 55528894275619) (lf 55528894275619)) (node (lf 122609439662223) (lf 1135032458745249838) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007221) (lf 124804636590102) (lf 2007221) (lf 2007221)) (node (lf 139646903238684) (lf 999887088138846228) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 1138699) (lf 16644104238) (lf 999887088541499418) (lf 1138699)) (node (lf 9002857885867424759972) (lf 1134993975837835294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162959) (lf 1144037459110920246) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 124807186939964) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 1135009369605242938) (lf 122060555943968) (lf 1237015)) (node (lf 69823216672799) (lf 125351036829740) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282128667113555558440) (lf 9372081008709192351820) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440975) (lf 6125012663782550487052) (lf 3440975) (lf 3440975))) (node (node (lf 18144022454287) (lf 1144040758250029158) (lf 891820484265033796) (lf 18144022454287)) (node (lf 5302231115) (lf 837768490630152238) (lf 5302231115) (lf 5302231115)) (node (lf 16040927441) (lf 124803965501452) (lf 16040927441) (lf 16040927441)) (node (lf 3383707) (lf 693632413846421518) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 125351036895260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206735) (lf 7527109350565335220276) (lf 15101206735) (lf 15101206735)) (node (lf 136905641238713) (lf 1022431474957811738) (lf 136905641238713) (lf 136905641238713)) (node (lf 136350045290501) (lf 846758097967349780) (lf 136350045290501) (lf 136350045290501))))) (node (node (node (node (lf 1335431) (lf 112159246352428) (lf 693636811892932630) (lf 1335431)) (node (lf 12550758563) (lf 1144026463994478620) (lf 12550758563) (lf 12550758563)) (node (lf 16443285653) (lf 1117010367412355124) (lf 16443285653) (lf 16443285653)) (node (lf 1720444884563640382) (lf 124809469231136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112159649513604) (lf 1035926879268028468) (lf 122056125956122) (lf 112159649513604)) (node (lf 12416622745) (lf 8264979101420431556638) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 8486430117691059191866) (lf 6510223393) (lf 6510223393)) (node (lf 3457325) (lf 124809335308356) (lf 3457325) (lf 3457325))) (node (node (lf 2214797333) (lf 1026933971449659397) (lf 8560136018197622521894) (lf 2214797333)) (node (lf 13758931139) (lf 16643440684) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 1117015867252277334) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 6125057699778824273932) (lf 3473755) (lf 3473755))) (node (node (lf 8191075032088930599054) (lf 1035914782559158300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 121509793849541) (lf 927843783054671918) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 1022425976594284558) (lf 2056437) (lf 2056437)) (node (lf 9060073500) (lf 120955809021966) (lf 9060073500) (lf 9060073500)))) (node (node (node (lf 1613957) (lf 138547525812268) (lf 6936723451720333836310) (lf 1613957)) (node (lf 1466419) (lf 1144037459110920220) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 918836583665713206) (lf 122609976631447) (lf 122609976631447)) (node (lf 3416479) (lf 1130506871703568422) (lf 3416479) (lf 3416479))) (node (node (lf 2214731791) (lf 117656804573238) (lf 747685504979615776) (lf 2214731791)) (node (lf 1126003273486450842) (lf 9298086841542593069086) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892579) (lf 1117018064396517434) (lf 1892579) (lf 1892579)) (node (lf 3227961) (lf 14899970147) (lf 3227961) (lf 3227961))) (node (node (lf 2080612379) (lf 1135024762768031830) (lf 120958627594296) (lf 2080612379)) (node (lf 127007486189767) (lf 1035940071326973996) (lf 127007486189767) (lf 127007486189767)) (node (lf 1663147) (lf 1117019166458298464) (lf 1663147) (lf 1663147)) (node (lf 3228009) (lf 936825693676224524) (lf 3228009) (lf 3228009))) (node (node (lf 123705863954585) (lf 139646432804892) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535523106831) (lf 1135020364117164078) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 1022431474555158548) (lf 8389566565) (lf 8389566565)) (node (lf 125353251864604) (lf 7674539170375017906196) (lf 125353251864604) (lf 125353251864604)))) (node (node (node (lf 598033) (lf 113258757996590) (lf 122055857520662) (lf 598033)) (node (lf 64324987297813) (lf 136350045405214) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 963883575726948406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211535) (lf 124809335210040) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 918836587491065914) (lf 120957016981536) (lf 12013756563)) (node (lf 16980091067) (lf 1117019162029113374) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 9371909871923351961676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 7674512144379207122956) (lf 3227975) (lf 3227975))) (node (node (lf 33537051025429) (lf 1135032459349426276) (lf 120958896242748) (lf 33537051025429)) (node (lf 7047028805) (lf 1135030259721961516) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 138001326563388) (lf 8523735143) (lf 8523735143)) (node (lf 3252619) (lf 5682272792713718054926) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 927840484519739420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781587041621250719886) (lf 138555109113902) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800631) (lf 124804636803094) (lf 8523800631) (lf 8523800631)) (node (lf 86870344450078) (lf 6789149498030877360148) (lf 86870344450078) (lf 86870344450078)))) (node (node (node (lf 2885804043) (lf 139646432821253) (lf 6936723453919357091866) (lf 2885804043)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025097375) (lf 136354877718582) (lf 123710025097375) (lf 123710025097375)) (node (lf 3473693) (lf 138003474776124) (lf 3473693) (lf 3473693))) (node (node (lf 84023517546404981246148614) (lf 927853678659469317) (lf 999890387747520548) (lf 84023517546404981246148614)) (node (lf 1548449) (lf 98959670804524) (lf 1548449) (lf 1548449)) (node (lf 136904835916005) (lf 1117010369157185614) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 7674539165976971395084) (lf 3244369) (lf 3244369))) (node (node (lf 34636831121423) (lf 139654620758021) (lf 1044942872669519940) (lf 34636831121423)) (node (lf 13758980291) (lf 1026919677798285358) (lf 13758980291) (lf 13758980291)) (node (lf 1941737) (lf 124803965714444) (lf 1941737) (lf 1941737)) (node (lf 3506559) (lf 6936696425724523053070) (lf 3506559) (lf 3506559))) (node (node (lf 11208507526) (lf 918836583665713180) (lf 11208507526) (lf 11208507526)) (node (lf 1008921229322191048) (lf 8486340042399976734772) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1121531563521933496) (lf 124809469181978) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 1144001175697211422) (lf 891794094777942036) (lf 1144001175697211422) (lf 1144001175697211422))))) (node (node (node (node (lf 1597579) (lf 123151745122309) (lf 6789122477532624715798) (lf 1597579)) (node (lf 11068316684945203691532) (lf 136353266909212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134154513055892) (lf 8486511179185817124916) (lf 134154513055892) (lf 134154513055892)) (node (lf 140204511707358) (lf 1022418281489170468) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 43433863553039) (lf 1135006070465789957) (lf 990906277566218266) (lf 43433863553039)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 8265105217603160948794) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440943) (lf 124807858028614) (lf 3440943) (lf 3440943))) (node (node (lf 5972959257) (lf 136353267376206) (lf 120957419634726) (lf 5972959257)) (node (lf 15369576645) (lf 927843783054671916) (lf 15369576645) (lf 15369576645)) (node (lf 1941731) (lf 9298185951520720978006) (lf 1941731) (lf 1941731)) (node (lf 3514795) (lf 738667310608580620) (lf 3514795) (lf 3514795))) (node (node (lf 999886538786652302) (lf 3087368220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724033677) (lf 1035930175722176558) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 138003608616974) (lf 2056439) (lf 2056439)) (node (lf 3624108037) (lf 6124994653782087483412) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 581639) (lf 98959536537605) (lf 990883187553255446) (lf 581639)) (node (lf 12550840499) (lf 1144039658134208540) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 1026922976333217846) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 1022425978204897318) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 125353251864630) (lf 7674674284960909033504) (lf 5436088337)) (node (lf 1548349) (lf 1117010365935960094) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 9371981919621785370682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 5903597691702104670220) (lf 3391803) (lf 3391803))) (node (node (lf 102815008776339) (lf 1026943869269082208) (lf 891816085010497596) (lf 102815008776339)) (node (lf 7896134315035445444742) (lf 963883575726948396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 1144050659827368032) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 1044912086343729164) (lf 3359083) (lf 3359083))) (node (node (lf 2617548835) (lf 112155286683676) (lf 2617548835) (lf 2617548835)) (node (lf 12322920480632667160590) (lf 1135024762163740718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16712114405) (lf 1022405086409916438) (lf 16712114405) (lf 16712114405)) (node (lf 126452897726492) (lf 8559982885914686996500) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 79791760605869320014184452) (lf 123154228576302) (lf 120956346105878) (lf 79791760605869320014184452)) (node (lf 93091568025196665124454420) (lf 86865042849822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 23220273178) (lf 1008923970718318646) (lf 23220273178) (lf 23220273178)) (node (lf 3195157) (lf 1022424880169648188) (lf 3195157) (lf 3195157))) (node (node (lf 83417800140907063963435012) (lf 1008908577555300357) (lf 7674737335355692335136) (lf 83417800140907063963435012)) (node (lf 34638576148527) (lf 1144050655398182942) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288199) (lf 9371954907919625748556) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375437) (lf 8559955859918876213260) (lf 3375437) (lf 3375437))) (node (node (lf 33537319477261) (lf 1144039658738401380) (lf 120959567183934) (lf 33537319477261)) (node (lf 13490512069) (lf 1144039658134208556) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 1022401787203895308) (lf 8523735087) (lf 8523735087)) (node (lf 3375485) (lf 6936651389728249266190) (lf 3375485) (lf 3375485))) (node (node (lf 1026919682161262724) (lf 1035926877187244060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412365) (lf 918833285130797108) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 1022405086678351898) (lf 17114800375) (lf 17114800375)) (node (lf 837756401169678366) (lf 990883187419037716) (lf 837756401169678366) (lf 837756401169678366)))) (node (node (node (lf 13624254603) (lf 98965106638900) (lf 828746999737548826) (lf 13624254603)) (node (lf 34638307680295) (lf 1116991674238009374) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202699579551) (lf 139654620758070) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211553) (lf 1044959920737026108) (lf 3211553) (lf 3211553))) (node (node (lf 118208171548823) (lf 1026932874152804428) (lf 846766894060372004) (lf 118208171548823)) (node (lf 13356277955) (lf 963869282075574316) (lf 13356277955) (lf 13356277955)) (node (lf 16712016101) (lf 1117015866715406414) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 8559982881516640485388) (lf 3424599) (lf 3424599))) (node (node (lf 34636696838159) (lf 1144052852743716988) (lf 122059750047824) (lf 34636696838159)) (node (lf 927853687049044106) (lf 1144013269854748718) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974965) (lf 124809469067276) (lf 974965) (lf 974965)) (node (lf 3342721) (lf 990879888481452046) (lf 3342721) (lf 3342721))) (node (node (lf 126455045701766) (lf 1026922976333217820) (lf 126455045701766) (lf 126455045701766)) (node (lf 679955) (lf 7600977391653600460852) (lf 679955) (lf 679955)) (node (lf 2089211) (lf 1022418281220735008) (lf 2089211) (lf 2089211)) (node (lf 98959536521221) (lf 122055723302932) (lf 98959536521221) (lf 98959536521221)))))))
set_option maxRecDepth 524288 in
private def p31915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480e31b877124f108ae115845f08ba0dcc1fd8c0d08de305a308d25d14fe18449018c310c463084934927aa407184492e8a7f24ce1c4c31b877124f5184630092030c2230c2901d25d14fe157c115862318422c1c107854524f61dc431b871324820dcc606846f182e0fec901527d86ce01b293dd25d14fe157c93cd1cf17d149063898741248149de29d85530a9e30145838c2706e2083c93ac4ad0a35499e2358c052362278292ed2710abe2fa42eb86170ee218dc3899267184218043118c3105ae4972933c22b08ee11cc922cc0d182e44ae1b98eb787f6116a35bc6830897191c02f42b98eae1ada115c22b0aca112c115cc33248a499c618925116f6157c75b916b05e229fc0dc84a707ba0fcc1f78c05181a0dc42a182b9225608ac116851b07761d043b186eca4e71c3435dc71d0d75480e901845c885f0fec2175245a48a2dea270c4e10a0949169228601249e30cc938c2ed17d118fe31f8692a4df15342be5245a4a22c1c4f0889b248a0e0404780991e7949a63b886370e26480c934526d8c02493a935c5a5056949a622f83712489499e928860f88ce0b5c30752358e86146a30cc5650c31183e300860f0c1a149491a526585e22dea3b0c6370ec13d260478f48a4c70c841d552618802111a92fc59d0b62107292dc76f0e21494692d92510c0249762e3924ca4b70b5c928525980d606f292bc54b0ace15f2928cc31184218043119250a4ab034408552538642107a928cc33249f159430f524d8a96182a925c403080a009a924c6010c410af630082bc8897180430f444587de0f6a1bec44b0b4611121bdc37d06f6009a923c4af09b949162328c04a487179c30c52218a96488244ec4b7097607e215cc2b9042e22740fb524188b6163428d523f8716482c36f858d247b18fc39f851aa46f06e48cac47309510ae62ae8373160e46546139237057148ee28d82310e821d8c34e52378a8212b415f82d718622dec2db820f240f181c28d875f0ede1cfa8cac2b90aba0dcc300920703ca227425a85490a7248dc6159195095e174c15e8131011248ec27584db0e5a18dc389845ea4770dcc91b8549240e15f41da889d05ae30c40fc8623004a30841f9837ea46f152415f8b07240e13d42be83dd05ae30c44f08b7b0a8a188c1078c2107e63014047838b044a48a6373871f0d310ae61b98b070c02227415c9237232a0ad215cc6010a9615246188c2724520ae4098845ea46f12dc3008373160e0ed4903889b0a7248dc6188623184248e409880892476309c27a857d07e60dfc012830103b6134a91dd22908bd48e630082b8a45316dc2a087110c7e1d7c9148606a46f180430592358b3a0ad2919c5c70c1518ee31d8718a4631d8c389522f86f20ddc01351c3a3861c4a916c023028948ae044830701b2009a914c2d313c1489e90f8772a44b12e425d80268dcb1d2c3725209a4120e32911c20b041243ea910c6010b8e0b5c3055203826e27823b6d2030ed91a8e257851b0e8218dc3b886168c7b18f4351469f8d3e487e3ac872ea433084c118520796f6481c2b28c32a337466c28d5213864e1372903d2070ace3032903c373240e07242aa81e50ac630ac25785d3160e083c90c921317f21554296852905ae0af461881310a8a487622f921b8a361c5c3a58742a4270afc90989e0a433083c2aa921517f20b9c90bc6170eea18e43508230a42b14b429482b4a427084c173813b237b46f430b5211847a0a92907c213047a0ab2906c4670b8e1822905c45b07164826388876f0dbd481e44e856303f1481638892038ede1d7a900c74b0d4147fe350874b0ee947f6149805f0d72191e3a4864684ef0bfc1a041df806a07040ef426d84da167413b51fb8cbe43963ae867e819f033c06685b2a1c308fc15a50dfa1be43841a690e4a1bf0d3c1ac90dea3f300cc095806ca3ef07040ee51f58b9e09c28f9c04706060dd419f518b896a12e419143cb8796462c1a28343078a0bfc1d5518b86be0d841d543cb8796462a8f8c2050412429a8f7c04500d947b606580eca3d7032c09580ec886b10ec21a85b2a3d3011c1b1806ca3cf03640a251e5896e17fc2f285b2812b00c404a51e38b1e162c28d84db0e821d8c39646878eba1a1a0fdc045038207ea0fec04503f91b4e3ad86d2a3c3476c22f82a70e2216148efc63f23bb1d7c30351db8d7a1b1431f863b0ebe1c6422e845f0b06142c30351b986e204ec8dc91d98c7e1af438891d7855647562c88460a37319cc36f91b902c9474e2fe854f0b8a182a8e8c29b00d9473e2eb82ef0c2d47361b4806ca397472c303875f0c7e1af43a682a50a2e164a8e5c5090a1a164c15287510eb21b028e4c6950dc6471e8d28519071947163b786bca38718dc3b851c187be0dbc1c551bf8676009a8d2c547234946f68d482a8a34312b42dd8541234146ee30082d70c16149415a51b9892e0e2a8dbc23f04e946d625a84ce8c230adc15c859d0a4a18428d9c1cd044146c609b919ea35f0a6413851ad827a0ab28d5c4b5064213528d4c771234f1d8c35f51a5811e089a8d1c23b054946860e984c68deb19543ad86f4a33f0dc422f519d8a361dc48cdc7630e8146662ff861ea32f08f41555195848a07ea8c9c13d055146463b7876ca31f171c308518d811e05928c5c303068d46261b783270771461e109821115e1) (ReplayFast.packedGroup 6 0x43dc239885e92873cfc35547bd806a43d431187bd03da217c72687948f7b250c72687bc9e2f00cc018803510f222944ae896d03a607b487a90f31fa63c5c17587f70f9e05540ad9073214e060417a903104f643c226ec0350ffa20ec40088231052157c17685d70b7214f40f690f509ba181a958c8bf10fa2114403853d03a6083c1678221059e16dc29e92af8d363cfe365876b0c0d39360dc8f3e8d5f12b439086a50986096c275828d0be5137611c84ad0ece1d943a587590e621abc26e84db050a0c9427584bf04a63932800c4b720011aa635486978e961a5a1d9c031006e0fcc1d952ab82aa377a222c5670889468e10991a2a0c3418478181551f81400627c85e109c93cfe0198031006a4aaa783c3fb08b91bc63a586f09de7400479f815b21b5373635f8f0702aa419235fc14f02b63bca350c033006a37320fcc6a109f2259c2758037099e255c256803300c2004401a887303f2156c35f88cd0bb607b426d872b0ede1c8495785c3053209cc11f88ef05be43d2957c4eb006e133c4ab84ad114216ec2618541106949fe12485b28d7f1a8427c89670ab613ac01b84cf12ae12b40198035119a176c0f684db0e5a1d8c35f927f1142170c14c826d04e608fc15f823711de4ab610982df05494aae7ea90a902b63c6a948c25b0e4b1c943a586a8a51b0afc17d528b8e461d6434a527f83a620d2802c4db251e0a92801d2010d853f761008e469ccb159c1f7857c9c9b00cc01b8fdd2006135c80246a18b821a82272c56309c9186623f86188d4316ac350897f1c6f177c6f0c5650c351a862f885d10bc2259c46685571bc21dd43a586a10aae21cc41a82ed03da083c1184de18c2e0bb4439472f8bc617c2267c4b5099d1bbe39787590ddd133e2df84ff099d373614c82729b831d2c39245ab8b5600cc01b85a90b2e107a6dec039014e0bc40544d9f8aae13626c9c3e31b1b06c437c87490d0519163ab864500bd36261f1927f00bd224e39187590ec92196093806c8b572194948928d255616ac449859f0b2e47442fa4d879b1a367c6c4843d02da361a6c6c17302de36f421e8df892b3200c2fa48e39c3237846c6843d02f23702459c7050ccf1d6c3334885a4821c5a401c12d00d916ae94585aa850315642ed86390e5a0a043a7c7630e9e164a2d5c533008214a402383d7008a010c25e88030b5639ac7268d931c6e39946e6827d10bb0edc45945ab802e16ac300859703ba09bc4ac480389f2200a415c3b7102310a448a48038b52010c023859f0892005c2ff86010532238c415885d1022200c7388e6508523732408c5ff0c0223d440888a9110a213417682cf1cb54aae2bd929092b3200c40882cf1109200e16282c91005217602285ff0c0224ec46e88b712b2217232fc75d0cbd4aa61628b22a54f2c2c1628b2ca54b0d5422c52a38d0206ca45dc8bb0c46234a872c0c301e9193e872864ea543174c2ed8c80a53f0a1c3b9929d8eb21aba94dc5bb0ea31d643a885928e131d5c38452998cfa19563ad8654a52f1c243ab8680a51b4a44449859f0b2e17d414d928ca527174c2ab929308914a562e9855707ae4a4e1928617244e1362946c4f90b3e165c2fa928d0c0201b40fe88f112d221d4467895985ce2562947d2410d854a362ff898123a14a263ae864e9c7709f48fe489985920b14400482b91ce25bc44c88c31056074c16282e321fd25660f68e3a90cb224c2d3859f0b2e4a3443284ff099e17cc268803700da005c471c29903b5219643288938b3e165c28185f090cb4a3c946928b12b217fc30088932512219493d82e71cb5224e14c889323a2238416288909127238c162889292b3255c4ac806ca523167c2cb85f0a51f167c2cb85f4a51b167c2cb829b0be94a2e2cf859724f12196432886300d94a2647188e100d94a1e92086a88d5b469c356528588b2191e02f86470e1549fe93f8644a5070d6408f849308b24a061f2870924ff1d5c37b527b92ba257c03647198baa0fec22e87190e3e1b143bb82a90293144c30b41478292006c0a3527985e617d2211c2a924d6118a20dc41b0b36108a93bc247048a48ba93ac23d027a46b422e926b8d8e1b2c38d52678bfe17942b4861a8e8317743a0520d8bfa4832115c22b24cd1bfe935861a8c3f1d6437f422b8c3e2fe41158c330a761494290851d0a9a15246028c270c360dc42db85a50bce0ad460b82bf1d6e49c690286068de71c7c37951d78276475a30fc61f24cf152c618525d8d961b1a30fc61f160d491635892418e961cc2919c4792331187e30f876f0ebe0b2429d8549184e484e2db8606a4230b9c5bd473f85c64842388c23d05c20a9230fc6bd04220b2430f8a7f027a465c5f4461f8e22148428e873f1866187c23f848124891cfe10892130e7e14ec30a854d0a923014613837124e9484e38886bd04220b2415285910a9a3014901c37108b5470619e84e2a31f04f422f46eb8ede1baa3a1c4af24251d06078828a8c730c9c26c422b84562dea308c547011e4702115c55f24ba29fc90189e10e26184492e8a7f026e0b5c61886230456308231bc2d3160d184692e8a7f0abe18049208c310c2218dc389874124ce49dc8c74611a48230c4308813124e2157c30087710c2e162422e87170c721d0c93b9232a4d30fa41eb52418c2204c492e8a7f0abe188c610822b0e26)) (q (ReplayFast.packedGroup 6 0x16f42f950e586e6116a6cfc0d10205361e10982ac91c7177c2b686208eff083c39143d58a560f523b7c2ff06851d8e31d845a8d5f16ec35746a38ac21a8a140c4af05011d7610892ba8eb7010495747599b0e238a3abc37123ad1d5617092748ea70bac879474d817e4a0a31cc5d90c711bfe2ff86fe8797011c1e5474b8ab246223a4c3932231136e25784da8d7f057435f4747807643923a2c4af1b3d18662ff86188167010c059473985be483a39bc07b23cd130625684c081bf00ac06f44d9895e13620ebc02d03ad075601681d4861b00bc186430f805e0c3a048c0290121024e014809281ef00ec07b40f5807603d207cc03b01f103ce01d80f281c700ac07140a580720292054c0390151029e01c80a6815700e405541f1807a07c20f9c03d03e507be01e81ee81cb00ac0724311805e0c420fac03d03e9038601580e0865700fc195432d807e0cb2194c03f06510cc601f8330865f00fc19746e18ec61b82325c76f0c951cae3b7872a8e3f1d2439c46f98e921be236cc7490db11b5e3ab87368cd71d5c33546618eae1982365c7570dad1aae36586aa8d371b2c34d467b8d9619ea381c71f0e051b9e38f86e68cf31c7c33c47238e9648d2353c7590d4d1b463ac87228d931b24368473d8d921cf2387c6c90e1d1bee36486fa8e3b1b243bf46dd8d921b7210ac71d04291cee38e873a8d1f1c7434746898e3a1a22318c75d0c611b3e3ae86ce8c5f1d6c317468b8eb61a2a2c9c7550b251a463a985928c971d342c9451b8e8e146a324c7450a350856348821480bf192c02f46438c92017a320c64300bd18d6320805e801718d400546338c66002a318c631001546f6173855f0276084c8de46c78d8e1b2c3bc8616a5830ba409e82a70b220aa428c858b0a26185c3b887138ec61c4c23144c3895a130a262c4ad0989131e25684c69c6f17fc71b4de18bfe3782350c5c30d41139625b84e490fb0fa443e43b38a9a0eca2d5c5fd0b55493e2ff924ea49b17f492652438bfe490a13bc04704ed49560219254a1c3180487051eb806647aa8f6c03323d94afe03d809483ef01140fb41ff808a07fa1a1c04706850d1e02383468683011c1a0433f808e0cfa1a2c047068918762ff861c8c3717fc30d46218bfe18820eec03503b918362fe860c839712ec0e5430989720c22076c03301d902c602080b089d312dc274410580860412083c043020d042e021810a8213010c08452bd808202ca056c041015902be02080ae812f00c404b409980620262081c0430205134625a84d089cf12dc27344e3896e138a0edc03503b5078e01a81e283c300d40f04323806e0c8a15ac60105690ade30082b68577180415d44d3896a134a26ac4b509a9182e2fe860a8c1317f430444cf8a92133a44ec0451139462e01b918aa5770b2495cc13d23b6464a95ac5210a3a4ad295bc5ff256b177c30d462f8c5e002a959c0f120894ac68018234a55f02b40419213810a14e28ffc34309720c142d944098b66036c8ef4407880e10240135151a2a2432424890caa2a3125c24a9150a3bf14c4297808b244947068a684d7222944661e1849907ed136e2ab84daa1ef16642d085f0a1e7157c05191cf23fe08d2878c5bf09fe17c2868c54103a60882839c5e30ace12dc27c91c0a063011c1be50058ab63fde2e986169eab12b42578d449e7f174c2ea8d249e2f178c763c5c10be939362af855717a9250e200841e8bf7170420f45f98bf216542fd48d19e763ff40ad90d6917f053c0ad8efa9133049c2fa487d8ace0dd41ec48459ea23fe41db8ff6905343447bc83b721a51cfe7b58ebf02aa3d32398cf731eaa055476346bd802600540a244dd8b8217c20fcc5670a060fb42be406183f200dc267803300c2004401a85ab09ba1cfc2e182990d4209b411b85a503ee0afc2f9900109d61af471b873110521ef442282e310f11ef617382df11a11cc640387fd05be203235ec7bd0a8a20a410882a50d7a1b0c3b7874b0ebe1cc443e921310c521f690988bf129a217e257855b0bb6217a414c54511c2212c45388e5095a16dc0f6855b0bb6136c3ebd1df0e551ef641488070ffa2034257855b0bb607b410990048e7f16ac0fc84dd0fae38dc3de88411106229410988990ebe1dbc35e873f10f9226601b84cf1122225e2db853d0c0d1ef62d58e3703f213743eb8037099e16e43de8545112e218c470895d05ce1a7c8d148978b5607e426e87d70f7a074c2a285b91132212c1088896913307e43eb820f03a615142dc8897a55e08823dec7fd1c6e13743de880d05ce20ea3dec4dd0f79217e0f684da8faf226444182cf101918fe31f86bc8f7b16e401b84cf0ffa203441191a30a7a1a7e8ef86bc89bb13742e1823f0d411376030801103ee400401a8031006e133c71b92b109ba1a7c1678841114a225c17681ed21ea0874790469f806600d43fe883b100220a417681ed21ea09547ed44dd80c200440fb8035006e137478b85d70f7a210444888970abe083c17684ad03da446487a84bf09b61a7c11847bd80c200440fb8033006a1ef4431894d05da07b487a91131fb6094c179910c8f7b1514030801103ee019c00781d30f7a040c42f82ef05da1f5a42fc2390b7200d487a903504fa250c12d47bd847216e4030801103ee019c00780350f7a0bb44a1825b04f209ec8188623020e) (ReplayFast.packedGroup 6 0x15342fc82f3137e0ad48c489bb046e143a37ec4c327c6159423a89c124ce26ec4e480f1064e0dcc1fd84330e021bf43789231077246241ee926f137d130e26189ca8b87499c4e444c389d60fec9f1860d09f213fc9f389c9138e176497089cf1376473c9a38775046e08e46e089b90986170c16a81cd053209ba9f4d1d10bf14f9e9e489cd0a8a267a9f2c54d07e615f231cc4af0c714f8e4e293dd139e4f8631189cb139a0b5c9efc5bd24994f7671b89caa49315b42409248a5c312bc23a84791382261419392e0a7b708e42ee864aa7b3049c08452a38c8a4a8a9ebc5b3019e08fc96a53d586de0ee29e9c53705794f462e091d6a357172c8d553cf939a4f262a5920c84431a5c11053c589ea158c2be48e388ea238a306c5b5278a27149e489c70b6e16ec4e689b908ce0b6c30653cd86ce0c8a9e4d3c9139a153c9e2920d13894f2e37883b8a793272c2dc89b9277313fc9dc53c5a79227342db89c7278a273c4e585df0b7226e42da829909fe17ca9e4d3c5139e4f2428e92b713954f264e593c926d626e29e4d3c5139e177c2dd90f1138d4f164e593c5138e16ec4dc8623139a152c9e453c58c4627349e2857f0b0616d4901863b0eee43c42d285e1139226ec2ab861705c646ec4de53c98c464dac4e653c784220a929e2d3c50c4627329e2c9bf0b6a475a9e1c211133d4f0619084cea77f07040fb52f78b624eac97b82baa77b169413753318c3e4cc29ddc4cd083d4ee614c85f8a76f0c8421041c9839213a29c3c06100d903f6010801b01fa4e1a9dac1072767035406985b2a76301e404a465b8dba196a9d7c0c301c54eb628e852b07590e6e1d4839b0a714eae122821705754ea626b81f08c6b00a405e86348aeb149429b83ae8adf15d42b78538a74f056c0704653818a053c07044c986ce153426445cd8b9a13521edc6dd0ce10f561ea83da861b0c343648652874716542d1841c872b0e541d18538a74b081c016803b0226112a9d1c11b018610a407b4691a4821a42264c4c90645035e06b85b2a743030c07044cb89960782048c0df000602429cfc3c5087a0cfa9ccc25327314e5e86a835921a60d749cb539d80f6025a9cdc08702894e6602d805d03ae039434486628caf01c405380932512195a9cbc57b21b54e5603880a8a37f101c9c38443020246fa9c9c6590cd603d293ec03724f9369e015802d1b4d4e462e7924b083d4e3e44984c0a71b01d4053538b9d3e390c26b8eb4a713190c39d84f2a70f101c223476f86be1dba0eac1bf03a91d4e29e854516911bb60f687528dc31bb43708610a70b023c0b45383824a0422319c0810289085610a8632a7030bc49bfc55f0c2d3de60bc8f78a6fb0824225537b856e48e42d2852d0c354de61b8838ca6ef496c339537581a204129b9c52d05794dc62e785b2a42f157c90b456b8ad617a419e84e2a6df074c2dd84c2a6db0b148d145c98b92182a989c5c70c154c4616b93112626182a9b5c5c905b6182a9b4c2e5042646b29b3c50d0c0d4d9609e82aaa6c7177c2f853618ec2181a9afc3730ac20efa9aec2b10b654cb611e82e126594d6e1b8918ea6b3470c22f535786f614e231ec0a306de08d431e851aa6ab0b2c09d9316a6a70bb480252158c3a46642d29214a6a317348da534f8a2a116a9a6c5b926571514995534b89d6217a9a4c079004d4d1e2ab93290ee6473a977c5bf25dd1c6609d8718a68b1784999534385aa0bea9a0c2d5267f0a6417d533d8bc64cca973c5b925cd4cee16591db25814ce62008448a66f15748e753358bbe4cca938c54324e14cce2e182990be94cc6078832708654cbe0918102a65b1c6c31d925d0eee46b428991ce8a1f175c38a863b0ea21ddc28791cea48b176c0f6885f248a0a12995c2cf0c0d4ca625785db0ea14c9e11f82b68eff15843bf5325843248e2388c21105921c42119c0a30ac208ca991c16d02e2414a990c10b24aa034c15b531f8c961d7a35bc6b703594c761468f16a35f170c8d7531b81e21774217531986e6028c2b083baa62f476c153531587f6084c3aa53138a3a149437f53118b2a167490a861aa61f07b4889530d825a06f2985c5cb06be0c8a984c41d0836172c1915307a40a117a982c135054d09c611f8270a6070494081530184760aaa97fc21105514bf611f85b2a5f7020c05752f9842e4bde10c924aa5eb01f404a52f385aa4382978c5690c411b2e36586f684930074124518d826e46320e2c1c503b54bbe2f084f70be14bb617f833e8aa711a42a952eb880210620e4c1c903ed4ba6067826101d94b9e1688606a5cb486c8c452e3861a1b2402f52e18de618e296fc75b07ad0c762a8831d23694b7631d8592a5b7020405652d98bce187288cc36f22311cce1f3846509411bce1b983fb0e5a1ccc91886f30e06118c1df817908654b5e216861f0e294b5609580eca5a749c422f52d185d21b1c96052cf8ada4ada966c0cf01d94b2e23284aaa59318c432b52c78b9646d2962c465064210042e58418a4c70f9c1ba855108ca498a2a9c5530c114b0e04080aea577181c9028f068e8b17643ba92410e8a4abe27585f8a31b069c8c652838aa2172c19091b48e970f7c3a5527585ae474a921c56d233148d62e3860ca41f1bc438b52078ada490a8f3d23108b9475e2a9846b0c1146261fd9202a233084c1659206a1e7))) (q (q (ReplayFast.packedGroup 6 0x11c8ff520b86e2482aa60c121052552ae1ae94aa81fb019c07e54a1847a528220bc127082d529e1ae94a681cb046407246ad80861ab2a30c0b928c1517e1ab945e8453045411454bf830a5152a23c201288d50ae08f942aa74f045c9d34657816a195a9d4c2052751114e2f28452801f03a4007546386ce518a0eac20103a90c4e1bb8312a89b0644a2646398ab218e29e2c54927894e7e1b0939ea72b02d49ca44db8ba6136a3a3c10f0e8d18662f38618937b130c4de52ed86be4bb22d5c5210b5509de1af8276a3ef00d48fb54a184220b8c15242438486528218ec501063952f609d845ea97749ac15552f1a386185a229c47f25e1113e227805b08a552e638f870a868b0d841e28344a8f30d9ca3c4417853a178c083440f881e105c2d9444188821142a5bc03b022a19129a8c1db26a20772a5ac5bf09a1484e05891fb242552ce23e837ca963119424454af879252b60c892c2a957082ca54c1210c89529e090845881cb094c07254a587424e72a51c089010e14e2a50c241004d527e01281dca93b159c1ba854d0a714c2e1d1841d08364c2c22443878a860dc41c346ad824a01b2145c23d05161ab415252fd8c024bf2a4dc54d0eb621f22a9c5bd0aa54c7e9738239263d52662cd85a30be9525e1b08340a92b195433380a7000603caa49caaf156211fc6784aaf88f211c423a8aaea92308fc16a91aea91f13e42fc548d859227f2a45d2250b820bfc2d98245004d522616182a6a90f15342bd927d075552162b184e2a907168c2cd85f0a743043c9d040d98a92134206bc0d901ad52060389480a35715448d55481816a024aa3fc02f06a6112a327c64f0125518603a9460a8fb06240de546f80e651ba186c385061a51ba9c8c2530529003e00d8015001e00849c840f781ee51ee1ed832ca777090c8fa44cb83c2132c9dd5479899a1412a3bc01b012951d6196945b061d51ce1b18342a8e30e9404b546f817a0e14049546d8226082c07982930cdf1aec337537583024dd2a35c0b5014d1fe603c80968fef1fe43fb806ca8d3003c00a806c801b0034009806c81234a24048546786020c8a3a7c74f0e5a491a067c0ed0b82033a971c03f05fa4b8a329c1170ca5519613391ea80fb01f403f8538a4e711649398294a8c713341915461876e029aa2fc2fd09ae0caaa2ec4672469516e36786d4a40f11ec90354598a923992a2bc18f26e908a621480f4843f087c2868228a52f06bc94b8450a8ab126c0de54538d1e07caa28c01f0161513e00e80aca89b0f3c9615443880217ea8fdc08301613b260d791fb01c13a3e1af83cf25d91afe35f8ec902a63b4a725d44302be054c6af4e3b885237726e7c081244936ae7478d6f1c9e38e46e7820b005202ec08e8e3a9b4b369470f8e4b04aa36aaa25c0b71b3151262d685990616107aa1dc2510232037a7eec10f018603ca717d43b1fba38baa23c25503a9511603c80aca88737940a88d6aa883112c35c8294a87f11ac1914da5a87e36bc1278da4a87f09441298e22a87b0e8404b543b8412081470e5439805e00b47135437a86e05740a98da0a86f36bc0a78de4a86b02ec05f8d748123197c048543384d2505aa18c079016150be705814f1bd550b639186c3055550ae08881171bae50a46dc48b381ea22cc2285429824650a2327c64f035d50a606480ec8d4b471435254279ca639441c28d66a84b006c04b5423897e382aa10c11101e9507e01f803b1ba550762d085ad096e12e42248447078a0d02a09cea909263aba3cec79d2825506e15594198a321182a0bc4b509760782a0ad4151c15462e8eb918aa82b125c74954139c1e1244708479d892a125c75347998f321e740365411873a503e1b28322a80300cca00540d80be1b24188540b873e1062a04ce1f097e3942a03c5030af950162d0859906d217c2a01c5bb097e096a6edcea31d6210a46ed5401819601ec91253ff8b3218229fec71b24ba0a9a9fdc37308bd13861b184e08c8f191c22844418db21c2a21cc439088216ca9fcc681036107060e081daa3af171c8eb4b778b7216dc5bb53f7848a085c15a53f59bc635a40aa81511b5a380409480eca7e707dc27443138a9a0fc418983aca7c315e42b985388f2b010c020819e8987130c93689cf27c227144e584c30f2a1e5c9b883f523a24f9e2bd85f8a6e312a40dd806d0a06267e17c85f88987272c26189c3267a4dc44e784c3138626e49f089c5279211bc23989cd138226144e593e70bc64fbc4e389bb04724cdc8c8899f03a60b3c2e086aea7e3158c27c857ca7df178c87853ed896e17a42e153e3883e0e9420e53718986270c2e4c5e71bc10b662a582d90b91170e20093708987130c9ee89ce8987170c2618985279211dc4e689c106e60fec9f193ed02620614231863b0ed2272c17d8299133e4d344dc53eda79227349f6899f059e4c9c4dc53eda79227343069271137e0fcc2a687950f2e272c0dc923905f614b414d857d27d7140c03653e3a792273430682bf24e24d8c4df5271a4e246229b1c3f308ca4b860dc84aa8b874f844e2455585ae4932261c4250f2a1e5c0b584c30aaa170c4e7848d0aae272c4e484f90bf21784271829b066e01b22e1c4c327c611d44e085590b851bf62e093628987130c37e85d11bc1130e26183fb27c605ac212860d139e123473289cb0a4a) (ReplayFast.packedGroup 6 0x2c9ca8b8b9e894f32f42538cad2ba357449f4ce371975129e2538cbf2467159491944a7a7d2574c65185d507f606e42538c41173e325caebc2ed2a7d4fa69f48cb50b6e574c65184651916280493895d585a62c9a9f4c8e511ce32ec26784ff063e4fa2ae9d5d30b8232eaae9d5d30bc632eaae9d5d3195a11cc47288e7197606e42fa84a905365312ae9d5d3197a32ec2de924d2b6a0afc5938bf727de32d42dd85e31e2e17c41468c4109d608e494855d38c46186465f44d18b961342ae8c623197d573e19a83d4ab9b0074010814aab97071c0fb55c98de20efaae3c1090206178c9d955c58a9616f430455c3825247b28e4c08f0a8e4722ae0d3c51aa556fe38b86e526f156f604b939d04320aea96ed18907f64b728cbc35506b20e1a0b2c3710276059436f925b08bd05961b8813b08be1c6c33d925d02ca465c24b850d2a3146ce2a484f5236556ee2d284e4ab730dc43914ab1955e2ac2a7cc15b29f1537e10b94dea983082ca6040fd80c603f2adbc5d52af154d62a69534a6df15049b755b58a964daa98fc5b9263d522e023948aa52315049b781d3252156ce27a9282ab632efc5ea8327176d56be16182c71615558611e9561255956b61708a708ad7152427a83398bd2158c2b5857d09c60ce41fb53c384264f0aad5c7150e361d4492e8517055556a62a694870af9569e1f483d2aa630b045b5454f8a9e54c2269c4f509a54c1611e82e12609569616f8b7eaa0f0b84a8352ad847a4ab296cc47125b10a9610982a4aaf717a4abd55a385fe0c8aaacd1a724625562ad0c6612741567e2b383d6ab3b1574a7d53d587be4f52acdc5430a7a283a9abc56726ad22ce08a88b2ab3317ac2d9558d8b9e106420e831b2b19522609d9488aa3f150ca8f5597895a14fcacac55f04261c8a12dc25b0d81564e86b815f1e75129e1f78477094d54fea9f9578ab23010c07f94c4ab1f2b649e28ad2ab1b03ac036558b8d8a562631d957cab0b11dcac2558786e652f2ac2c1b90951560e0dd806cab03171c926557f84ee1122231d25d0ef21b1431d83fb0c2e1444231557d8276467aa79c13b29e555ee19e844ca4df159c93755798aba185aabbc55f0aba2edaabac56309cd1a46257869110bd55ce27d85e90ac60ce4271557187e6129aab7c123020d55b60518f98aad7084c34f550b8ace526aa83c23d027a541ca8595588d3f1a7c152425b8d4e096a319c1910c6555a62ad921aaab70bac257955aaacf063c9905565852e01b2287c50f08b9558e0218041032955860f686c1253a0a12aafc7730c2d55760108142a69f1d943af875124b64d3a3a7c5590e9d49be1f4926ea9af4ecc0854701a9ae1c029b3d1a70ec24d9c15246ed841e1bb2aadc1ed0c795566a0c82aca9f70dbca7d456d8ada12048cc550785c208f409e9506aaaf528c0a547258e4a097a352c23b0422074c15586a504bd5556a518142aaa71ddc9c05551a38a1c82aa7c56106de48f2a8ec3732a3955362a491b4aa2312bca88554b8efe1d9aa6ed4dd2a6201b2a16c4af285955262f385b2aa8f152c3045545a34e549c8cd5543806a00cc13a41058246041291dc4af0ab607b491d554187d254aca49553fa3864392a9ec19d03320204058553b86e61dfa211c13b084554e61598538a92715341f495029563524c558847b1575524e0b5848129250c16182833eaa6f3e5c82a817321ad54d61f4953386ea0eb266cc54319b13bae0b08eeaaa6300dc01a84d49e733ce486a815b1ff554be257855906e61c8a8d9d1b309a154b62d485ad293954ae9d883d6aa53023c79d55278a2e163c152552582aa3c42a91c3550c8d54862f084e2aa3f0dbc39151198a86158488c551d8ac21c8a274c045008e13a2a8dc4af0efd54661b8838aaa2f083ca805515841a0af294cc0a7253206ba327c0730176054432747038bb212bc1b983270e061922a84c4af2a1149fe011802524fd544e25785590e4554462ac923ca837496c8e2941aaa1f45f41c28f46aa1b496c230550b8d82118428a8750aa1317643a855078e2a1c6c3a8925d0a2e0ab2379c3270de618e2a82c3e72a070dd41d7414d80460532a80c08f0a8e0892a7fc36f071953f67f98f3302b64332a7dc5470e4553e60b090cca9ef0c041bf43a786e6118a1ccc399074e14e2a7ad0812186054479554f386e21182325c64b0e4153c600f8094a9df147429583aaa9db3e4c8668173209948b600f922ca9d701f404a54e99fd642040aa8f2aa9cf486c23054e58a5a14c429b92dea9c7022403d83aea9c3010c020819ca9bf0914a6482bca9bb53641b381db09a1536e2ac83270de6491a3a7c5dd095e0c9c3a7859305061c0e3818432a9b3076c26a54d7a482491a28dc3710a361c8c92e87170ead5356109823d03da0a1411894d3a4021ac29dec5952779534696180af01060aea082c0c90209533ea6493aaa85b084c2ad942ca99b152c6f085950c15532e29f84ad03a6083c166923d0d264692a64c01d00420512969c37125a5531e2af821305ce1c8c361871723aa0ab2a61c2c129853c6604782cd1e3153161fa806ca78f08ec16093c6a98708ec10882a50d861a5c868463d8ac218f23a7c4af0e9d49ce0909272a70f140c9c351bf88fa46fa949c4af25254a562579294a47f0dc491f530b88024c2a764c1171d914b8e1a592e2a3ff)) (q (ReplayFast.packedGroup 6 0xb1c5255551a6de55449e3561f801a0252955ce9b0af650526d0d2ab02b605446d0561d8a3e149c2be561b9c56358c1c28e26a54f4a9c16782c917f9585625a84b72c2958669f18322ac2f35ac72f83851cd158561b38504a5574aac6d15205a40a4caaa05c5ad0b3202641d0940aac2716842cc85f4ac230e7c191560f9c3a12fc71e560d88ca0c8aa11d4231bf5582e06480792449577e25b84b92bbd582625a84bb03b91c0e1fd8702ac0f16b42cc841cac0b0ed495e4dcf81a2373ab01c3691a7d45f6b018497092a45f2b01d0eb0922439ab00cd332bfb0dc4a654d3d9a7a1dc2afdc36100d957d616782d30f3157be8f08716abd702c40ca504181e24102934c567008e01041ba9268aac315a42f284e8aab3159c29183c30af9548627c9520996b151465a444d8086011c22652c9a592029a94cc15b00e24a62a9dc47d03314cbe064932ea9a7534c17782ed14d9534e5c782f115192c9e11f8b26846b1d04a698234a91308eca4452ff858e4bfa442c3731d6e22145195519824e515a4a3c55b128d4fce10882c729e6151c2c6851aa6db496c2c690e4a65715141698606a603083c8d251cb86e644ac90783be9a7b48c49fd4cdb82b63cb2657c16f1f31118e3118452855b0fec2319559055a1dc40a443a787f60e9a610c2df17b12d561b08342946717643a149458bb65582229c453195e251469e91cb16aa084415f8a3302760b6c610823b05561b0c34b91d72a02336a8e5c9452b0234f28c9c2c3200704ec9804c6b842608cc8019192928b114c6578c6b047a25149aa8a32871f16342c085870b1e472a1c4c38f0a160e2269fc4b7096a141269bc5432a3134c63b38dc126dd33fe164854504221b143b4813b0c0e16141554bc78a9253624a3c2df255a07b48018230928b114caf58cae84b708ec9b682c50b72096a229ccff1a7e4c9c4a28c2119fe34fc5e38c6b1a6e07b49d581ff08a62d544a39112928b25146988cff1a7e4eac2298b55056e08fc0f08c2103a643fc4a3c2cd1465251667f8d3f128e251415b823f27560adc91c859d0b4a091c292852d043253649f982ff004d34fe995875f23221d9c900845316aa2f1c107953b1a7e499c6358d3703da156c118532b85aa308416b932b1a7954ee6358bc70abe114c2eb8616aa53091410b82bc9e4f3c9c0a890bca49316749264d179f22431c0b9904a99ff57d469f813116aa18049888d3d0a8a54a466d8a332bfa0ac416a8c212bf64d343b3875f24b633fc2ca85a31a2d33fe9888d3d16aa1514af78ac92a764924230837319fd345e2d991e50ba2179c69b8d1718d657fe25783fb263d57f69888d3d16aa28cc1698453128e25149fb95ff2bfa08fc9798c6b178e4be48f28d3703fe4c3aafed5ff27ee57f42a8832129b157fe2e785cb2bf954a6afa8d3f26220e042298b5514664e742369528abeb57d451955fd9a624fdc2298b551842078416781d321fd57ee610845316aa12ec25a81e11a62074c71255f5826257d49108d3cabeb114c5aa854505a632f43af86070b0615fc22e863b178e1ddc9bf4cbda4b6464422f845d0a22162430b47438ab21d0a229c45318422f1c11f8b552bea34f42a295fb159231ac1768d3f1bc249b42f284811a6e33fc257855906e632f2afdcbc705d631aa229cc6b08a62b241758bc6abef0fec3a8532b8b724cac5aa445398d657d469e8b55269a1d9c2a284532bee54ee1fd8d170b1a481c5e3953b19fd114e11c95f51a7a2d549a687650b724ca469b95fb0bae177469f84531a2d57ee5aa95f9a69a16e411c934eabef34fc1768bc6abeb4c4469f8bc705da31aaaf9c5650dfd57c62a192e6abdf04dc22f845d06e60fec67f92071a2d57b62d28de09b0f01ec01346c78b22162417386c71b0d57ae5e382df18d557a60cc80810339579e2e78035006609caaf2cf7d02fe40a2ad3c3752b4d578e09e936526d3164422e4ca3827a0dcc65186c30e2e47568ea9368abc3158c9f955df86c60d028f0c4ad23c157760e1821aabb70b540a355d985aa0aeaaeac3f70af95746275926ea7d3060c96153598ace0f4a978c1ab02c536366c683e49b27047c05f8d92a577473c90ed381172147862a0877e997f15742af8b96997b4bcc593820d0262487265dcb8f05c62e8265ac20f233532b617482a89947084ca8e4c9785964782645c6e50ced1c0638084328de717643794c418aee14e25fbc33b08992c9e16a82b695334bc47834a0188f21872472c2390d4e097a287c5df21e1129e65d93e9197e239464583710a1e32b42538a990b82188c65e924d14022c9c15f8137231a2e7e9bb845e91cb143c65691d72ba232f2287c8e5279232f45008cb517ee16e45cf8cbf188208e42eb84a715320bbc09b850f07f6328c2378c9706e64d64abc4b9fa79232f465a8bf70b7228045cf88e5094e2a642388ca3028e04dc9388c8b08ca0b748444cb594022e7c9e48cbd094e2a6465d933d053217e465184ff196a16dc29e813725752e7e9e495d51979239e237810491cb23949278cbe91cb129c54c88e511ce2e7c2328a01191604dc1b8845f0c7632ec3bb937118820fbc99b8c96973f239447384a5094206eca6244a7894e2e7aae9c547011e482a304c5c70c11129e2a584a6973f32ec2538b9f23ae322a5cfd5d31946462438b8697094e16f430582bf1402) (q (ReplayFast.packedGroup 6 0x1a3a048c0e501760242072c0091ca2046407281ad03e63a026c4c20b1c3d1a3ea52842081cb002472880e50c87582471340e58cfe197c07241f382ee3a64a578d94801300243218da903e6056c6b894a51d2d00266d4800901234afc6b840099d36362400496091c4e0be47058117012208743474e9b8176190a6d4c2f91b51387e2bd8e9a9b5337ac06280090cbe382ca17811701be362612594171c4e095434741f383e6190a6a8d4b70cb1308624d8e9883e707cc6ca8d511ae201c4004889d1c7a027401e8c211d264a2401581172c12056c71394810402191434086591b1205dc7404d89814e0f7c0d74d5185e612ec25a81dd1c4e002432f8e5f04aa025403d8deb018a055c06f81170c8507ce9d8889d1c7a002434396091c4e35c40f9868f85e6397a0f9c21d288d0276ad28e92801322740158e3d007a07cc6e8810f0d1e354432080091b523a4a004c0091c7a07cc6e8810f0d1e00ac01e8d510c82030c6c486690daa0d841b48e951d223a6c114842909ae05ac04e832f2c0a3652004ce3d03e63744087868f005600f46a886411b5200247494da9817e190a004c1f31aa2374471e868d0daa36241b083691d2a3a4474d84292752135c004832c9b1338f40f98dd10cd216842d785a7096e166474a941d23fe3a449d182831d01354661083490b4216bc2d384b70b323a541a7941d1aa130864ac8e9283e707cc740495986b23a520f9c5310b5e07cc6108d9510ba07ac17682f105ce0bcc15a8a8503263a6242ec5a103eb149c30d41f38b42149c0f9861b03d507ce71e868d0cfe14c42d784b709723a6417c82f31c16397c15a811702ba1a3c0f9857b273e07d474d41f39d2602fc0f941f59d22135c0fa82e3094d1ace0c692da8d1f12d425d82012c551a2e01e82050c81190e17c8e0a8c6b062408441f3834250540d941ef9b6a227471e85af096e166414681ef2c1207b4713827304a6277a03cce1f051a16842cc960900f207cc2f98da91d36149c28f84b7118e31dc26b8e912bf615f20f9ce27051a16842d78599025217dc6da827304a62fa203cc5a10b3201e4035806700c6256469f40798a4e14bc03c96030af601040238e931b2a0f5c42e8e9080f30a34b1696091c4e06fca1c82030a4e14bc034836906c63a4c7488e95092218d46b881f30172365403c80ad0162062c1e941f3807a190c3238d890d1e07ca31ac03d0c6a1acc34586471b1207ce19381f2ac07147c2cc96031a7d58b62d08599069217d469f5603a70e0bdc30546b3817a02d47498d95008247320f7ce1f2c06080c25a84bb05261acc34581ef037e58ae0ee8e26ac07048474a55a5817a02e46b893b11b29387e13c8e809c3b0bdc72f4da9896e019402388c31a7e3a4426b8e9a9aa347fc74841d5843a0752610c4b7097608b456ac1ff1c7925be2dd85b916b907ae25d8c21096a0784b158d51096e07fc0f58e1d1b520a7c16f9603050107ae25d8c21096a0784b158d5103d609e470f962d096e25bc56a962b1aa214c42d795a503da0af44b686249b5312dc25d81ff184212d40f08ad52c5635440f585310b5e38c470e827b1b8a010cb1882bd285218946d48253114958c6140963103a62cb2b18ccb905be2f42b16d60316fd2b566a8962b15aa0bac6108b7f1aa258ac56a82eb0976308425a81e103d6580cb164ad58976308425a8d5103c258ac0f58a8315aa58c452d4c21ac1214c46a892f3096e12ec0ff81eb0b5e58ac2cc8273184238c4ad282831b8e032409181071e2e2f62610c1eb1aa258ac2cc85af04e614c497984b7097607fc13d82791b8a032409181071e2e3084661563183a658b2b17c2831b8d58b670f8279113a3872b15c1eb0b4216642fa8c7e810300cc25d84b90102032c0135629827a04ec4ce5627827a4c5ab01cbd103a62bd2a98c67d03594a9e95382d105863312953ca4b058a281a71cd2a7198a54c461a4dd39b8a377426b8dd29aa335440f596129aa312dc6a884b7097607fc71c55a585be129c0f68ba4a9ab176c2ad82df29a935466a88c7f03da2f620f5c5af03d60bcc298851f0a4e0ad42be8599249a16842f885ad2b4a107ca05960307e22da45248ced011e58846b55603913a47e40239626ab4b07ac28f85270afa22742d684b5096e12e42cc83651c6a0c8c20e926f23f20d04b13542388e64cba714ce291c1950462d6859923f2107274ec351069e3ad271ac4b509725042714cdfd09ae386a6cbce91097e38a24b7c8d312de07b443d495fa846386a312c13f02824892213d2d508ca5092140d5a517f907aeb01848f1c6a12dc25d81ff09d6147c2cc857b03d60a6c179962883d71684293852f0b5a12d425b80430082011c3c688d312be25bc1eb8449124e24ec1938e9d1c7e365c74f8dd306b207ac05c8427296e0a043be85b70c49589e25b804311a625bc43d941d03da24ec7218dc5085238fab01ce35096e12ec0ff8299282e589c2bd9602ac53182c9c35627896a12dc69d8d35179631bc61281ed1c3a074c5ac56158b4216644ac560385f21e7271ac4b7096a580c282806b05e60a74ada83630692585425d81ff0a6216bc0ee82f90f3a0ad471a9625ac422dac4db962385962cb2b10d621198a0b4c5034e35a872380c7378e691c4638d4731811f017e00f4100805f1b121bec1db83e51b224ec4b0b56218592) (ReplayFast.packedGroup 6 0x36ba408ce35006e149c29785ad0b5e12dc02382770ede477c1ec8413087a036a204c00101fa38d46f78df1013600dc2d085270a5e16b42d785a7096a12e42cc83d71bda0edc2098cfd064636542248409102236ea6cac4650a5e000471a852707ae00dc2d085ad0086477c6ca84430202186ca584d959bee06242424cfd800200dc2d085ad0b5e169c2cc806500d610246fb8b55893651f207ec0fd06ce0d94b0e40fd8a3e14bc25a84b906460ebc1f384b701fa09dc01b86ad19fa01b4a0e8df31d423abc6ec84291b7a04ec46e43e7806e16b425a84b900d6018c6e8832281fb12d425c852f0a4e026c07e83d706ca524c19140fd8a6214bc04580370b4212d428f84b7097612e4023835f0ede477c19183af07ce0f1407e91bf03792a5604d80010a4e14bc25a84b70972113c54a827706be1dbc1ec832308de11f41d28deb03792a560008b5503e636d40008d951529382e30d84829bd700dc2d680631ba3563467e447b86ce11ea54ac099152a33f62d6859906361074094946901d92a5667e852f089e149c04d83d7152936f629885af2bb12a566f985310b5e57642d085ad1b7a04ec09b844903122a526deceaf027604dc6498a95085206246ec4db59b6a00023cdc5270a3e1e6c2be4db59d7236561d2809899fb113c67e8def05ee39a40ab8db708263aa267ec4b7076a09dc1db8b5581320e94750444f896a12e41b2961083e707cc2278cfd16a935c617381ea99fb16b42cc841d01360004293852f096e38d41ec827719fa3aac1db8ea299fb000425b82770b5a16842218c211bb638d401b89150a4e147c67b94072c293086092937496ab113c70b407b80f651c2415ce351c25113e0f980010b5a16642278e350839113e2278185028e0bdc29885af056911ee2d08d3f05f23b1a227ce0f017207cc6d1809b0002149c29785ad096a12dc25c85991c22046c22783b507ae0d7c3b78323084a10f423d93e31b7e07ac6b080c300e2381c6de817f2725113e7078e1103e620ac00085a10b5a12dc13b8e0d076e113c04e80d1089236fc2148cf50f362b5644e8e288f3716b425a84b90b320d9cb0c444f9c1e12dc00082771c1a0edc0f98da3096a12e46b081611c261e6ca1f832308ca1e74b0e8cfd1a0213ac29e85b7271e181a0f9c00103e6113a415ce0f1c22026c293852f0086011c6d48dbf07ae20ac706444f882614bc25a851f09721e6c22783228f370d9cb0e444fa57e0eba0f9c413096a12e41b283231d720fcc0f38e1283d315ec70d41e7825206140de4079830206f2000c0e503e600046108e0a8013080c939400183e612dc25c8e9500020d241ac834f1d263a441f78340800307cc0008e9309323a62000ce1f1bd601e41ee80091b6a02046ca80b71d2a06840f985270a3e12a40f48dd10f3600045aa857c800300246da80811b2a113c38281e70cce000407a444f9d2a07cc247845083cf00e425b84bb0e0a1c2c32a8667089603e407a800303fe02940f38e3c83d300246da80811b2a00e40f9848f096e12ec021812328ae5004212843d1ae2113c74880290e0a0edc32386d30caa0cbc9ca81e915a9387e03c81f31d3212647498e9506b202fc70f81f3091e116270fc1f3091e00246da80330e121a040d98151036235c43cd816f1ba23654021960a9c3b1c249fc444f83e6123c2274da98b4216b46c4c043008e11226c3c04126912d5625b84b9084a10a4a398e9092b304a40de479b801236d40b681731bd602046ca41f390ba07ca37ac0b928c21bd41f24291819248920f9c51f0b320394148879b08da182c74a895921ee07cc2294959801236d474a8e9912b2114c24884951d26382c1b4941d025251f24acc5990a3e182c1798f168f370a440728e99001236d42d085ad0b3225643cd95df16aa114c28184490bea010c8fc479b8a4e147c3cd857c96ab3a6414889590912577c2758e990b4216b495581890891256674c80091b6a11f4937926907d225642298d3f24b250524acc51f03f247e4b09429181ca3a64293852f096e12e4241829124de54d41f494732a550a460048db50b4212d428f84bb0b3211b43058e95052207cc2298a2f135a17d40ee82671c4e074c4ed41f3892a07ca148ce950b32147c3058959092a0a424acc51f013235c474a80091b6a168425b84b90b32114c04881f90bea0d0c1338e91285210a46e8479b806612dc25c83f107d20e84244848306821e6ca0e80430192063c8ef479b8b4216b424484830d1f064c22442919c1600246da82911ae204a474c94bf1bd6056470e464387420262148c46b013107be28f93fe81cb16b42cc84188103010404040df896e12e45aa4091968e023c6674079823e3a52004c0df012200246b8815b02c2387470540098012394408c84b70976039403c8ad481cb037c04892bf285d037e0048e51040e190a048c0091ca2046406e80910d725824713825303de0a4204ec4bb097200c46c340918122027401580911d2625640048e510232112c01e8e3d0012394425a80df03be389c129879a81bf03742d784b70b3207ec1394091801202446f580c51ca2046407280df0cc61aec6c4829481cb00240728e5081230024728809101cb094c3214091801203742d7859901ca35c4b048e2704e6024472f821d1341024604881f385ee382a0c1c18325b5039606e85ad0b32))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc01a894d097e358a210c409017602dc6ac889d1aca50d42bd8d8107ce35cc26b80012c12358c25f8d5f0b42149c29885af096a12dc6b782bd02e2129c56781930c4235c45e64409a8164ec433040e580020c2c07243e7878e06a2194c5ad08410ab6000830b1b2e135cb0741ab8bae08f415641a9896e12e4a4b409385fa0ca203cc34d0895000603c8001096a12e40498e3503520d9c191841307020e940d584090e9a36e40ad8d76835700040498e3503520d9c0d5807903421e7469f83e7006e1ecc8e844099aea056c6db41ab8b422d520d4c001012638d4b0e409380f216b42cc844f083a024c6bd815102be37cc73a94651842024c03c866b035206ac0d385ad0b32000420e84b7005205447578ebb1cae37cc1ae820b0102367401c80712956017c22586590e1e1ae4a358455052a0ed4125827728521022335c0930b5a166420e80790cd600a405d815102be3abc6f98e75023e0204a328d9d1cae00e46108ebb06ba082c942466b889e35ea049c66b0af620ac22784b5096e22743458043008e36a43df87b90f5e374c32b842909da024c6b9468b913a00043358365096a12e4191844f006e356c6bd8093913a01e4415811f096a12e4000866b06ca0c8c1c085ad0b32107425b802901761a2ca0e876f15aa22cc3209289012652040398d9d010237ca345c079017600a408f8001006e0a44037809325123aec722835d0d15356e2d684b5097638bcac681e0984315ec335482b8cd615ec2d68599000219ac1b2841d096a12e41918381089e35dc03c80bb1ab64a2461080291d6a227456a938b1c8620ac3454d5b812652040398d9b010237c2415cd77096e50ac4158267286639bc716821d1361308600084b704ee0f14758466b9d5e01e475480bf000212d425c851f089e14bc1d7832306be0d24b039413023e19ac228870b0e121a046108d5b1af63a84014815102be00fc6f98e75089651941058e569ab702fc0d94c21800212d425c851f0a5e0ebc19183671d7519ae03c8ea9000212d425c851f089e14bc1d7832306be0d9c1a4806b2c0e3aec335820b1cae12dc25d943303fe38ba335c4251ab6504c25a84bb184200a4335943303c2359c12592729ab7507c06481069843047c05f941325090a460218290889f0004227807901320e04754874d1d5d2d567638d3e95ab3a7474f835d1d492a5608f81111bad22ce01f803d1c7d10262048ea09057047c401c11d1ca919ae01680291ac5198605f944a8caf3ad471d8ea48ca338c4b178e4e8c9b031c459447b8b5a16bc95f80da81fb064c06d407980f2000407e8d8b1056587425a84b906ce0c8c1c08d3f2316383c02085a10a3e1664708879d0bea0d64a089387074a04346b08459017a4a021f3c4b509720d9cb0643d99a7e15f207ec0fd00010d46248845283d304940de40fd9b2a38d46ce8365006e16b471a8599083a04a4020806c81570be42fa4079800203f405581e90002365400080791c6a581a03cc001089e12dc1da8277013600dc09483510086032403c91de86a3000425a84b906ca0c8c1c0844f096e0ed413b85a10b5a11241a88651290235fc24e8de109050d4600084b7076a09dc2278e3507b23a8c6bf83511d610f6625b82770b5a16842248527093a382a0f3c49d03cd0d4605a80290e1200e41a78351296e368417c8dc686a301641a7840908a907a625b83b504ee00dc25a84b91c1a0edc7078e1706ca38d422783231ac20e04a4086510e12581c708834f03d236fc214811508a907a66b080b50052026c02180c923be063c1a881e8815703f400080ab07ce383423d84b509720d7c19184b70ede09dc04d85270a5e0f6421e8dbf0c9a0e94709464d870214bc28f8d61075e520420986512b42368a23dce0d096e09dc1e28e1687cf000425a84b907ce0d9471a844f06460e0423d8d730cae05ac6d7447b896a12e41b28323096e0fa413b43e7800200dc25a84b72c3a0d9c23d804707cd11ee297852701360f5c25a80012c3a0d9c01b84b70f5a0f9eb0a8504815703f400085270a3e2b54326847b0afa02ac25a84b906ca0c8c1c0865702d60c9401b86ad06ca507425a84b90646113c71a851f07ce541424e8a9480f330842d085ad0886127403c40ab889e0d9404d80370cc2357c03a8dbb0156014c05386590cd636d46ae804323be200c0648d670232356a055c44f015622746b2822d1add1986227832516aa06146bf40ab889e026c01b8d5f1b7601d405586590cc219ac6da8d5d0086477c06080c901c2356a6ddc17d1add2d5625a84b906ca0c8c2278e350a3e36eca82849d16a936ee71a83e69b6b031c1148d769b5f0fcc1f3c3e7037936861a794a88c9b12d425c8e0f06ca113c1918d61070201c405a80930c9a1954054889d1bfa08b4703435186a200e42d68599295610746ff94331bf60824a5b932f1b7d2b5607e83dd0a5e0c94293809b07ae36840008e13064a12d425c8ad506ce0c8c232879d14352b5625b8ad5143936861ee80011b2b149c28f847b0af933f6238847f03792d562d085ad0886308454acddb14311e6e0928b5488133abc2148dd883e70b2430340fd800207cc07e84090f36384a408c2d528511e6e22784130f3510266b08da10826384a07ec1f300022a5407e84130002026c07e881108120bdc67e815702aa35aa67ecd5b02b2) (ReplayFast.packedGroup 6 0x4adc43c897f107649ec489865712d915562aa81bf12f11a2e44d81bf1c6e229232bc20f0ab60e0a2aac6571bc1134e2698491092a3f22269d007092e3f2a07bc213128d00c632b8de1037e56d4452883b23ae244c3e780f7037e25740e9854110f2083c0188035011e0b3478c822705ae1a4c479925b2af90ece0f68a32837f06fc34888350766134c49b43b38d2206fc1d9890d06e21a2c4ab88730abe1ee436d94cb0f91134e34881bf09a621cc2af83b3121a1a2c4ab853f06e220d410786490c763ada269c4ad095e255c2698966876706fc2a6806107661a32211c2e70426108a0dfc799037e1ff43c9882f0d22238429f84ad0abe4f7c15f82d7101a084c28d41bf8ffa083c07b86910b8e1e642a385550f6e4f24926808f127e0afc16b91b9037d1e668eb85c70ffa157c3d495b5249a222415f82d711ae0b9c11d813b0d8e0ca22aac541095a171c3fe820f0abe019c03485552b6a49341b88799057e0b5c39187a50d8620022aac541095a171c3fe820f0abe201c1b887230e2e4fccada85551105201e2af95fc90030b9c8d147fd81ee00cc01b88632b6a12b442085bb10da4f7c16b884b04762424a2191d710b64b74428474d8b9e46da348c6910ffa1a2c2e7890312a620bc3dc85b70e9a49c449847fd8d2200cc01b88910d16200442087fd10da0b3ca2188149003019c019803700d2201c400889b2886222cafa9270900f150c01980371256208c41784ad288617ec40e879307f2175498f88069257157c0198037041e0b3c1c18953288649c44954383859e150c25681d316aa46849a687670d2e0e0c3914b558da21d949a643838706089a448c5b70b722242484c033006e1754436944310b52056938885a8dbb158ca9046918dba180c40a80610d211b7636e869112071a8414c88ff8b4a3b1a36ec6dd002207dc3018035006e1a4480084cf00c21534428888911fe240c456c2ed03a607b487a469192120ecc34846dd8c0622b436e868c91231a2c44848ad8c0601842a688ac89a71524269494f806600d42e782d5236d134e01a803709a520562a68814929b08e433548e1906a03dc41148a1a69a224c8d0482b8b6e49c23e1c5e109f217c23dcc033006e250a3a6c2d30f851b7648483b388ca0eca36dc5cf0b8e228236cd40323411a468eb868d88a6188c4b9468b806a00dc2e5854909a919ae256929a8cb3074c78c4657806600dc328c5950a9d17de7e58f0f02aa41aa2a7c5a3083d11ee8c785192bc5118e2a192d2888305e481644218b62107a1e3d0671ef2408a194d3fd08b90ab67e6952520d907c67698fc502a23eca0f3c11d1fd106fe47088ef01ef17142a7409f86be568a04ec361078e51441a0400b8bb61a42002c00b000a02746ea80b92762361204ec0050c86002c6ec405384fa51b2024c2b5028d002e204800b000a0124a3b81290b5e12d425d859901da077417b826e80930be4005c00507ce03dc1f3809d1bbe031c002947707ce377c00284b50976014c6c5807503ba15ec6fd889d0cb200041f38e0d05fa386c0248055005e37f471481bf001618c436e868d28be027c0f8409d800a0f9c000830b096a12dc25d81e71c1e0ab404e8045008e07742bd895f1c52253a156c00107ce00140f38e0f294a032c18585990651079e00283e70172362c029808108f506a61e281a881ef383c05c93b11b15014e01884bb0972361a002c3e7055a001444e82f91b7e37f41418e06800b227415681e70af6115406f83e700a6015c02a800108420be47088dfd1c52383417e8429065a03dc36d800528a5108615683e705f236fa156c1e7084222742d0857b0b3217dc22a80df2c1212d425b8c7118ee318c1568656884322742bd845501be1944b0485a10b3217dc25a84b7084237746e984411a8510862d085990bee118c2104651913a1942231c001061612d413e8e3f1c8e583c2148d1c88ab16842d684550891108672a827d1c85079e21081e7017a0f9c7078dd5113a390417c8e5304fa168428f859905ee21742fa860b03d6118c63e444180020c2c25f960f281209f46e1442183ce02f41f38001061616842d6859908821124223846f03521084707444187ce000418585ad0b3219ac345874d08821b646df474d9c22127c7574441891e0f9c029805700021d34706857b113a0bf42148e2908820cb23a6c001061616b42cc86d9893e1062345c1e7017a0f9c70780e509363aaa335c1e7016a02f425b84b901be0d1c6cc83cf1d55079e0f38d7f07ce3584330c001061616b42cc8421893610620f3c1e71ae60f9c6b084211afe062c6ac80b91aea196606f845586c25072210c1e71ae612dc25c8d7f08aa037c210834688ab079c6b98d7f07ce358425b84b924b20d04a0e8421879e35d405c8d5883cf079c204d4490001079e6ae865903ce35d46bf80b91ab20f9c6b0818b1af604a4a2a41e787ce358400082fd1aba014c02b84091ab215ec6c08d7f03ce357c0638dbb01ea19b436c832d09ae22746b2440987ce35846bf8129031612740de43e780ae000405d80b7081250d46ac857b113a36046b283e71ae60bf426b84211aba11546af80c702da198419683db284119861f38d730cb310a46bb4455a95e35fa227d47b0e8d108605d8409286a15ec6c080b71ab222746b283e71ae6135c22780411b9e1082227c001096a)) (q (ReplayFast.packedGroup 6 0x3994280869f0951131e26392c5120d131e26386df23222314abc82ed10d519ce14880cf12a24f244b88673123a498c483854306e20fec44986768ce717642ac83270ce6241c232928309d61bcc1b986a10fde0f7497046738ab24f244b884af0a860dbc26386df247a19cc41644c78a86219a067c0cf098e14fc9e4872112e1131e067853f0522131c390c9730e4e1b9c33b46ab8bf20be42554677805200bc9bc44c78a7e4f24016802f1196131c2dd889f053217e427584c50e421cac3a144c78a7e00bc01684c70e521aac33b87210e5617e4275874390be21c233bc02d00560a3414c87c1113d033e14893c90cee033c48588710f0e1eec4be85d3104e1fcc2398477126a24843c187810e851e0e90f87730f05209e2d5854d07e621c43c387bb12fa174c017800102d64e041788775104e24841ba926f0ace1d6c2759294904f0dcc8f088328f77238c2388479124224d43f985d90f02536a3c3c78b07e624da3c1d00505da232a3c0c1ed1195033e3dd853d12e61c843958291005e000423280cf07e612ac0dd806d0fae1e1c3c092690f060ecc3c240cf8b8201ac18d8419083616a42d19333019d1f0611c825c8f7714f44b986d10eca1c843958291109e1e9c97388ab110e217c14c92ae8cef4f244b8853d12e61ca434d882d279225c4014802d0ce6089c16987c08ce7083c435429185221eea285c02d005e16ec2634291852225942858827059a56d444a450b805200ac33b850d0a162304253813b02ce476433949018b220aaa460c677104e0a444b2854124ea252a354c5850b0600a4015813b02ce506c33946778cee160c014802f0d5224041b8838d11271b7c92d845a8d530a448eb89648cef0a444b28029005a00bc01586a902ce19dc6e086e5098e4de44a5890108d60c847a092bf21351aa6098813b094e0a444b28029005a00ac16b82b7164e48e411b8895104e083412f86a9044d1b8e449897285230a443714867805200bca7f46e392c223043718029005a209c113820f10cd1b8e34a86930da246444b986e31295246614d85f89183151441346e38dc62464287896b1182219c2eb82ed2af11b8e014802f12f224042a18371071a1b8c37286d10ece25cc4bf894b128215244b084ff1cc925fe14888970c46252c4b0850f12d525e64138545052200a4016802f24de13ac10f86950da213144a593c112c10a4614887ba92e700b4017896d8b6e131a148c2d3104d004600882908c4b00443124967802258524aec01127d5255e008958c92a700449ab494f802256424a3c0112ac9251600894c48d5b004435642438022090a49fc011291524de00893709263004497c492b80224bda203c011080d244e00891de921b00449154909802249da1bdc01106f5240e008922e91e7004492548ef80224892474c01123dd238600891e8804f004401348d78c02051a466c55f10c922660f68898905f080c41748c7963e2d0c16589a8914f32ec17682e718852296044837e913717fcaa448999466489cadb489181fe0672445c5ad0b4616a42cd94d6911304f4174886491070d646c948798276325a381c5590e0501e601f80788aab08ec2aa487385ca31aa436c11d036521962ea8a989097159c42548418a6a21020f9c54503e5218e092947c8d8f157c36346f38ab21bca3d4c2df12891a9616086a4869703143d440938696024a42dc5df140109c62e7827090a3173c97e426f8b9e09ba13ac5cf04e91f5e20087d68d47174c351484b86ea5502420c52529c920ee2dd9290906b0bc4ab646a58b761a92417c02f25c509ae13581c080f302fc03c482385a60b3c4f2481d85964c1240ac3b7204920360bb817f204d201e2ca859b08912006078832720b51ff60ed80668faf011c02185e308911f3e00980948f930d9c19085048f7b4624907874a8f7349bc1f483750ace12e425b800128e60c2c1eb94452a691ede008926f07d2159c1ba83d329360d8c8f485990b5a168469f8899088d1ea60ab943a84e7173c13947a5824e040c084843f27650e160008d6f070a3a0a1e8d2bd07a21d6a01ac54d0dba400425b85ab27e200d4ae591f327c11e6600891d08f2700448e640f582da03d2377c4010bc6110a36dc601047e4fb2350c4d90dde0ee234fc0112b051a462e0841c8d1b00ac0148eca8527080c13e82930cde03e2345c5e309b90886160821103a615041108766885710ac9234657803e008c0a545cd959a2a2c1718a96837f00b49be406d802201b2033c54909fe52d2030c0110086219201bc27b1fb900d62a6856307e200c627d857c8023019c00882372bce173c1799542802300d40088031006e16dc29e886d118e084c16f869f059220ba01ac0110cae23a2008c1bf002238dc43c403390be4a3c9564011806a019c019829904da0afc35082370022084c01880370b6e14f471b87bd0d3d0046008806703ee00c401b85b70a7a195c2e781bf006600d4479884b114e177c14c85f304da13ac15f9001094e1f5c42f403780ce00d401b868b0b9a01844a9468b8d1615244a9468b837e4ad42a4895c8caf253c03340318062195c486887300ce20d44a788ef119a1f2431fc20f058e540431f92ac8caf00c42a6897300c300c403045558b720b14ab540698a6e0eb2033c555006201842a6851d006e133c34581bf00ce004403481f72002) (ReplayFast.packedGroup 6 0x1a2c14684eb050e03bc94943398c460ce2216c20f0c910ce630487770d2a0ce4abb86170bae2e4219cc3390c121a6434a86a90dba0c9427c83b524de19dc5d685d507f646248b58715078a187c8b2849108591aa635486958d3218243bb84c70abe185c2eb85d50d2a31e2354c6090eee131c5ea46998c12188c63e87770c12188c34c46098a960ce4304467582760522287c13b25fd13f62f084fd09b9142e79e821d22090ce619c82a70ce905263bb86c502910a9e3bb84c70d8a4f7cada82bf05ae132c253850f0293052415344cb8a164f7a19cc6750eee131c3628727091e152c35495b50b8e11ac92682bf05ae19cc36886d7194a15ac26583388daf461c09d82a88da32f4c25391a318551aa63bb85d50c2e157c33a86c52b6a2dec2e3924d13960b5ca448ba08ceb1ddc33a862318fa1a662eb86170abe2f5a2b5d5b30ad51a5627c868b18c919d633a86938b821f0a33bcbb720e62efa33ac777098e19d42eb86170abe188c5ea46758c461ddc2638c788ce726cc4f093c71405143e253813b13be4f1c4d8450b8bc213e417990f289972fe459484eb26de32da263c5571fed0526154858b029113162e3841e8863462409d94ba877b06d40364389ab160aaa1bbc5470d2e1b9404791c685230ddc184428991e60c2212cd1c122b9088e148804b04b20afc016802b04460b54144889f10660e244658239077a255428585bb0e490ef64198029005a143c4be92a11196155c438820f05da089c34991910c2d0e262a0854712aa4f044854289836e0a242a2881f1042143c3118838851300b4017802b05120e241de888d103e1ec447d85b92392239445c43bd805a00ac1de85b90862181c3b286a70f3e08e412f4431805200bc97387670dca4de4311850f12210ef6287862311450e269e08289805200b4410888f269a1d9c34b8227041e2182111c2910512096415f82dd0b9e0a6411188ed1066084471b897d071249bc2f989211196178c1de8934871300a4016802f09d613fc4aa8541098a4a2c11342238862132c2a28029005a089c34a86d1044638dc1c48623278224f21c4d3c112b50a2612c82bf005200b401582891216204c3d388d50a8a084411386990cf2131a144c029005a00bc015838912921f1c47688330422151c11386990cf21b9c1444389805200b42a184310712237c3d88211044e1366349925b238a1d5a1c4c543005200b41c482270997084410788488713188c014802f00561a5434c86d10cf21b9c1118389092e4e143da850f0f9910c640f86231c6e20e212cc2db05ae4f442de85fd057e00bc0008029005a00ac21888d50f46220440583712392151c35393790dbe496c75b88db0bc6100478b85b3051a08dc12c4431805200bc01584cb0862221c3ff813b0a8e059c6459378899700a4016802f0f4e1e441b885470422089c914838c886300a401584310cea131e09d8166886308ec016802b0d4e1aa412f43eb89fe15f2144c169092e0e22111c02d005e14f44b641fb8bbe17d20dbc53d0dc6225a067c1b700d9012e14893c9019e131c02589550b7e07ec4be85df10b621c43f993350be217d444f84eb051a232c175822283f70a449e4804b098e033c4aa93ef126a155c2e984ff0bf2232c1468299113e08e40fd84c705224f2402580cf12aa0a243f9404f837211dc02784a8851306e427f88cb0bf24fbc49a8289077a248423b83eb09510ef6350887085131e2c3cc41fb85de03c494f91ce8097131c067804b03f5088e11c924483f70a4425781fb11c6216c37e84eb09fe245c3f492d90de624a20fdc029005a256c3c68051063a20e4492887712221514107954f0445013e1f5879880970a4406784c70096013c2ab85d303f61e1414488f7063b16fc27f831d123201b2144c029005a150c458881910aa0bb410786170eea1a5c11382d30f5507ee2638291019e012c027805189fe5162027c557122e22f41de87752482013c2dc888f053217e4275885f10c1013e2e98557117a0ef43b892310ee6187c94e848f00a2013c0fd8325086211bc23b89290fd20fec17780f126364d1c11c9273051207b443044318dde24a48c4873311f90ef68e787e904bb0fbcac241038f323c5a025c4c7019e0a44025810283f7155c2e9802d00561a9c90f84d909d617e414682990f82223a081c103117a097444785b903f5097645e933d12521a8443041fb847207ec49483fb009907ee2ab85d3005a00ac78b868b051a13ac12e928709b1040e0178001064a0c9c49485e3267a170478b84010d161bbc14d844908e6040cae3932f0042132c6d3404b898e13fc025404d8e9e13ca025c4c7052219cc19393ef0aae033c24784af00960134028804f00ce133c0fd876f077a1c840dc84310d421fec2a284f305c6212436b90b50cee449236bc3fb04fe0a0c3a787030b720834979883e89e70fec2e9953e886300a4016880510860dcc2a2820f247a088e3498222877b174c1de9381266e210a1dec3270aae174c257804b00a2013c3ba87730de2490430f84d909e61b5c38f86f70e1610c407888051086083c051959d07ca0ef2218c04d00a2116421847218faa1f6c350c2ed113119de27981b10e7a1a12339d3ef116a206c2a2885905da083c1b986a2898f033c14893c912e22544339892f25b225dc2e985490f12131c48e846f07de))) (q (q (ReplayFast.packedGroup 6 0x132e2658b9b05da30f2265c2e705c62e22153c215188e0bc45424285974a29841778b8084ff0b8cad6421585ce0b7c1728a90839f175c14240ef89964f7cada82bf039e085413f93d101de38dc153850f166e2cf426384cb01de4f449ef82bf039e085413f95b5054e143c3b891a723462ba2153ce37057e2bec6018bdf18120a9ca5040ef842a146c10880ef04fe073c9ef82bf2b6a132c2de8e370c9617d42f186d90bb6277c5f386af1829176e2ab85db098d1b6610895b517da279460d86af847a10c2325c2f327bd176e108853f095a56e43ba451ba7be0bcc07795b515ee132c58285db27be268410a81cf057e16f42fa85df1616155c30b87910ee103be9ef82f31c6e16f42fa8f170ba2146c2de85f50ba24f7c15f81cf042a09fc28785bb0a7e12f425684cb0c962d2c2ab80ef0c2d192e11d92dc8a374f7c15f81cf042a09fc28785bb047612b496e8b508a1f08ecaa893c709d61b0c36085f91b821a9c14686d889b742f485482531f8d10be1ff8495092e458a1ffd0d50922434a006c00d28d2052a1fed01b02e63dca143c55d0c2e56dc26385d718c109fe13f828707fa38dc51f43fd9c6e052410a81cf0a1e1b1431d82872b8a55f42358ce4850f052410a81cf09960a1c28786c50c760ff48eb957d19c10ff628782a7a4ba1de42634287842256d451c89dd095e155c8eb93c7141e1b0c2a395b8850312fc1ab9388842b085413fc4ff04fe4f7a10ad3df05ae132c25384af2b6a085471b8281050e311c65c8bfd23ae1a2c2ed85bb19224b746544287842a0a049ef82d70996129c2ab85d3039e56d48eb868b098e1dcc3b89231054e32245f7828719090a9e1b8845b07f62c846508bf113f6532c5cc42819c6e073c9ef82d72b6a16448eb828106e2088c3b182a6850330dc11c8bee8447311c11c8bfc842b08549ef82d72b6a088c57c82391619088e10a84eb27be0b5c26584a7095e56d4111823916de2fd42ad885f041e475c2a0872d23360dc45f74223a7be0b5c26584a72b6a2f744f38b8123ae156c61b83710501085627593df05ae132c25381cf057e56d42de82150bea0a3411183fd248a2f7441d8c3e87fb2dbc41d8b9c84472c349228ae6842b132c27593df05ae129c0e782bf2b6a177c8eb8215098e1dd46e0924109b6088c1fe936f161a217c57343fd96de07b45ee4223987e217c5ce4215895e311c5968bfd1922176c11141cf9c6e4f7c16b8215039d09fe17985f8842b475c9ef82bf2b6a132c10a827f04220b9c17183ff0d162e1c5c18b6d07fa26ea1ffc2e305ce084427f8b8d17162e0c4dd84af0aae150428d43fd847610c213fc21527be0b5c26584a70aae12bc8eb95b504fe2f744f38c3706e2151c140868b07fa30ec10792e4850313fc61f94cb170109fe10a93df05ae132c25385d3095e475c9e482bf2b6a0bb41fe84eb09fe0a041fd827f19122fbc2dd936f0472192a13fc3fb0ba60dc413f845b17e632ac4a68714850313fc2758e3717320a045ce8f1704720a3441d427f85da174c25783fb23121c5c38a92410c3e136c141827f085e4b7424895d30c190ff69ef82d70996129c8eb93c90d162e6c5cc8b95137a0fec3de8547011e482c5cb83dd24ad08568eb8e3727be0b5c15f95b50996085464884a717fa311c1b88547095e176c11c82230d1632a45d29189041e55a2111c4eb09fe32e441d85bb051a4b7478b8ca8842b475c71b93df05ae0afcada84cb042a31545f689f518f60dc42a3823b027650b45c94215842238dc11e82df042a1a2c5e089cf08622eba10ac2df042238dc27584ff0502273c5d78bd103a64dbc94591a4839f073c5968b1b05be2bd20e7d3df05ae073c09cc1391619073e17382e315c904e61768ae681df1dc49188775248246440a484ad2b6a1e342de93df09960afc11182d723ae03bc3c8880f163a129c57c920306e246242ab859107fa0ffc22f8b212b7204e434585e309d61abc58681cf10be08523c8d1a7246204eca5e845d0a322402077c77124621dcc94e8775134226c44d289a70aae08ec1b891892b72117c4d582a301de268a3c6c771246226cc8eb8b3906e252f49108b288f170fcc96547898f6e1ee4a854787836a25723abd0ff225a094c7f7473d99b63fba120c24103b919d623984a482932d6c58a873d16be19d45ae862316a62c5433a8149164a2d744128785135e1d5c15f82d105f60a645814785837625744cf475796ba20943c184ab0952119459a875705322c0c4b7927108c62d2409b847314a91d5e78b82fb16920b543ab92708f070fd43c0c79927cd052658a867516ba26bc39e814916bd19d69ef82d7164a26bc39e8b5f05c619d23abc5b916051d3e0f6855b05d6084c11e92b123591d0e0f688848553084c17382a882930b2c09d814905ce2bba0a4d1db02924c5c154863b0b22506233ac13b23ae2cd41b8845f0c760ce433a8b53057e517239ece3716b51cce2d9841906160002395c2cd16591ca6123813f056d1c9e7fa825322011c967e3815f1da91c867e0815f1d9d1bf67f78fe304f23f6218ac315083d1bce1aa830e8aab0b7c2aa46e7864a1b72371c4f52a990a0614082e305da2dba36bc26f048207da368c0c328751aa612389528d3327fc1648a3c8d2b09ec07c4677850610ca304c2e726fd0a1e1fd866a81df175c2f18f170802) (ReplayFast.packedGroup 6 0x2e065af814696df0674a7080d1004d2d7e300935c96bb180415886250b652d6e13d8279207d2d562e593b6914f229c5aa8cc305be31fa5aac8a717b12d4e08b80e09693456c852815321dd23f65a488fd1f9a054c7dd48fd9692057447e4b499fe643340a79088966f4bd415e4b359cee054c6fa4b25a57e239258fd0e72012056c7a24b158e522c9c0764b058482078a581d2f524710ec61d885370396240a507ca0f0c3928065008a0fa33216949b9488d911a27aa4ffc9ff02a2053c768497192e23edc507906892e325c450781511dad25c64b88fc895ef027ca3383d68d4b1a945624aef82820914013423585d608d252aca5521a52b96808828320ed2a665408a4d059229d201bc253006d26be14c826e9357080c88b498b85822d8a4a4c9af1356433219fc949067d1afe2dc9270855b1afc1564987930a262c4c4899b0aaa261a548c8150e4a05740ba81771ebd098e13181c494e740ac0bf8f7e94c3434c813817b20d1295679b815b1ff101a62928068947308fcade49af935e3ccc0a89088935f054c4d749b193623efc0ad8efe941f053c0ad8ef6848309048fa4877920621dc14448b9a7ee1ca445c4241848209b247ec15720d90326064956e917f4fdc0134899807623f235fc8bf1f76054476d41f18d7e07c444c8eeb1f5927fe778815b1f61277e16182d1188926c60a781511dbd26be0af8efa93573c440ac906c93533ba40ad8faa92ff276c51a82c513f925f65238a03058a27824bcd02b21ae05ec83648e592f223947e64979a9fa057c0ae8eda91cb53e478848c191ca23024bbd0db112a40ba4b9cfd11e2a0554838497182aa3c324b7c4ad095e351a1bdc37b07ad25b6821912d0506442a4b5ca4f058a29624b2cb67058a2ca235bc1170d6d0a261448026807f00fc01e80391f112586a0b81c50b65256e00e955c91fb00fc47e48c191823e6c0898fc2805b00ac01680291d99053600f814c925f24bc103820b221125564aa913320a209f488d495592aa411c13c903c92ab09ec141910e92a309ec1419110912b09ec14190ac878f22541e3494baaba086a053c075014d252625c927e927b05ec8324935807624d2449c03b12790f1e1e388931ed605fc806494182da05d484b48e5822e2392029c0c700a512fe01684bf06ae503249ec03f007a40ea49ac03d00723d6a497d0fd041244ea494c25104a640ca492cf8f02ea3d72197c32f089123b610588ec83cf213c0f34921a02e05d4849451d8c3a186c28e83d09183046408b810f203d081610288c0912b224c44a817702ea3d5a48ec27f1725246648c8921123923ce4798f7a924302f405c8ebe923b3c3405a8f7a923302ec05f80b71d8923ce40690d291cb04740888fa0902b23cc4728f4a815302a4414817f102a203248bc7d50c2d13de1b382ff013e13dc1a049119f923e9c0b98f5291f7045c47d439f873e518a485c34d22f5241e023890186be01b20d6c117035923f601c8f6291f7046c0879028814f029c32a953091ef044408f8fa891e705cc0bb8fa491db0d74a2048e582ea3d42471c43d0215237e75684911d65236e2d4859f06c6110a46ac31b00d9232e2ff84868cb7147c29783ac81270edca30865b01252316787815920d50816102820b2159230685d8203218922f6128825521f5222e06595568cdf10dc44543db840e4e42197c18f08850a3e214822907b60cba01bc10f04f600dc337828e91734c9401348b5916a2a1c1768a62916b0bc41778b82916326640478a568d7f07c40af86be915717a422448a3811e4de244fcf7720ca05e4810489982ae056476541f19b9a07c244ad01320ce05cc7b64893912605f40b8817b1eb1224e1e3816f02da3d82220c88f088205b47b4488fa0de11047c0429382260a4a446ca1d10be2702443c6dd094d220611f85a52666280a43bc317004d08d60f68327046921c617389ba90d721ac17282e1137521ae4c282df1311219e1fd92d72255218623a92428d6317741fd9506835704f40d54235814615843a082350d621464ae4485b8226030c12880e290b3070c0ed464d86b2193242ac59d0b621062427c11b023e04847e148498a5214cc1eb48438a5e149c1eb483f899a527ca31483b808e0d8c8fc4839873e0262419c11f252d20b626691f6888305bc2204827a20644dc1298ffc904b04ec1558821a4d63c1a40fcfb520ce056c77a481ba1ae3ff40a79094903327a450b82e313ed204e83784972141203eb148a9e901712543d84805826e23323ffc23b047a2fb23fdc06b01da10723edd499083d1f562eb85d30baa31823e6d09d092e41aa3e3cf43092e3c3a3e0c15502a23f1a3ddc1b5025d1ede1ac84588f6b121c96784848f631eac4c9813b152d1eae09e813713f91e9e3d390c1092242fa3d3c497092a44e2218c21108611e8e224847d2bbd1e7e11c800a84930fecae940d781ae16cc124814a8db305840af8fce8a173ffc8a38f3d02c23ffc8a391050a161b6239ed1c32af11c963928f09218e05847e347258e7a05743924791892e12548bf478d847a08448d6476385da26f22e6cf351fea056c86745bd8b9a0ba42de46d984aa2682357c21d097e0522325caf705da2b8a2edc5e324c116f663782e11965146e28d8b6d05e229ca28dc2ed05de2972287c02f005a00a478e44cb899632cc63782df1795)) (q (ReplayFast.packedGroup 6 0x5422399c5a10e65096e2e087c3099627fc03384ff039a17e41468c1d04b636ba60ecbe516ea1ea460f49ff9aba27fc5e18bf5183927fe1cc85c10f8614f48ee9191238a1b642638bc48db34ab48d18be4875703740b3439b8b6e4d821ccc5b90b6e30721cac9ff0db101fe04c8095072a0e6c1cc854d00fe0eaa705c2bf1c0f2fd44e24df9964e36726fbc54d29d537ce873909f02a23d126f8c63b0ed2225a6f6d4371c05375604c81f097eb0b9c5fa91a2990f327c8c48c869b5f2e6c38c8bba994332849ce8f32903f475c04c47278e4e44c23e0c81f0f823c240a78ed48db33f0c782815520c5173636c85cc9a0331b46d78d0099b3336444b92e718391b6636c8f1302ba3b72295c5b11ba9148e291852b0af937ae8418fef02aa3cb26eed5592b3d3766171871880a7420c896904b2292014c8894d9781320ea4a7545ef9b2e17bc86c4dd791ee23ec7e54dcd9b9a3f1a32dc0010616196a6eac9310579368610c808a8e6716642d785ad0e65252e043894a94c336845304c85990a3e5c82a8179212932166428f7102f63d9a6e6cf4d02fa3eb2490c92120d643540bd90288f231e446ea4dbd9b9a371c0bd8f689b6b12546da47918f2236f26eac79121d9374e5b4862316cd3746280806c8387070c0ee47818f0243543c0906b02fa3df26e7c5790ae61d6a6e6c17d1b8d2a6601d80391ec919363268a989b2f17bc6cb4dc79f32425c0bc9056995f106c1b2930896934eac91c821910ed0a9e17582a6838f071c10d491d923a57924a0c94102e232ba4a0d09702ee3dca2f7cb491282406a2f6c5ef0bda16ca6dec49121d136de24890269b6b12448344da19b4205c40b690509b4342440ba9014969305c40b6905692434c8c49047818f02424c0b78f9492d7125c84e478182e205dc7b7464d92d60b041678a9c814f48d432680a70f0236845a48a3713da130c176916a9b43029c3c0915b026236d26cecd9d1b6e36826ddcf9920ae05cc86c4daf8d4234e26bbd3b10335193605387811b4e456a053d2350f0235dc6d7848709060ed459380a72762064c3268949146e271417689ec814f05ac0ca80c911fa28d46d080a69b5f36ec9d88949146e27f42438483032636bc3264dbb9b4e43348ab811f21123e4c0b780b7036219f432a8dbb271935de6bb8db983224b6a6bbc1310f0236e40c78dbd27ee120c1da8db5209a45146bb828303ee44526dacdc71b6a0b4c5a38b5915db2c4c6448aec9b8f28dc51289ed191227126decda7099645126ddc3b5090536e66dc951905f536e624583b50f0229cc56589931576294c1699157219a4134214914d078a220c8a94db79b3a0b441698b009b4f369c658ccb105a60b2c5914cb196ae0b1c6584db59a3235046368bc919130bb44664a73991229cca9b4d77a2ae433408f90cd209a3e4ca7680b71aee06c24bfc97f05960b445f940a7a2ae433408f90cd1f2602dc053464d82d60f241e79165212a459c82a915f08521932053d0891f26029c8664cd98a7a33626d7c2e7138936ae1b587989b4f28d4a4689ac9b47431c8a18883228116f62de8cb3152e0bbc61e4da193b60b3c4d64d9d96ae28d41668c229b3747ac17d4d999b36366416792a89b37308c5f982c9160136665ab82c119611e0691a87809b2b04546ca4395872a02626cac121203d1e06670917d0f020bec24183ed00c11e066708781090e06546ca8482872b4bd41ca4d97a0de05ec8164d95879245f26c9d05f050644a26c5c6231a511e06670917d0f02120c17d8d8787da47e23c0cce109061e041f4917c8f0345f49ce88e50f02120a26bcf0309ae3c526c2c5a30831360650289e3058226d26bfd21303292f7643589bd17ba0bc4176898897bb27d4175899c93bf277c5ee4d7b819604ba6bbd4950cf935d67948ee704fa3c8a48ec17502ee3d92142c91d0509135e26b8f0a91db048447647818f02322a6b9c79905f535c699985a5235d35be95389e49acf0d941b083088f030fb43c04d6385d2358a57cc2d315f1359616489b293a70b2416789d29ac70bc45d14d5d8baa175c62f4d5ba056438c21490ea9ab325742f84d4787e201b26a1c06b07ed0a0610482809a3b032caaa4ce1a306125487746258a6216bc31282bc99b7159c1f492de935326a48154cbb9e4a3f7c0ad90b899573ff484a81551e75328666f808f16b1325e64b8fcf1e2605548374c97992e3ef40a88edc992f056c0a78efc9917291c3118a4887b3149c28f83d8990b05f40bf901892f332144bc4c89991205d40b98f96991341540bb8f66990b32140ba816d2129321680c817120a91d76174875c855f091c157895298e3188c3fb4c6ba75a15f2630c2eb104d311e18584ce98434d9c3b8487986e221e260ac0a30e9d300e44b814897eb46a43044bf18c461eca286c50d25cd2fbe1bc80b097cf0b94b134bcd9b56381a447c27f05da0a12220c5210a660eb21fec44107fa223a07ac0c701e92e4e5c98e1895df29bc57082e71539045e08b8bcc9107124c4414a01827e2bba3ffc4791401079e08b81e6888304c422041ab85c606aa1edc11907b5088e3ff822284ff0b7c13f478d85c21e325eac08902950c56201831481eb044407a4bd38bb2536a087c10f275d23de08b88f697a3159cad34bcd81764a6249fc601127d2e4e74681711bf12e2e17882e90509) (q (ReplayFast.packedGroup 6 0xdcc895953f0e2e1c5431d861f0ed2192c33b8b0716f62b9e2a28a35946a4caa33bd5f1269a2ce2325d2410baa2b9c3258545265616d42c087c30efe2de45b683270ced2b9eaf8934d161e0bb45744a358b021dfa519c5d507f628cc901863b0ed21ddcaf88b7117c2157c3d44a3397fe3124afc8b2e875f0fcc2a683ae945f0fcc2ba49df8bae318a4d6cc35059a2daa47acc0f059a2d0a463d25b2255228e60c82cd169d1d1661985b91aa9002e10791e300151ce61b8820f2475136610884d92a01153e1b98371190504e601993c902710e9e11d814907f60e9c2dd95aa88c304ec1b894c70b02118228cc2c3058e2c22211c0c90a9e4ed2154cbd110fa52743b793b100d104e609c825d84ba00ca09cc033246604e41548cc5194e0fec2ea8ba31936575c62242a982720aa45ed8d2d1a260e9c09d871b24ba1ce464042a982760aa467c8bbf06e61b1c21182c7169d0aa62ea82a9074e18ec3bb95b70c120b8c5c842a9976e231c8de413982720aa46618ca50baa0fec64c88a72a7d0e3e519822d26bd0aa6154838f1a5511862c685870b1e56ac230438f9a2244ac31d8cff16d10aa6165813b071e561c8ed863b055233fc578438f99ee0b2c2ea91bd176904e6019838f027232a464e912b0e2e18ec3b4851905a62cb228cc8f5112e32e42678067063a2cb418581cd06ee324209cc38f197e04e46498b9906e630ec2eb82ed2af254fc3b8858d196a2c8209cc38f0baa06e428c83fb225654fc38b863b0dca1a5c3b4874511462e742db932b0271228e42684cf063a2b9c1858b950a8a228a3a2c2ed0e8a0afc99f89de8e8b22a444b8c3f00ce0c7458681cd260230da28cc5d5197e2e5c61c83fb05da185c3ba8771240248c48c4845b1906146401a84a703da08c21c7c2cb0e8a26b45e08cfb0ac2084c0dc8c67255a0b7c361838f2a3e1e2c66b49ad935a0b2c09d83a723b618ec67f8b1b255a2bd24d6cbb907f604ec4d6873918b926b616586c524ba18ec3b594f3112e33349e08d068e8b06e416585c10f861e2c3ea8745135a2e1c09d823d05c64c5a4d6c2cb23791d162e087c3059626b43a28a2f053217e427583a70e321c5c17192410c722e32517c2cb074e1c6431d82e30ed22db4af88b82935b0b2c4d68dd9170926b616582e70e311d1616585d505ce56dc5fa8771234e4ab415295270b0a44646278bdf064e0a643a2497fa4d61ce2463c2c7118d19de33b8a32915b30c45eb872d85862fd2360c2dd05f51a8e62e8c751be244aa181c3031149154671b8452806700cc2a885df08a515466f080328733172caa640918aa21cb2026d2f312622142019c033244200ccada809113fa276c019854b146e28942ea8e0b262500ce0268aed0065088e35192f2806702444fe8da7009a28d40198452809b024451a8a37144a276c2dc804d044637e44d6952924e228344e284530ffa00d44f68a2f03c628c40fe88ac8447024451a89db146e28942ea89fd12fe381a026c091146a276c111839908a6024451283fb0b7228dc01a8c69146227b40268a1a8733088c0988091146a276c2dc8a2513fa25fc11d89ad04220aac3608453006a28c41fd9508844704c40488a3513b616e45068d9d08c50246111922104462bb40488d4116b215141cc8d1b0446309497387670ebe370492d912b1a0618040f5949d042e15346128b5924de13ac9b7872d1a692cce2ee931e885716e41688607263e1d7c28a950c8733088c91080911a822d641698cdf1a36088c2368399184a0b546508b2687330b4c35f40918446488411180911bf22c9ca9483990856114a580c373243644aa215c7fd1aba10ac0f1803503fa2c046118bc918da34e44568d3296033574215854516022eec5ba8b892bfe2f12580cd5d085635745e1442b96ae2d1c5808b1302920fec215439984460244a948b271bf2114c6ae87fd07322ccc5dd8bc917522ddc9384b338abe2ccc611960119b92cce2af8cd90ebe496c8c8861705da31348c48c5e87332d5c5a38b33073249c2048c22301222bb616a92f308a61a8e99993b90532070c9de409188a6088c098809115da357401a8c690d462eec5ba8bc917662e245e283fb0b72013611c804c98d31534300856724d20dd493781f90c4a14e43c382b31ae51a8e107803518d234646788c5f1a2a15141b982ed0d4531a601a8d011b3a4f045e1c55f07324cac3b3875f0d2e46445e18616862f18041f4949d012a085c18b40919b3a04c4236939d190e02446344c8796ea2f2460f8ba88123157c1768f3b10ca0242634cc4d17ca31b460fc5b908c52bb65768b46983b0b5c92482b69787083c1768be521a231a24ffc1d3043d1ea61768616862f009c18b80688e5b0c842e594d88447088c22946d9842220921d3c13b074d088e0778cb1044510ae256839b8a7a4c7a111c22308a632cc2e087c3094e155c61e8c9f0baa2e6c26586a1192a185c3ba8771248248c442f95d1190d088e1118452851703ac036425b83b60362111c5c104461f0c69c8bc918da1ea4956828d0d8617e4920934a8447088c019c5c10f864ee414c93330bf2174427584cb006614f41cd872d0ee2096c69d8bcb10be31ba12dc4c70c122f12019cbc318d200cc69742238b821f0c12d8d1b184a34ec2dc8c6f0bba088c5e584cb04261b642ad81ed0d861b0414592410856) (ReplayFast.packedGroup 6 0x156412b439b8b720b441cd8aed0a2e4f044b786a3047218dc9a68c028c6f57dc3b245179466231c3af439b85a216e468684af0bb20fec9388ccd278231741cd8d0684af0dcc89588670e2e12449e540fb8ada03ea07ec3fb269d03ee07e8257161e2c1c07d91d7244230145fc83f9858e084404785472371095e07e80fb04ae2d341669221194a08ec108813b05561b14ac491d719a5095e07e80fb161e0fe412b85d52442145c8eb81688a2f0b3436c416982d2323212bc0fd01f60fe4166922104ad0fe607d8b690baa488459482c3237a2bc207dcb0f055203ec18bcd8b1a550aa66198623186103ee5878dd3059a0fe406d82a904ad036e93792690c021894a4e821925ea54d4a49927d062e24c4209813f048e03ec06d43f9961e374c16683f90c4617540b48cea87f335543a2927119d90fae31b8c30871b0b2c57c425799861b645b4424d87f608ec09d8b58843f33b46198cc316d20fe4ad7872a82d30fec1669189011e574c38b871b092e1a5c33d81692a02087c28b824d04ae4b72154c6231a5233042ea88ac81fb2c3c1c683eb24d20fa4311926f01fa03bc3c382dd0a32454207ed26f07d215349f8856703f216ac93483750c4a1e1c3cc8c692a5214e415482fb04324bd4157953529261dbcacf88771262104c07e43eb871a2c3c45180ef0ace0fac3118bbe87d70fac3118cd487d7157c1b88623169e083c2a3808f247e0f741f58c192996347a1f5c54907d5228e0778b0f071a123c23680991146188c6038b7d161246241b8855f0a8e023c10787171af21c8a451c099091e11b431189ff059a2cec57991890abe1c5c31d88a3067127fe4ff8bad16320bb46294b19975a157c43291451e76054417b90d693ff0fec8c487170c761b9419c861511462bcc2a3808f2ba64de41ee84912a1d228e1768b190a8e023c1078d792b71192e32588a28a3310c428c8bfa88630b3416182d116550fe611d8430871b07ac07785ab071a0dd493483e90a9a49bca4e81f927e201b43c3879905524bd4a9a94930ede567c2098193025d0e364d683f91a5a306c5a88cd7146615141b8808f0ece1b9434b838d0616133c4ff8d2087f326b45b689ad186a2c2c6048547011e462493887170b6e1b941fc8c2896db2db45b58cef0a8e023c8c487170dca1a5c9bc830b099e27fc6a64b6d8b7228cc3af925b07f62db49388eb70a8a14545998c548db308ec36c49ad935a208c1688b0a96db2dac35f8b3c96b356ac7834b579c0a379c7388151092635b41d08e6a8a1b476c31d82ab0ed21432597c37323c12cb67f590c302b63caa590c5eb23fd2c3e019825d0c1f183c09c4b0d8bd6013257fc4af0ab656e212ec25d00612bb62ec85dd18f5277e2ea89de8e7b16e460b45878bba253218ec4af2a9500c60199233006204e4019831d0b0e34b4689912b1a262f6c1b98717130206e497993430a4a14b45b5829723c201b44a28d4d0a0215f22c3c58719f22efc1b981b905aa2c9c99f813118ca277c22f82ed0e79161eabb81b925e60b5459393430a4a14b429b8219042e1ca4098829710ca2bb44a2857d24fa2384144431d806200cc18e8d2d17b6344c895871706e60fec5b5820f23c235342c3936319dd161e2a395d32a5e0f74ae0431d806200ccabb831d19f22efc5a7858705da31922c3c3770a8e4d8c66a4377841e0dcc1bb85890b1a4674abc437786e64394a9f87170b0e1dfa18ec033006217541fd8aff22561c5c38a8b0d16fa2bcc5eb82cd10ea2e4411c866b179e019c267831d039a0c2c1bb8bac961b44ac38b92410de217541fd953f05da0e3c5878b0d16320b345f54b0fa2561c5c1b983f3163231e48f093c518e52c362ea83fb2a7e44ac38b82ed0d2e314ca8b8b1895ff0fec5db8b4311ea2c3422d871715fe1a5ca8b4b0d86e22bfe9b18cca95db21d417688ce946b0804942442b8bba10aa519d34d2be22cf2325c2d105a62bfa284c2390a110fe66239378806304e401983f90c9606e497982d5164e4d0c292852d267e04c414b803119f62f045a88373260e28ca018c3fb08ba1c5c31d92410ed234445ec8a33107a2c6c1d98b6500da25140184a3386e615149958a350b061c5c872464b83724bcc16a8b27267e0834098864b13be33dc1b993fb0e2e18ec3b487772af228cc5de464b87f6175478387170c761da43bb864b06e61574abc8a3315e215149958ae78b02539a519c2ed15ce2c5a325cbb5191231621fcc03307f2192c60d8cfb17822d4433bc545269a083c3b3875f26da5472325c64b16fe304458583732256151438b863b0ed228d2325c2d10b72192c89592710c761da49a693631679192e5a29363269a1d7c92d91891999164e2af82ed04724ca4aaf43f9827200cc2c9864b26c619dc5b98aff182e0fe45f1932b0bae0bb42c1953e8cef157433b87670ebe496c872858d07f2334c5a68bbd041e547a33bd5f1269a2cc21fcc55d06e61d9c3af86e524b646449fd90e502620fe42c4858d0c2e19dc5d38aeb0a86023ca8f85c126f2083418582bd083e169412392d51d8d19de1768b110a8a1dfa325cc0b1762157c59f934d0ebe46443258cc719ee00d462b935319e9192e9a687670dca083c2a28371011e532cadc8d3719e612bc1ee93c519e9164e9b1864a871f0c9c1c745098ed216e497385090b25192e2ea83fb1466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab43e08f1708da3074453450da3ae558c018819501fe01b40cd84372852040417d82dd2a52240c4d583130a1926ae59b859d27c525be4539055226e0a4c88f44e98ac613a24a8cbd70c462f624a6c0ef08a524fe57a8b1b03da2d92484c20b135522fe45f814a91f725b413d8279206d23de2e093e2918f25445ad90488e5b50a42ed419f856e169491c82190f2a067c39680b0917b44bc84081591e5522b68158ee902a240622e9c5d70ba5228e7d08fd705063f92373c6e704ee2d22274c5e92ae613a41de4887856e48e42d2957f00d1213e204841f0b2e01f2412c12102323fc23bfc12b0539095e12b91588ea71804a9c435791ee0d5a375c6eb20c11d2e19a837c8e5b4fdc3948027080e2fda395c5950b36111a113cf33044e42222e9c5d318ed1a3e34784428d47425486b81511e750d5e47d8dd7022a3e6a0f3c1e70d4646041ab917080f351fc03c835922dd1c6638c8ed902a23ee238cc15b029e3be2375c6eb1d9e05447d746eb82b6053c77746df8e121914228803d00723e2a0f3c3590dbd04760f3884f0239146613b86e0806f3f2c8558037205110c66b68e0502b636c21c6c51908620e32374c11f1b2915068658541210d16362c6902080a7229c02946e780d20eb415a89090b4a16c422646e1aa662fbc1d6411da182046408e8fca8dbf0d4c1ad91768db30d3c1aa916c8d470d541ae917289a31344865469b807600e47af4693a18e420c0a78fee8c6f0d641a9914a8c2300f401c8f848c1f35d40a8909320f60a0c80b45c59c96380a2c6cfa302b63b8a2a0c1511e61145e797908502a24322286cda1004d142645e8fd5049e3f9227ec1591e1913e60a9815f1ded1366825912d0526444a268cff102b63cc21efc4010bc60cbc0a0893e874f44548a2822d1f250e6e7bb90c7045a42ba19fc3590c8d0c169fb95cc849b510c13b86ee84934564214904e844f05547f9421f883a0e5c20f41c180661ffc09c416998a20f7c62c40fb83a615041134031806203ec9e4803281f703ec01880ef2442475c6528cd307f22d3207dc03103820c1407d83fb01de475c602839b160d03ee01880ef03820c1407d9311299a0afc8eb8169191a0cfc5944169a30e44ac935900281f700c4910803103820c1407d854b01de123c98991d7057e0924268821f0baa09341d3816916510e9e1ef83fb0276574c1d3424d991a09346714249a3ae03bc10f84d907be1ef41248b6089b317542ae872b19cd13462b1854b09ea4f142e295d506ca46d21cdc3df2ba50cfe1ef8248864b0b1c26c4305806203bc07d8c0d01f600c40779221193208ec161882504222d02112d00b21d6056c7a341c18066183c018c0310382089471b8c16844b0704018822524ce44ac38b92411c6e30ac5f483b316f5095e8aa8493219d089607d81c1006238dc60641c1806207041128e371a51089601880fb03820894168830524ce348c6f085a50ba2318c11c8257067e329212bc4af169a15149a6931f0ece1d7c192925b04ad0c962ac858d06e654a415e820d2a22547c2a2875301222cc2182ce370061089671b8cf6838300c40e0822524ce44ac38b92411c6e353c63e83b317ad089601881c11c6e0fec895863b0ed208949a68b16844b177428441c1806203ec0e08e371a1d070601880fb24ce38dc68483fb095e31645998545168100c607d8031044a070460c86231835070611280fb0062070461a8c0f0baa157418282a9006a1cac616430581f608940e08031181e301c61a855d05522c2430886df0dd61d2c9ea86e71859070607d80310c4603ec018822503820aa40188305006a145c61741c181f600c411282a90062188c192803118122c2c4d686110dbe1b9437587670e96225c6178c2909f20702192c031060b188c608422581f600c41828225062d095e09893fa844b0c1407d8325073600c468782250aba17545b383732256095c38b83271a9e56cc6a491e117ad0896687803119d62d9c16686110a8e023c374869b17ae083c11241c18a92172c37184d125da0704aba439b864a0c146aa432581f600c431180fb00620c14688912b0c761da49a68dd2860b1a4c1cd83050c6e329c1928f3f0e5a2efa192cca70bc243c45a78d1f177e0b9ca61430587361a4c07d80310baa188c27e83250e5a0c142ae85d52b62095a192c55d0baa095c1928327110d09362dd824c89fb326c161871905c6316a19fc13b0a1a561a182c6dd0b5613f418285c10bc21b7427e833e8d2703ec018848f07361a4c31b8cf90aba120c1b98b4f0d46349436c8cd52782347c63281d30dc204c49fd871723c22efa370d52903c22efc17691048db30dbc30885470dbe1baca8893d5041e56c2351c6dd006a0c9466a86e127a918de07d863707351a4e01885d50c6e1a4c36c855d0d464f043958d4507f644ac38a894d18f11a8e2ae80310baa1a8c395c32704ad1b66018848f09061a4c31b85d51a160fec36c93c11a0a316c2dd8593176d1b66018848f08da45ac62d82ed176d1a8e2ae8ce90d4631e436f91910dd6185c9ea82ed2b611a8e5b1861119d11a4e01885d50d26157436e832504ad1a4e018848f090618dc01a8ccb013211b47a48b428c6f188c018439b81f61a4c1cd8d2d1a4e33ec2dc84af06e62d442a2932b0ece1dfc5e0439b8d2603ec018839b1aa6344c28bc5d9064e) (ReplayFast.packedGroup 6 0x4fe01b82f3027d06367ff815b21b104fe0c6803701ae04fc8f585cc831b0d04020803101ae00dc0c6872d05361a2c93e9442831b035c01b8031079a066209fc39b0ff200c409f832107361fe4018813f01ae00dc0c683cd81fe0a721cdd2bf0683035c0cd413f81ae00dca1491eb0331035e01880d7068200dc8f5813f01ae0d0401b8031031e47ac1e682f307350f3620092750b8e475c26291bb013e1694224439b8062035c01b8341030a4fdc1e691eb032211cc23f81f708a618444a884d1092a0e6a1e6d2bf0681035e01883cd0bc60d040c2803723d603bc16e838d257e2c9421894430822100420480d6879b00dc1798031006e11fc1a08185257e47ac4538724868300dc17c8340872325442294341872200dc1a082f303e10e4601b92d5003600c4a14847d2bd50d0601b82f9072203bc018839106824ec42398195086e1a44190846c8723207c1c843b1a76206521c8c341276200c41c88099032a10dc4d54391868200c423982dd071a23f4321915108a50d0601b8333a8ee4b5209fc13f07be510a190c40111ed0c4683e8fe502ae44b2158c4550f39072e47d896d209609f4889419f8826032c5ea83ac831b100439593e2830f1c642fb4085892e12547a1815112d501764d88972806f021402e818105f600c430c8037008603fc0368aed030e0b5c077854b2852573432b894d23ae067a0c3c031146606040c6942901fe0b740a082b10566058c470890706662dbc0e5839903c5058e200832f0b2a0e8c4a1831b08d9017601b803100ba058c17b872b2499058e02e8031010a00dca9e82fb05ae061c0b14293962e2ca457880f716c1058e3dd874b0019017601b8085006201743dd837d008e1cac2008901083d01761be80472b86032c17d819d2bd21004a9e8081088e0b742b3957b079a0cec2d282b30ea607f4013854903c6072a01bc031006e11cc4a68085031e061401882fb006e0b5c0b187bb001a5734032805d0cae03bc2a58619033f00c420085c7098a5374a0780f882c70174042818500620bec01b82d701de11f4239861909b247b207cc8a7085d01768eb8037810a0614018847d08e600dc0fe957300ba11b41fb948f049901760428037006207f4ab988e9031e1eec01884731e2e114c042818505f60b74018803703fa17a4022840116ba10549df91ab1e2e063c45584e1113a1804158840f01ba158c2a6875306da55cc474810d057e06440988381125e2e7c9788163092a2a648839175097e461201bc031010a061495f818f08e610940b5805d006e11b459689a9052632ea01bc05d010a4afc0c78079006e00c4042818f257e01e423980f908a501e62a680470f76241c4708d4718d500de02e8085030a0bec16e82b30062180495f818f01f200dc03c818509a612540ad87c681f3178ca4c8448806f0174042818f030a0bec16e82b30c024afc018803700f311549f083930722106a01bc1850d1a063c4608191126a10940b589190f4e0ffc86f840111560cbc2ca841f06421f240f18205006e112c6db866d0d290176042818505f60b741588141027e180495f803123da018c47780790a9a017421d8435081e172c20a81e3076101e604291ed00623c5c0c2847d08e611b46a1824c80bb00c4042818f23da043403180dd030a0bec16e82b30562050409f82bf257e0644098842502d60e042a688770396078c25e9283064215ec48c83ad06da067c5cf816302ce06c4014867d0cfe1a0434186670d9e1c2403c805d1b1a0c44228917080f324d436f807912aa1b6407c905c833f02140c282fb05ba0ac415991ed00c604fc0a088770396078c190854d257e4a0c2bd83ad06da064448c8381021a037415f81310f4e2e7c0b18495092e45e48b8882f224d065e2349570830f152c2fe91ed01961004035837d088e195c0a585a10bd2528c2b38340810b00c40cb80412762021417b81b50316061c1de819f09d2560428644e981da006c1be833501610216018808508e646544a78198810b021460e80ef032e00c49d8861909d2146645387c089d300c430c8197010a03bc60e91d7285254ec058801b01da13666a188a701de036e2178452810b00c40cb82fb2762010416e86010c4a036c23682ad285254ec8fd80b1057a02142ce85a527c217d4126d17d08a5036e02086250c024ec42a680db242647ec2b18573057a14642d285b10d1d065e0188197036a27fc0cb82f72b02093404c8031032e06d40dc82f70c32136458a8729056e11b42ce85b129d232ac27487fb077913a60218b5b110d136601881b90c3210940b5850d28523c5c236896e849b475c018819709d206d40dc82f70c321364126850d01b61ca42a68031104a010c0c48d470dcd20960188f17104a351c43e8deb11f6221e45d88ce90fb18446ce4825856e16c444346119ba60b34154450d806218641c68deb1e2e229a126c4d90062065c27481b505ee186458180952c3e0e3400e81db0a1a062443e83f10a9a0e04200824d0636213c2b888a70c2244b47c890ff228244f48a48825121202e425f450d832e136404a82f716060e340da961f0062153430c816b08023c5c18d884f0ae2014a26cc031032e06d417b8619084a05aca148b151e2e0e3445384d8832f00c42868473032e2bb64a79194946703fc4ffc1fd2ae623a2286c0310c32143404c81952852)) (q (ReplayFast.packedGroup 6 0x80c10390f88d2b1f0402e869504e616946f088a68d2b14b402e85cf0386229c30d846d0b46494a348c52d0a4a01b46e8857d06ca553210dc52d0a6a1494a5195cd04351a3e63f862318f919b60f7852d0a6a149402e82d50cda11fc24082f323f6186c2d2868f0192222c0ca468f8a5a14d429282ad04e6528caee466d80ba0b54336868d914e1a8a336c05d0cda14b429a852505aa222a336c05d0c230b5445388d083df14b429a852529d614b429a852500ba0b54336868d04ce4cbc347875b2b96499c1e38a8d044a17dc0f78611092a2a5c56394d514cd1a3e29685350a4a3472346c66d0a5a14d4292805d05aa051c3e082f30eb60e5430d85a50bce09ccae595dd0dd6006c13c810b078e2a32336c52d0a6a14943ad805d0cda0b6c16a932f028e19fe1e382b88cdb017416a814705b618fe3e082b907220b941788cc28c4f4f841c9846c8897131422544d78a72555c1cb800e81af0fa41ce89430905017626b80d70a6216bc02e92bf0579183e1668a80834f069ca5844d780ba135c06b860109fb02642b28df689af017406b86010062026424481a78a9a159ca7540d781ae069a112c22504f609e4770900f02a24072112c62704fa3c84858815120f1069e0d3822500ba4dec17b803100ba18040d382251bc2169415e852507a21794a9481ff26f6179c27e9429126a0f1c1799429044a0174a9481ff00622a3431f84d70bee18440f7849508a5135e112805d2a52076ca14803108a6183c3748351092a25545368a570fde2b5c209857b068a135c0f68977011a429c14090b28c1f183c814827b21a918fea1494f516b61a8a27ec03100ba18040d382251bc2169415e852507a21794a9481ff26f6165437587c109fa1e941ca818704f22e3c229822d092a1cfa27ec7c100620f1c179839504f22a320d3c63f00ba089427e93ab0062069c15b92390b4a16c4123821910c606f42248063004e0cec244463f8062121a0d3c4fd044a07c4a14805d0c0200c422980851b9e488443e81a70571189e8118ee502a2404a308c895203d17de793907c89fb0bdc27e4563a5f60f1a27ec05d05ae08943008031057213f4a1483c71242373c1a88a6089fb017416b839100620ae411284e90f8110d61e492bc886302240a24225844a035e2d7853100ba0ad416b86010e6611b42d0803100020c2c6f080d6881f23d416882d315f90896018840f044a0174a64922d0d7a180423484fd0a9a528c0138247056a14dc96d84350a9a499c2e48431089510d6244848707d254d421a959e89fb4884236440f806213f4ae1822525b6103c02e93f703ee48d41c8887d074d150616882d3149914368ab835122a513f61128d9b11c910d62088434844b0bdc11242b985722b22274c2f105d631fa24bca5512222034479815b1d89089602e82b305ae0afc098860100620894a1480cb08d218cc0a28089294615342368a73092e13869f0917c892f2a945658c1f14f50896018805d05660b5c300844b293a11b424b8b1f06a2089224bc60105660f0c9f0434d869a0cac36583e2887710ec24b893d204113666da87cc89a747acae182fa89a315c42bb94a2810b05948a880851b6a124427e44bfa57a0f1a25ec06b0539125e0ba8171202110ee863904b02da420a207c3a31bc10ffe7c8904b02f2420a1adc35b06b2242a15ccadd0c462b7a0dbc7e9036e1fca0d3c1a7113d0176018814700ba0be417982b90efe07c215cc05d05e60be415c85ff0efe533404c92f50062051c1c68ded0753527422542b980ba0bcc17c809500364b5404c8031028e23f41d283a925ea025424484692a5a213a158c3350891089e09d8a9a83df183c86041658a8223140af81531df10176018816503de017417b8863044e1534225949307d249bca9a865b0562121c465926708610ac63e4840b07fd0176018814702ca07bc0f8839505ba180c0c381470f82114c24889710af60174453861324ce189c0fe877d0dd60ae413c94c083df00c42348095013215340f782f710c60ac42fe840f24990ac601881bd021a0bdc92c838d056217fc4538e5a85634ec417b869b012a00740ed80990a9a125a0f7c0990a9a0254018846905f60b742fe807d03de190c3ce894c82cb12fc16e854b0bfa0afc0188469097a2564a1480dd028e0ac49338de10b9207f42ca85a1090a551c1e883c70862104c21d857b2a9a05943d88a9714a61a9453d443b8062051c1e3843b09a22a5c5298aa50c7e2a2a268c085085e134485b822d1ef9134624884471e1910c6a9a83750ede336a158c4bf05ba152c2fe82bf00622564a1481470912121c4a682b107a20f1c07c83e9086113161ef846c897f00c44ac82fa897b00c44ac9429028e025404c93b1103e007400d854d05ba0e340ed80ed0d3601ac08684971c0a379c4058e70892f01f400080051a7e388c39983d91c6a39fca1c828088d315942b38488889712142e48488888f22c4554443b806229b2113d5810062051c11342c3859a0b0c5944431806205965548a9b151a22c40b2440f8b3201f20fac5e703ea226a113c46d071a089a1ffc33d11550f7ea9a84132925035ea9a8488806f006c96a884e806300c406b812d006e0f362ed868b0dde0d8c030413f91720504013412d827e00dc096829c8737510c27b86ee86832d9c5838c1f16710c8639081611e05) (ReplayFast.packedGroup 6 0x16640d380e50bea10249998426834f19840d382430b42166493c42439c9617146b081591bbd069e0a38191891e11cc09c410780f201740808107047e0adc0449566820f01e4083810101b606440f8932f08fe0322083c10100f201740d3818f264e04040d3818f00f2090c08385fd064211b41d0845316ae13640a988a71c11041e1218101034e063c03c805d020e0a4421f85c304c20bea148c10100ba01e40d3818f0192041e2e788fd05f6026404a8127074a006c4a18106848704040d3818f008601e40f889490246104c12185fd090211b2121c101034e063c03c894903e210342098123008601742e782b10a9a0f7c241843d087e0a442d9824306f2351c1d642b180f204040d3818f129201742e78344834f040403c805d0b9e069c300932f0f4a09c20d3c0790202069c04c807900ba173c080932f0cde4f8c0d3c147265e07c2080c1010322069c15883b102010d16926846c834f040402e8345034e17f4465848908da0e842d485cf2762212419a93e301d6587a0d3c3450202069c04c43458562040403c832125ea11a403f4321966a3852158d2bf0201087610e8321045a09367a681611d7d08760ae815f0e4208b475e419f828e4e6c870410180f201742e7924d020209342ff8565033e252410e80850af20ac4225421d80f217244a480330895067e02e810100f2093417d812b24ce17242e7924d043a11b420983df033e43840348d4712c6247c464886f0e8624ca10ec101049a114c8be807905f636e402e82690256499c0fe8de10b4617242e7857b068a10641b2806d0792564c10e84951ab624ca10ecd93220e3d1c10e880887930e9c12c8868849b017403c81010b9e4934126894907d204ac262845309ae0f2404244d7897e0ae2158c195098a484a126c10100f201742e7924d05620934236841300d203ac870819e849b0ac412643e980f20bea158c10100f201742e7924d05f604ac158846d1a8e0c1622989750c4625ea158c10100f20bec02e812b295e15cc2bc85cf249a0e4453982b90562222c87095cb060a0d9403684531ba61a3c1d3959305a60bb44c04305a5d60974053868f062e011c6ad8305092a364a1e4d5630753351c236419f8a9a032c0a5819f0026351a182d59322890ac670a8e7702be35f2080c07900ba173c92688e508da07c4182872511ca0bec08090e10e9a077494184cd0af601a2080c2970a9a0034453831b07e217fc2b2806909ad01e617b807881b7063c0a3407980ba0b5403c85a10b4e37841d482b10792010c0c781930202244c399864301b50f261d482b108fa01e42d085270b5a147c22a857d2bbe1122158c0790b42378424483a900ba0b6c03c85a7056210f42048733098a4ec432188428563017416a83a9028e01e42d08de105b616b41e482b107b10f261e4867e875301e42d08de109060ea401980790b42378402e82d505b61e741f4846d114e3a1a1d4c07905e601741d481050b5e582413943a980f216846f081eb05e61ee404c83a9086f1e7422943a9913a15ec06f83c915aa2264a698bcc83df2da40478cec80f30bdc03c4169a23a414c13e913482c7159c3ad4089887e10dc428407980f202240b1816900ba07bc20980eb05aa0ea402184810c8617fc06dc8a701b50ea60f783a900ba104c0759563032a4ec4240cd4708810ea602e82db0bfe52c499788cb0bfe16a42cf8449079e1d6415c41ef8a6614a402e82db03de0ea402181231a8e56a21d4ce151bea05441d88d7c83df17fc29088cb09120ae41f4950310964ec43ac416982c6022402e807904ca07bc16d83a902d201742e7840d0b66527431386d9032a50c42a684130dc10ea603c8163011205a41d48619090215342b280c91afd0ea604481692ac6017403c816305aa153434693b129d606542b994ef024623520b4c1ef0752058e044805d05b6058c2368e151bea054404c8d7c82c7017416d846d00ba0b6c16a807904ce022404c816329ea1a3430c9267090200cc2b280c903fa065411292130af205a46f9416388da058a10dc5711881058e99794f512f21a8c456827b1519022602e807903de0b5416d816301124afc2ff85350bfe1462044c0790196017416a821b02c6052c044847f03de0b6c23680330bfe13820b1c07900ba0b540f782db02c6032c02e92bf0c2214840a5801309fa03ac6a3819e8c234afc28c85358c4e15340cf4519819615340a595570ae6538a0b1c05d05b601e416a81ef08da058c27ec8a71d11058e23680cb02960224270845280f301e40b181918bfe13f20b1c07903de058c04c805d0b9e0e944a1805d0b9e120ca9693e282c701e402e82d5257e229c40d407980ba0b6c308807903de11b42ff805d0b9e37842b2854d0b46087c29c40d78636107a03cc2f300ba0b5428c86110a6a017416a82db0b9e11b40c8818f01ae01e4241856706ea49bc1eb812f11c101e60c787bb00f2058c00646118a6a07bc02e861109020b5415686111bc216942d182f30aca573432b85ff04e607742a4853916aa229229ac05d05aa051c16d85350bfe18fa29ac05d05aa14d40a381ef05b6189c4b88351030d14d6156821babb601720f7c5350a4a14b4a7581ef0a6a017416a82db0b9e19b4179821b0d2a099420686cb0b651b6621f80c88d97017429a85cf098a47ec0ca8123087e104c21146a58416))) (q (q (ReplayFast.packedGroup 6 0x118c30381370ebe2af48c884c687b326b415843d5899e0f32158d2710562118a1e6c2d526660a64a6781dd27790f268ca825c87532c9c16a8141117d0e962c18ae6870b11d42388a092256282a1bcc1371e0e4fec22f8371198d0d4e09b8f0727f6117c1b88ccd08de335a1a2ccc11a5231f498a8bd686430fec2154315801e0b540cf8b26861b04dc40742b1826e2b0a153c00102564ba42f642919ac604dc148837110ca117c632932d194d0a4666a8c5305de2192147c47909510a0e5258a17145a35bc35f89e48503123c12e424da5ce225c53e4243a1ca480c5504229a4062ab20f5cbd905ca330a0e8c613171506c617782f1172106a650182e71395069e2ea8a28831b09347bb417d95360b8c546412d8baa2afa088c111128241bc0be8f808223250486c40df8ff2037c1fe40f3831a3cf2072cab7158229bc54786a115b1037ea12810a81b704440d840ab879a3c5a054cddd07a9022e0988dbc810305ac153405f8b820c52029c09b015100de0d08a90802317643804007964a23f2002c34f051d000e2e087da800303940018007000a000403180370a3e00440de936b0259001e001803700021684293861b060900160008005006e011c02185a10b5a001a002c05f0002004c002943d00a5017e008800080a7000c000806300ca00dc29885af00f2090c15a800c802300dc3e24003806e000402380430b4216b40018007889a376c49940058002019401b83d8800700dc000806509320f62000c001006e1684293862103d63a2c453862529a5000628f85990002182c02f9417000600dc02e80070f360be444e8001000a168429385310b5e00446d289592b8605ac15a861b12fa014a02fc00705f200042d78426802300dc4f040078022001c0d4829100060014040960900bd02060088005000e06a401b84090006000425b94330c860a0c44e8453148212549c54011806e000c00085af00ba109c000851f0b32182c204812b000e000c1d4400185ee5824001803700f20014000802f061612d4179800703520de4148801080bf0de401b8001005e0c2c25a801188a628ec4af83e7092a3ad41408e2c800f5874002c003006e15ec69f800524b221740554005806e147c2cc80070c1634fc1b1857b06a6000c29885af0f3a102400282bb1b4e39a47318de50022090c114401181324ec41c08d910f561bd2003c003006e0bdc2bd8436800b000ca00865b08d9000e2478003093e126420483f523f201b4b048379024615ec01b8001005e12dc002845501be22741488ddb1c5e348ca91938a8007119c001840905ee001c06595c30372067a003c00309360bdc01b85310b5e0aecb0482f904de39ec1c6897c8007000c25483b10811000e0d38003091e0044204805f0b42149c29885af0c360ad4003405f819600dcb0e8d3f00d647b401b85a10b5a34fc1b1844904ba067a008c345000a069c0018353091e000418584b50976090c204805f113a0c840ee801107be509c103961a80bf090c29885af0576123c1e485270a3e50cc2be8005091e00dc000830b096a34fc1b1889d283e00444d983df2c36074434c401180220e940d986830df20f941584011800200bc02f92a30df60f947074003891e12a40d384090006032c04080111022036a008c5a10a4e186c01b85ad0a3e12ec2cc857d07b20d8c224837b091a09745ae80078cb600dc50988a70709000e01b81a708120bcc1bc960909520d4c24780010b42149c2d6851f0022001444e83210afa0f641b18449011605ac12e83df074a0fa40d9867d0cce03cc0018007018e37bc1868d5e811716b42d085270a3e15f401b83d906c6112444e8321000a0de4b0484a9091e21740f5848d076a0d4c01b808b29a63a12045c001005e4a94942870b0df20f8c15840118a5e14c4008808b0326239c95e41a788ca026201bc44b1b52011c02181a7006e169c3d78ddb08d2126c3994469889600dc2d085270f6603bc30d87cb0c4607aa055c4b7097206240c580ab28e6210c241444b834e16842cc85f10a06259a213d60904dd0e8643a896901ee233a0d3c1a72c250a4644e88b284030a646cc41a7834e0802141c001096a0e82114c001061614bc28f83ad141a369cb0b4201881208043ce85a10b3204ac01b87b31ab1042621e81088403069c2d08599052217d2079c0f3045208041418e24845338fc1148e4287d3370c1008dc487bf0004017864125464a247078ddf28de35821e4ce031bca372c0b680010616380cb0b8d6b0c9e37921d8d42301910e966fd82011bf90a461488353091e0a64a198001005e12dc25d9429000a0d140ff8321074a38446fd8a351bf90e9601b8001005e06cc95186810e124a9471682011c850d1654a834486f30de44018e1086a700041a983551d4d06c60b981b0815716842d687a2806f02ac2d085990bea102401b829923d50e866fd8e031ac21abc70d40378b42166401b85f4812710a40494037806e0bcc121403780020c2c29385ad0a3e0a6401b8094815702ac2d085990bea4ccc018930c815702ac0d3c2910b4216642fa9405025651a499980ec8157069c2cc85a101550de6090811f1bfd069e0d384a8868b384408a8dbe864300f401d8dc4834f16842cc85f5052204ac0d3933323d90ac672082011c550a46000830b0b5a17ea0d3c531034e16bc15e41a78b42) (ReplayFast.packedGroup 6 0x6c45258f3f1eaa285451e8a4314560dc429f855707f6116c38b87150c761bc492087230c3e1ddc2638405133611dc5108327077e18e41c78867077210cc05c8077014a13b41ae8d50880b473c4f941b1899e06c41ea82bf00bf4d0439482fb027e4b5402f879887ab566c1e684770b821f0c9a081d90ece1d7c8c8828709860bb44f589a3165e27ba143c287098e28721e6ca17147e20ac51641b1800212342b384cf2b3617043e185ab079a10145ee84c30362157c48b877124621d840ec82bf125617ec23485f911fe13ac2bb82bb07a214dc94a83c9944e462450841d9912e181c2dc89dc8363285c51f8a2d136e16dc411927081f7123c1e480fa827f4fdc09f40fb81f60f54254846f03622b7c0ec8ab714b22aac53785470aba0ddc1768a8e83b3295c55a85450aba29b4a698376836312a423781b103b2100422684b780020b4416582d316822ca41f5813727f6214431d8af10ba2554a0ecc1d9089912d625a8ccb026e4fec31d877727022eb225ac4b5026e4fec31d8777266e487225ac13706e2117c31d877727022eda226cd0f026e4fec31d8777266e31f20ecc1d9199204dc9fd863b0eee111e99b8c5083b30ac40ec82f1074b04dc23185830afe54fa0eccaf1026e07649fd42b18a862d045da813706e2157c10783a508c506c625482b108de26b40d88d1319de2dac1b7854706a6588438b86db17b6546c6a941b1857e0b4c0d88b4514721b6c11f8af503fa24fca6880a31eea057c76143ab967a48141a94325826e118a158cb691aaa33b41a9813703b3118c047871b0b6a19ec1d5894282cb0b2c527412d826e08ba07dc3d501f6051c254848d02ca12a409681d905622aac52c832515390ac615883e399820b1c5b342b1826e08bc38d925d258233020ecc22903b20abe5688aa910562afa114c2d305962ca20ecc13723b64b046468ca5105632da096c12d19de2dac1928cc4825b06c4096875f24b60d4c11483fb158506c6169962282cb0ed4247854928b2172c04c850100da04340a4838d05ba536428b8165289e18dc48c83e30dee1c243db4149801e03ac14b810b025d04b644b8d4a81f70f540e2814903b20c540d88ae115562b4c5608a59150204b404783fb059a480c38b87150d2e19ac07d82372a2906c61ea81c503b20c540a4809903c60abc09b81b0855f33bc6a68b6b186a023c09b81d31dd907660a483d5038a12a424683b529924e7418a81e103b22aac5698ac114b22a04047853f07f6074c9058f0111063c7a0ecc1c503b108be22f8f0706e233520ecd4c903c24b6c0ec8131036306c40b38d2883b333bc6a68b6b186a2f6c1b881d3011e532c760822f1e35059e1fd8f07119a1c545be8bcf0b0e2e420a4c3d5038a05240b38447062a12a4246809929be14ac15f82b103ee0c84226841503b214942bb95bb0579076600086011cca0abc0ec82bc889b534c3e042b185622ab2223c315299e077404c844c82cf05241ea81c529924e7418a81e1089a0afc0e2860105e612a409894c9245a123492a81f7064212dc73284e50a7616542d1824d083e1da406e8679088e059a226ca5715522b4432c8a7e87cb2ab44d6874508c5071630084a9091a0714a64922d0899052625483d5096a071418a8149038a0c5430084a9091e0bcca6f800103c60264287848d03ee0dec0b183cf0aee55d4190437b92320f1c3c08105023a25c41ca86eb06b200f410192848293000424681490c0202640f8932f29a60dec0b183c686f704dc1f241d99082137c2d941c580021804254848d0ace15249e294590b9613540b1850103b2071442c93d30a7107662e58601001e08fc0ec8b2106f512d61ea939d062a12a42468601299248b422684b5097212a42469255064204c417984b71cca08aca69853b25ce32f43af44b98c0212a4246844d0e8a495419082bf05e612dc732853b0c0e1d7c92d8352896f000427d84d100da35ec01344b58952052417d91eb0903534c39243e584560b442dc846307c905264d6874506a618ec3b48148889b00042b38549278a51642e594d902c651cc007837a87ab16ac1ea85e309ba3b1c2e0840108570a9ca2143d587aa051c21584a9091a0ed425483e7084e0e3416e843b15de368a072c0e515c10f5621583d50952123420285c10f86133c213848105e617e427584b51c9a11345408aab15a62964afe8a6e889b16ac22685f8896b34b46a68d5319022f6c61a83fb0b761e7a240c48f125617ec04c81650c5a1df438484690dd21edc952851709f24372234d2d5019a0ada202c5670b821f0ca64922d08d247ac2fd85a3080a243426e863328e6567a234c5f9000651cc065863306f5115648b84c70abe29aa226c001078e15c42bb875a88970b4c1688afa8293225c9958148886f0dbc2a1951f2a2212b4567442b899e0f9c2044427820a19bc2fd44098b821f0c19043fd81d604ba1f3c2990bf2000c1efc50305150ac615885b90b6e30a2190c3df06420fa445a83e687d316e42db8c0087cf1f541f28137154e29dc5318a8715460fec2c943e5997a1d7c9958b31119a2ba2190caad19ae31546728c09026e14f419043df87be0f942dc85b70a3630a21f2c3d90a360b4460f9271026e2a241768a6487bf0f7c2dc85b716ee30a4609880514f90f7e1ec83df05a60b443258ae3100a29321efc54324e2)) (q (ReplayFast.packedGroup 6 0x1f0c3fe848d0ede0ac20b3c48f08e60972044c089095104b616e8dd48113003c044816b028e104c2058411025a059c209809902d607443e041eb85e609ca0b3c16b0826051c04c81eb0f8104b60b585ab061204b20b1c1f902c62bda096c16b091a01443e1830b01f610241268e4d05210226007808903de04b4237835302ce0e0eab993c50bd20c8c04f80252bc1059e2e984b4825b1044205841306a605ac24689df06f2027c1588341026e04b48e1938125762efc30a816686f300043008549278a058c3b785eb2b3e16cc29b82450d510d4e185824d99de09342a38b6a83df02240078411081618040b5830b0f860c24246805103de3cfc72692bb0ee248c409642b1a45a4f3496d80a883df33bc6a6853f04990226007837902d6102c2088601061211bc20981ef096e02241a0813705610d0616a8a3903e10226098808905630f641a0854508060ac4664408980020b5404481e683df0c2c67681ef06a6150cadf437982d612342b3800f0822102c209832107060de459383ab070a1cf409b83e8870b04dc1c282f107b10de6205841302d6532491683b301b60de414b8900876704c41d9873d0c960fa62318cd287674e7409883b305e20f6416982d115c50f665bd8c1f17550ece39282bf07090eae16883ea870b32f4432875f0a0e155c44b92e7184e4f14615438382d60e145938382870b05ac2468567299248b41c2834386be0d0c9e2809e870b05ac1bc83838e8a0f641d5437980020b54428874d03ee17aca3184e686431f0c028949106410c563d2843f16be0bea126ccef16d60d4c1b8824c8613000423785e31e2e1a2c3d284f708910936047920883cf05ac9ce92db0b1a1c9401b817f031903ee14c85f926660a642d2883f04e5036e16a8270801f003c25480fb03ce11d451092d9145644ac38d925d08f2266c4f989b50f1a036c50241e781f6003c254847925b2079c4c8898d23120dc438b9241095211e423a898f25b226444c48983130a0ecc8f08997278a26520f3c0fb001e12a423c81e7070a1c6c31d925d0ed227a44d38711269a27dc18a89d483cf03ec0078e3703cd08160d889b32bde28ea0f3d26703ce12a423a84790809079e2a18371095211d423c92d91bc2537c18a85950b462f1c20f8105257a0f1c09891eb08be0bec31d82bf0ed2076207dc00f095203ec0f38479155611d496c83790e36497406d8c5316761e3464741e781f6003c254847508f24b640f38ac1156e44ac1b88717248212a423c8475156e4b645608a8f14b229bc1d991e12b1d00462c8801083cf003c07d8e3725b20d1406dc001095211d423c856525b217fc309848f0c36499ca6f83150b2a168c0b281ff03b6107c2878105257a0f1c49a8629123248b48f591ed01961df438e8027021a1a1426881e70c8a0814352892501b605dc82241498a8621e454d40fb8292109c00784a908ea11e407d824d15262a1c531823d05be4d52126c309199209345d5430985a60b2c58e424d90e6323207dc4a908ea11e42b292d90bfe186ca6f83150b2a168c5e383e90896107c95e8aa9000204141e3922d0196009ca51853b01f5059600085650bfe365a0a4c427001e12a423c92d9049a051c0a48309070605941574383a5b212a423c93d908ea051c25f43098a924b1c280809905e647e40f84149801e12a4213824d08f20c240a4816585a605920a4c00f084e12a423c92d9055e1524963850100da05243604309a51a003c254847925b2109c12684750a860c242da80fa8613051c2b2861b0b464af420f8105078d03ee07d8606849b12a423c85650c36537c18a85950b4a168c5e3841f049a15f429286ff057a0afc0988c1f0455093623a8479257a4b6408285650c36169493385430efe0bec15f850500d647b415e83c7041a0c2412683830ece1d7c2b08436884f38dc00742438ebe496c121438394ca20ac534430988ea11e4557882b156503ee3af925b06f101de99b876d2699003e25480fb00ee003c239846f0612292c50a8a21133626d42a3840313990c261c18308880b284c4cc8a1f1406272c5208543095e328a1c1c1c50706266450f89b31396100e2ae82f106ed0e0e50b8a230a8626dc1f389cf147e26dc2b0820f07060c544f243e7933a4f1452289f509862f7425781ed041e18f2007c0fb00ee003c52343df8c122732007c0fb00ee003c1e6c30908ee29241d4c1a71452287c1fd81a92a7d0c2652482a39332280c3ae89b2838b15142a189a6801f03ec03b81c5001e0efc1e682a2801f173c00782d507524d0c87084030a4a14b429b841f0afa20ec18443cd8a924f142e583cd29b254a40988a13183e27821e6c0011619071607d8077038a0c5415183bf93660b3c4f042a3ab3607643af925b0363284c8c48a28814b2f74261855f122d01de2e085ab00ee10042f194431e2e0a9c345407780ee17043e184cf014a292c7aa8a15147a28ac50283fb06e214fc22d87172b2a2732052c077014a11dc0d882bf05460ee64e989a5058a26821c7c9fb058a2762151c2991ae20f7c2fc41b1899e566c2e087c3079a0f9c0ec875f24b64644143881923120dc422f8a19144e27ec1519510814b133cacd8077091a051c00085ab07ce109c16e8987078e0bec0b183cf0aee36aa03bc0010b56170403b84010bc6510c9eb8f1680ef17043e1804b099e) (q (ReplayFast.packedGroup 6 0xeea0c3c0010c02170478b85db024e571a02fc00f091e017c0bbc25d006205964a2814981fe03ac14b87ba80bf003c24c83dd030e051c0db81650392052409b906f00be32342a78c990a86117c2ae87170dca1bc41c583bb02be05dc1d241c9836e2b7c0c3830d036e330c63f82cb23b620720dbc783001d06ae2ed868b265e0e6a0c3c00f07ba05943c181ab030e06dc554854306e20c743b386e511620e2a0dbc141001d061e1ee8137028206dc6648d3d030d06de2a1837108be1c5c31d86e50ed20e2caf8808f160d06ae1ee81ab155a150c1b88141150657c43b386e50716023c52d41ab87ba04dc0a081ab199a4fec38b86f126322eba0d5c745026e26b4231414187ea05040c6c2971289022631d87770111061e2238cc88113277ca6980892af231620b2c3ef001d050614580da801f1194007412d936e4d344f2411d814a27c2059d34d136502262eb933727022ed202fc137267500fe2a693f0806f0bf4196402da69e181a007c03f006e003c01f802d00be12a423a92ed0822102c0db8a2908ea11e450f8999036229044f883fb0e2a1764998405f9c6e00fe016803f00be0224254847314920a8c523408980be00fc01684a90112069c1e68a15145628141fd92030c761ddc1ef4089879a292a02fc00f00be12a423784730b5604b202fc03f001e104c016805f011228545158a0507f6480c31d8777095227cc2ea81ab05c6266cabc847714410226254800f005a104c208803f00be1f0c07d87d5011211dc08e80b3141628242798a10823b02944e889e713760b145fa40b386e20a1c3b8923108b646242c1859113f60e3c9b340a585c61d8a044c48d028e0144acd82dd0772261c17d93d90875017e07d8282807f003c016803f00be12a40448a49014a11bc5108a1513e611cc4cd82ef0aba26d419084c2814b0224524847308de07142618bdd0abe26cc1bb8a1e811329240448a1514560dc41fd92030e2e18ec6e0830b164e26d44f18547234228f49e28a4309863934257842c81132c9c5098a2913c20efc35f405f8952022401f802d08e611dc59380b32a52017c51589f313c628842ea83fb047244ac38a866b0ffa28f202fc47300be1ff415f83d4811312a4007840b08221804184812d082600b407d80b30112285451589f313c617541fd823924061c54335805114790226016800f007e104420586010612104c07d80b3025a0c2c3e1808900a2071429280a509861dd43b88dc1248248c43b083c903b20afc30282bb0b4a1374275885f098227ba059ca2d1496285c4fa89e50bba0fec8c485b904721c54a84866b148a4bbc51f403f807e12a2029c5d713e100fe0078411081600b401f847708e6014c26180010c0202cc18c93c514025662059ca1f06e60812029c14129ee180402f82b305e6000410d85f8807f00fca648131001e10442058413005a123c059811d08de52b40c684c317ba0e0c13b84490ba2014c916838304ee2f7426192bf1232229427593cd030e0594106939b0abe185c0608775240249044468845105208cc764418d8002180418a405383b60364029855f0c2e1dc49188761039207140c641c9a7f628820c6c3bf03b1014e52581c500a5061e0008601043505965258a17144626dc0e283e6823b1044205824c8167003c208840b082607ba029ca1713ea26dc39c8a44807f532401f800e80971494296857c807f104c0fc402d807e0a3c01f802d006f11c4254402d895200b4025803f1c6e0d1456e402d8096003c01f847525da104420584130c26123c0db94df0aca38dc04c81f9005a4dec4b881870c521df41798709023a1eda016d4df03fe4bb492a92c315ba2464449835729be125c314877b0caa00dc12d835b03b600b201bc9190e4a00dc0f3818d081e08740508052809700fc00780b31c6e051c23a92ed0822102c209848f036e15940b281f1057e0b746f085a5039215f495e81fd05e61524025837b055d0726a3c81ea836f17942b481c923c902ce01f94df24ce06dc23a800f082617fc30985651bc205942d281f901662aa455f8a7f2be20fec12140b38002537c0ff92ed0822104c24782d10f4a4954059804b06f50b4600094df06ae224c158922d114a52b448c849705a21d4c12d854906b60784016c2f3005a18ac3be87090c8a1edc352891d22690b4639281e705a20b4c10e8ae28563158c15e425b800248b445284c90ea506de71b803f807e12a20bec17d0c1e29620bec0310a81058e18c81dc825b102c20883090919022600085ab0ace01440b1403f807e022400781b7025a059c56f8add02932aa40be8148836f06dc01f81670112003c209840b08220d0412d846f07060ac4a6980990f810c862a38376863b2aa4af88a7e85632ab45708a5b15721d145388adb06de150c18e932a84b702640f882bf091a0de41578adc836f180401f81670112003c209840b08220c243e1848d01320c840fe8a8f15b229bc0f686ea825b104c07d812c807f00049ce8167245a53240a388d7001e104420584130262022424781ef03f20934212846f07062294961827712320ac424081ff057e2e0401f843f06ae096c9e6832303c206dc25e94d31e7229547799223067d096e159825b0687000410d42b187ca2b82126d22d068612341bc82b083f30b5406d874d052e077418f806c83df532446b830901f6) (ReplayFast.packedGroup 6 0x264c52982cd24ce0a8a033c61300ce0ae414f9221152d019e0778acb14ce157c5298067053e2a5c0c38abb0baa0da43af91910f522a2a1b4c99305a6225c9a68ac5277229ea0e6c2d5047e26ba033ca5313260b341b48ac500ce07345458a670bae083c176855f0c2e1dd434b91a527822a921b4c99314a60b34077829f152e180430983690ece37041bb8a7b047e06dc2434377a6de13ac345848686d3225c565429f86ee294c1b48acb0a8a264c1638211053e184c54585bd29421b0c92e86970ed61de42e08897158a46cc9f7845486ef0da430982b886d3475c5298aa50a8e264c163846114cd0b3616682d314f656d4565435b8066264a1abc0d1260507e61b4874903f10d4e96a83458042076a1a0c5951b090cfe2919358846352642e082308613100465742c5878a4bb2153c0cb0c650a062bd84aa819f0a0406785f90bc61cbc2cd8d890536013c4a286aa8503267c067d3ef0bc600fc2d585c11d8e1004140809f019e1bba140c4010b82178c21540cf88e60c2201fc03f05020b14281855307e61f3c067800e807f38dc14083f30b5600fc2f18321054e123425442a7854e1e12190c54d0ace0a1a153c7cf050100fe01f8401054d00fe232854d07e600fc25083cb10960fcc2508e3709190a9e14082c50b56170476382a727c50a0671b83f308ca12842a69503007e154c19087d7091a0a043d087bf0f5a1f4409886a10f5d0c863c2878a85d327cc5258a2b14421a84521400f801e12aa162c78b0f0a0fcc29184650f9e0eba15dc20f0e05006600b801900ca0c8c27f80670ffa17e413480fa8547299c07b8ac6823f0e3408f4291858a0b245714233827a0fec11983730e261a72142c13d06e64752141c04f09450926021903084630aec2ef85e3090d08be23f80328453076411393c919a9089e66982271c6e335a113c2271546312c2eb8ba72702089c5518c4b1662083c2af82ef0eea480411881e503da33448008cd2844f0764247860304ba282a0f3c2cb23b6084467f82ab0c764da20eccccf03ce33540ec8e3719a5079e0778cd283b3188c66b41b78bc6170420081e6801707b400540dfa62203bc8eb8131140603bc50989b30a8e03bc06f935b2312266430c8a2881bf0dc407782130c76037c9338a4082634f744e78131138a188c4e680ef139504c609889c3036e26144de860d0d6226ea098c13125b2273a098c1b7137a04c44c293cf0c1a0ba40ec8463258226fc92e83f30a9a272c3bc93f1098e27220ecc9bd279e0b144dc933d139506de0db89c30f2e06e42398190836f06dc91989ce836f17544de84c30c1a26ec081823d139606dc23b89c107f655e43b987512a1212b44e492ef138d06de3cb81b90323013c25240b583220be40c881b70062061499395b5016a072611483e2816b06440c4818b0d3600c4ada8099036e06140b3824b08da3e4c8ab88bd1e6602d4286802911da15ec8ae41b78062064414c85f9036300c414c878709fe005c0ee88ff04dd06ae16582c7106d069e9df86d68323069c0b3c03103220b640b341a7806205de99f810682cb165c2d4841c828311941ba856724d24f94a4381bb0f1504c609d813d1309047e1dc8d808207029443889e681030a1410a8081153d04066e8945881bf12bc2ad8648809f119c0274089826e089a03bca4113e2280c3a789ca80bf09248a7404f801e1264927804e80a70bcc15a404f80be013c525800f08ca28541f78a2113e626d42a3855d139a02941bb404f88ca017c007849900ee022406f804f02020fbc50f855d1406059402981a913e225f44f08617047a16e4610410182ca285c2a189f5140e27942aa89ce809f4cf402740df80ee017c00780df07de1e0c1d440df87ba285c51683f50506462438b86e5070e0c2c524806d0f3203ac001408980ee017c00784990112037c1fa81030545037e1fa810314910226247808907de1e0c4cc8a29143e280c2ae88888113051c1ee8a17133a28b45038543027a0fec8c4906f2146482c38b811f01761b940d991970d021c2422c407780be003c24c83dd00ee02240a0804f14920fbc5098a1f13c226cc1df83710aba16e49a684630ece04c437881b70335013e78b868b0e5a013c1cd408981120fbc3c181a7143e28a41fd811d2a7d02263c18a4880ef017c007849907de02240c381411492287c4cc89f113c201dc4d9408987de0f7406f8783133202240d840df942e26745118a2d23121c5c37893190985017e232800f091e05dc08081d900be003c24c83ef01be06ac0e4814715ba358c84b40df87de1e0c0e4822f0c761ddc38d925d028e41bc56e89df1ac6037c14895791dfa144c64d815f1959072609b813b15390406007848f02ee0722000c0010201041e0008106863b00043a943198002108a18ac00125990c360008d9680ff000403f404d8002013217ec0010bd90b8e0008dce85a30004aaa42bb80022e02157c0010a390a3e00087a4851700041e84287800253aa13bc0012b8d096e0008952849b0004a5142438002484a10ec001293901f6000807c843700049f0420d800210e2102c0010b8507e6000856e83df00043ad41eb800214e20f3c0010b65076602f800f03b207241f7878315ba003c3c1844c83b3050401841c980be003c1ee8ae1026e0fbc68993fb0e2e1bc498c8bda80bf119402f41b78136))))) (q (q (q (ReplayFast.packedGroup 6 0x24c2031c00112550146000927c808f000420340458002240a021c00123f1009e000802680830004036401980021e62005c2d50015005e71b8079249d00561268144801700042b286ff26f6021c933924f1c6e02540058729030a04fc17d8313128d002e0008087012a153400582971a8e15f43e48068801708fc8fa82fb12b2127424d800a8027123c783845f06e20762006c13b03cd002e97992bf0ae900060d5814100a2123c3018045019e097435e800d00c601440228013007e025c0008017008e006426781dd039a0054076849b0016050402080431b8e022c398817f203500060288041001a011c24d8141091e00040d58603008a033c12e80150026010c0a1800b03a2371a023c051008a050424781ab0c06033c12e8013002a01040218145190a002e0a08051091e00040d58603008a033c12e806300ca002c3fb404581521fc44378051001a02bc24d80450296011c02182f11266459c8af842920a902be02280a900a2011c020844502ee02bc437417781521fc2057c013015e247a022c14b00c602a40288001008e0104021806510f624ec3fb8045088a249c0518f6901e2234a022c001001a050443d805103560114020849b05ee0e9c169883c829702a4028800d002a004c02080430fe2092424d8368815301440dc800c80a300040d58603060a0504031800d037a06ac30180510fae0972028c14100c600340de8031002a004c02880a905aa052c3ca40a98356000430183050282018c00681bd006200040d5804500860a6405482d3039622ea054c0010356188c41e40518282018c00681bd0062173c0008051016a49a424180a90bc60a640d885f2815300040d586030609014617b800d81520504009801500a20514018806300ca003416a817729c102a60288141002600540a281ab0c06123c0b3824904b9014600080630082010c032956300a20f1c3fb40518082010cab18227078e002e0d5804700821f7403387f10dba00fc06787ed0fc21f942ab8543053e159c1f7805107ae02a43f5836d0fa613ac3ec83fb0b6e002a14fc7e50fc61a843ec42278356558c00080630082010c03283c718e1000671b8227249e55840d5814100c6010c0008079037a33f40c2856d053e232415882d1094e237444288d8856305040228043059608f409d8ae526a9089e92781ab028211e411382b10fbe04ec0f387d28563004c00a924f08f205140208043078e493c24d8013002a11e40a2804100863212113c013002a493c23c814508ea11c42b295610356180c02183771c6e186c2d282b1057a0254113849b093a15d21bbc7dd0fda1f943f187430fb10a760198066835706ac910829c853f49b40a0804300622c9c23c818500010a764ba88370282004c04a8041035621d4023804500861b7471b89691302233c1bb82ed053a1fd4376892324d2243c0478ec31dc205e435e8eee853b05040228031164e0a649a18185224106ae0a08047053a03bc36e88f103560e8214ec97506f256d4031829d028200540098031028603b400b80410086076c47582c706f6211c3ee887f05ca0a7c3ab437b828256d4009809500c60a7400a8031028603b42a5837b241a06f21bdc141008a010c112839486f320dc07788308577458482b842922d1089eab082270fc61fb43ec87d30fc21f942ac84af041e151c5804227aac2089c4b4892312720ddc5e94227aac20dec4828227102e23e41bc88530a8a0aea1bdc54306f60e0c1c28857122a2bfc38b9188870b12bc2a18559160221bcaad88b687070104021891b125a230c43480f10ac2028c6c18b0086f721bc107883086f308a43f080f1115d0dde43a896903da233a168c4a7115207b4426422b847203f20a0c1410f9603bc3e2414182821f445f882d103720b4411594e085a31e3c3d08047008208ac22287ad00861f1436e80cf0f7e20043d7422b82821f4411580150026010402182d10f5a188c3d9847709361e3c1b4c14519090b4616887af0f8a05043e880cf17e10b461da822b0282109424681b9090508ae168878f06d211cc23b87af0f5a011c1bb822b0f7d0dde3d081410fa21a843cb43698f66050431187d085a305ac35e804100860f1a115c6dd0f89050671b87c4813f172c04f40af876a02bc41a4137828230c41158137241a114a09bc2d1026e051c5fc8a7f13c204d4247805d05a229fc09b8bf9212e0b945bd41418c0604dc5fc8369182e050422982a9240e18646068a7f06e62dec5f4813d12fe463a0a0c14105a229fa0a0c37918662dec2af8377026e2fe409e86c706f6162c0a0437b827a185c8f3877086f30da496c8c1686ef04dc9088bf886d30b4453f813717f22fa4194c13d07f608f417086b10c0a0ca2168c03113c105069aa89e0826f278409b805d24a104de4f08031026e2dec53f8861181a028c96c8c1724ce30ac1938559239504de4f0803114fe30cc09b82d10ebe2dec1b487712462467c9fd8c05028230321b4d221186227840188a7f270215fc9958b0685a300c453f813724ca32f2166c49b009d07460e8808085470fe452b429f85ee0f1a12dc31d05a1061e2fe854b04b5019e0338acd13260a7c1518187152d0a8e2b292b724da0b5402e429f80ce2b34545899314a60b342b287e7030e2a5c95b926d0dfe1724990805d020e572c92c89470395061e0338acd1516) (ReplayFast.packedGroup 6 0x52e4a53407b82b6053c6b48de3294a39ca01ece67022e39240938e01017e39b41ac8493007a109409981351b5a056c0a78d691bc601ec739413580b24cbc0b58e1d08a104ce7008e671cda124c1ac80bf021739b4700805908a21c24340886c807b049c7008e671cda124c05f8059096612c40648dad005600f46c78039021603040688de3029e01d40b78132821700f46c78039019236b401581271c02399c736849306b202fc08b8e4900b2042c0b581350d0206bc0188271027104d602c94ab0c8a39f410382031c4220b4719403d819236b40938e011cce39b41ac80bf022e392472c803d026a042a01ec02b004203440fb8de31c66053c0b8803d04061ada099c62f0cfa06ba093ce6d024a045c7248e6700820d6409284b1095e0d9c1af8e7d1cc2045439a86d3065a109431a8e78822f049c02889071cfa398408b82f91c01045e73680610692399c25984b1095e12b405f8493022e36b499780c9084a04cc196824b04d21b5471086870412075a08bce6d1cce124c05f84b1095e045c6b481511b1e0edc1a64151a88a04d60c98e78822f39b473384930342049c0ad81171b1e04d40c981e7014904d60938d9f1bc639640b88190822f0edc08b816b02de367c6f1413382d600c4419412186ca018208dc4b3095a094c0eb4115895e12b4105835d09dd043625884ad061d016e0c0835680b3016472481211cd9016602c8dad023639b202cc05b1aae12c425780590daa04546e480c9285210942e78261065a0834730405980b21a1c08694291b92045608a8e6c821b12cc256824b04d20432089cd8f276235a2086c1d71c4102f640a8fc681574afc772408d92b24cbc046806701564b6c6dd40ab811a032c9cd81470156067c15a91eb11fd02aea328230811b02f44ac80ab08a6023403393b11b8e04cc3da408d811a3ed405e80a51dea058417b90828157114c05e80670156098a05ec08d08a6019c05280bd265e1f049d8825d022102f6052806720ce068c0d280ab0bde0f1c80993b11dea1f04014815f2106425405e85f70226043421a8a6106b22482089c207040641d41359078821b00ec8fe80f10c8e248205ed013007610540958267081a104c13b892105fa42341a9909906aa4a9483a81bf0e1502362298067015602940e681570f824cbc0ae83c702a610ec0a890231e1200ec01490d7021a4e5c05e808d217a10540958267081a0c5449092d505fa0d4c2f08115250a008486d81ff23e1023603380ab02ae02940e687c102ba4cbc1e381511e1202f49cb8153087604340149023007604d4089808d2152081c32286f700ce0f1c1718a61257a0ed41e7884107c20af40478b22817b02f417190d2811b408c0898f09005202943e0892102da0994046826b044a2c4a132d39700764a120b6c20304d642c2086cf0900ce0f1c05287c1015616742d285b104ee0994086812b086a17dc530892106b21edc38580bd12c20a3a0a8c16d02a23b92147d023274a42a20a9c15902a63c2213bc5a504ca0c520abc1cd02ad098e09285c104ed055e0528959051e3b540ab8262851f0564131c2f71bd5073603380a5026a4ec40e6826324b2587c0928dc702660a3c58183ff193e30f40ab80f11f490a3e17b826380ce4ec40e68111078e09760999477021507369978959078d02ae30080aa82bb4cbc4ac85ee82670c1405281cd020e019c1e38781084a0574349825d1b9a4e5c8338e090236115c09987070cbe17040db80e3051e098c26d425d80ce029412e814f02de3d4212ec0a500ce068c0d281cd02ba1a4c08383c70f0210f42128fb51eda423c0158039069e191c6f485c1036e0a3c131907d040e41d20aec25d02a605747da430580ce17240e7c1cf05de0bac5e541cf97120bc463741cd88a60be478b40ab8f5637a2052c0a50aa228da052c0a50c260732052c35b08a6178c99989ed13b608e403380ab045e28dc2eb845306b611f450d855d0262029418286170ee64a7498e81ce81570d6c0558452839b114c51b81cd13fa27b411e8306839b28dc4f681cd13b608e4183c13105de175c18293810ee64a743a081cf263a28920e6c16b13da0a640e694911e2e4efc9978131144a121c820830583ca07b48008a30846b11b420d4011846a03c4193801085a73e841278f9c85a302bc4d989f10a8a084416889f107f61d5430382270b0215b46f08a1f0bca2c042ac8a4085a308442a287670ebe471438882270ada499c50f952f148102be0578a2d1c6e28a2057c2d1145628a43118a25015202bc00742d181de28a2166c729027d0ac624f804e853f34c49a64289a9ee0dfc183841885072e8414180a9015e0922141cba101de2e8c71b8ba50c462e6a12ed06702ae3f1a124c04f095507be0f780b103260f4a0c8c2490322266a124c0ef13310646113899d04ba09244cc80a903210926113899d0492097631180668493180c1138999019e02a400783ef0919089e71b89988003000416641e780020a0a0c8c0010321003e000800e83b3000434f41878002061a080c00102010636000818c809f0004027413f800204fa0d8c0010d2106ae00083bc809b00040264177800237420a5c0011b0d029e00080a6828700046a3414180020a22057c0010f0502a60008784812f00044ae40958002255a045c0011289021e000893680db00043c940658002)) (q (ReplayFast.packedGroup 6 0x417c800300ea0bdc00480990a02493c0f188a70a1501d617b945d001206ec0dc82f927ee01dc028841b0006000490a81db00e601d203bc2f90bf206e417b93f728ba00240dd81db00e6022c02595f3056a497c00080758a1604dc5ee94d3135a1c9a039d2bf160501c6178805480df0adc123930280c7229c02bc13700ab14243ab403da65e4eec98140098b9e06e417b82f9007a015c074932f0012064402a8001093a4bac20c8341033e16a40ec8063055e3212031c191091a321414583cf0aee0daa02ac00903720be417b803d00ae4cbc074805510aa12840cf82b703b201bc1b0807080ab06e400482f905ee00f402b932f01d2127c0cf81d903722c9c03781911b8e01c402a806280e30df415d80ae80c706ec47085f900c501be098819110d60bac4f340638372064404d807680ab06e40c8926717ba371c95e84fb066e0cfa004c1b905f20bdc01e805701d201540cf8b27093e00040d3824b0376123c0438041249e0d24453808920f2424c004907c80ab06e417c82f7007a015c0d380e90b9e4bac42a84190682067c1378063293207640dc932f05ee51740dd83f51bc21284246810103ba007405681c900aa01660e883fe80af173c21091f4809b072c12c8c76807b07640dd805105f200f42fc841305ee51740dc831f00ae4ef413786d7009a37849978059110201bc6b28a4680df072c4f840598bf20724453914480af0be42fc82f728ba06e48fb81c303ba4bcc00e895b265e02b4642819100ab29b40e483a6807b0bdc17c826d160a0c7c0ec403b858604da01cd04f211605ec8a34037a23e231c82a827d226d00be0bc809280571dbca3994f12a6900a60968a4a803f00940b140059ce600ac01e80371b92015c6d680c3005200bc72e8365007601646ab84b309620e741fb8567000a007c00d806f064618bc2a4865d01c2043c126807d04964fd2002c02b005e39741b2803d073a0fdc1da80051cda00e401b8dc900ae36b40618029007612cc25884af00aa398419886d50c6202c40568d8e80ab0154015403d807a00aa002c02b02d6001401ec2b11ce5001601b8dc900ae36b40618e6d005612bc01e83b5000a398402ac3c51cf100f60178e5d00560d94739839d07ed00e6212802b005e397401b80391b9100a6015802f1cba00a441c8d68807310a473c82c51cc100ae736802f1cba00dc6e4802b018600f2015c0391c0201540158e6706b200dc6e4803b096612c403980751bc601ec6c780b9092202ec382870b0c5e1be4050807107c235a41c0939c80f700e4700805500ea060c6f14075806e37240bd8e58805705ac0178e5d006e372401580291b5a35a420993b11b1e05e46f195c3273a1cdc04a407380aa00dc6e480731b1e05fc72c40559cce00bc72e8055007b00f46d6407380f639e202ac02f1cba00dc6e4803b0056030c73c8073084a10a403d8e611b1e4bb405c83b5016e01c403a80551ad102de25984b1259102c60178e5d00de01c4a388d6880e739e401b8dc9018600ac1ac802f1cba00ec25984b1095e1d1c22786691cc218c40378e7328e235a403880731b1e51346f140399cce0d6424980571b5a00e40588425034239cc027829c816300dc6e487470ce20164387845080f700bc72e80371b9210942148e8f1cc1015e0178e5d007b104c739402f896212b401786f31cd900be01e802f1cd900e601b8dc902ea3962017c0391c021b2433280371b9201640178dad0186038c5a993a7049601ec6b480311cce39cc9d88493009e363c0b98066805f39cc73c8039009e00dc6e48059005e380436680571bc61b3c38382a71b1e05cc24a8451084a0a7202bc667006e372401d84b3096203d406384290c5e39e4730806f00ea363c1e780b0807300e401ec3551cd900e636486650d9a1b4c01780371b9200ec25984b1095e00e46d680c3274218bc01e8de300ae35a40388d8f27d20ed41958e61289a39e202bc0390d92199401b8dc91b5a4e84258802f0d9a00ec25980c30c5e00f402ad2bf1bc500f66d6815500ea044a01cce6d005e1b3c38386cd00b239e401c8959091e4a9201cc0371b9200ec25984b1030a062c6f18d8f018e015201bce790072049401e8e5d095e062408493831cc21094736834f006e516c0864039807a397401784b30962380402b816b017e36b473c8193031e363c6f18039016e01d4062814f0c5e19f40d640bf807a397425884af095a03242128e79087a39b4730835528e9015e7008e6d00ae4cbc6d6803d1cba01641aa810d0d9e1b24383866508a2194c21292551bc5015e9978dad007a397425780571cce01ec7368355021a39e436686c90da619943298b531bc6030492a88e3084a00dc7304057892639b202ac0750c5d00f601e836500aa1ab470040559cda00f40908e4900aa03246d6807b0342125402b80a500b212941628e61069e1164386873b022a15ec73e4057809e15ec2fc845280ab00f40908e491cda125401e8365022e109402a80bb06ba015c73e40bb80b2114202bc28d1b5a02fc25984ad00ae4e647104057899a2c1202ac03d06ca045c05f842500b21c3438287090d121cec3698681022a39f402a8057036501566d680bf034200f425884af02160cb402a80bb1cc2046c6b482ff073e388208bc123008102fe01e836500f636b4091804300da392473e8e6d022a) (q (ReplayFast.packedGroup 6 0x69c0048021025206f40c082f705f2072cac0803d004204a417c8039039100f617b9581001201340528021025200f201bc0210252010400481bd05ee0be458a93f70e5204fc039818103ee0c4c2368036809b499c010812900120be402b81bc804300840da82f705f2013401885cf04da06ac5828177063e5532026c02105f2013493380578c3202bc02b85c103f5015e2b68a41143e1d0c098404d85ee56040048021014a06d401ec2f9191600e604b85f8804300f417b803927ee0be406d802103b6015a01ec2f911fe008401c82f901b600f417b82b527360ada01ec0ef05ee00f400482f9048e0ad4ae581cb0bf236742bd8955092205a201ec05b00dd00e6040804d00420bdc17c8039225a00f493381fd221a07b42e48e3700f64e0c82280f11a4500f601082f900720bdc896804d007a07f488681ed094e002402c806d1b3238e4311898b1859016625384531ba60b246a7403d80420be401c82f7225a0024a4782b900b200f4229405985ee0be42f4811f0b9e069c136824109ca1334371403da7064acc18b4039809a008400482f705f200e402c803d047a0a94361920100fe01f40f293bf03fa486402a855f184a523c154407fa4ce07f403ec1e9039500f601e926703fa4c3c253403d80fa01549df803c80fb2fcc5fd862317f900f60e59113024a4e0c0f680412ae6129a01cc04d004200e400482f705f201fc04981a7007a47d4136806d0b4a01f481c81ed094e139427a8b04812709445f98bfb0c462fe471b8bfc80ff00240f4804d00fe084c010809303ca07f49338e390bae485a049c04d00fe00e4128811900420bdc17c809304fa04dc04a86630d760a541ed820b21ea448c043c2f705f2021a04ac38d0da1024e1289039012617e409b40938406094408c8137052a1ad432f86870696404c043903503aa02aa043c4ff160901fe010803900120bdc17c81a7007a01b403e9039040607b403f905920a60d442bd905080ff094408c82950d721c7c829835d09e101f6128811904fa01f4891820b052a1ad432f885a80fb44741a8857b12a9013601c807f0102021c03e8251009a0a0a043c02100120bdc17c8059010e01549df81cb068a4c0a043cb7d16ea04dc3118e3716fd02062e3802280ff051c03f407d80120bdc17c807c80ff008417c82f7062204c203ed1f50b4a01b46f0839080db0bdc6b8404d85222df2010c2f905ee0024026802100da036c03e82ef05d6488403f92151c6e0174098407f96fe2f6c1678af480fb0be402682f700da488406d802102fa0642036c2f905ee0134010806d00ee01ee17b82f91bc253342d291f50c9901de17582e1050501d654d80ef1539008603a8021039501d60fb81fd27ee499c036c88f0101008602d93832606008400d80d303ee02b415b910b1f1a08b414185c904fd016617b82f9007a01640e5404d84f600e417b82f9009a09440368929277e072a036c00903d1013617c804d01b6146c03682eb00c62a0a036cb7f00c738dc09b404d85ee0be403182df04fe0b840268a5c80c70bdc17c828305d60bb453a8a9f009b57b48fa403980ee00e402d82f700da4c0c06982b70036018c17c804d0dfa09e47d882a1015a01d414140778072016c17b806d2606034c15b80d500420be401e938300c6013437e8faf1fae0a8414182eb05da29d454f824f03ea2a6c7e985bf03c101b617c804d00c600e40c4806c80eb09e41168f4e80db3f8413c8fec80c700e400488631ffd013601c805b00120bdc17c95cb2472018c0268fef00b24efc02a813701de047a031c125037a069c018404d8072016c17b95cb247207f4081813124ce0b7c5034039809a3ea402682f90072018c03a827b1fd1013617c803900b24efc031807505ee0134ae5807f00f601b42fc813705a609ec03e8fed00ee06140c84077a4723ec41508a0280db01dc036407f80c6002424880a480fb09ec0bd817f1f62060c7a7407b9fce09ec7d34077836a0644175813080eb572c00482f705f236cc02c93bf00aa04dc7fd85f9014a12447fc8ffd03f23ffa031c2f905ee013401c8063034e0be4ae5800905ee01d403b88ff056a0e3203bc05d1ffd01d68e980ef03be015a031c2f905ee013401c80751f42016403191d301de077c7ce824f026d01d617c82f7009a00e4004827b00b2018c077805d1fd9018e17b838d27ee07da02cc2f705f2069a026cfe31fde09ec7d14039914600e47ed827d1f4900e613d82791f3d00de4638036805f4bd403f402385ee4932004c009037606e417b82f900c6570ca1480ed004207dc011805111c200bc96c804d03960164000803900be2a2202cc3411bc1013600480632b860bdc0dd80ed019a0adca2e811e805f0bdca2e800900c6570c0dd80ed019a0adc17c81b9285200840fb801b015a008c028806d11c2047c0e58059150a297c10a8f912096420c8a1913d228200bc89f40238012018cae182f7037603b406682b70372006c056802103ee50a4a2e82f90bf2008c453811f07fe072c5464023a4ce06ec004806301da008c96c8861068e570c17b80cd056e0be42fc802103ee50a4a2e924f023e0004026406380c6493c6f080010745018e0ec807b063e0be403b85f900ea0bdc004806280f70be403b85f900ea0bdc004841b0ca2000430e839900c7078c031407783b206ec028841b08ca) (ReplayFast.packedGroup 6 0x6e028801d003601a4033829d08da00c420081490b9e035c02040398012013c0048003003a011401c81f0808b01149d892bf0012000c02c819a808b0024001805900a2493c00d804480a300240018059003656d4018958105ae0144033805f0c864afc044881280bf56d4018958105ae0074004800300b2051c64b4051ab0256d4018801d0012000c02c819700be026464b401d80a25604004800300360074018804f00ce014430182d723ae2aa4151807480a300240018059249e006c00e8031008b013c15c401d8012000c02c924f003656d400e806905710076004804f2b6a011400e80090006016402886430af215cc0cd84c50485014600e800900060164028819b082611b42a686e080a300246bb4045ab6a006c004800300b21484294846d01d601040a188df053a236c2be401d80124afc027801d0bfa235c2368031082603ac0a18440803b002402792bf0006016400e86b325b654f401895b509890076004804f003a00fe0018452803b0024027800300b21e4400e91eb008656d41f8846c803b002400180590f2215e42b9824d0af6032c95f924f05f60afc00a8031033a4d0c091803f038e01040a1836109ce014400188a6803705ac00d92bf00d200240018059028e4884936846d003a03cc2748390803b1534a6488d70196104c9cd804504360eb200dc00900060164088806902d600240018059015a4af400e801b0106061c2368b93043901a6004804e80bf0b5c0a340598002041a028cf3d0526023c6738c51175603dc646403f8f222f5410d403980f2325a01ac29700a215f200cc0a904920fd400c4021804226dc019ce371365008600589b32b8a00fc01089b480530024124400b806600e40058059001e16e401a846b00be00a43af925b00d228b41fd8eb70a2a4f6c4fa4069806a017c01c8059001e26dc411846b005229243b286a70b7218040db8237048a024451f88a103a60c2c12f80dd2885017e02c800f1c6e26cc9a685b91bc217442f389f1045628a202cc03508d6292c71b8a46807311ac01c8a4708d600e401a8e37149501368c7926b26c900e623280a508d60134645804d00b2017c164803905a1017e4d9804d9c6e013201cc0390c320642026c04d0bc6016401a846b2c4a26dc9e08a3f112e0884999800e809b013401a846b015e38dcb128a23225618ec3b493c1112e28fa02cc035140e38dc501404d8006280c2358465000626cc0528039032215b4645403984220b2409e91db08f60aac31d85850ed207ca01ac61300671194052846b0006322a007c003026d003600689d700c6279491089e30c46029409b800f019e27644e883fb2bad00ae19e94b2801f018c4f285d713a1003600680a500560fbc30181370152003a006c06313ca188c00689e280574f244f140238746107420d809f09c5008631180a4801b03bc09b40039c6e000c01980ef05ba0162001c00d27ce00cc00180310012003401080a5007215340118035009a16ac0778791090617e41ba821d0ace0c842628097005608643dd81ef07ad000e02f802300120034010848700061e4403381cf0119000e004800d0042008c0268039090e16ac3c492bd00be015c03485ab000617e41cb834280d34bd403482b3022206442098c9680bf00349f34039809a0024006802101de11b2019c00d007200cc004800d004203bc02f40338b9e013400685ab0a9a01b401985730af60e741c985f3099e07ac2d281c304e500ce006806d01b616ac019802300120084243804d0bf215c418681470f22325c052406d801a00e60758038806700240068021004600cc2fc9345266652642bd80970f2201b42e780eb0ca20ff410f84830ede064cacf406d81de03ac02fc0fb0469016e23c822e80b3003402bc00905f501560ca83c703210136004800d0bf215ec8be85770ae2008401185ab050e0294019829d039e02344684021809e0a042fc400d8012008412480190a06008402582f3001a0ad42d284dc801b008414c82f3004603bc004804d019247ac199800d023e00c4042843b00cd013600c85032906008c17980090b8203bc20f831b08da029a010c0190a060a6c14c82f3004616ac077800901160fb42bc857306ca0d8412186dd009a170426e83190ca247ac0ca83c709160394010864d00be188c561404d89ba19442d291eb056d008e78b80190a061a2a010c4cb0402019c7c890c702de420a006c11f22a20292004c0231c6e03bc006802100120bdc17c804d006225642fc84eb010e13fc02a805717222fac5478071190101565f28067039e015202bc62318ea2fb414f8b1a809b27d44f6862313e5008e006802100120204011924f007b01744f8402f99160292011c009004200da006c02f00420024ada803d006e17240118c7d1886003458b402393ce008c16889f2807b0be40368129007100de3478452805f0be4017812901b500be2e782f705f24fdc979823f04de06c40ee402393ce27cc16489a28043015c17b803d0012008409481bd00620be40d38037009a008c2ff86190382493c2b280c9016a00bc0e5814312aa12446ba815920fe405c13d909280af008409482f90071008e01e8009004204a40de80310b9e008c17b82f9034e00dc45381c9039606248a34037807a00240108129037a00c416c8036809b0bdc01e8009004204a40de803105f2)))) (q (q (ReplayFast.packedGroup 6 0xad412484a50a5a01942bd83ef295e008c0fe808d00a60e9a017c02d000e000c004802e8017001c005804f257e006c014802d0012497c0538a2f0569013e0038029056e006c001802d0012497c017c04f005d006e00380270052006c02b4027800e000c02b802700a200a42e4802e80a300240c68248806b00d40284053859e26ca01ac035026d01460408136800b000c003802f000e000c2e4802d000a004200cc007003101361a09484809711cc0cc404787860c04452403d87da573a018c3c1060500a600280ae8043001c052800507de48dc0574017801212fa002c017000a000c5244005802e001400cc0a50006023a002c0030042175400c802907e6287c2ae8071038a26cc50982c9000a1dd4018400586de00644d982110d2e53eca8984ad000a290451d80450b9e46ca014c02100520062018c0190c1204c2014c13127860b9c2af80291366287c16485452b6e1dc41b99544805304c417380312b6e1dc491891a7050a06440dc824880430fbc01440178042064400c801700be08f41708131042604f441091ac802f04c400b80010149005e00b801880430084001856d249e499c02d8a1f14821ef45094021800600f4212801905a20b24010403d800601c200cca03008e280c02589f90032279c02680af0bc2129c3508130803300f40528a0300323b1c501404d807a02940678a02809700f40528a03009602a4124404b807a0fbc052403d940600f4023ce37140d00f63118058807704745244039a15240d40b98f82806b0b3c16080688023001c5144001a466002492780011c6e00b493392d910c200e40088b8f005a00e403b886125b2499c71b924f0002004495e803b24aa041440d8130802307f495e8011007a0b9401a804705ca0ca4049911e806b012c01a89ea80970b94023c0a31f2d00f62538c4305d607b47c380a31931004601e84a700fe01d40088066807b084c172803d00fa08cc029403d807a011c60a80728077051c1e3402d9bc2002401d802d141e00042d282bd10c21ffc03d85df0bce2c9c01c83c707624f6400388590262018c63089f0805b00ec91985a5007600b402582f5056a485410c8001028a032c1d1404b8b4a179c92a803b10c201ec0278a73007100f6026805100da012c008806e805b00ec919802d0073001c113402d805a001c098402d8076015c15f85e724aa21842ef80790ba200f401c8c59009a083c2a2802c807b493c01d807901e20bac00090548077493c01e85df0076017403880790bbe174409b82390b7203f4059403d8bbe00ec01e40798bce024403c8083168d024e67a81ed18ad020e03c85e50bce16944309233167e29445888b4b15d6028c17581ed00f607f47c3407ba5f64b0c15e40798122177c03c926d0076017405240798bce01e4114926d07e6000400484aa80f302442f38079053a01e404885e724da00ec9198ab114f201ec33b8a6480f302442ef84530a8e17942ef85e710c200ec0498083008e01e4039820f2ab5020e39e80950262020c19240958a8e083c0038a272ab62862049c07d170e2f8c33b8c568123177c01d848f24da01742f38a28802307b42ad8010803b076ca9480448027004c00e402f802600ba047c0131915023600982e88113004c1c8408780260ae201bc013006d021600982a88107004c32540818026259203fc013188901f60098c6480f7004c560407980262efa03ac013193501ce0098cf880e3004c523406f8026343a036c01315b901a60098cc080cf004c653405f802627ca02cc0131409014e0098c5a80a3004c6a7404d802631f2025c01317ad011e0098d24808b004c16e402d87f6158458085810b1e00b201dc2d5004d00e600389a28067436424a9168802f00e401d8033008a186402382df05a2123c09d924f002e041c0c29082808f00ec00389f0808b001c019803b13e2064411e8be6806700e416582c9006500ee71b80398c06000c0038c8a806b0b2c1728213257100c60098a20803b002c2364013a3ae488407780131406284c06f8a492792114c1b8958105b606a433983390d86497431d801d0ef2462451d84c7015e15ac520401dab2e04c2009d22101de4f242298603002656d409b80310076022401a8b29003a01d201ac0ef0476461c1c4401381de4f242298c8d16720b1c10895b5027604dc018823b23262aa4362804d0c7614441b9801308ba3324903858925a233b2013c057008a009c11f804300a61494296804b264e00d41b180cb0071011611f85cf23ea09d402982970362070a013c0510b9e49340138223000e00ba013c0271bc257cc93680570b4614dc14b818d00820fb46b382cd0909009e8708045047e173c29b8219042e011c0d8804103ba359c13a802701964c9a028c18d00ad007e00f9350808b0a5c07580da807314dc10c8217028100768d893772319006e8f58468802b12f402b40078012000c00e8107003612ac04581670af20fcc04c8573000e03ac00a40078012001c15682f311ae04bc068843104b500560048003003a041c00d84ab07ea010c17d800900060074083801b0956022c07393c907ea010ca148167086a15cc1f980990af20b7430094df03ee0054a7a83c7044a2a3200ec003003600242528ce108a5006e028801b091e11b42a68039008a0074004800300b2493c3c885730726173418e88a701e5) (ReplayFast.packedGroup 4 0x922009c01300c2015a009c0150026001c004803704920fbc00b8190802b004c00585c90012005402080ff0096006200ac02700060052009c00b004e0024009801b004211f4448803d008100860058013005600840168009091e17240018023085d00b6004848f0b92000c1e2802c804300240058013004e006c010802b091e172400193390b4a00bc9fb82b503b6210417d814b0046021c0048d17017a00e412a8084805f001c005802b091e004c00480270042201c01793390b3e00cc2e480031296256c0a6821d03b60c8c06c857b01f100ce0058013001200841f6833510824ce42d28048804300840358d9e8057004c005802b08de00fa015c0270016004c00d8007001200f4010837d00660292010c06105f5006e001800925b61acc6dc94b30056027419d82cd00360082009c013006e00ce005800904920fcc158805706c219d40308043245a4c2a009c00b0b921004013800900260bec0198037011611cc24c83f3025648b46574037801600d62e4801880670df422180d1082d004e0048249004e134c019800b0802004c19784888027001c00983a28067002c200802706fa110c068841700ad00be00992ea805b00cc011c037010e0bac044401b806a095a005c027000e000c004800f026200a4016801b009e002c017925f014e)) (q (ReplayFast.packedGroup 2 0x19d42da808d002249c4509400d80160014004824901160fbc2b98579000e00340758123008a18041218054801b001c004800b000a09241f9857902620ac42bd800105e6000c007802905aa003400e803b104d003e158925f02ca0e8c000867506120814012801f17ba209c007400b8012002c009803507ea) (q (ReplayFast.packedGroup 1 0x3412482b1094a0fcc098800f025e106c0b280d1031e011c12d400f84920ac425283ef07e60afc07580cb008a180418e824d0062011c2188289009a) (ReplayFast.packedGroup 0 0x1c001800900160bcc0028001049215ec2bc85730116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31915 : (runProg 6 (evenMask 217) (s31915,get4 s31915 0) p31915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h45 h46 h47 h60 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31915 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4126 u86 86),(R Z7143 u95 95),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z4821 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5357,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6309,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4257,(R Z7349 u46 46),(R u65 Z212 65)⟩,⟨Z1355,Z4950,Z1355,Z1355⟩,⟨Z2447,(R Z5508 u91 91),Z2447,Z2447⟩,⟨Z3471,(R Z6570 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z532,Z4493,(R Z7528 u47 47),Z532⟩,⟨(R u65 Z1692 65),(R Z5081 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2704 120),Z5736,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3721,Z6779,Z3721,Z3721⟩⟩,⟨⟨Z732,Z4732,(R Z7835 u108 108),Z732⟩,⟨Z1924,(R (R Z5208 u87 87) u91 91),Z1924,Z1924⟩,⟨(R u57 Z2916 57),Z6022,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3906 u87 87),(R Z6943 u47 47),(R Z3906 u87 87),(R Z3906 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4165 u86 86),Z7192,(R u65 Z31 65)⟩,⟨(R Z1098 u24 24),(R Z4857 u78 78),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2187 106),(R Z5400 u60 60),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3263 u95 95),Z6361,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z296,Z4306,(R Z7385 u47 47),Z296⟩,⟨Z1450,Z4991,Z1450,Z1450⟩,⟨(R (R Z2501 u108 108) u128 128),Z5553,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3540,(R Z6638 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z566 4),Z4545,(R (R Z7602 u47 47) u95 95),(R u4 Z566 4)⟩,⟨(R u106 Z1755 106),(R Z5106 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2739 117),Z5806,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3775,(R Z6809 u95 95),Z3775,Z3775⟩⟩,⟨⟨Z758,(R (R Z4752 u78 78) u86 86),Z758,Z758⟩,⟨Z1965,(R (R Z5232 u60 60) u87 87),Z1965,Z1965⟩,⟨(R u121 Z2936 121),Z6106,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7042,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4190 u87 87),(R Z7224 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z4895 u60 60) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,(R Z5426 u91 91),Z2235,Z2235⟩,⟨Z3351,Z6426,Z3351,Z3351⟩⟩,⟨⟨Z387,(R Z4349 u91 91),(R Z7439 u108 108),Z387⟩,⟨Z1505,Z5027,Z1505,Z1505⟩,⟨Z2581,(R Z5584 u60 60),Z2581,Z2581⟩,⟨Z3593,Z6717,Z3593,Z3593⟩⟩,⟨⟨Z639,Z4653,(R Z7735 u95 95),Z639⟩,⟨Z1814,(R (R Z5145 u60 60) u86 86),Z1814,Z1814⟩,⟨(R u53 Z2760 53),Z5852,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3803,(R Z6859 u46 46),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4773 u78 78) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2004,(R Z5284 u87 87),Z2004,Z2004⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6176,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨(R (R Z4037 u60 60) u78 78),Z7069,(R (R Z4037 u60 60) u78 78),(R (R Z4037 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4229 u87 87),Z7294,(R u68 Z159 68)⟩,⟨Z1317,(R Z4923 u87 87),Z1317,Z1317⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z5476 u91 91),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3415,Z6541,Z3415,Z3415⟩⟩,⟨⟨(R Z462 u42 42),Z4398,(R Z7469 u108 108),(R Z462 u42 42)⟩,⟨Z1565,Z5056,Z1565,Z1565⟩,⟨Z2649,Z5693,Z2649,Z2649⟩,⟨Z3672,Z6751,Z3672,Z3672⟩⟩,⟨⟨Z669,(R Z4697 u60 60),(R (R Z7779 u47 47) u95 95),Z669⟩,⟨(R u68 Z1851 68),(R (R Z5184 u60 60) u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),Z5970,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3874,(R Z6908 u95 95),Z3874,Z3874⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4796 u60 60) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2052,(R Z5316 u91 91),Z2052,Z2052⟩,⟨(R u121 Z3027 121),Z6236,(R u121 Z3027 121),(R u121 Z3027 121)⟩,⟨Z4076,(R Z7104 u47 47),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4132 u86 86) u91 91),(R Z7159 u46 46),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z4838 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),Z5362,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3205 u128 128),(R Z6316 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z4266,(R Z7358 u46 46),(R u65 Z219 65)⟩,⟨Z1366,(R Z4957 u91 91),Z1366,Z1366⟩,⟨(R Z2451 u109 109),Z5526,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3495,(R (R Z6588 u46 46) u95 95),Z3495,Z3495⟩⟩,⟨⟨(R Z544 u91 91),(R Z4502 u60 60),(R Z7562 u46 46),(R Z544 u91 91)⟩,⟨Z1706,(R Z5086 u86 86),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z5744 u60 60),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R Z6784 u95 95),Z3727,Z3727⟩⟩,⟨⟨Z738,(R (R Z4736 u78 78) u91 91),Z738,Z738⟩,⟨(R Z1946 u46 46),(R (R Z5215 u87 87) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2921 57),Z6040,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z3962 u60 60),Z6964,(R Z3962 u60 60),(R Z3962 u60 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4170 u86 86),(R Z7197 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1102 u24 24),(R (R Z4873 u60 60) u78 78),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2198,Z5407,Z2198,Z2198⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6374,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨Z304,(R Z4316 u91 91),(R Z7402 u95 95),Z304⟩,⟨(R Z1471 u61 61),(R Z4999 u60 60),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5558,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3568,(R Z6658 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z583 68),Z4597,(R (R Z7623 u46 46) u108 108),(R u68 Z583 68)⟩,⟨Z1787,(R (R Z5112 u60 60) u86 86),Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R Z5814 u60 60),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3783,(R Z6834 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z771,(R (R Z4757 u78 78) u86 86),Z771,Z771⟩,⟨Z1970,(R Z5251 u87 87),Z1970,Z1970⟩,⟨(R u121 Z2940 121),Z6118,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4002 u78 78),(R Z7048 u108 108),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4197 u87 87),(R Z7244 u46 46),(R u4 Z144 4)⟩,⟨(R Z1282 u91 91),(R (R Z4902 u60 60) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2239 u108 108),(R Z5443 u91 91),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3357,Z6493,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4360 u60 60) u91 91),Z7447,(R u65 Z415 65)⟩,⟨Z1509,(R Z5039 u60 60),Z1509,Z1509⟩,⟨Z2598,(R Z5660 u60 60),Z2598,Z2598⟩,⟨Z3613,Z6732,Z3613,Z3613⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4665,(R Z7739 u95 95),(R (R Z649 u78 78) u109 109)⟩,⟨Z1818,(R Z5159 u86 86),Z1818,Z1818⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z5860 u60 60),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3823,(R (R Z6878 u46 46) u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4779 u78 78) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2012,(R Z5296 u87 87),Z2012,Z2012⟩,⟨(R u121 Z2979 121),Z6193,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R Z4042 u78 78),Z7076,(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4236 u87 87),Z7301,(R u68 Z167 68)⟩,⟨Z1328,(R Z4931 u87 87),Z1328,Z1328⟩,⟨Z2388,(R Z5488 u91 91),Z2388,Z2388⟩,⟨Z3424,Z6546,Z3424,Z3424⟩⟩,⟨⟨(R u106 Z476 106),(R Z4410 u60 60),(R Z7476 u47 47),(R u106 Z476 106)⟩,⟨Z1569,(R (R Z5061 u86 86) u87 87),Z1569,Z1569⟩,⟨Z2665,Z5700,Z2665,Z2665⟩,⟨Z3679,(R Z6760 u46 46),Z3679,Z3679⟩⟩,⟨⟨(R Z678 u46 46),Z4704,(R (R (R Z7788 u47 47) u95 95) u108 108),(R Z678 u46 46)⟩,⟨(R u68 Z1863 68),(R (R Z5191 u60 60) u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),Z5989,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3878,(R Z6914 u47 47),Z3878,Z3878⟩⟩,⟨⟨Z924,(R (R Z4801 u78 78) u91 91),Z924,Z924⟩,⟨(R u120 Z2059 120),(R (R Z5324 u60 60) u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3039 121),(R Z6260 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨Z4097,(R Z7123 u108 108),Z4097,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u86 86),Z7178,(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z4844 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2179 106),Z5372,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3209,(R Z6330 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z249,Z4290,(R Z7364 u95 95),Z249⟩,⟨(R Z1418 u60 60),(R Z4965 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u64 Z2471 64),Z5531,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3524,Z6602,Z3524,Z3524⟩⟩,⟨⟨(R u4 Z551 4),Z4509,(R Z7584 u46 46),(R u4 Z551 4)⟩,⟨(R Z1738 u42 42),(R (R Z5093 u86 86) u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2728 53),(R Z5751 u60 60),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R Z6789 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z746,(R Z4742 u78 78),Z746,Z746⟩,⟨Z1951,(R (R Z5220 u87 87) u91 91),Z1951,Z1951⟩,⟨(R u57 Z2928 57),Z6062,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z3977 u78 78) u86 86),(R Z6992 u95 95),(R (R Z3977 u78 78) u86 86),(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4180 u60 60) u86 86),Z7202,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1151 u24 24),(R Z4884 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u47 47),(R Z5415 u60 60),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3319,Z6406,Z3319,Z3319⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),(R Z4325 u91 91),(R Z7414 u95 95),(R (R Z330 u72 72) u87 87)⟩,⟨Z1479,Z5005,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3577,(R (R Z6678 u47 47) u108 108),Z3577,Z3577⟩⟩,⟨⟨Z599,(R Z4610 u60 60),(R Z7694 u47 47),Z599⟩,⟨Z1791,(R Z5129 u86 86),Z1791,Z1791⟩,⟨(R u117 Z2748 117),(R Z5840 u60 60),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3789,(R Z6843 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4763 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1975,(R Z5259 u87 87),Z1975,Z1975⟩,⟨(R u121 Z2944 121),Z6132,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4021 u78 78),Z7057,(R Z4021 u78 78),(R Z4021 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4206 u87 87),(R Z7259 u95 95),(R u4 Z151 4)⟩,⟨Z1300,(R Z4912 u86 86),Z1300,Z1300⟩,⟨(R Z2264 u42 42),(R (R Z5451 u60 60) u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,Z6502,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z4366 u91 91),(R Z7454 u95 95),(R u65 Z424 65)⟩,⟨Z1519,(R Z5044 u60 60),Z1519,Z1519⟩,⟨Z2608,Z5675,Z2608,Z2608⟩,⟨Z3641,Z6737,Z3641,Z3641⟩⟩,⟨⟨Z654,(R Z4681 u60 60),(R Z7754 u108 108),Z654⟩,⟨(R u4 Z1828 4),(R Z5164 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),(R Z5867 u60 60),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3837,(R Z6892 u95 95),Z3837,Z3837⟩⟩,⟨⟨Z877,(R (R Z4784 u78 78) u91 91),Z877,Z877⟩,⟨Z2023,(R Z5302 u87 87),Z2023,Z2023⟩,⟨Z2999,Z6202,Z2999,Z2999⟩,⟨(R Z4048 u78 78),Z7080,(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4245 u87 87),Z7305,(R u1 Z176 1)⟩,⟨Z1337,(R Z4936 u87 87),Z1337,Z1337⟩,⟨Z2433,(R (R Z5496 u60 60) u91 91),Z2433,Z2433⟩,⟨Z3430,(R Z6552 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z512,Z4416,Z7490,Z512⟩,⟨Z1573,(R (R (R Z5070 u60 60) u86 86) u87 87),Z1573,Z1573⟩,⟨(R (R Z2691 u56 56) u60 60),Z5718,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3684,Z6768,Z3684,Z3684⟩⟩,⟨⟨Z708,(R Z4721 u60 60),(R Z7803 u108 108),Z708⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5197 u87 87),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z5998,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,⟨Z3882,(R Z6928 u46 46),Z3882,Z3882⟩⟩,⟨⟨Z940,(R (R (R Z4810 u60 60) u78 78) u91 91),Z940,Z940⟩,⟨(R u120 Z2068 120),Z5331,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6274 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,⟨(R Z4112 u60 60),(R Z7132 u108 108),(R Z4112 u60 60),(R Z4112 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4145 u86 86),(R Z7184 u46 46),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R Z4850 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5388,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3258 u128 128),(R Z6340 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),Z4296,(R Z7368 u95 95),(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨(R u96 Z1433 96),Z4974,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2482,(R Z5539 u60 60),Z2482,Z2482⟩,⟨Z3533,(R Z6618 u47 47),Z3533,Z3533⟩⟩,⟨⟨(R u4 Z560 4),Z4533,(R Z7597 u95 95),(R u4 Z560 4)⟩,⟨(R u106 Z1746 106),(R (R Z5100 u86 86) u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2735 53),Z5800,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,Z6796,Z3739,Z3739⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4748 u60 60) u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1957,(R Z5226 u87 87),Z1957,Z1957⟩,⟨(R u121 Z2932 121),Z6078,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z3986 u78 78),(R (R Z7006 u47 47) u95 95),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4185 u86 86),(R Z7218 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),(R Z4889 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z5420 u91 91),Z2230,Z2230⟩,⟨Z3335,(R Z6414 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z341 4),(R Z4341 u91 91),(R Z7419 u46 46),(R u4 Z341 4)⟩,⟨(R Z1497 u95 95),Z5011,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5576,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R (R Z6690 u46 46) u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u45 Z608 45),Z4616,(R Z7718 u108 108),(R u45 Z608 45)⟩,⟨Z1799,(R (R Z5135 u60 60) u86 86),Z1799,Z1799⟩,⟨(R u117 Z2752 117),Z5845,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3797,(R (R Z6851 u95 95) u108 108),Z3797,Z3797⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4768 u78 78) u87 87),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1998 u47 47),(R Z5267 u87 87),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2953 57),(R Z6150 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4028 u78 78),(R Z7063 u108 108),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4217 u87 87),(R Z7263 u95 95),(R u4 Z155 4)⟩,⟨Z1309,(R Z4919 u86 86),Z1309,Z1309⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z5461 u60 60) u91 91),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3385,(R Z6533 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R (R Z7458 u47 47) u95 95),(R u65 Z431 65)⟩,⟨Z1533,Z5049,Z1533,Z1533⟩,⟨Z2634,Z5687,Z2634,Z2634⟩,⟨Z3647,(R Z6743 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z660,Z4688,(R (R Z7760 u47 47) u108 108),Z660⟩,⟨(R u4 Z1836 4),(R Z5177 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),Z5954,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3861,Z6902,Z3861,Z3861⟩⟩,⟨⟨Z899,(R Z4790 u78 78),Z899,Z899⟩,⟨Z2027,(R (R Z5311 u60 60) u87 87),Z2027,Z2027⟩,⟨(R u57 Z3013 57),(R Z6218 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4056 u87 87),Z7097,(R Z4056 u87 87),(R Z4056 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4250 u87 87),(R Z7323 u95 95),(R u65 Z202 65)⟩,⟨Z1346,Z4943,Z1346,Z1346⟩,⟨Z2437,(R Z5501 u91 91),Z2437,Z2437⟩,⟨Z3456,(R Z6557 u47 47),Z3456,Z3456⟩⟩,⟨⟨Z518,Z4472,Z7499,Z518⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5074 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u120 Z2697 120),Z5723,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3692,(R Z6774 u108 108),Z3692,Z3692⟩⟩,⟨⟨Z716,(R Z4726 u60 60),(R Z7818 u108 108),Z716⟩,⟨(R u117 Z1907 117),(R Z5203 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u88 Z2901 88) 120),(R Z6013 u46 46),(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,⟨Z3886,(R Z6937 u95 95),Z3886,Z3886⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4815 u78 78),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2083,(R Z5337 u60 60),Z2083,Z2083⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6284 u47 47),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,⟨Z4120,(R Z7139 u95 95),Z4120,Z4120⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4128 u86 86),Z7145,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4823 u60 60) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5358,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3158,Z6310,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R Z7353 u95 95),(R u65 Z213 65)⟩,⟨Z1358,Z4951,Z1358,Z1358⟩,⟨(R Z2448 u109 109),Z5521,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3472,(R Z6578 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R Z540 u91 91),Z4494,(R (R Z7535 u46 46) u95 95),(R Z540 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5082 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2709 120),Z5737,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3722,Z6780,Z3722,Z3722⟩⟩,⟨⟨Z733,(R (R Z4733 u78 78) u86 86),(R (R (R Z7843 u46 46) u47 47) u108 108),Z733⟩,⟨Z1931,(R (R Z5210 u87 87) u91 91),Z1931,Z1931⟩,⟨(R u57 Z2917 57),Z6033,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z3914 u91 91),(R Z6950 u95 95),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4166 u86 86),(R Z7193 u95 95),(R u65 Z32 65)⟩,⟨(R Z1099 u24 24),(R Z4858 u78 78),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5401,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u64 Z3267 64),Z6362,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z301,Z4309,(R (R Z7389 u47 47) u108 108),Z301⟩,⟨Z1461,Z4993,Z1461,Z1461⟩,⟨(R Z2502 u108 108),Z5554,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3543,(R Z6642 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z574 68),Z4548,(R Z7603 u95 95),(R u68 Z574 68)⟩,⟨Z1761,(R Z5108 u86 86),Z1761,Z1761⟩,⟨(R u117 Z2740 117),(R Z5808 u60 60),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3778,(R Z6813 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z759,(R (R (R Z4753 u78 78) u86 86) u91 91),Z759,Z759⟩,⟨Z1966,(R Z5233 u87 87),Z1966,Z1966⟩,⟨(R u121 Z2937 121),Z6110,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z3993 u78 78),Z7043,(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4193 u87 87) u91 91),Z7238,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1271 121),(R Z4896 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u108 108),(R (R Z5428 u60 60) u91 91),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3352,(R Z6430 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R Z4352 u91 91),(R Z7440 u46 46),(R u1 Z389 1)⟩,⟨Z1506,Z5028,Z1506,Z1506⟩,⟨Z2582,(R Z5585 u60 60),Z2582,Z2582⟩,⟨Z3594,Z6718,Z3594,Z3594⟩⟩,⟨⟨(R Z646 u78 78),Z4654,(R (R Z7736 u95 95) u108 108),(R Z646 u78 78)⟩,⟨Z1815,(R Z5146 u86 86),Z1815,Z1815⟩,⟨(R u53 Z2761 53),(R Z5854 u60 60),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3806,(R Z6869 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4775 u78 78) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2005,(R Z5292 u87 87),Z2005,Z2005⟩,⟨(R u121 Z2976 121),Z6178,(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨(R (R Z4038 u60 60) u78 78),Z7071,(R (R Z4038 u60 60) u78 78),(R (R Z4038 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4230 u87 87),Z7296,(R u68 Z161 68)⟩,⟨Z1319,(R Z4925 u87 87),Z1319,Z1319⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z5478 u60 60) u91 91),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3418,Z6542,Z3418,Z3418⟩⟩,⟨⟨(R Z464 u42 42),Z4400,(R Z7470 u46 46),(R Z464 u42 42)⟩,⟨Z1566,(R (R Z5057 u86 86) u87 87),Z1566,Z1566⟩,⟨Z2660,(R Z5695 u60 60),Z2660,Z2660⟩,⟨Z3674,Z6754,Z3674,Z3674⟩⟩,⟨⟨(R Z675 u46 46),(R Z4700 u60 60),(R (R Z7782 u95 95) u108 108),(R Z675 u46 46)⟩,⟨(R u68 Z1854 68),(R Z5185 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5974,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3875,Z6910,Z3875,Z3875⟩⟩,⟨⟨(R (R Z916 u84 84) u86 86),(R Z4797 u78 78),(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R Z2055 u56 56),(R Z5318 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3028 121),Z6253,(R u121 Z3028 121),(R u121 Z3028 121)⟩,⟨Z4080,Z7118,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4133 u86 86),(R (R Z7163 u46 46) u108 108),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4840 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2167 106),Z5364,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3206 u128 128),Z6318,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z225,Z4278,(R Z7359 u47 47),Z225⟩,⟨Z1367,(R Z4959 u91 91),Z1367,Z1367⟩,⟨Z2452,Z5527,Z2452,Z2452⟩,⟨Z3498,(R (R Z6590 u47 47) u95 95),Z3498,Z3498⟩⟩,⟨⟨(R Z545 u91 91),Z4505,Z7578,(R Z545 u91 91)⟩,⟨Z1712,(R Z5087 u86 86),Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z5745,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,Z6786,Z3729,Z3729⟩⟩,⟨⟨Z740,(R Z4737 u78 78),Z740,Z740⟩,⟨(R Z1948 u46 46),(R (R Z5216 u87 87) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2922 57),Z6042,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3966,(R Z6966 u108 108),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4172 u86 86),(R Z7198 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1140,(R Z4874 u78 78),Z1140,Z1140⟩,⟨Z2204,(R Z5409 u60 60),Z2204,Z2204⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),Z6378,(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z307,(R Z4321 u91 91),(R Z7406 u108 108),Z307⟩,⟨(R Z1472 u61 61),Z5000,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5566,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3570,(R Z6662 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z586 68),Z4598,(R (R Z7627 u46 46) u47 47),(R u68 Z586 68)⟩,⟨Z1788,(R Z5113 u86 86),Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z5815 u60 60),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3784,(R Z6835 u46 46),Z3784,Z3784⟩⟩,⟨⟨Z773,(R (R Z4759 u78 78) u86 86),Z773,Z773⟩,⟨Z1971,(R (R Z5255 u60 60) u87 87),Z1971,Z1971⟩,⟨(R u121 Z2941 121),Z6126,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4005 u78 78),(R Z7049 u46 46),(R Z4005 u78 78),(R Z4005 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4198 u87 87),(R Z7248 u95 95),(R u4 Z148 4)⟩,⟨Z1288,(R Z4903 u78 78),Z1288,Z1288⟩,⟨(R Z2240 u108 108),(R Z5445 u91 91),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3359,Z6494,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R Z4361 u91 91),(R Z7448 u108 108),(R u65 Z418 65)⟩,⟨Z1510,Z5040,Z1510,Z1510⟩,⟨Z2601,Z5661,Z2601,Z2601⟩,⟨Z3620,Z6733,Z3620,Z3620⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4673,(R Z7743 u108 108),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1822 4),(R Z5160 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5861 u60 60),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3830,Z6884,Z3830,Z3830⟩⟩,⟨⟨Z859,(R (R (R Z4781 u60 60) u78 78) u87 87),Z859,Z859⟩,⟨Z2014,(R Z5297 u87 87),Z2014,Z2014⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6194,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R Z4044 u78 78),(R Z7077 u108 108),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4241 u60 60) u87 87),(R Z7302 u108 108),(R u68 Z172 68)⟩,⟨Z1331,(R Z4932 u87 87),Z1331,Z1331⟩,⟨(R u106 Z2391 106),(R (R Z5491 u60 60) u91 91),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3425,Z6548,Z3425,Z3425⟩⟩,⟨⟨(R u106 Z482 106),(R Z4412 u60 60),(R (R Z7479 u46 46) u108 108),(R u106 Z482 106)⟩,⟨Z1570,(R (R Z5064 u86 86) u87 87),Z1570,Z1570⟩,⟨Z2666,(R Z5705 u60 60),Z2666,Z2666⟩,⟨Z3680,Z6764,Z3680,Z3680⟩⟩,⟨⟨Z705,Z4705,(R (R (R Z7791 u46 46) u47 47) u95 95),Z705⟩,⟨(R Z1865 u108 108),(R Z5192 u86 86),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2844 117),Z5990,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3879,Z6917,Z3879,Z3879⟩⟩,⟨⟨Z926,(R (R Z4802 u78 78) u91 91),Z926,Z926⟩,⟨Z2061,(R Z5325 u91 91),Z2061,Z2061⟩,⟨(R Z3050 u91 91),Z6262,(R Z3050 u91 91),(R Z3050 u91 91)⟩,⟨Z4100,(R Z7124 u46 46),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4141 u86 86),(R Z7179 u95 95),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z4846 u60 60) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2180 106),Z5384,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3211,(R Z6334 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z250,Z4292,(R (R Z7365 u95 95) u108 108),Z250⟩,⟨(R (R Z1419 u32 32) u60 60),Z4967,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2472,Z5533,Z2472,Z2472⟩,⟨Z3527,Z6606,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z554 4),Z4510,(R Z7588 u95 95),(R u4 Z554 4)⟩,⟨Z1739,(R (R Z5095 u86 86) u91 91),Z1739,Z1739⟩,⟨(R u53 Z2729 53),Z5752,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,(R Z6790 u47 47),Z3735,Z3735⟩⟩,⟨⟨Z749,(R Z4744 u78 78),Z749,Z749⟩,⟨Z1952,(R (R Z5221 u87 87) u91 91),Z1952,Z1952⟩,⟨(R (R u57 Z2929 57) u61 61),Z6064,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,⟨(R (R Z3978 u78 78) u86 86),(R Z6997 u46 46),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4181 u86 86),Z7205,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1153 u24 24),(R (R Z4886 u60 60) u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2215 u47 47),(R Z5416 u60 60),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3325,Z6409,Z3325,Z3325⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R Z4328 u91 91),Z7415,(R (R Z332 u72 72) u87 87)⟩,⟨Z1481,Z5006,Z1481,Z1481⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5571,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3581,(R (R Z6680 u47 47) u108 108),Z3581,Z3581⟩⟩,⟨⟨Z600,(R Z4612 u60 60),(R Z7699 u95 95),Z600⟩,⟨Z1793,(R Z5131 u86 86),Z1793,Z1793⟩,⟨(R u117 Z2749 117),Z5841,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3791,(R Z6844 u46 46),Z3791,Z3791⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4765 u60 60) u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1976,(R Z5261 u87 87),Z1976,Z1976⟩,⟨(R u121 Z2945 121),(R Z6136 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4024 u78 78),Z7058,(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4208 u87 87),(R (R Z7260 u95 95) u108 108),(R u4 Z152 4)⟩,⟨Z1302,(R Z4914 u86 86),Z1302,Z1302⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z5452 u91 91),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3380,Z6510,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),(R Z4368 u91 91),(R Z7455 u95 95),(R u65 Z427 65)⟩,⟨Z1520,Z5045,Z1520,Z1520⟩,⟨Z2609,(R Z5677 u60 60),Z2609,Z2609⟩,⟨Z3642,Z6738,Z3642,Z3642⟩⟩,⟨⟨Z655,(R Z4682 u60 60),(R Z7755 u46 46),Z655⟩,⟨(R u4 Z1831 4),(R Z5172 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),Z5868,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3839,Z6895,Z3839,Z3839⟩⟩,⟨⟨Z882,(R Z4785 u78 78),Z882,Z882⟩,⟨Z2024,(R (R Z5304 u60 60) u87 87),Z2024,Z2024⟩,⟨(R u57 Z3010 57),Z6206,(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4052 u86 86),Z7082,(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4246 u87 87),Z7307,(R u1 Z180 1)⟩,⟨Z1338,(R Z4937 u91 91),Z1338,Z1338⟩,⟨Z2434,(R Z5497 u91 91),Z2434,Z2434⟩,⟨Z3451,(R Z6553 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z514,Z4418,Z7491,Z514⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5071 u86 86) u87 87),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2692 u56 56) u60 60),Z5719,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3686,Z6769,Z3686,Z3686⟩⟩,⟨⟨Z710,(R Z4722 u60 60),Z7806,Z710⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5199 u87 87),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6002,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,⟨Z3883,(R Z6929 u47 47),Z3883,Z3883⟩⟩,⟨⟨Z941,(R (R Z4811 u78 78) u91 91),Z941,Z941⟩,⟨(R u120 Z2070 120),Z5333,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3100 u128 128),(R Z6278 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨Z4113,(R Z7133 u46 46),Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4153 u86 86),(R Z7185 u47 47),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4852 u78 78),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5389,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6342,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z281,(R Z4302 u60 60),(R Z7373 u46 46),Z281⟩,⟨(R u96 Z1439 96),(R Z4976 u60 60),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2484,Z5540,Z2484,Z2484⟩,⟨Z3534,Z6622,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z561 4),Z4536,(R Z7599 u95 95),(R u4 Z561 4)⟩,⟨(R u106 Z1749 106),(R (R Z5101 u86 86) u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5801,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3741,(R Z6797 u95 95),Z3741,Z3741⟩⟩,⟨⟨(R Z755 u95 95),(R Z4749 u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1959,(R Z5228 u87 87),Z1959,Z1959⟩,⟨(R u121 Z2933 121),(R Z6082 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z3987 u78 78),Z7038,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4186 u86 86),Z7220,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z4891 u60 60) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z5422 u91 91),Z2232,Z2232⟩,⟨Z3337,(R Z6416 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z345 4),(R Z4344 u91 91),Z7421,(R u4 Z345 4)⟩,⟨Z1498,Z5022,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5578 u60 60),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,(R Z6694 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u45 Z609 45),Z4620,(R Z7728 u46 46),(R u45 Z609 45)⟩,⟨Z1802,(R Z5136 u86 86),Z1802,Z1802⟩,⟨Z2753,Z5846,Z2753,Z2753⟩,⟨Z3799,(R (R Z6852 u46 46) u95 95),Z3799,Z3799⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z2001 u47 47),(R Z5278 u87 87),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2955 57),Z6170,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4029 u78 78),(R Z7064 u46 46),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4218 u87 87),(R Z7275 u47 47),(R u4 Z156 4)⟩,⟨Z1310,(R Z4920 u86 86),Z1310,Z1310⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z5462 u91 91),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3390,(R Z6536 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z436,Z4385,(R Z7459 u95 95),Z436⟩,⟨(R u96 Z1539 96),Z5050,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2635,(R Z5690 u60 60),Z2635,Z2635⟩,⟨Z3649,(R Z6744 u46 46),Z3649,Z3649⟩⟩,⟨⟨Z663,Z4689,(R (R Z7763 u46 46) u47 47),Z663⟩,⟨(R u4 Z1837 4),(R (R Z5180 u60 60) u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),Z5958,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3866,Z6904,Z3866,Z3866⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4792 u78 78),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2028,(R Z5312 u87 87),Z2028,Z2028⟩,⟨(R u57 Z3014 57),(R Z6222 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R Z4061 u91 91),(R Z7098 u95 95),(R Z4061 u91 91),(R Z4061 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4252 u87 87),(R Z7327 u108 108),(R u65 Z206 65)⟩,⟨Z1347,Z4945,Z1347,Z1347⟩,⟨Z2444,(R Z5502 u91 91),Z2444,Z2444⟩,⟨Z3458,(R Z6558 u47 47),Z3458,Z3458⟩⟩,⟨⟨Z520,Z4485,(R Z7513 u95 95),Z520⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5076 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u120 Z2698 120),Z5724,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3696,(R Z6775 u46 46),Z3696,Z3696⟩⟩,⟨⟨Z717,(R Z4728 u60 60),(R Z7825 u108 108),Z717⟩,⟨(R u117 Z1909 117),(R (R Z5205 u60 60) u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R Z6014 u46 46),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,⟨Z3887,Z6940,Z3887,Z3887⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z4817 u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5338,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6294,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,⟨(R (R Z4121 u86 86) u87 87),(R (R Z7140 u95 95) u108 108),(R (R Z4121 u86 86) u87 87),(R (R Z4121 u86 86) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4129 u86 86) u91 91),Z7150,(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z4824 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5360 u60 60),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u64 Z3171 64),Z6312,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4260,Z7356,(R u65 Z214 65)⟩,⟨Z1363,(R Z4952 u91 91),Z1363,Z1363⟩,⟨(R Z2449 u109 109),Z5523,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3475,(R (R Z6582 u95 95) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z541,Z4496,(R (R Z7536 u47 47) u95 95),Z541⟩,⟨(R u65 Z1700 65),(R Z5083 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u84 84),Z5741,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3725,Z6782,Z3725,Z3725⟩⟩,⟨⟨Z735,(R (R Z4734 u78 78) u87 87),(R (R Z7844 u46 46) u108 108),Z735⟩,⟨Z1937,(R (R Z5211 u87 87) u91 91),Z1937,Z1937⟩,⟨(R u57 Z2918 57),Z6034,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3930,Z6961,Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4168 u86 86),Z7195,(R u65 Z33 65)⟩,⟨(R Z1100 u24 24),(R Z4869 u78 78),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2189,Z5402,Z2189,Z2189⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),(R Z6366 u95 95),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z302,Z4310,(R (R Z7392 u46 46) u47 47),Z302⟩,⟨(R Z1469 u61 61),Z4995,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5556 u60 60),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3563,Z6646,Z3563,Z3563⟩⟩,⟨⟨(R u68 Z577 68),Z4549,Z7616,(R u68 Z577 68)⟩,⟨Z1765,(R Z5109 u86 86),Z1765,Z1765⟩,⟨(R u117 Z2741 117),Z5809,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3780,(R Z6814 u46 46),Z3780,Z3780⟩⟩,⟨⟨Z760,(R (R Z4754 u78 78) u86 86),Z760,Z760⟩,⟨Z1968,(R Z5234 u87 87),Z1968,Z1968⟩,⟨(R u121 Z2938 121),Z6114,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3994 u78 78),(R Z7044 u95 95),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4194 u87 87) u91 91),(R Z7239 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1279 121),(R Z4897 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u108 108),(R Z5429 u91 91),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3353,(R Z6434 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4357 u60 60) u91 91),Z7442,(R u1 Z392 1)⟩,⟨Z1507,Z5036,Z1507,Z1507⟩,⟨Z2583,Z5586,Z2583,Z2583⟩,⟨Z3595,Z6725,Z3595,Z3595⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4662 u60 60),(R (R Z7737 u46 46) u95 95),(R (R Z647 u78 78) u109 109)⟩,⟨Z1816,(R Z5147 u86 86),Z1816,Z1816⟩,⟨(R u53 Z2762 53),Z5855,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3808,(R Z6870 u46 46),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4777 u78 78) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2008,(R Z5293 u87 87),Z2008,Z2008⟩,⟨(R u121 Z2977 121),Z6182,(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R (R Z4040 u60 60) u78 78),Z7072,(R (R Z4040 u60 60) u78 78),(R (R Z4040 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4232 u87 87),Z7297,(R u68 Z163 68)⟩,⟨Z1320,(R Z4928 u87 87),Z1320,Z1320⟩,⟨(R u106 Z2385 106),(R Z5479 u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3420,Z6544,Z3420,Z3420⟩⟩,⟨⟨(R Z466 u42 42),Z4402,(R Z7474 u108 108),(R Z466 u42 42)⟩,⟨Z1567,(R (R (R Z5058 u86 86) u87 87) u91 91),Z1567,Z1567⟩,⟨Z2661,Z5697,Z2661,Z2661⟩,⟨Z3675,(R Z6755 u95 95),Z3675,Z3675⟩⟩,⟨⟨(R Z676 u46 46),Z4701,(R (R Z7783 u46 46) u95 95),(R Z676 u46 46)⟩,⟨(R u68 Z1857 68),(R Z5186 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5978,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3876,(R Z6912 u108 108),Z3876,Z3876⟩⟩,⟨⟨Z917,(R Z4798 u78 78),Z917,Z917⟩,⟨(R Z2056 u56 56),(R Z5320 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3036 121),Z6254,(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨Z4088,(R Z7119 u95 95),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4134 u86 86),Z7173,(R u65 Z20 65)⟩,⟨Z1023,(R Z4842 u78 78),Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R Z5370 u60 60),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3207 u128 128),Z6322,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z242,Z4285,(R Z7362 u95 95),Z242⟩,⟨Z1394,(R (R Z4963 u60 60) u91 91),Z1394,Z1394⟩,⟨(R Z2453 u109 109),(R Z5529 u60 60),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3500,(R (R Z6592 u47 47) u95 95),Z3500,Z3500⟩⟩,⟨⟨Z546,Z4506,(R Z7579 u95 95),Z546⟩,⟨(R Z1734 u42 42),(R (R Z5088 u86 86) u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),Z5746,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3730,Z6787,Z3730,Z3730⟩⟩,⟨⟨Z742,(R Z4739 u78 78),Z742,Z742⟩,⟨(R Z1949 u46 46),(R (R Z5217 u87 87) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2926 57),Z6044,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3970,Z6982,Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4177 u60 60) u86 86),(R Z7199 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R Z4875 u78 78),Z1146,Z1146⟩,⟨(R Z2210 u47 47),Z5410,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R Z6382 u108 108),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z4322 u91 91),Z7412,(R (R Z328 u72 72) u87 87)⟩,⟨(R Z1473 u61 61),Z5001,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5567,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,(R Z6664 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z589 68),Z4604,(R Z7688 u95 95),(R u68 Z589 68)⟩,⟨Z1789,(R Z5114 u86 86),Z1789,Z1789⟩,⟨(R u117 Z2745 117),Z5816,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3786,(R Z6839 u95 95),Z3786,Z3786⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4761 u78 78) u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1973,(R Z5256 u87 87),Z1973,Z1973⟩,⟨(R u121 Z2942 121),Z6129,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4008 u78 78),Z7053,(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4200 u87 87),(R Z7253 u46 46),(R u4 Z149 4)⟩,⟨Z1296,(R Z4905 u86 86),Z1296,Z1296⟩,⟨Z2241,(R Z5447 u91 91),Z2241,Z2241⟩,⟨Z3372,Z6496,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R Z4362 u91 91),(R Z7449 u46 46),(R u65 Z421 65)⟩,⟨Z1517,Z5041,Z1517,Z1517⟩,⟨Z2602,Z5662,Z2602,Z2602⟩,⟨Z3632,Z6734,Z3632,Z3632⟩⟩,⟨⟨(R Z651 u109 109),Z4674,(R Z7750 u46 46),(R Z651 u109 109)⟩,⟨(R u4 Z1825 4),(R (R Z5162 u60 60) u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5862,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3833,Z6886,Z3833,Z3833⟩⟩,⟨⟨Z864,(R (R Z4782 u78 78) u87 87),Z864,Z864⟩,⟨Z2016,(R Z5298 u87 87),Z2016,Z2016⟩,⟨(R u121 Z2981 121),Z6196,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R Z4045 u78 78),(R Z7078 u46 46),(R Z4045 u78 78),(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R (R Z4242 u60 60) u87 87),(R Z7303 u46 46),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1335,(R (R Z4934 u60 60) u87 87),Z1335,Z1335⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5492 u91 91),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3427,(R Z6549 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z487 u78 78),Z4413,(R (R Z7480 u47 47) u108 108),(R Z487 u78 78)⟩,⟨Z1571,(R (R Z5066 u86 86) u87 87),Z1571,Z1571⟩,⟨Z2670,(R Z5706 u60 60),Z2670,Z2670⟩,⟨Z3682,Z6765,Z3682,Z3682⟩⟩,⟨⟨Z706,Z4706,Z7797,Z706⟩,⟨Z1871,(R (R Z5193 u87 87) u91 91),Z1871,Z1871⟩,⟨(R u117 Z2846 117),Z5992,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3880,(R Z6923 u95 95),Z3880,Z3880⟩⟩,⟨⟨Z935,(R (R Z4806 u78 78) u91 91),Z935,Z935⟩,⟨(R u120 Z2062 120),(R Z5326 u91 91),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3087,Z6266,Z3087,Z3087⟩,⟨Z4104,(R Z7125 u47 47),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4142 u86 86),Z7182,(R u65 Z25 65)⟩,⟨Z1044,(R Z4847 u78 78),Z1044,Z1044⟩,⟨(R u106 Z2181 106),Z5385,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u64 Z3220 64),(R Z6336 u46 46),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),Z4293,(R (R Z7366 u46 46) u95 95),(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1420 u32 32) u60 60),Z4968,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u64 Z2473 64),Z5535,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3530,(R Z6610 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z555 4),Z4520,(R Z7593 u46 46),(R u4 Z555 4)⟩,⟨(R u106 Z1740 106),(R (R Z5096 u86 86) u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2731 53),Z5797,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,Z6791,Z3737,Z3737⟩⟩,⟨⟨(R Z752 u95 95),(R Z4745 u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1954,(R Z5223 u87 87),Z1954,Z1954⟩,⟨(R u121 Z2930 121),Z6070,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z3982 u78 78) u87 87),(R (R Z7004 u95 95) u108 108),(R (R Z3982 u78 78) u87 87),(R (R Z3982 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4182 u86 86),(R Z7206 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1155,(R Z4887 u78 78),Z1155,Z1155⟩,⟨Z2226,Z5417,Z2226,Z2226⟩,⟨Z3327,Z6410,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z335 4),(R Z4333 u91 91),Z7416,(R u4 Z335 4)⟩,⟨(R Z1495 u95 95),(R Z5009 u60 60),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5572,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3582,(R Z6682 u108 108),Z3582,Z3582⟩⟩,⟨⟨Z602,Z4613,(R (R Z7700 u95 95) u108 108),Z602⟩,⟨Z1796,(R Z5132 u86 86),Z1796,Z1796⟩,⟨(R u117 Z2750 117),Z5842,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3793,(R Z6845 u47 47),Z3793,Z3793⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4766 u78 78) u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1977,(R (R Z5265 u60 60) u87 87),Z1977,Z1977⟩,⟨Z2946,Z6138,Z2946,Z2946⟩,⟨(R Z4025 u78 78),(R Z7059 u95 95),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4209 u87 87),(R (R Z7261 u46 46) u95 95),(R u4 Z153 4)⟩,⟨Z1305,(R Z4915 u86 86),Z1305,Z1305⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z5453 u91 91),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3382,(R Z6514 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),Z4373,(R (R Z7456 u95 95) u108 108),(R u65 Z428 65)⟩,⟨(R u96 Z1527 96),Z5046,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2611,Z5678,Z2611,Z2611⟩,⟨Z3644,(R Z6739 u95 95),Z3644,Z3644⟩⟩,⟨⟨Z657,Z4685,(R Z7756 u47 47),Z657⟩,⟨(R u4 Z1833 4),(R (R Z5175 u60 60) u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z5872 u60 60),Z2806,Z2806⟩,⟨Z3840,(R Z6898 u47 47),Z3840,Z3840⟩⟩,⟨⟨Z885,(R Z4787 u78 78),Z885,Z885⟩,⟨Z2025,(R Z5305 u87 87),Z2025,Z2025⟩,⟨(R u57 Z3011 57),Z6210,(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R Z4053 u87 87),(R Z7086 u95 95),(R Z4053 u87 87),(R Z4053 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4248 u87 87),(R Z7311 u95 95),(R u1 Z186 1)⟩,⟨Z1339,Z4938,Z1339,Z1339⟩,⟨Z2435,(R Z5498 u91 91),Z2435,Z2435⟩,⟨Z3454,(R Z6554 u46 46),Z3454,Z3454⟩⟩,⟨⟨Z515,Z4420,(R Z7492 u95 95),Z515⟩,⟨(R u96 Z1644 96),(R (R Z5072 u86 86) u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u120 Z2693 120),Z5720,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3689,(R Z6770 u95 95),Z3689,Z3689⟩⟩,⟨⟨Z711,(R Z4724 u60 60),(R (R Z7808 u46 46) u108 108),Z711⟩,⟨(R u117 Z1900 117),(R Z5201 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2897 120),Z6006,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨Z3884,Z6933,Z3884,Z3884⟩⟩,⟨⟨Z942,(R (R Z4812 u78 78) u91 91),Z942,Z942⟩,⟨(R u120 Z2073 120),Z5334,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6280 u46 46),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨Z4116,(R Z7134 u47 47),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4154 u86 86),Z7189,(R u65 Z29 65)⟩,⟨Z1093,(R Z4854 u78 78),Z1093,Z1093⟩,⟨(R (R u106 Z2185 106) u108 108),Z5397,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z3260 u95 95) u128 128),Z6350,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z289,(R Z4304 u60 60),(R Z7383 u108 108),Z289⟩,⟨(R (R Z1444 u84 84) u91 91),Z4977,(R (R Z1444 u84 84) u91 91),(R (R Z1444 u84 84) u91 91)⟩,⟨Z2489,Z5541,Z2489,Z2489⟩,⟨Z3538,Z6630,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z563 4),(R Z4541 u60 60),(R (R Z7600 u95 95) u108 108),(R u4 Z563 4)⟩,⟨Z1750,(R Z5103 u86 86),Z1750,Z1750⟩,⟨(R u117 Z2737 117),(R Z5804 u60 60),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,Z6798,Z3756,Z3756⟩⟩,⟨⟨(R Z756 u95 95),(R Z4750 u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1961,(R Z5229 u87 87),Z1961,Z1961⟩,⟨(R u121 Z2934 121),(R Z6086 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3988 u78 78),Z7039,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4188 u86 86),Z7221,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),(R Z4892 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z5424 u91 91),Z2233,Z2233⟩,⟨Z3339,Z6418,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z347 4),(R Z4345 u91 91),(R Z7435 u95 95),(R u4 Z347 4)⟩,⟨(R Z1499 u95 95),Z5024,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2560,Z5579,Z2560,Z2560⟩,⟨Z3589,Z6713,Z3589,Z3589⟩⟩,⟨⟨(R u45 Z615 45),Z4649,(R Z7733 u95 95),(R u45 Z615 45)⟩,⟨Z1808,(R Z5137 u86 86),Z1808,Z1808⟩,⟨(R u53 Z2758 53),(R Z5850 u60 60),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3800,(R (R Z6853 u47 47) u95 95),Z3800,Z3800⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z4770 u78 78) u87 87),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R Z2002 u47 47),(R (R Z5282 u60 60) u87 87),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2973 121),Z6172,(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨(R Z4030 u78 78),(R Z7065 u47 47),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4220 u87 87),(R Z7278 u108 108),(R u4 Z157 4)⟩,⟨Z1312,(R Z4921 u87 87),Z1312,Z1312⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z5463 u91 91),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3412,Z6537,Z3412,Z3412⟩⟩,⟨⟨Z440,Z4388,Z7462,Z440⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5054 u60 60),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2639,Z5691,Z2639,Z2639⟩,⟨Z3651,(R Z6745 u47 47),Z3651,Z3651⟩⟩,⟨⟨Z664,Z4690,(R Z7764 u46 46),Z664⟩,⟨(R u4 Z1838 4),(R Z5181 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),Z5962,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3868,Z6906,Z3868,Z3868⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4793 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2030,(R Z5313 u91 91),Z2030,Z2030⟩,⟨(R u57 Z3015 57),Z6226,(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4064 u91 91),Z7099,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4254 u91 91),(R Z7344 u95 95),(R u65 Z207 65)⟩,⟨Z1349,Z4946,Z1349,Z1349⟩,⟨Z2445,(R (R Z5506 u60 60) u91 91),Z2445,Z2445⟩,⟨Z3469,Z6561,Z3469,Z3469⟩⟩,⟨⟨Z523,Z4489,(R Z7518 u46 46),Z523⟩,⟨(R u1 Z1663 1),(R Z5077 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,Z5732,Z2700,Z2700⟩,⟨Z3718,(R Z6776 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z719,Z4729,(R (R Z7833 u46 46) u108 108),Z719⟩,⟨(R u117 Z1913 117),(R Z5206 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6016 u46 46),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨Z3889,(R Z6941 u108 108),Z3889,Z3889⟩⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z4819 u78 78),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5339,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6298,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨(R (R Z4122 u86 86) u87 87),(R (R Z7141 u46 46) u95 95),(R (R Z4122 u86 86) u87 87),(R (R Z4122 u86 86) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4130 u86 86) u91 91),(R Z7158 u108 108),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z4825 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),Z5361,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z6314 u95 95),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z218 65),Z4265,(R Z7357 u108 108),(R u65 Z218 65)⟩,⟨Z1364,(R Z4954 u91 91),Z1364,Z1364⟩,⟨(R Z2450 u109 109),Z5525,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3489,(R (R Z6586 u46 46) u95 95),Z3489,Z3489⟩⟩,⟨⟨(R Z543 u91 91),(R Z4501 u60 60),(R (R Z7557 u46 46) u108 108),(R Z543 u91 91)⟩,⟨(R u65 Z1703 65),(R (R Z5085 u60 60) u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),Z5742,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,Z6783,Z3726,Z3726⟩⟩,⟨⟨Z736,(R Z4735 u78 78),Z736,Z736⟩,⟨(R Z1945 u46 46),(R (R Z5213 u87 87) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2920 57),Z6036,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3938,(R Z6962 u95 95),Z3938,Z3938⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4169 u86 86),Z7196,(R u65 Z34 65)⟩,⟨Z1101,(R Z4871 u78 78),Z1101,Z1101⟩,⟨Z2193,(R Z5405 u60 60),Z2193,Z2193⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),Z6370,(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z303,(R Z4314 u91 91),Z7398,Z303⟩,⟨(R Z1470 u61 61),Z4997,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2504 u128 128),Z5557,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3566,(R Z6654 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z580 68),Z4552,(R Z7618 u108 108),(R u68 Z580 68)⟩,⟨Z1782,(R Z5110 u86 86),Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z5810,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3782,(R Z6830 u95 95),Z3782,Z3782⟩⟩,⟨⟨Z762,(R (R Z4756 u78 78) u86 86),Z762,Z762⟩,⟨Z1969,(R Z5249 u87 87),Z1969,Z1969⟩,⟨(R u121 Z2939 121),Z6116,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4001 u78 78),Z7047,(R Z4001 u78 78),(R Z4001 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4196 u87 87) u91 91),Z7242,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z4901 u60 60) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u108 108),(R Z5430 u91 91),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3355,Z6442,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4358 u60 60) u91 91),(R Z7444 u95 95),(R u1 Z398 1)⟩,⟨Z1508,Z5037,Z1508,Z1508⟩,⟨Z2585,Z5654,Z2585,Z2585⟩,⟨Z3596,(R Z6728 u47 47),Z3596,Z3596⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4664 u60 60),(R (R Z7738 u47 47) u95 95),(R (R Z648 u78 78) u109 109)⟩,⟨Z1817,(R Z5158 u86 86),Z1817,Z1817⟩,⟨(R u53 Z2763 53),Z5856,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3809,(R (R Z6874 u46 46) u108 108),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4778 u78 78) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2010,(R (R Z5295 u60 60) u87 87),Z2010,Z2010⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6190,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z4041 u78 78),(R Z7073 u95 95),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4233 u87 87),(R Z7298 u95 95),(R u68 Z165 68)⟩,⟨Z1326,(R Z4930 u87 87),Z1326,Z1326⟩,⟨(R u106 Z2386 106),(R Z5480 u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3422,Z6545,Z3422,Z3422⟩⟩,⟨⟨(R u106 Z470 106),Z4404,(R Z7475 u46 46),(R u106 Z470 106)⟩,⟨Z1568,(R (R Z5059 u86 86) u87 87),Z1568,Z1568⟩,⟨Z2662,(R Z5699 u60 60),Z2662,Z2662⟩,⟨Z3677,(R Z6759 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R Z677 u46 46),Z4702,(R (R (R Z7787 u46 46) u95 95) u108 108),(R Z677 u46 46)⟩,⟨(R u68 Z1860 68),(R (R Z5190 u60 60) u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5986,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3877,(R Z6913 u46 46),Z3877,Z3877⟩⟩,⟨⟨Z922,(R (R Z4799 u78 78) u91 91),Z922,Z922⟩,⟨Z2058,(R Z5322 u91 91),Z2058,Z2058⟩,⟨(R u121 Z3037 121),Z6256,(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨Z4096,Z7122,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4135 u86 86),Z7175,(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z4843 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2171 106),Z5371,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3208 u128 128),Z6326,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z248,Z4289,(R Z7363 u95 95),Z248⟩,⟨(R Z1415 u32 32),(R Z4964 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,Z5530,Z2454,Z2454⟩,⟨Z3505,(R Z6594 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z548 4),Z4508,Z7582,(R u4 Z548 4)⟩,⟨(R Z1736 u42 42),(R (R Z5090 u86 86) u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2726 53),(R Z5750 u60 60),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R Z6788 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z744,(R Z4740 u78 78),Z744,Z744⟩,⟨(R Z1950 u46 46),(R (R (R Z5219 u60 60) u87 87) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2927 57),Z6061,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3976 u78 78),(R Z6983 u95 95),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4178 u60 60) u86 86),Z7200,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1149,(R Z4883 u78 78),Z1149,Z1149⟩,⟨(R Z2212 u47 47),Z5411,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3317,Z6394,Z3317,Z3317⟩⟩,⟨⟨(R Z329 u72 72),(R Z4324 u91 91),Z7413,(R Z329 u72 72)⟩,⟨Z1478,Z5003,Z1478,Z1478⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5569 u60 60),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,(R (R Z6674 u46 46) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z595 u108 108),(R Z4609 u60 60),(R Z7693 u46 46),(R Z595 u108 108)⟩,⟨Z1790,(R Z5127 u86 86),Z1790,Z1790⟩,⟨(R u117 Z2747 117),Z5838,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3787,Z6842,Z3787,Z3787⟩⟩,⟨⟨Z780,(R (R Z4762 u78 78) u86 86),Z780,Z780⟩,⟨Z1974,(R Z5257 u87 87),Z1974,Z1974⟩,⟨(R u121 Z2943 121),Z6130,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4016 u78 78),Z7055,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4205 u87 87),(R Z7254 u47 47),(R u4 Z150 4)⟩,⟨Z1299,(R Z4907 u86 86),Z1299,Z1299⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z5449 u91 91),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3373,(R Z6498 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R Z4364 u91 91),(R Z7450 u47 47),(R u65 Z422 65)⟩,⟨Z1518,Z5042,Z1518,Z1518⟩,⟨Z2607,Z5673,Z2607,Z2607⟩,⟨Z3633,Z6735,Z3633,Z3633⟩⟩,⟨⟨Z653,Z4676,(R Z7751 u47 47),Z653⟩,⟨(R u4 Z1827 4),(R Z5163 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),(R Z5866 u60 60),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3835,Z6890,Z3835,Z3835⟩⟩,⟨⟨Z873,(R (R Z4783 u78 78) u87 87),Z873,Z873⟩,⟨Z2021,(R Z5301 u87 87),Z2021,Z2021⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6198 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R Z4046 u78 78),(R Z7079 u47 47),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4244 u60 60) u87 87),(R Z7304 u47 47),Z175⟩,⟨Z1336,(R Z4935 u87 87),Z1336,Z1336⟩,⟨Z2432,(R Z5493 u91 91),Z2432,Z2432⟩,⟨Z3428,(R Z6550 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z493,Z4414,(R (R Z7483 u46 46) u47 47),Z493⟩,⟨Z1572,(R (R Z5067 u86 86) u87 87),Z1572,Z1572⟩,⟨(R Z2690 u60 60),Z5707,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3683,Z6766,Z3683,Z3683⟩⟩,⟨⟨Z707,Z4708,(R Z7798 u108 108),Z707⟩,⟨(R u53 Z1874 53),(R Z5194 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2891 120),(R Z5994 u95 95),(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3881,(R Z6927 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z938,(R (R Z4807 u78 78) u91 91),Z938,Z938⟩,⟨(R u120 Z2064 120),Z5328,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3093,Z6270,Z3093,Z3093⟩,⟨(R Z4109 u60 60),(R Z7128 u95 95),(R Z4109 u60 60),(R Z4109 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4144 u86 86),(R Z7183 u108 108),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z4848 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2182 106),(R Z5387 u60 60),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6338 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z4294,(R (R Z7367 u47 47) u95 95),(R (R Z277 u72 72) u86 86)⟩,⟨(R u96 Z1432 96),Z4972,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u64 Z2474 64),Z5537,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3531,(R Z6614 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z557 4),Z4529,Z7595,(R u4 Z557 4)⟩,⟨(R u106 Z1743 106),(R (R (R Z5099 u60 60) u86 86) u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),(R Z5799 u60 60),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,Z6793,Z3738,Z3738⟩⟩,⟨⟨Z753,(R Z4746 u78 78),Z753,Z753⟩,⟨Z1955,(R Z5224 u87 87),Z1955,Z1955⟩,⟨(R u121 Z2931 121),Z6074,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R (R Z3984 u78 78) u87 87),(R (R Z7005 u46 46) u95 95),(R (R Z3984 u78 78) u87 87),(R (R Z3984 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4184 u86 86),Z7217,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z4888 u78 78),Z1235,Z1235⟩,⟨Z2228,(R Z5419 u91 91),Z2228,Z2228⟩,⟨Z3331,Z6412,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z339 4),(R Z4336 u91 91),(R Z7418 u108 108),(R u4 Z339 4)⟩,⟨(R Z1496 u95 95),Z5010,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5574 u60 60),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3583,(R (R Z6689 u46 46) u47 47),Z3583,Z3583⟩⟩,⟨⟨(R u45 Z603 45),Z4614,(R (R Z7701 u46 46) u95 95),(R u45 Z603 45)⟩,⟨Z1797,(R Z5133 u86 86),Z1797,Z1797⟩,⟨(R u117 Z2751 117),(R Z5844 u60 60),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3795,(R Z6850 u95 95),Z3795,Z3795⟩⟩,⟨⟨Z791,(R (R Z4767 u78 78) u86 86),Z791,Z791⟩,⟨Z1984,(R Z5266 u87 87),Z1984,Z1984⟩,⟨(R u57 Z2951 57),Z6146,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4026 u78 78),Z7062,(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4212 u87 87),(R (R Z7262 u47 47) u95 95),(R u4 Z154 4)⟩,⟨Z1308,(R (R Z4918 u60 60) u86 86),Z1308,Z1308⟩,⟨(R Z2267 u60 60),(R Z5455 u91 91),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3384,(R Z6518 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),Z4374,(R (R Z7457 u46 46) u95 95),(R u65 Z430 65)⟩,⟨(R u96 Z1530 96),(R Z5048 u60 60),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2623,Z5679,Z2623,Z2623⟩,⟨Z3645,Z6742,Z3645,Z3645⟩⟩,⟨⟨Z658,Z4686,(R (R Z7759 u46 46) u108 108),Z658⟩,⟨(R u4 Z1834 4),(R Z5176 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),Z5914,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3854,Z6901,Z3854,Z3854⟩⟩,⟨⟨Z888,(R Z4788 u78 78),Z888,Z888⟩,⟨Z2026,(R (R Z5310 u60 60) u87 87),Z2026,Z2026⟩,⟨(R u57 Z3012 57),(R Z6214 u108 108),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R Z4054 u87 87),Z7096,(R Z4054 u87 87),(R Z4054 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4249 u87 87),Z7322,(R u1 Z187 1)⟩,⟨Z1340,Z4940,Z1340,Z1340⟩,⟨Z2436,(R (R Z5500 u60 60) u91 91),Z2436,Z2436⟩,⟨Z3455,(R Z6556 u46 46),Z3455,Z3455⟩⟩,⟨⟨Z517,Z4469,(R Z7498 u47 47),Z517⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5073 u86 86) u91 91),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2694,(R Z5722 u60 60),Z2694,Z2694⟩,⟨Z3691,Z6773,Z3691,Z3691⟩⟩,⟨⟨Z713,(R Z4725 u60 60),(R Z7810 u108 108),Z713⟩,⟨(R u117 Z1903 117),(R Z5202 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u88 Z2898 88) 120),(R Z6010 u108 108),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,⟨Z3885,Z6936,Z3885,Z3885⟩⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z4814 u78 78),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R Z2078 u72 72),Z5335,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R Z3102 u108 108),(R Z6282 u47 47),(R Z3102 u108 108),(R Z3102 u108 108)⟩,⟨Z4118,(R Z7138 u95 95),Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4161 u86 86),Z7191,(R u65 Z30 65)⟩,⟨(R Z1097 u24 24),(R (R Z4856 u60 60) u78 78),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5398,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6358,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z291,Z4305,(R Z7384 u46 46),Z291⟩,⟨Z1447,Z4978,Z1447,Z1447⟩,⟨Z2495,Z5552,Z2495,Z2495⟩,⟨Z3539,(R Z6634 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z564 4),(R Z4544 u60 60),(R (R Z7601 u46 46) u95 95),(R u4 Z564 4)⟩,⟨(R u106 Z1752 106),(R Z5104 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2738 117),Z5805,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3763,(R Z6801 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z757 u95 95),(R (R (R Z4751 u78 78) u86 86) u87 87),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1963,(R Z5230 u87 87),Z1963,Z1963⟩,⟨(R u121 Z2935 121),(R Z6092 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z3989 u78 78) u91 91),Z7040,(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4189 u87 87),(R Z7223 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1268 121),(R Z4893 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,(R Z5425 u91 91),Z2234,Z2234⟩,⟨Z3341,Z6422,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z352 4),(R Z4346 u91 91),Z7438,(R u4 Z352 4)⟩,⟨Z1500,(R Z5026 u60 60),Z1500,Z1500⟩,⟨Z2576,Z5580,Z2576,Z2576⟩,⟨Z3591,Z6716,Z3591,Z3591⟩⟩,⟨⟨Z637,Z4650,(R Z7734 u95 95),Z637⟩,⟨Z1813,(R Z5139 u86 86),Z1813,Z1813⟩,⟨(R u53 Z2759 53),(R Z5851 u60 60),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3801,(R Z6854 u95 95),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4772 u78 78) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2003 u47 47),(R Z5283 u87 87),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2974 121),Z6174,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R Z4032 u78 78),Z7066,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4226 u87 87),(R (R Z7283 u46 46) u108 108),(R u4 Z158 4)⟩,⟨Z1313,(R (R Z4922 u87 87) u91 91),Z1313,Z1313⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z5474 u91 91),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3413,Z6538,Z3413,Z3413⟩⟩,⟨⟨Z461,Z4393,Z7468,Z461⟩,⟨Z1564,(R Z5055 u60 60),Z1564,Z1564⟩,⟨Z2647,Z5692,Z2647,Z2647⟩,⟨Z3671,Z6746,Z3671,Z3671⟩⟩,⟨⟨Z666,Z4692,(R (R Z7778 u46 46) u95 95),Z666⟩,⟨(R u68 Z1848 68),(R Z5182 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),Z5966,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3873,Z6907,Z3873,Z3873⟩⟩,⟨⟨(R Z914 u84 84),(R Z4794 u78 78),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2032,(R Z5315 u91 91),Z2032,Z2032⟩,⟨(R u121 Z3026 121),Z6234,(R u121 Z3026 121),(R u121 Z3026 121)⟩,⟨Z4068,(R Z7103 u46 46),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4256 u91 91),(R Z7348 u108 108),(R u65 Z208 65)⟩,⟨Z1352,(R Z4949 u60 60),Z1352,Z1352⟩,⟨Z2446,(R (R Z5507 u60 60) u91 91),Z2446,Z2446⟩,⟨Z3470,Z6562,Z3470,Z3470⟩⟩,⟨⟨Z526,Z4490,(R Z7522 u95 95),Z526⟩,⟨(R u65 Z1689 65),(R Z5079 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2703 120),(R Z5735 u60 60),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3719,Z6777,Z3719,Z3719⟩⟩,⟨⟨Z722,Z4730,(R (R Z7834 u47 47) u108 108),Z722⟩,⟨(R Z1919 u109 109),(R Z5207 u87 87),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2914 57),(R Z6018 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3892,(R Z6942 u46 46),Z3892,Z3892⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4820 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5352,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6306,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,⟨(R Z4125 u86 86),(R (R Z7142 u47 47) u95 95),(R Z4125 u86 86),(R Z4125 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31915 ok31915)
