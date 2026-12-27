import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 1022425976594284558) (lf 155653)) (node (lf 12013838499) (lf 1144030862511161428) (lf 7674539171474529533974) (lf 12013838499)) (node (lf 14161584323) (lf 9371954890327439704108) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 8265096210403906191418) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3277145) (lf 1044959919126413348) (lf 10403045515)) (node (lf 12550758539) (lf 8412490003615593103390) (lf 6936768493214165762080) (lf 12550758539)) (node (lf 13758980235) (lf 963865983809404974) (lf 13758980235) (lf 13758980235)) (node (lf 1007659) (lf 963882477960216652) (lf 1007659) (lf 1007659))) (node (node (lf 10403111059) (lf 9060614149) (lf 1153002877862707212) (lf 10403111059)) (node (lf 7583703057) (lf 927828390697353246) (lf 7969930285327948841008) (lf 7583703057)) (node (lf 5839151171) (lf 1144027563506122804) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 8486466160781729382484) (lf 679987) (lf 679987))) (node (node (lf 221205) (lf 9060433972) (lf 1153009475066789902) (lf 221205)) (node (lf 4094124077) (lf 918828887084269612) (lf 4094124077) (lf 4094124077)) (node (lf 123709622493337) (lf 1008922871206674486) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224653501) (lf 125352379449434) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1022424877485293588) (lf 1335443)) (node (lf 1026915284316102788) (lf 7516930055) (lf 972878684648833046) (lf 1026915284316102788)) (node (lf 7822338331541218279556) (lf 837765192095268910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003056068993060733092) (lf 1035930175722438714) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891447050372) (lf 3408231) (lf 140754334122032) (lf 918828891447050372)) (node (lf 103915728511117) (lf 9297942726354516951070) (lf 8560136014899087638560) (lf 103915728511117)) (node (lf 936861435992506508) (lf 9298167915131978907694) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023323630321834) (lf 8486529206778466173004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 47832447049751) (lf 1008893186875850782) (lf 8560009903114404757516) (lf 47832447049751)) (node (lf 12550824099) (lf 963857187716382750) (lf 140750240546878) (lf 12550824099)) (node (lf 5973385285) (lf 7516930100) (lf 5973385285) (lf 5973385285)) (node (lf 1728691) (lf 9298167936022699835476) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454295) (lf 8926396470) (lf 7969669061156398088212) (lf 18144022454295)) (node (lf 16912982202) (lf 1026915279751790636) (lf 16912982202) (lf 16912982202)) (node (lf 745549) (lf 125351037190198) (lf 745549) (lf 745549)) (node (lf 17249067199) (lf 9298185957018279116896) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 319495) (lf 3375425) (lf 140752723296278) (lf 319495)) (node (lf 2751782949) (lf 1135030260460388448) (lf 7674566195271317061658) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1144009971319881774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1035930176393625658) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 1022424880169648188) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 86867458834462) (lf 8560081973902582349860) (lf 34637904994319)) (node (lf 14027448463) (lf 123151745204276) (lf 14027448463) (lf 14027448463)) (node (lf 16980484269) (lf 954876378753957966) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893333) (lf 94566925893676) (lf 1044936278015803404) (lf 10268893333)) (node (lf 12416516248) (lf 9298167906335885885470) (lf 8560226103384309628990) (lf 12416516248)) (node (lf 1098995421161226388) (lf 139646433361972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 9372081013107238862932) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 927853682484691020) (lf 8560009907512451268628) (lf 10805829787)) (node (lf 34638576148511) (lf 8265060173910305767468) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114603727) (lf 1144039658134208566) (lf 17114603727) (lf 17114603727)) (node (lf 3293443) (lf 1135032458745413732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253509) (lf 3440975) (lf 124806919094304) (lf 1253509)) (node (lf 1400875) (lf 1135033558995271782) (lf 7674701303260138422298) (lf 1400875)) (node (lf 14027399367) (lf 918829989012013102) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 927853681478058060) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456911) (lf 3391869) (lf 140752723771472) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 837756399626174494) (lf 1153025969352065062) (lf 7010555477762724118670)) (node (lf 101553901350691461298487312) (lf 1144016568389681204) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114718415) (lf 8486511193479468286030) (lf 17114718415) (lf 17114718415))) (node (node (lf 6107389979) (lf 927837189676056622) (lf 6493929531958414721038) (lf 6107389979)) (node (lf 103916399648939) (lf 783720896652492844) (lf 103916399648939) (lf 103916399648939)) (node (lf 14430036119) (lf 963882476215304246) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164312) (lf 9371972927815693402198) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214846489) (lf 1008919575154917454) (lf 140749837598740) (lf 2214846489)) (node (lf 139650795946142) (lf 9371900847131911159852) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332287299617) (lf 918836586081779770) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 1022405085738827788) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 140752723230734) (lf 286739)) (node (lf 1351717) (lf 117655261069317) (lf 6493974572352735019030) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9298185928430976794668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 9298113878533520130106) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3440987) (lf 1022431475763118118) (lf 13624369291)) (node (lf 33538124849165) (lf 9371720695450234617886) (lf 1153018272367902752) (lf 33538124849165)) (node (lf 1679437) (lf 9298122879135705120814) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1008918473160212556) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 86870478733342) (lf 5903651734897633214476) (lf 14161240211)) (node (lf 797232803100295312) (lf 927828392710619166) (lf 1153049059767681072) (lf 797232803100295312)) (node (lf 14430150867) (lf 1026937269984591924) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 9371909876321398472788) (lf 2007267) (lf 2007267))) (node (node (lf 2214764557) (lf 8926462004) (lf 7010555459613533536270) (lf 2214764557)) (node (lf 499765) (lf 1026915279751774252) (lf 499765) (lf 499765)) (node (lf 977398781112287384) (lf 116556286296118) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153060609606910140) (lf 126451891093594) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1044959918052671508) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 138547391594586) (lf 7674701301061115166742) (lf 88858040197222780681601030)) (node (lf 8412670172896167501956) (lf 1008901980485484590) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798918) (lf 1144016568389943354) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43432789811215) (lf 3342697) (lf 124807321944126) (lf 43432789811215)) (node (lf 130304812884133) (lf 927828389891833886) (lf 8560145022098342395936) (lf 130304812884133)) (node (lf 1062963875027648652) (lf 9298185929530488422446) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194637) (lf 1035940071998275660) (lf 7584194637) (lf 7584194637))) (node (node (lf 711652314142883974) (lf 86868935032837) (lf 7674584201973245181964) (lf 711652314142883974)) (node (lf 64324987297813) (lf 963857189729648670) (lf 140750643200068) (lf 64324987297813)) (node (lf 102762974708232082422267924) (lf 123152819290164) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131109) (lf 1026937271326900308) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121431) (lf 139646903238710) (lf 828747003763834900) (lf 34636831121431)) (node (lf 1564735) (lf 1144008871808253996) (lf 1564735) (lf 1564735)) (node (lf 794709) (lf 138546787336246) (lf 794709) (lf 794709)) (node (lf 9445881521099734106302) (lf 123153356292192) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1368199) (lf 3506497) (lf 101165405331482) (lf 1368199)) (node (lf 7046766629) (lf 125353251962980) (lf 7010510430214329516058) (lf 7046766629)) (node (lf 1646665) (lf 7896044228741662457902) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 102262635364410) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973581) (lf 3506547) (lf 1044959920871243838) (lf 1140973581)) (node (lf 91277957880799342247591950) (lf 86868935229470) (lf 1044936279626416164) (lf 91277957880799342247591950)) (node (lf 16040714383) (lf 139646432886836) (lf 16040714383) (lf 16040714383)) (node (lf 8523751535) (lf 8265105228598277226574) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780629) (lf 94566926204972) (lf 1153024868095590412) (lf 10805780629)) (node (lf 12416516248) (lf 1026907584512950302) (lf 1153040265016705092) (lf 12416516248)) (node (lf 48934106587159) (lf 918836583665713206) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 117655797973078) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829775) (lf 112159112249420) (lf 7010501419716539875348) (lf 10805829775)) (node (lf 69823216705567) (lf 7822347323339725979692) (lf 69823216705567) (lf 69823216705567)) (node (lf 14430101663) (lf 8053981238) (lf 14430101663) (lf 14430101663)) (node (lf 3482023) (lf 1135033558256975974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384593) (lf 3211601) (lf 1022425977802244128) (lf 1384593)) (node (lf 3959808043) (lf 139646903238768) (lf 8560181047596826542106) (lf 3959808043)) (node (lf 14564270277) (lf 8265069182209072152622) (lf 14564270277) (lf 14564270277)) (node (lf 128108541313192) (lf 954875277229064268) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14026940557) (lf 3539325) (lf 5903597691702104670220) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 7600977379558972555294) (lf 936849889374634032) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 112156226453556) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 9371954909019137376334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 837756402512576650) (lf 95663551791111) (lf 1153003977508569102) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 7600842279266732589100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882133) (lf 112157702848566) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988130267224) (lf 1144031961552912470) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 270353) (lf 1135020364721520718) (lf 8560145015501272629268) (lf 270353)) (node (lf 4094042145) (lf 963864885774172204) (lf 4094042145) (lf 4094042145)) (node (lf 17248821457) (lf 7822347331036307374138) (lf 17248821457) (lf 17248821457)) (node (lf 3211543) (lf 124806918930444) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1022405086275698708) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1135024762163740677) (lf 7674566193072293806102) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 9371981911925203976236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 8412679170193105797178) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5167521805) (lf 3178845) (lf 124806919225392) (lf 5167521805)) (node (lf 90673421238059478307602444) (lf 7600842271570151194654) (lf 891813892027105312) (lf 90673421238059478307602444)) (node (lf 5436448781) (lf 95665028546606) (lf 5436448781) (lf 5436448781)) (node (lf 1958115) (lf 1135019264605634636) (lf 1958115) (lf 1958115))) (node (node (lf 5704687637) (lf 927828393583034398) (lf 8559982881516640485388) (lf 5704687637)) (node (lf 97318457376912) (lf 954849988461625374) (lf 972880885953790012) (lf 97318457376912)) (node (lf 14430134419) (lf 117653784674356) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 116555749474388) (lf 2023651) (lf 2023651))) (node (node (lf 270349) (lf 139646903238708) (lf 855785093800116238) (lf 270349)) (node (lf 1024061) (lf 1144008871808237612) (lf 1024061) (lf 1024061)) (node (lf 6510305365) (lf 1008923970718318646) (lf 6510305365) (lf 6510305365)) (node (lf 14093884496544902529086) (lf 138546787516506) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3522871) (lf 1022413882503069718) (lf 565253)) (node (lf 127005338443943) (lf 1026943869403299936) (lf 1153035863883120662) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 1144009971319865390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1008908579166224442) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370651179753903570950) (lf 3539307) (lf 118759604641880) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 86868935213086) (lf 1153030366995988512) (lf 8707709976289488486564)) (node (lf 12322920481182758551622) (lf 95665565597742) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693613) (lf 1135019264605880396) (lf 7315693613) (lf 7315693613))) (node (node (lf 963857191810515078) (lf 86870345056286) (lf 7674638245168773726220) (lf 963857191810515078)) (node (lf 11363716799950764670996) (lf 1026907583170691102) (lf 140751985377368) (lf 11363716799950764670996)) (node (lf 134704738771141) (lf 1035953265466703924) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 1035944470581657684) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 102263641817146) (lf 8559982885914686996500) (lf 34636696870927)) (node (lf 8523341883) (lf 8486340038001930223660) (lf 8523341883) (lf 8523341883)) (node (lf 8389304397) (lf 123152819290166) (lf 8389304397) (lf 8389304397)) (node (lf 141304291885280) (lf 1144037459111116896) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 335889) (lf 3227973) (lf 1022425977399590938) (lf 335889)) (node (lf 12416524455) (lf 125353386246244) (lf 846777895350665242) (lf 12416524455)) (node (lf 7047028807) (lf 837765195719196718) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 1144016568390189114) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 3408249) (lf 1044959921273897028) (lf 2214731789)) (node (lf 97318524510351) (lf 7527109338470707314718) (lf 828759099599880230) (lf 97318524510351)) (node (lf 62127843434573) (lf 963872580610506804) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 963883578008715342) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563942553) (lf 1026915279751708679) (lf 1153049057351761932) (lf 14563942553)) (node (lf 32439015923739) (lf 9298194927933650157598) (lf 1153040265822011472) (lf 32439015923739)) (node (lf 12618104419557713788998) (lf 1008908577555300406) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 8486511197877514797142) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579279) (lf 112159112429644) (lf 7010555462912068419604) (lf 10671579279)) (node (lf 69823216607263) (lf 927836089292013612) (lf 69823216607263) (lf 69823216607263)) (node (lf 123159665295518) (lf 139646433427510) (lf 123159665295518) (lf 123159665295518)) (node (lf 3178761) (lf 138546787582064) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646761) (lf 3162451) (lf 140752723378208) (lf 1646761)) (node (lf 11745468587) (lf 1144052852743716988) (lf 1153040262198132762) (lf 11745468587)) (node (lf 15638143177) (lf 9371873826633658515502) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 954875278705459276) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 3441023) (lf 5682263784414951669772) (lf 1204243)) (node (lf 62125695688749) (lf 8265060166213724373022) (lf 7010609521500759752752) (lf 62125695688749)) (node (lf 941365585509941392) (lf 1144026463994478644) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510795824) (lf 1135020364117442638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 102264984453258) (lf 95666438078510) (lf 828747003361181710) (lf 102264984453258)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 66526963769429) (lf 113255738097718) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 1026943867054456922) (lf 1007675) (lf 1007675))) (node (node (lf 1008894837821472912) (lf 116557158760532) (lf 8560262109091584475156) (lf 1008894837821472912)) (node (lf 1441185969645944864) (lf 94565516918828) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123709622460577) (lf 8412643141396086767674) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359007) (lf 1022431474018287628) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 124806918995988) (lf 1204359)) (node (lf 774711505958748292) (lf 125353251864666) (lf 1153018271696814102) (lf 774711505958748292)) (node (lf 117111747322053) (lf 1135001672419835948) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 9298122885732774887482) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 3391845) (lf 1022435874480783408) (lf 112711552868493)) (node (lf 95119232770189) (lf 8412499010814847860766) (lf 140749837697056) (lf 95119232770189)) (node (lf 114912724033677) (lf 8412724199592309817390) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 1008918474234003532) (lf 1859787) (lf 1859787))) (node (node (lf 116558232961156) (lf 963857190602063902) (lf 6936696424625011425292) (lf 116558232961156)) (node (lf 3959857203) (lf 954849989938020382) (lf 891817192172601406) (lf 3959857203)) (node (lf 48933972369477) (lf 1135024762163740724) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 8412724220483030745172) (lf 2056403) (lf 2056403))) (node (node (lf 499733) (lf 117656670355510) (lf 1153035863346249742) (lf 499733)) (node (lf 8389107757) (lf 954857684640120876) (lf 8389107757) (lf 8389107757)) (node (lf 6107603021) (lf 117655797940278) (lf 6107603021) (lf 6107603021)) (node (lf 17249067255) (lf 1144052852273938522) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1613957) (lf 3473723) (lf 1022425977131155478) (lf 1613957)) (node (lf 1035920284480454790) (lf 123154228772960) (lf 828750302701420570) (lf 1035920284480454790)) (node (lf 127007486189767) (lf 1008901980485500974) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 1026922977138868282) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911371) (lf 3441009) (lf 17181376611) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 837756396002263070) (lf 7674593222366639472676) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 1144009971320422446) (lf 14027448523) (lf 14027448523)) (node (lf 16980484325) (lf 954876376740692046) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 1144001175697211422) (lf 855785093665898508) (lf 5972893719)) (node (lf 11437512784544503578662) (lf 1134993975838195742) (lf 1153035866433257532) (lf 11437512784544503578662)) (node (lf 1098997070630109380) (lf 126451354222644) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852433461) (lf 1135023662652325972) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551816850382935736334) (lf 102263507845178) (lf 6936696429023057936404) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 7600977387255553949740) (lf 4228243487) (lf 4228243487)) (node (lf 12839492374438240485452) (lf 1035953265466703926) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 3162371) (lf 9371981942711529554020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253511) (lf 3162439) (lf 140754333941786) (lf 1253511)) (node (lf 15637749925) (lf 126452763590758) (lf 972878684917268506) (lf 15637749925)) (node (lf 5973352521) (lf 7600977388355065577518) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 927853679464792140) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 3539321) (lf 1044959921408114758) (lf 5436088337)) (node (lf 131404458762415) (lf 837756398149779486) (lf 855785095410728998) (lf 131404458762415)) (node (lf 62128917192781) (lf 1035930175722176564) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 113257214591054) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959676955) (lf 95666437521454) (lf 7010429358823966933006) (lf 3959676955)) (node (lf 94905178115550791936065562) (lf 1144001175227334686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384967) (lf 102262634922038) (lf 14564384967) (lf 14564384967)) (node (lf 17114783959) (lf 8486529212276024311894) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819095695) (lf 1144026464464650316) (lf 855785094202769428) (lf 12819095695)) (node (lf 140200551768223) (lf 8265096202707324796972) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843297) (lf 7896125300132025040954) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1022395190134030348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3473751) (lf 1022420480512458788) (lf 9597722763)) (node (lf 11745452195) (lf 774706000950558750) (lf 828753601639006240) (lf 11745452195)) (node (lf 6107553867) (lf 8412670156396781273134) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 963882476483821644) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 86870478536709) (lf 6936642381429482881036) (lf 10134659219)) (node (lf 3288703017) (lf 9298077834343338311710) (lf 7969849220534656024624) (lf 3288703017)) (node (lf 1728595) (lf 1008919572671742004) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 9372081009808703979598) (lf 974947) (lf 974947))) (node (node (lf 4093911067) (lf 102263507337268) (lf 828750301896114190) (lf 4093911067)) (node (lf 8389107771) (lf 9297942734051098345516) (lf 8389107771) (lf 8389107771)) (node (lf 123709622509781) (lf 113257751363638) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 1135030259721961562) (lf 2072701) (lf 2072701))) (node (node (lf 123156108083344) (lf 116555749425157) (lf 6493947550754970746902) (lf 123156108083344)) (node (lf 4765294659) (lf 8412724198492798189612) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 9298086856935755857978) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 1022405085873045518) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 1022431474152505358) (lf 548869)) (node (lf 11476983971) (lf 117656670388310) (lf 7969687076654419230742) (lf 11476983971)) (node (lf 13624729795) (lf 8486529189186280128556) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 8486457139288823463994) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3342681) (lf 1022413883576811558) (lf 11476787339)) (node (lf 1417261) (lf 774706004842872862) (lf 7010555469509138186272) (lf 1417261)) (node (lf 13893198019) (lf 8265105211006091182126) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 963882478497087564) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 783713199668314117) (lf 5903633720499123699724) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 8265069173412979130398) (lf 8560226095687728234544) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 963886874261880884) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 963886876006727764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093861901) (lf 125353251864628) (lf 6494001589552452780046) (lf 4093861901)) (node (lf 68723570860077) (lf 954857684640104492) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905638600) (lf 1026937269984591926) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1153060609606975724) (lf 1135032458745249882) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1022425976996937748) (lf 1597587)) (node (lf 1368103) (lf 8053800965) (lf 140749837615126) (lf 1368103)) (node (lf 8412634141899923931268) (lf 954858784151732270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 102262098313274) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3424615) (lf 103366441852988) (lf 918828891648401540)) (node (lf 130304812916909) (lf 9371729702649489375262) (lf 1153024869437767712) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 8486529190285791756334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1026932872743518284) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 1026907585385365534) (lf 1153009474932572172) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 8265105202209998159902) (lf 936856486981271620) (lf 12550824083)) (node (lf 5973385237) (lf 8053801012) (lf 5973385237) (lf 5973385237)) (node (lf 9224480056518695862450) (lf 9371954912317672259668) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022454287) (lf 8926462006) (lf 1153003977911222292) (lf 18144022454287)) (node (lf 138551150198956) (lf 94565516623916) (lf 138551150198956) (lf 138551150198956)) (node (lf 1024091) (lf 126450683035702) (lf 1024091) (lf 1024091)) (node (lf 17114783983) (lf 1035951067114553440) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 581639) (lf 3408193) (lf 140754333909014) (lf 581639)) (node (lf 3288670247) (lf 1144037459580928096) (lf 7969714100451206758426) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 7527109347266800336942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 1035930176930496570) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574581174406) (lf 3391859) (lf 1022431477239513148) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 1008893184392478750) (lf 1153018272636338212) (lf 34637770711055)) (node (lf 13893198023) (lf 125351036895284) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 9298113889528636407886) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780631) (lf 94566925910060) (lf 140749837533196) (lf 10805780631)) (node (lf 1515688) (lf 9371954882630858309662) (lf 1153035866567475262) (lf 1515688)) (node (lf 1098997070629994644) (lf 138546787582004) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523817079) (lf 1008923970718351446) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282391) (lf 954875280114745420) (lf 1153009475469443092) (lf 105014166282391)) (node (lf 69823216705591) (lf 8412634126500250615852) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101190303) (lf 126451891093558) (lf 15101190303) (lf 15101190303)) (node (lf 3326211) (lf 1144039658134372452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384581) (lf 3457359) (lf 1022420480244023328) (lf 1384581)) (node (lf 3154485291) (lf 8053981189) (lf 8560145018799807512602) (lf 3154485291)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 128108541542568) (lf 9298086866831360507980) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14026940559) (lf 3416479) (lf 1044959922616074328) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 837756400163045406) (lf 7674737338654227218470) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 927853678659469364) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 1008919573745631310) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738740763) (lf 954858787440328750) (lf 828744804337893390) (lf 50031738740763)) (node (lf 103916399648923) (lf 783720896786710572) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076770979996205891734) (lf 112156226453558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583272) (lf 9298194958719975735382) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 53328528793625) (lf 1026933973664432206) (lf 8560136008302017871892) (lf 53328528793625)) (node (lf 4228358193) (lf 963864884297777196) (lf 4228358193) (lf 4228358193)) (node (lf 15101272273) (lf 918836586618650682) (lf 15101272273) (lf 15101272273)) (node (lf 3211535) (lf 1022408384273760268) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 140754333843470) (lf 548899)) (node (lf 29140078338083) (lf 117656670568534) (lf 828750302432985110) (lf 29140078338083)) (node (lf 1613893) (lf 9371972904725949218860) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 9371900854828492554298) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 1022435873809694758) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 783713200071098398) (lf 846777895753318432) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 9371909855430677545006) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056429) (lf 1026932871938129996) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 837756401035460638) (lf 6493947545257412608012) (lf 7748434236364146507923)) (node (lf 97318457409704) (lf 9298086841542593069086) (lf 855787295641944124) (lf 97318457409704)) (node (lf 14295916739) (lf 116555749425204) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 1008922871206723668) (lf 2007251) (lf 2007251))) (node (node (lf 4093911061) (lf 8053489671) (lf 7674638246268285353998) (lf 4093911061)) (node (lf 8389107765) (lf 94565516607532) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 1135023662652096566) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 1135033558256894042) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 106501) (lf 3424567) (lf 140752723279892) (lf 106501)) (node (lf 88859811084653856798556166) (lf 138547525812314) (lf 8560145016600784257046) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 95665028235310) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8412724206189379584058) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863553039) (lf 3359083) (lf 124807724597316) (lf 43433863553039)) (node (lf 130303739076749) (lf 954849988058710046) (lf 1153025968949411872) (lf 130303739076749)) (node (lf 1695823) (lf 9371972905825460846638) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1035940072535146572) (lf 7584194605) (lf 7584194605))) (node (node (lf 7895918115861830975622) (lf 86870344990750) (lf 7010510422517748121612) (lf 7895918115861830975622)) (node (lf 11363716799950764785700) (lf 9298122870339612098590) (lf 140750777417798) (lf 11363716799950764785700)) (node (lf 119311307530437) (lf 123153356161076) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131093) (lf 9298185950421209350228) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636831121423) (lf 954865384510095418) (lf 6936669407425293664276) (lf 34636831121423)) (node (lf 4228341815) (lf 7822257251347178405932) (lf 4228341815) (lf 4228341815)) (node (lf 8389402701) (lf 139646433181750) (lf 8389402701) (lf 8389402701)) (node (lf 141304359002337) (lf 1135030259722092640) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1630343) (lf 3522881) (lf 124806919045146) (lf 1630343)) (node (lf 7046832169) (lf 125351842578439) (lf 828759098794573850) (lf 7046832169)) (node (lf 4899528773) (lf 837765194242801710) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 1135009369001164858) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731791) (lf 3539315) (lf 1022425980218163268) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 86869472100382) (lf 140749837729828) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 918836583665713204) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 8412679181188222074958) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393365) (lf 1008900883457245228) (lf 1153025967607234572) (lf 12416393365)) (node (lf 12416516248) (lf 9298185920734395400222) (lf 1153049061109858372) (lf 12416516248)) (node (lf 48934106488855) (lf 954865381221548086) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1135024762163773526) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819112095) (lf 1026932874152804428) (lf 7010510426915794632724) (lf 12819112095)) (node (lf 34638307647519) (lf 927836087278747692) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114521759) (lf 138546787516470) (lf 17114521759) (lf 17114521759)) (node (lf 3514795) (lf 1144040757645934694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 3244369) (lf 1022431475360464928) (lf 1646737)) (node (lf 3154468875) (lf 139647037456496) (lf 1153030366593335322) (lf 3154468875)) (node (lf 15638012101) (lf 927837188266770478) (lf 15638012101) (lf 15638012101)) (node (lf 128108407095464) (lf 8265096220299510841420) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11879587985) (lf 3359103) (lf 6124958620587021942796) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 7822338308443889827870) (lf 972878686393663536) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 1008918473160097844) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 8486529207877977800782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86871821664394) (lf 1026916381478387758) (lf 5903651735997144842254) (lf 86871821664394)) (node (lf 9224227824150619963546) (lf 7822203208151649861676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769431) (lf 112158239719478) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024123) (lf 1135024762164019286) (lf 1024123) (lf 1024123))) (node (node (lf 794657) (lf 1135020364855738446) (lf 1153025968144105492) (lf 794657)) (node (lf 1441185969645944864) (lf 9371909854331165917228) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101206689) (lf 7896134307331279798330) (lf 15101206689) (lf 15101206689)) (node (lf 3227927) (lf 1022421578413490188) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 1022407285298987028) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 123154228576346) (lf 8560009908611962896406) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 94566053969964) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132933) (lf 8486466146488078221370) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5167751181) (lf 3318163) (lf 1022424879364341808) (lf 5167751181)) (node (lf 103915728511147) (lf 7822203200455068467230) (lf 936849888300892192) (lf 103915728511147)) (node (lf 5167947789) (lf 95665565417518) (lf 5167947789) (lf 5167947789)) (node (lf 2056431) (lf 1144026463994593356) (lf 2056431) (lf 2056431))) (node (node (lf 117108257235091) (lf 927828393717252126) (lf 1153006176397639692) (lf 117108257235091)) (node (lf 97318323159184) (lf 8265096195010743402526) (lf 1044938479991849020) (lf 97318323159184)) (node (lf 963886882651390098) (lf 1008923970718318644) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023635) (lf 116556286345300) (lf 2023635) (lf 2023635))) (node (node (lf 499745) (lf 102263507337270) (lf 140749837549582) (lf 499745)) (node (lf 4094074925) (lf 837764092583657516) (lf 4094074925) (lf 4094074925)) (node (lf 6510305357) (lf 1026938369496236086) (lf 6510305357) (lf 6510305357)) (node (lf 1720444884832141374) (lf 139646433362010) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1155205) (lf 3359035) (lf 101165136896022) (lf 1155205)) (node (lf 127005338427555) (lf 123154228707424) (lf 1153040261929697302) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 837765192095285294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 9298167921729048674362) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590043142) (lf 3285391) (lf 124809066774616) (lf 81605370723245044590043142)) (node (lf 8707655931444491223180) (lf 86869472083998) (lf 1153035864554209312) (lf 8707655931444491223180)) (node (lf 12322920481182758551566) (lf 1135002771931398190) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501005) (lf 1144026463994839116) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 86870479274014) (lf 8560081960708442816524) (lf 1253401)) (node (lf 34638307680295) (lf 1035914782559649822) (lf 140753059119208) (lf 34638307680295)) (node (lf 119311307415701) (lf 125351842578484) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 9298194957620464107604) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696838159) (lf 1026922976333217797) (lf 1153006176934510612) (lf 34636696838159)) (node (lf 4228309039) (lf 837764096207568940) (lf 4228309039) (lf 4228309039)) (node (lf 696397) (lf 123153356161078) (lf 696397) (lf 696397)) (node (lf 141304291885280) (lf 9372081019704308629600) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 598033) (lf 3260741) (lf 1022431474957811738) (lf 598033)) (node (lf 15637749927) (lf 1135032459349426276) (lf 855785094605422618) (lf 15637749927)) (node (lf 5436416069) (lf 837765196256067630) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 9372080998813587701818) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3424633) (lf 140752723673156) (lf 3288473613)) (node (lf 105015240155303) (lf 7600896314765679738910) (lf 7305703377987562766374) (lf 105015240155303)) (node (lf 62127843434569) (lf 102260621656116) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 9298122896727891165262) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 94566926385196) (lf 5903624714399380570126) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 9371981904228622581790) (lf 1153049061915164752) (lf 94905178124558541550665770)) (node (lf 12618104419557713788950) (lf 1026922976333217846) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 1008923971792142422) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 112159112495180) (lf 8560081965106489327636) (lf 12819095707)) (node (lf 105015911243935) (lf 9298086849239174463532) (lf 105015911243935) (lf 105015911243935)) (node (lf 139653010866334) (lf 1144052852273938486) (lf 139653010866334) (lf 139653010866334)) (node (lf 3211529) (lf 139646433427568) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767374980) (lf 3424597) (lf 140754333990944) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 1144052852877934716) (lf 1153049058291286042) (lf 11611234467)) (node (lf 1663051) (lf 7896161322331974303790) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 954875279242330188) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3473791) (lf 5903624713299868942348) (lf 1543675923)) (node (lf 3288719401) (lf 8412634118803669221406) (lf 7969840213335401267248) (lf 3288719401)) (node (lf 1008921229322190992) (lf 954876376337989684) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974965) (lf 1144027563506401358) (lf 974965) (lf 974965))) (node (node (lf 837756402512576650) (lf 1135002772535476270) (lf 7010456380421731205134) (lf 837756402512576650)) (node (lf 4094124085) (lf 8412499018511429255212) (lf 4094124085) (lf 4094124085)) (node (lf 103971162662587912732344344) (lf 1008919572671742006) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 1035951066443415642) (lf 2072827) (lf 2072827))) (node (node (lf 123156108132504) (lf 1008922873689800788) (lf 1153040261795479572) (lf 123156108132504)) (node (lf 175926021586976) (lf 94566053789740) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345441441) (lf 8486430117691059191866) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408159) (lf 1022435872064864268) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 101165002874900) (lf 1204363)) (node (lf 8412490009117514285188) (lf 125351037190151) (lf 846777895082229782) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 1144008871808794668) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 9371909862027747311674) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 774698310208405636) (lf 3424613) (lf 1044959919931719728) (lf 774698310208405636)) (node (lf 103915460059277) (lf 8486285987109820284958) (lf 7010609512704666730528) (lf 103915460059277)) (node (lf 130306155323533) (lf 8486511175887282241582) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 1008918474770874444) (lf 1859755) (lf 1859755))) (node (node (lf 116558434312324) (lf 963857190736281630) (lf 7010483400919983849484) (lf 116558434312324)) (node (lf 3557187619) (lf 954849990474891294) (lf 936853188446388286) (lf 3557187619)) (node (lf 48933972369429) (lf 1144031961552699444) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 8486511196778003169364) (lf 2056371) (lf 2056371))) (node (node (lf 499725) (lf 8926216246) (lf 1153049057485979662) (lf 499725)) (node (lf 139100906021037) (lf 963864884029079596) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389353557) (lf 1135024762163740726) (lf 8389353557) (lf 8389353557)) (node (lf 141304358953151) (lf 8486529217773582450784) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1022431474689376278) (lf 1105927)) (node (lf 1035923583082487942) (lf 123153356161031) (lf 6936696432321592819738) (lf 1035923583082487942)) (node (lf 127007486173379) (lf 1026916379263418414) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 1026922977675739194) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198828687) (lf 3457393) (lf 17181728952) (lf 113811198828687)) (node (lf 1433647) (lf 918821190502891550) (lf 828759099465662500) (lf 1433647)) (node (lf 14027448519) (lf 9372080992216517935150) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 8265096221399022469198) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 1144001175831429150) (lf 882806691430170636) (lf 2214797333)) (node (lf 11437512784544503578646) (lf 1144001175227154462) (lf 7674728344649111994430) (lf 11437512784544503578646)) (node (lf 972894631594852500) (lf 126451891093556) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980549861) (lf 1144030862041284692) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 102263642062906) (lf 7010483405318030360596) (lf 88521357615255)) (node (lf 8523341871) (lf 7822338316140471222316) (lf 8523341871) (lf 8523341871)) (node (lf 15101255887) (lf 125351842578486) (lf 15101255887) (lf 15101255887)) (node (lf 3187075) (lf 125352379547748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384583) (lf 3211591) (lf 1022407286104293408) (lf 1384583)) (node (lf 12416589993) (lf 126452897808486) (lf 140749837647898) (lf 12416589993)) (node (lf 7047094345) (lf 7896125293534955274286) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 8265069198701746569292) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 3187075) (lf 140752723689542) (lf 5436219409)) (node (lf 131403519221903) (lf 8264979101420431556638) (lf 936849888703545382) (lf 131403519221903)) (node (lf 101553901350691461298487368) (lf 102262098051124) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17114718439) (lf 113257751461966) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107160603) (lf 95666437537838) (lf 1153002877996924942) (lf 6107160603)) (node (lf 94905178124557991190806554) (lf 1134993975838441502) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577667287) (lf 1135009369000722486) (lf 16577667287) (lf 16577667287)) (node (lf 16577781975) (lf 1026938370301657174) (lf 16577781975) (lf 16577781975))) (node (node (lf 7010483411371519295630) (lf 954876379626373198) (lf 882806691967041556) (lf 7010483411371519295630)) (node (lf 139650796044462) (lf 8412670155297269645356) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510288977) (lf 918836584605384762) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 1022398488668962828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403029131) (lf 3490135) (lf 1022424878559035428) (lf 10403029131)) (node (lf 12550791339) (lf 7600833264370896437278) (lf 6936723457217891975200) (lf 12550791339)) (node (lf 6107521091) (lf 954858786031042606) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 8265105227498765598796) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 113258757996549) (lf 7010429357724455305228) (lf 10403094675)) (node (lf 3288702993) (lf 9371864810638310735902) (lf 1153025970023153712) (lf 3288702993)) (node (lf 5839167571) (lf 113257214492724) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 963886874530332756) (lf 974931) (lf 974931))) (node (node (lf 270363) (lf 112159112134708) (lf 7010483402019495477262) (lf 270363)) (node (lf 33539064504365) (lf 9371729710346070769708) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441764553) (lf 1144027563506122806) (lf 119311441764553) (lf 119311441764553)) (node (lf 14020088513050675347516) (lf 1144037459110920282) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2617548835) (lf 116557158940756) (lf 828747003898052630) (lf 2617548835)) (node (lf 5570601027) (lf 1008900882047959084) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 9371873833230728282170) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 1022413881966198798) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3260711) (lf 1022435872199081998) (lf 155659)) (node (lf 12013854883) (lf 117656804606038) (lf 8559982887014198624278) (lf 12013854883)) (node (lf 14161600707) (lf 1026915280557473836) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 954865383100809274) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3359067) (lf 124806919143462) (lf 13624270987)) (node (lf 26941055131685) (lf 774706005379743774) (lf 7674638256163890004000) (lf 26941055131685)) (node (lf 13893197963) (lf 963865985285799982) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 9298122895628379537484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 783713205641134110) (lf 7969669056758351577100) (lf 14161207443)) (node (lf 97318524526761) (lf 8412643126002923978782) (lf 1153035865627951152) (lf 97318524526761)) (node (lf 6107586579) (lf 116554273030196) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 963886876543598676) (lf 2023669) (lf 2023669))) (node (node (lf 221197) (lf 8926396468) (lf 1153012773601722382) (lf 221197)) (node (lf 8389107771) (lf 94564040212524) (lf 8389107771) (lf 8389107771)) (node (lf 8265118743802991411352) (lf 1035944469373550646) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9445872513900345131196) (lf 1144039658134208602) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1022431474555158548) (lf 1597603)) (node (lf 30239724216359) (lf 8926462042) (lf 7010609507207108591638) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 963865983540690990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 102262635184186) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3457383) (lf 124807187726396) (lf 1171471)) (node (lf 130304007577741) (lf 86865042898974) (lf 7674701306558673305632) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 1026916380069101614) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194661) (lf 1026932873280389196) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517438318590189256710) (lf 1026907585519583262) (lf 828752500785184780) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 8486466131094915432478) (lf 972885284000301124) (lf 29140480991253)) (node (lf 48933972254741) (lf 138546787336244) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 8486529211176512684116) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121435) (lf 138546787041285) (lf 5903651739295679725588) (lf 34636831121435)) (node (lf 138551150198956) (lf 94566053494828) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510256205) (lf 7516930102) (lf 6510256205) (lf 6510256205)) (node (lf 17114783935) (lf 1035951067651424352) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1171591) (lf 3440961) (lf 1022405086678351898) (lf 1171591)) (node (lf 7046766631) (lf 1035953267681312868) (lf 8560009910810986151962) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 7600896323561772761134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642343) (lf 9298194943326812946490) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574514024582) (lf 3424627) (lf 140754334220348) (lf 7600842271574514024582)) (node (lf 91276186993368266130636814) (lf 1026907583170396190) (lf 846777896021753892) (lf 91276186993368266130636814)) (node (lf 13893197967) (lf 8053506100) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 9371900865823608832078) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 7674692288364302270476) (lf 12416393367)) (node (lf 1515672) (lf 8486529181489698734110) (lf 1153049060707205182) (lf 1515672)) (node (lf 1761367) (lf 139646433427508) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1026938369496268886) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 963882479369502796) (lf 828752501322055700) (lf 10805829783)) (node (lf 34638576082975) (lf 918828889500385324) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114603679) (lf 1135033558256894006) (lf 17114603679) (lf 17114603679)) (node (lf 3416479) (lf 9372081021903331885156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 3490127) (lf 1022421579755667488) (lf 1646725)) (node (lf 3959791659) (lf 8053981191) (lf 1153025968546758682) (lf 3959791659)) (node (lf 15638012103) (lf 7822347324439237607470) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 9371873843126332932172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715085) (lf 3441021) (lf 140752723837016) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 9297996769550045495326) (lf 846777896827060272) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 954875276826345524) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 1008919574282502222) (lf 16040714415) (lf 16040714415))) (node (node (lf 102815008776339) (lf 95663551791109) (lf 7010438366023221690382) (lf 102815008776339)) (node (lf 103916399583387) (lf 6862972516317008347180) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1008918473160097846) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 117655798153302) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846481) (lf 113258624057422) (lf 1153024868632461332) (lf 2214846481)) (node (lf 4228358177) (lf 8265105209906579554348) (lf 4228358177) (lf 4228358177)) (node (lf 17248821465) (lf 9298077849736501100602) (lf 17248821465) (lf 17248821465)) (node (lf 3244303) (lf 1022413881831981068) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 1022399588717477908) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 117656804786262) (lf 6936696430122569564182) (lf 55528894308389)) (node (lf 55531042086981) (lf 1035922479812231212) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 963872580879171642) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3490139) (lf 1044959919260631078) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 783713200205316126) (lf 855785095008075808) (lf 90673421238059478307651620)) (node (lf 5436448837) (lf 1008901980485795886) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 112157702963276) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 837756401169678366) (lf 828747003226963980) (lf 1220629)) (node (lf 797232803100295312) (lf 9371873817837565493278) (lf 882808893406216252) (lf 797232803100295312)) (node (lf 14295916691) (lf 116556286296116) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 1026937269984641108) (lf 2007219) (lf 2007219))) (node (node (lf 270357) (lf 9060679732) (lf 1153018271159943182) (lf 270357)) (node (lf 499757) (lf 94566053478444) (lf 499757) (lf 499757)) (node (lf 1008925627771322520) (lf 1144030862041055286) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2089087) (lf 1144040757645852762) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3473719) (lf 1022401787874983958) (lf 172037)) (node (lf 96218610196643) (lf 139646903238746) (lf 1153025968278323222) (lf 96218610196643)) (node (lf 47834057990211) (lf 95665565106222) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563297027211302) (lf 8486511182484352008250) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43433863667727) (lf 3391851) (lf 124807858815046) (lf 43433863667727)) (node (lf 130304812884109) (lf 86867458818078) (lf 7674728328156437577760) (lf 130304812884109)) (node (lf 44535523106831) (lf 1035923579323858990) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 112158240014412) (lf 8389501029) (lf 8389501029))) (node (node (lf 963853893275631750) (lf 86868935032839) (lf 828759097855049740) (lf 963853893275631750)) (node (lf 11363716799950764785684) (lf 9371909846634584522782) (lf 140751448506448) (lf 11363716799950764785684)) (node (lf 119311307530389) (lf 1135030259721961524) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131061) (lf 9371972926716181774420) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 963872583764852794) (lf 7010456383720266088468) (lf 17044242358287)) (node (lf 4228341807) (lf 8264979109117012951084) (lf 4228341807) (lf 4228341807)) (node (lf 794701) (lf 1026943867054456886) (lf 794701) (lf 794701)) (node (lf 141304291885280) (lf 1144037459111051360) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 139271) (lf 3547567) (lf 1022420479841370138) (lf 139271)) (node (lf 11342766245) (lf 125353386180708) (lf 7010555466210603302938) (lf 11342766245)) (node (lf 5436416071) (lf 8264979110216524578862) (lf 5436416071) (lf 5436416071)) (node (lf 66527500754985) (lf 1144016568390123578) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473615) (lf 3252619) (lf 1022431477776384068) (lf 3288473615)) (node (lf 91277957943850287122137102) (lf 1134993975837900830) (lf 1153025969217847332) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 927843783054671924) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 8486466157483194499150) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877013) (lf 1026915279751708677) (lf 1153035863212032012) (lf 14563877013)) (node (lf 1531963) (lf 9371972897029367824414) (lf 1153040265150922822) (lf 1531963)) (node (lf 65426915254295) (lf 963872580610506806) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800663) (lf 1144031961552732246) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579287) (lf 1026932874287022156) (lf 828759098391920660) (lf 10671579287)) (node (lf 69823216672815) (lf 8265069181109560524844) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114456223) (lf 139646433361974) (lf 17114456223) (lf 17114456223)) (node (lf 3547567) (lf 1135033558257041510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3260753) (lf 1022435873407041568) (lf 1384601)) (node (lf 3959775267) (lf 138547391594616) (lf 1153035864151556122) (lf 3959775267)) (node (lf 14564335817) (lf 927837188803641390) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 8412670172889455689804) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3383707) (lf 7010402336126691033100) (lf 14027071633)) (node (lf 1450033) (lf 7896125284738862252062) (lf 1044936280431722544) (lf 1450033)) (node (lf 1008921229322191048) (lf 112157702848564) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992464) (lf 9298185947122674466894) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102265185853586) (lf 1035923580733145134) (lf 6125012664882062114830) (lf 102265185853586)) (node (lf 9224218816401005428890) (lf 7895990184446622285868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882121) (lf 1144026463994478646) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040507) (lf 1144031961552978006) (lf 1040507) (lf 1040507))) (node (node (lf 123705863954585) (lf 963886877416013908) (lf 1153029266679037972) (lf 123705863954585)) (node (lf 175926021685296) (lf 1008900880974168108) (lf 175926021685296) (lf 175926021685296)) (node (lf 17248821409) (lf 927843783860142138) (lf 17248821409) (lf 17248821409)) (node (lf 3277079) (lf 1022424876948422668) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 1022413882368851988) (lf 1597573)) (node (lf 125905692565667) (lf 123154362794074) (lf 1153009475603660822) (lf 125905692565667)) (node (lf 125907840311491) (lf 1135001672419770412) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 963872582355566650) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 1022425978875985968) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 7895990176750040891422) (lf 972878685319921696) (lf 97318390292621)) (node (lf 114912724082829) (lf 1135002771931217966) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 8412724216084984234060) (lf 1958091) (lf 1958091))) (node (node (lf 83572884127876) (lf 954849991347306526) (lf 6493974566855176880140) (lf 83572884127876)) (node (lf 1466419) (lf 8412670147600688250910) (lf 140750106329148) (lf 1466419)) (node (lf 1744981) (lf 117655261069364) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1135023662652145748) (lf 2023603) (lf 2023603))) (node (node (lf 4093812749) (lf 112159112134710) (lf 1153024868229808142) (lf 4093812749)) (node (lf 68723570810925) (lf 918828887084285996) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402715) (lf 1035945568885194806) (lf 8389402715) (lf 8389402715)) (node (lf 1720444884832075838) (lf 138546787582042) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1220741) (lf 3391803) (lf 124806919012374) (lf 1220741)) (node (lf 783718705347707014) (lf 123154362925152) (lf 1153049058022850582) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 954858784151748654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 9371954898024021098554) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 96217938927759) (lf 3375473) (lf 118759604838488) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 1134993975837884446) (lf 1153040262600785952) (lf 8707709976289488486540)) (node (lf 12322920481182758518798) (lf 1144009971320356910) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389500973) (lf 9372081008709192351820) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 1134993976442454046) (lf 1153018271025725452) (lf 1677910037)) (node (lf 34638307680279) (lf 86868935524382) (lf 1153025970828460092) (lf 34638307680279)) (node (lf 134704738771093) (lf 125352379449396) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564565) (lf 9371981933915436531796) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850933027127318) (lf 1026922978548154426) (lf 6493974571253223391252) (lf 10551816850933027127318)) (node (lf 4228309023) (lf 837764096744439852) (lf 4228309023) (lf 4228309023)) (node (lf 1024085) (lf 1135030259721961526) (lf 1024085) (lf 1024085)) (node (lf 17249059040) (lf 1035953266137808996) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 1022435873004388378) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 1144039658604183652) (lf 891813891624452122) (lf 11879653541)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 7822347340931912024140) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 3449251) (lf 1022431477910601798) (lf 5435957261)) (node (lf 97318524477583) (lf 7822257243650597011486) (lf 1153018272770555942) (lf 97318524477583)) (node (lf 62128917192783) (lf 1008908577555300404) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 1008919572671840334) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822190145161576596) (lf 94566926450732) (lf 6124985643284297842702) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 86869472575518) (lf 1153049062452035672) (lf 94905178124558541550665754)) (node (lf 12618104419007622332438) (lf 1035930175722176566) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 1008923972329013334) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014031999119) (lf 112159246712908) (lf 1153018271562596372) (lf 105014031999119)) (node (lf 140200551866543) (lf 9371873825534146887724) (lf 140200551866543) (lf 140200551866543)) (node (lf 139653010800798) (lf 7600977394952135344186) (lf 139653010800798) (lf 139653010800798)) (node (lf 3227913) (lf 1144052852273938544) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006739467) (lf 3359063) (lf 1022408385884373028) (lf 1006739467)) (node (lf 12550774955) (lf 6420241643651337650206) (lf 828752502127362080) (lf 12550774955)) (node (lf 5302231115) (lf 954858784554647598) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 9298113888429124780108) (lf 892971) (lf 892971))) (node (node (lf 1812127763) (lf 3506559) (lf 6493920523659648335884) (lf 1812127763)) (node (lf 3288719377) (lf 918821192918990878) (lf 8560136023695180660784) (lf 3288719377)) (node (lf 1008921229322158224) (lf 963883575726948404) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958547) (lf 1135020364117508174) (lf 958547) (lf 958547))) (node (node (lf 2214813717) (lf 1144009971790233646) (lf 1153006176531857422) (lf 2214813717)) (node (lf 4094124077) (lf 783720900679024684) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584074776) (lf 1026933971449659446) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 123152819290202) (lf 2089211) (lf 2089211))) (node (node (lf 123156108132496) (lf 1026937272199315540) (lf 1153049057888632852) (lf 123156108132496)) (node (lf 175925887369248) (lf 1135001672419590188) (lf 175925887369248) (lf 175925887369248)) (node (lf 141302345375905) (lf 927843785336537146) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490079) (lf 1044959917515800588) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 846758100450377748) (lf 1335435)) (node (lf 1026913085091496068) (lf 7516930053) (lf 855785094336987158) (lf 1026913085091496068)) (node (lf 125908377215173) (lf 9372080991117006307372) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 1008908577555562554) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 3457381) (lf 140749300326448) (lf 918813498284261508)) (node (lf 103915728511141) (lf 783713204097630238) (lf 7674692299359418548256) (lf 103915728511141)) (node (lf 130305886822541) (lf 1008901981559586862) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 9298167931624653324364) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 86870344810526) (lf 7231844329804901122060) (lf 1237015)) (node (lf 3959873587) (lf 9298113863140357341214) (lf 972881985465417790) (lf 3959873587)) (node (lf 5704933445) (lf 123151745499188) (lf 5704933445) (lf 5704933445)) (node (lf 1859795) (lf 1008922872280514644) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438598586380) (lf 125353251864630) (lf 5903633724897170210836) (lf 10478020867438598586380)) (node (lf 12685099180) (lf 94564040228908) (lf 12685099180) (lf 12685099180)) (node (lf 745557) (lf 1144031961552699446) (lf 745557) (lf 745557)) (node (lf 17249067247) (lf 1026943867859796064) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 122887) (lf 3522875) (lf 1022435872735952918) (lf 122887)) (node (lf 1035923583015338118) (lf 123154362990688) (lf 7010483408616565243930) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 95665565122606) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 9298185936127558189114) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 17181376635) (lf 6420178585566483398790)) (node (lf 34637904994343) (lf 927828389891850270) (lf 6936768495413189017636) (lf 34637904994343)) (node (lf 114912858267791) (lf 102258474139700) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 8412670173988967317582) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 783720902088310828) (lf 936849886958714892) (lf 5972893717)) (node (lf 11437512784544503480342) (lf 8412724190796216795166) (lf 1153030369009254462) (lf 11437512784544503480342)) (node (lf 1098997070630109332) (lf 8053981236) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549845) (lf 1135023662652391508) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615247) (lf 1135009369605242938) (lf 7231844334202947633172) (lf 88521357615247)) (node (lf 8523341855) (lf 7896125292435443646508) (lf 8523341855) (lf 8523341855)) (node (lf 17114603735) (lf 125352379449398) (lf 17114603735) (lf 17114603735)) (node (lf 3195139) (lf 1135032458745348196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3260743) (lf 1022408385615937568) (lf 1646727)) (node (lf 15637815465) (lf 126452897874022) (lf 7010609509406131847194) (lf 15637815465)) (node (lf 7047159881) (lf 918829987535618094) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 8412643151291691417676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956877) (lf 3219847) (lf 1022435876628267088) (lf 9731956877)) (node (lf 96218744414351) (lf 8412553054010376405022) (lf 1044936279760633894) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 102262634922036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 1135020364117262414) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959644179) (lf 837765197128482862) (lf 5682272792713718054926) (lf 3959644179)) (node (lf 105016045559987) (lf 1144001175227400222) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384919) (lf 1144016568389681206) (lf 14564384919) (lf 14564384919)) (node (lf 139654554501334) (lf 1026938370838528086) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1318945) (lf 963883579015348302) (lf 972878684514615316) (lf 1318945)) (node (lf 139650796044446) (lf 954857686519414828) (lf 139650796044446) (lf 139650796044446)) (node (lf 6510288929) (lf 8265060181606887161914) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 1022399588180606988) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11476770955) (lf 3178841) (lf 1022425978070679588) (lf 11476770955)) (node (lf 11745452171) (lf 7822194193255813709854) (lf 1153012774809681952) (lf 11745452171)) (node (lf 13893214411) (lf 954858786567913518) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 8412679180088710447180) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 125353386082309) (lf 7674512144379207122956) (lf 12013707411)) (node (lf 7583703085) (lf 7822347315643144585246) (lf 1153029268558086192) (lf 7583703085)) (node (lf 6107603027) (lf 113257751363636) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 8265105231896812109908) (lf 974899) (lf 974899))) (node (node (lf 1812111373) (lf 116557158711348) (lf 7305631307199385174030) (lf 1812111373)) (node (lf 4094124085) (lf 94561624293420) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764505) (lf 963886874261880886) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719085) (lf 1035953265466703962) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 116557159006292) (lf 6936669408524805292054) (lf 11208532131)) (node (lf 13356277955) (lf 1008900882584829996) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 7896161328929044070458) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 124806918946830) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286731) (lf 3309863) (lf 1044959917650018318) (lf 286731)) (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 1153006177068728342) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1026915281094344748) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 954865383637680186) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3391835) (lf 1022424878693253158) (lf 11476885643)) (node (lf 26941055082509) (lf 9297933719155262193694) (lf 7969786161343779700768) (lf 26941055082509)) (node (lf 927853687049044106) (lf 963865985822670894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958125) (lf 9371909871923351961676) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 86870344515614) (lf 1153003977374351372) (lf 12013756563)) (node (lf 97318524526737) (lf 927828392173748254) (lf 1153040263674527792) (lf 97318524526737)) (node (lf 102157552558725185994768402) (lf 1008922871206674484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056437) (lf 9298122900026426048596) (lf 2056437) (lf 2056437))) (node (node (lf 499739) (lf 8053489669) (lf 828759097989267470) (lf 499739)) (node (lf 4094074925) (lf 1008900880973856812) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638552) (lf 116555749425206) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1153060609606975676) (lf 126451354222682) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1022435872601735188) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8053800967) (lf 1153024868766679062) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 95663551840302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 1135009369000984634) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 25840603766799) (lf 3506535) (lf 104465953480766) (lf 25840603766799)) (node (lf 103915460010125) (lf 837756396002246686) (lf 7969849211738563002400) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1026916380605972526) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 9371972922318135263308) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 1035914784774340638) (lf 7231862344203410636812) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 963857189192777758) (lf 1044942878038360132) (lf 33538661720085)) (node (lf 5704818709) (lf 139646433181748) (lf 5704818709) (lf 5704818709)) (node (lf 8389599349) (lf 1026937270790029396) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022421519) (lf 138547391594550) (lf 6493947549655459119124) (lf 18144022421519)) (node (lf 16912982188) (lf 1135001672419295276) (lf 16912982188) (lf 16912982188)) (node (lf 8389402709) (lf 8053801014) (lf 8389402709) (lf 8389402709)) (node (lf 17114718399) (lf 9298194964217533874272) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1237127) (lf 3473729) (lf 1022413882771505178) (lf 1237127)) (node (lf 3288670245) (lf 125351842578437) (lf 1153009475872096282) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 7822257252446690033710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 9371981919621785370682) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 3473779) (lf 1022424880303865918) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 1035914782559354910) (lf 855785095276511268) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 138546787041332) (lf 13893165199) (lf 13893165199)) (node (lf 7584211047) (lf 963883575995449422) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877015) (lf 954857687928700972) (lf 8560136003903971360780) (lf 14563877015)) (node (lf 12416516248) (lf 1026907583976079390) (lf 8560262135479863541828) (lf 12416516248)) (node (lf 48934106587207) (lf 1144052852273938484) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 117655261102166) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014166282383) (lf 963882479503720524) (lf 6936714443421567451156) (lf 105014166282383)) (node (lf 69823216705583) (lf 9371864818334892130348) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114521807) (lf 1144040757645852726) (lf 17114521807) (lf 17114521807)) (node (lf 3449251) (lf 126451891175526) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 3178833) (lf 1022424878290599968) (lf 1253521)) (node (lf 3154468899) (lf 138547391594608) (lf 1153029267081691162) (lf 3154468899)) (node (lf 14027399365) (lf 927837186790375470) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 7896161338824648720460) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 3473789) (lf 140753059471464) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 9371783745845017919518) (lf 855785096081817648) (lf 8781505959783715651726)) (node (lf 114912858316945) (lf 963882476215304244) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712428351662) (lf 9298167932724164952142) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 102815008776331) (lf 95666437832750) (lf 7305586271203111387150) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 7527055302971760164908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348821) (lf 1026932871938015286) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264484952) (lf 1135024762163953750) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6509830175) (lf 113258624122958) (lf 7674701299961603538964) (lf 6509830175)) (node (lf 4228259873) (lf 8412679162496524402732) (lf 4228259873) (lf 4228259873)) (node (lf 15101272225) (lf 9371864826031473524794) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 101164465807372) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1022401787740766228) (lf 1138821)) (node (lf 55528894341157) (lf 117656670634070) (lf 7010483406417541988374) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1035922480349102124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 8265105217603160948794) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3020005387) (lf 3539291) (lf 101166881726512) (lf 3020005387)) (node (lf 90673421238059478307651596) (lf 6862972508620426952734) (lf 882806692772347936) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1026916379263713326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 112158239834188) (lf 1941675) (lf 1941675))) (node (node (lf 46732801155093) (lf 918821194462494750) (lf 6936669403027247153164) (lf 46732801155093)) (node (lf 97318457409680) (lf 7896161313535881281566) (lf 936852088934760508) (lf 97318457409680)) (node (lf 14430134467) (lf 1144030862041055284) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1035944469373599828) (lf 2056439) (lf 2056439))) (node (node (lf 4093911053) (lf 138547391594548) (lf 846777894545358862) (lf 4093911053)) (node (lf 8389107757) (lf 1135001672419278892) (lf 8389107757) (lf 8389107757)) (node (lf 12765696388194831515674) (lf 117653784674358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 8053981274) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 303109) (lf 3506487) (lf 1022405086409916438) (lf 303109)) (node (lf 127004935774371) (lf 1026943869269082208) (lf 1153030366324899862) (lf 127004935774371)) (node (lf 56630687948871) (lf 1135002771930906670) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 1008908578629353530) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81604190059559036492267526) (lf 3457387) (lf 124808529903696) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 1026907583170379806) (lf 1153029267484344352) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 1035923579860729902) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 1144026463994773580) (lf 7315693645) (lf 7315693645))) (node (node (lf 963857191877664902) (lf 86870479208478) (lf 6936768482219049484300) (lf 963857191877664902)) (node (lf 93091568025196665124454420) (lf 1008893184392773662) (lf 1044953873154637912) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 1144037459110920244) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566565) (lf 1035944470044786772) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 102263507599418) (lf 7674539170375017906196) (lf 34636696870935)) (node (lf 4228341791) (lf 8412553061706957799468) (lf 4228341791) (lf 4228341791)) (node (lf 1024097) (lf 1035951066443415606) (lf 1024097) (lf 1024097)) (node (lf 17249059068) (lf 1135030259722158176) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 204817) (lf 3195205) (lf 1022424877887946778) (lf 204817)) (node (lf 11879653543) (lf 125353252028516) (lf 1153018271965249562) (lf 11879653543)) (node (lf 5973286983) (lf 8412553062806469427246) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 1135009369001230394) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957263) (lf 3375481) (lf 1022435875822960708) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 1144001175226859550) (lf 1153049058962374692) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 954865381221548084) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 963883577471844430) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416458905) (lf 1026915281966759980) (lf 1153040261258608652) (lf 12416458905)) (node (lf 34638710399003) (lf 1035914783767707678) (lf 1153049061244076102) (lf 34638710399003)) (node (lf 47834326425623) (lf 102260621656118) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 8412724221582542372950) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 1035940073541779532) (lf 6936768486617095995412) (lf 105014032031887)) (node (lf 69823216672799) (lf 927836088755142700) (lf 69823216672799) (lf 69823216672799)) (node (lf 139653010866382) (lf 138546787582006) (lf 139653010866382) (lf 139653010866382)) (node (lf 3383707) (lf 1144040757646000230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646745) (lf 3342673) (lf 1044959918857977888) (lf 1646745)) (node (lf 3959775243) (lf 139646903238776) (lf 8560262112390119358490) (lf 3959775243)) (node (lf 15638077641) (lf 9298086850338686091310) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 8486457149184428113996) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3408255) (lf 1152999579327774732) (lf 14027202705)) (node (lf 3288719405) (lf 918821191442595870) (lf 140749837828144) (lf 3288719405)) (node (lf 8265082710607389065360) (lf 112158239719476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 113257751642190) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102265185853578) (lf 95666438012974) (lf 6493947546356924235790) (lf 102265185853578)) (node (lf 9224227823600260169882) (lf 783720899202629676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882073) (lf 954876376337989686) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007707) (lf 9372081014206750490710) (lf 1007707) (lf 1007707))) (node (node (lf 88521290481808) (lf 963886877550231636) (lf 1153035863748902932) (lf 88521290481808)) (node (lf 175926021685280) (lf 1026915279752085548) (lf 175926021685280) (lf 175926021685280)) (node (lf 141302345441489) (lf 8265069188806141919290) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490077) (lf 1022425976460066828) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 101165002678292) (lf 1138823)) (node (lf 125905692598437) (lf 125351037190149) (lf 7010555464011580047382) (lf 125905692598437)) (node (lf 125908377182403) (lf 1144008871808729132) (lf 125908377182403) (lf 125908377182403)) (node (lf 134705812644005) (lf 963872582892437562) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 112711552835723) (lf 3375461) (lf 1022431476434206768) (lf 112711552835723)) (node (lf 103915460059301) (lf 783713202621235230) (lf 1044936279357980704) (lf 103915460059301)) (node (lf 112713566560397) (lf 1144009971320176686) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 8486511192379956658252) (lf 1958059) (lf 1958059))) (node (node (lf 954846693886673028) (lf 954849991481524254) (lf 828750301761896460) (lf 954846693886673028)) (node (lf 3691421747) (lf 8486457123895660675102) (lf 882809992917844030) (lf 3691421747)) (node (lf 5973385299) (lf 117655797940276) (lf 5973385299) (lf 5973385299)) (node (lf 2056419) (lf 1144030862041104468) (lf 2056419) (lf 2056419))) (node (node (lf 172045) (lf 116557158711350) (lf 1153025967741452302) (lf 172045)) (node (lf 8389107765) (lf 927836086473244716) (lf 8389107765) (lf 8389107765)) (node (lf 794715) (lf 117655261069366) (lf 794715) (lf 794715)) (node (lf 14093884496544902529086) (lf 139646433427546) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3440955) (lf 1022424877619511318) (lf 1351813)) (node (lf 8486285992611741450374) (lf 123153356161029) (lf 6493974574551758274586) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 95663551856686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 8486529196882861523002) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198713999) (lf 3408241) (lf 127558584041576) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 1144001175226843166) (lf 1153049058693939232) (lf 8707709974640019669132)) (node (lf 12322920480632667160590) (lf 1135002771931463726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 7896161339924160348238) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 1134993976576671774) (lf 846777894411141132) (lf 2214797335)) (node (lf 34638307581975) (lf 86869472395294) (lf 7969930291925018607676) (lf 34638307581975)) (node (lf 134704470204565) (lf 1144039658134208564) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 116556286525524) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850933027094542) (lf 102263507779642) (lf 828750302298767380) (lf 10551816850933027094542)) (node (lf 8523341879) (lf 9371783753541599313964) (lf 8523341879) (lf 8523341879)) (node (lf 1024077) (lf 1144037459110920246) (lf 1024077) (lf 1024077)) (node (lf 17249042656) (lf 9298194966416557129828) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1187975) (lf 3342661) (lf 1044959918455324698) (lf 1187975)) (node (lf 12416524453) (lf 1144039658738401380) (lf 936849887898239002) (lf 12416524453)) (node (lf 7047028805) (lf 9371783754641110941742) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 7896134317226884448332) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3473785) (lf 1022435875957178438) (lf 3288604689)) (node (lf 105015240155279) (lf 7896044219945569435678) (lf 846777896155971622) (lf 105015240155279)) (node (lf 62127843434513) (lf 1026922976333217844) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 1026933971449757774) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 828743704826249230) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1134993975838375966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384979) (lf 102262098051126) (lf 14564384979) (lf 14564384979)) (node (lf 17114783975) (lf 9298167937122211463254) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546511) (lf 1135019265209892940) (lf 846777894948012052) (lf 10671546511)) (node (lf 140200551866527) (lf 954857685043019820) (lf 140200551866527) (lf 140200551866527)) (node (lf 139652339712158) (lf 7822338323837052616762) (lf 139652339712158) (lf 139652339712158)) (node (lf 3260681) (lf 1144052852273938552) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1812062219) (lf 3424599) (lf 124806919127076) (lf 1812062219)) (node (lf 11611234443) (lf 774706000816341022) (lf 1153011675298037792) (lf 11611234443)) (node (lf 6107537483) (lf 8265096203806836424750) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 9371900864724097204300) (lf 909411) (lf 909411))) (node (node (lf 5570224147) (lf 3539327) (lf 828743704692031500) (lf 5570224147)) (node (lf 7583703087) (lf 918821193455861790) (lf 1153024870511509552) (lf 7583703087)) (node (lf 1008921229187940496) (lf 113255738097716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 1144027563506466894) (lf 958515) (lf 958515))) (node (node (lf 2214813709) (lf 8925921332) (lf 6493974567954688507918) (lf 2214813709)) (node (lf 499771) (lf 783720901215895596) (lf 499771) (lf 499771)) (node (lf 103972048137830297449857048) (lf 113257214492726) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 123153356161114) (lf 2056379) (lf 2056379))) (node (node (lf 1008894837821472912) (lf 1035944471454072916) (lf 5903651740395191353366) (lf 1008894837821472912)) (node (lf 1597507) (lf 1144008871808548908) (lf 1597507) (lf 1597507)) (node (lf 1153045214162190496) (lf 927843785873408058) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522847) (lf 1022399588314824718) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 1022420479438716948) (lf 1597579)) (node (lf 1026915284114751620) (lf 8926396506) (lf 936849887629803542) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 95661135921198) (lf 125908377247941) (lf 125908377247941)) (node (lf 8707908163813707907236) (lf 1026922976333479994) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 140752723509296) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 783713204634501150) (lf 7969840204539308245024) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 1008901982096457774) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1663147) (lf 9371954907919625748556) (lf 1663147) (lf 1663147))) (node (node (lf 47832446984211) (lf 86870479028254) (lf 7674566187574735667212) (lf 47832446984211)) (node (lf 3691405347) (lf 9371900839435329765406) (lf 1044939579503476798) (lf 3691405347)) (node (lf 46734814781461) (lf 125351037190196) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 1008922872817385556) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 126452763508790) (lf 828744804740546580) (lf 1302559)) (node (lf 138551150198956) (lf 1008900880973873196) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389353549) (lf 123151745499190) (lf 8389353549) (lf 8389353549)) (node (lf 141304358887615) (lf 1026943868396666976) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 188423) (lf 3350935) (lf 1044959918186889238) (lf 188423)) (node (lf 1384489) (lf 1135030260326170720) (lf 7231844337501482516506) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1135002771930923054) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 9371972912422530613306) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600770206283894702214) (lf 3506545) (lf 17181925560) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 954849988058726430) (lf 7010555471708161441828) (lf 26941189316623)) (node (lf 16040730831) (lf 6040240180) (lf 16040730831) (lf 16040730831)) (node (lf 16980484301) (lf 954876378217087054) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972959257) (lf 783720902222528556) (lf 972878683977744396) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 1008893186003435550) (lf 7969930293024530235454) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 138546787516468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 1144030862041350228) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 1144016568860000314) (lf 7674566191972782178324) (lf 105014166282395)) (node (lf 34638576148527) (lf 918828888023990316) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101255839) (lf 1135032458745249846) (lf 15101255839) (lf 15101255839)) (node (lf 3219847) (lf 1144039658134306916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187973) (lf 3342663) (lf 1022413883174158368) (lf 1187973)) (node (lf 15637881001) (lf 1135033558861054054) (lf 1153024869035114522) (lf 15637881001)) (node (lf 13490512069) (lf 8265060175009817395246) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 927853680941187148) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715087) (lf 3375485) (lf 1044959922079203408) (lf 10805715087)) (node (lf 105015105872015) (lf 8486340030305348829214) (lf 140749837746214) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 1135009369000722484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 8412724217184495861838) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959644171) (lf 918829990421299246) (lf 5903633721598635327502) (lf 3959644171)) (node (lf 105016045559963) (lf 9372080983420424912926) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441649815) (lf 954875276826345526) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077785) (lf 9298185951520720978006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270367) (lf 113258623877198) (lf 1044936278552674324) (lf 270367)) (node (lf 1144019321196232862) (lf 954857687056285740) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510223393) (lf 8486421110491804434490) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 1022401787203895308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624254603) (lf 3227993) (lf 1022435873675477028) (lf 13624254603)) (node (lf 12550758563) (lf 8264916051025648255006) (lf 828759099197227040) (lf 12550758563)) (node (lf 13758980291) (lf 9371900848231422787630) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 8486466156383682871372) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 126452897726469) (lf 8559955859918876213260) (lf 14161191059)) (node (lf 7583703081) (lf 7896134291938117009438) (lf 1153030368069730352) (lf 7583703081)) (node (lf 6107619411) (lf 1135020364117164084) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 8412679184486756958292) (lf 811059) (lf 811059))) (node (node (lf 4093861909) (lf 8926216244) (lf 7674566188674247294990) (lf 4093861909)) (node (lf 68723570860085) (lf 837764092583641132) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622493385) (lf 116554273030198) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224719037) (lf 125351842578522) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11476967587) (lf 1135023663256404052) (lf 7010456384819777716246) (lf 11476967587)) (node (lf 13624713411) (lf 9298167914032467279916) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 954865381624414266) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 1022424877082640398) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p35620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x345c27f815b0b1d0b263bb83a9281623ac3e788b5040634ec364822f13120b24346847d19de348c35484390c7a1bbc312859f1a861e2c1cd82fd171910e634686032812187421c87050c650b261d4940b11e21f1c43b882b0c06088c164842b087a345c6628121067e1c042aa540b8d924fee3b687908c4b1cec39f8d430b363432164c22f095e2e3435583a90d921db411186250f2223ac47987cf0f9222d440b82c9185a0b7c9fd54098d1a11f4241861d0c3e1cfc21053fb8eee1a8425784cb0d462e3426682fd0de1080e1018ab30e9617f4364876d04460ef43c888f10f8e228c315863d0c7e34d430088192816350a9fac6bb0d4120662d18d228c4b1b243b6826104ea09ec5c68c2d05e20f449fd4203a7ea18944c6820326d61ddc40c827b06ce08bc9f88d23280e2e3435582ed0e9618943648313074e01ac334940911d61f3c45a86ef0c7e34d4a06c60128171cec35c861ca8131db49f48790a80f0e6ca02c5a31a854fd6312898d040608ea40cc3d30475080e3a586250bfa1b243b6822f044626344c48069049e094c40c93f1185a08f400e860704061e4447888f30f8e1f2445188170c564fcc31f8b8d1a6a1af415984af0c3e125c04e53f1817609ec1e982e69033093c11783a9102a30b405d879f84f60b9a164c22f044612bc5c6826305e21bc416484cd014a132a257c6010d7a4f1a117c4af1a8a1e7c1178c2d102b0f34662422fa7e212bc6a293ff045e350c12682530d8a088c1188d3b1a7a1e3c47887c7114620523cfc6870d224fc4129824d045e350c40c86ad0f3d20d69f288ea90331a1c34893f104a609341178d43103212bc6a293ff0ed6093c36286970f2223ac3e788df0ef60dc4158839917192066392872f0c3a34d240ac6c50d221a1c2fe862b0c7e1e7e69a861d0e7e34342cd8d22895f08bc6a193f1049a093c03486c50d2e1a1c111898d0dc21b8c36d8cfd1a7a30b469d86a7198a08f400e80c1076612bc66e88150f3e0f5c55982f7015a463240acd3d0dc630b417b879d25f512be3a9876b04d20c74257835306e20e0c9fa44af8bfa20d441c87c50f92204c45088af059e18b425786848f9b1f3440c422f931a08bc40a8d450dc61b6c11e4815a7fe20549f4c3b7198920563b693f1049a094c9f68d350bf61b14111879711e223cc3e387c91146205c40a8c2d046234ec69e94030c5520569f48d3c845f34f49f8822d185a33141d9822f1a761d4c126825327da34d42fd86c50446500c9f4862b102a4ff646a88a2a7d34fc436286970d0e088c9f98b8d27960e6c9f453f384c60bc416353f18d8a088c9f881fd1a464ff461682330dc634ec69e8d450bfa1d2c9f98d4328064fae9f5862aa80718f431f93ed1a694fce69e8d3b0e9617f4362878f0b3623c468687c7114618ac31f8d350e7e4fca9fec98d05764ff46a286db04755006217862ca7fb348c9f893ff27fa0aec3b781fd0d8a1a5c34382231a7a33141e6879711e61f2440b9401058e098c5c682b1056e039c18854018d2e1a1c17682f127e94ffe3a78cc4a7fb348c3b786c504464fe45c682631a7a331417b83cd27f71e5c9f082c6a7174e2c3cb53f986e2168c6a1839b19ba05849c653f7863a0d4a9f9c6910d0e4fca9fac2b117194fb6348868727d91e3e3b6878ea7e718749b88622a7e326349ef53eb8eda4faa9f7c73d0f054fb639d861ca7d7228c3e388f10f1d4fa666e93e784d20bdc16353e591da237a9f1c8bd102d4f8640b88bd11e54f7e11a86df04714f7601993d302291f5e45987d6a7b70ff422053d9806e09340fe821ca7af03ac0fc53d58092093c1698234813700cc150809aa7a703fc07e8722a7a300d40a580728c63180c31886a0a79f07f410d53cd8096100c23e843ea797093c12682b0a79341a4226906a8987130c201843ea78f1ddc13a86a0a78b1b749e1c47d0d414ee613893b8a77f01249df53c181f6052c08a53bf8472009422153bd829e07ba9ddc461097613d29dcc6df05c94ede025846500e54ed695b86eb25654ece1508312a7631e8494453af8c061dd43ab8722a75b0a9c9d153ab81f604529d4d3a3013a1b0c15853a781ca07ba9d2c46f0cd14e8e019809aa74323743fd539d80924e729cfc24d009207f411c539d8472004c039539b8092093c11d485991b62162274c4e900e54e663b986b90e761e129cbc76d0e9e0f3c3cb539591be1f3c41988c106a619fc381466f8cde19d438183532727231446a8836a72303e408c538f91da20ca279c7c511dd13b6276806b09e54d6e177935aa71b1db41e386d704d21e549c5d37b06ad18462fd87370d6218429c4c68f06cd186e300861aa70f0da41b5870d0d1e1e2a9c2c7eb119a1f928e3c111238d4e0e47b83f110971f34425538182c60d6a0dac12103694dfe300841f0c454df639986b5072a1dea9b9c3550dee4dca9bdc8ef26f3238c41a537786320d4a9bac7730f1518461078610a6e70d5c33a877aa6e311ac334536f8fc2236c43343458d0a23bc47188ac86870d140368342a6db1c9c359877aa6d70c8411c53698ad61d1c9b3c72d0ec94d963b7816306ad4d8e17786d707760fb43c8936190824d7e47688eaa6bb1cf43c5535b83d60e341f853598f9623d20fac38d012644620f9c1f300ce07d29abc403088d198e033806d0625198633080710cc5) (ReplayFast.packedGroup 6 0xbac17187fb07e20744331811502f620560c691ac8f8b0e6c5c68371040630b436286df1a7a34ec35582fd0dde0fc4a01820903220a423cac6630b0f096c1a542038b0e2acc691820306e2205436b876d03be168c6a1839b171a0bbc9c187948407348ca1387c51a86167c67786c31a7a080c5c647c5a84e205436b876d24f622b43e288ef0f29509e3bb85a3284e350a9fcc47d093d4e262358072a4f71a8c35f86c10d7233bc5c68d3508ee098c2fd8684911b1ddc3c387890e1a4e222c3c8150dae1db4662874f0f2e23bc3e2888711d61f3c42087770b0e34ac2e185bf19fa348c68b888d08f213fc2c7815706864fe4a18827506d6072c0ec8187287e05ec93d543fa31e0afc1f654318eda1b5c40a8cc50e9e1e5c47787c511d61f3c42085871a56221c69185bf1a2e13fc2e18cfd08f2163c5c682ef071a50c29fcc76d0dae2054662874f0f2e23bc3e288eb0f9e21042c38d2b110e348c2df8d1709fe170c67e84790b1e0dc49fc8b8d05de50c29adc7d700a9161e69187770b2a164c2c88d4319de34349ad8586a87b0964334455389fe154aa1dc7cf101150e638a8366a86f1b243c748af915e1a12a1ac1df024202b40db48e18f8a2382a19c4d10de150c60bd83f0a85f09ec350542d86420c8c31286a0a857107c24f54298e1a1c8429e5427a6ba2632442c8ed110950963b68794a84701ac03781f0a843506c662541f8daa1e529c3c777270d507647088e31085506e3a78792a8330f3c6625417820205aaa0ac10102614d6e1cd935b17194fa69f48794a8271cf429e45878d7e4d722c1c58300de161a187c50b0a1a009a185c30f00d20c2aa02c7ab2809194ea098cef0d7e194aa09c5a11a4508b611682eaa81f1b5c3b6874f079a1e42241c4850906009aa04c835280f1db43a586cf0f2118b62fe862ca7ff180c36e843d0eb618ea9f9c47d28214fae1ea87a8a7c3094c126861ca58f180c3038236868b0d143c748ab8f9e22ac342488d816634f23e5c7cb111926362ce8d0c9317168467747c791c6221a059c65301664f640fe8989049a08643ddc6bd0eee0e6c39d878a8c4b120423f802689e713cc44342c9804605aa135c723045f02242038109004d02ce11180b304ea09ec5c68c2d0d921db440a879527c24fca059c0b30d9209ac5c6822f19de13443548d2305921f3c45a86f105da503c2fcc39b0d820ac2117cd2304d62e343618777045e088c4c689890bf21a84240847f280e0ac415b93cb01ce18941028323004d18963bb836705a60c42135c6c904d6088c05987bb0bf2348c10186c90c4a4ffc3e3462591d61f3c45a86ab0bf618923e3c8eb0f9e22d405987bb19de348c1018777045e088c2fc86a108fe120423c86ab0d921f1c312cd350c4a187431e87c985fa1bba3e3c6c911de1f1445686ab0eda1a141318c2d11e21f1c45188870eee088c4c68989131634ec119802706464b1c1b783d30f922aca963c15701f604242c784fd09fe165c2d18d0d1a2e34ac6a192bf8e7a15e429e498b8c7e18aa2fcc6c90bf218043018d351a761d2c31f93ea930f4ff4478420399de1aac364876d04d61afc6a188eb0f9e237c1cc8202902f1814303802684071afc35d8d43040634d23e4c6c905fa09ac1de838d0f7f077c9c147bb8d561b2426882fd0de222d43e782c888771d343c742c991d609ae9ff878e84cf1afc3c440b384d61b243b687770446099c616827b198a1d3c1db879111e21f1c41580b305fa2e343df8367062a0ce2101c72f0ef502ce117877719fa080c69d860304ce30b413d87c90eda1b2466283b70e9e1e4447887c7105623ac3e788b510820d0c119826b0446502437786f10c7a0b243fd80b306ce0dac18a8715067e10ec31940b3985a116c67e878d1316261c1b883f101b201543e887bb0fc2077c55980b30176465c2e187b48ff71ddc191836706de0dc40b283f103be2aca3e4c6a30d521a8423e8cee887726344c4843b087a009c68b816702422aca3dfc39b0ca720646a14267a7fe099a21cc8e111c622da133c3bb05ee0aec13586c90f1a1db4111898b130e1e4447588f111e61f3c3e387c9108222d4415881727e60b1c1668b8d04c219d413386ef0de2116c0678439049208443fd87bf0fa60154a048cc488734afc966824f06221ebc07386c107360ada164c249258d09ae67e82031a761b243b6822f044626244c5898707520b2455983d3185a331417b874f0f2223ac47888f30f9e1f1c3e48841116a20ac40b93f3058e0b345c6867504d61bbc378863d08b6033c05887e10f761f44a0480550ca634d421c84aea8130cf409b83f285934ffc16442dfa6be22d2164c3a9040634ec30186c90eda1ddc1178223281623ac47987cf0f92237c40b82c91a6a1a94a0482df19de50445c693f3185a09ec35086bf1a861cbc1c7877aa8231b0c9e342df8d4a17ec69187770752502c47987c9102e23c43e3887711de1f1445688eb0f9e22d430186c90eda08bc11184770d0a0984350859f1a861b045c693f3185a0b7c66282fd0de21334265842b087a345c27f81210aa950261d4940b11e61f2440b88ef0f8a221c1018d3b08e61a3423e8485090633bc6919409281f167c6a154098b32343439e86c90eda1ddca048b8d07361e2aa04c3a90c061ddc111898d13124fcc6168233004e143419187230eb6)) (q (ReplayFast.packedGroup 6 0x10c2194435808610d2218c043086110de02184368f271db43c9462b8bfa18aa405c8e31015225647188988fb323b43ec487591da227a436c8ed10e9209e47688268fe323b43f848539166214a402c8b310092176459886c90a322cc42e484d919a2142401c8cd10051fae46687ea906321344184825909a2092408c84d10211fde42687f690f7225443d47f5912a1fd23f7c8950fdd22be45e88ae915322f445d487391aa234a410c8d51041215e46a8872907f20fc42b4893907e22a2441c83f110521be41f886e90bf20fc42f481b9126206a403c893100d1ff644987fc8f7b23743de484f91ba213a283c8db0a0d1ee646d87b88fff236c3ff470391961c0a438c8c90e051f6e46387028fb32304381468591621a12283c8710a0d01563ed80548fa71f6402a47d18fa601523e1c7d100a900363e1800c8f831f0400647bd8f7a00329c5c3c70dae1db40b08269271520f641e884d11ee4feaa5ec3c902c60d54380876d06ae1a0c37e867b27f652ee477888791c6221c2c7541f8eda507a1a9c77106a50d6e3b8835a86ab1dc41aa43598ee20d629b6c76b26d9163e3b7858e8c1f17ec30754b3808a52caa32c04728c933160228cc4a7bf01249ef409b81ce026a9aec77326b94f8630093e0a7b7012c9ed45f984ea17e29f8c6e527e15056023941484cf1dcc13354b98daa10ea261c04b09854f3e12693cea78300d49e053ab806a4eaa11ac049046908de02482368473012411c423d809208f2221c04b0885111e02584468883012c220443f809610fa222c04b08894d5e02593568f531dd43d4423b809208ea10dc03704354dae024936a86df1ddc1b747878ee61e1a050c03301410276019809c840f181c10344098c0a102208cc0350231045601a81148183011406040c5808a031231dc6030c754e4601a93908257011c095412d808e04b2098c047026104be023812e8187011406140bd808a02f205fc045017d027e019809e814700cc0514117806a045a094c047025152de01a811a8c3b180430e46218c02188231cc6030c7118de30186368c6b180c31a46338c0618ca10cc0370431088601b8220843b00dc10e421f806e087a211c0390845108601c8420884f00e4213442580721092214c03908510d9e3bb836686d31ddc1b4436b8eee0daa1b6c77706d94df63b5937c8c3f180430f46238c02188a3c4c7730f111e163b987848f071dcc3c154af8ed652ba963c049258d1ee63dc800ca96b02f40419359810a1a828ced19d05ee0bf45bc519d99660bbc60a51038886181420287228a23440c8ce817d23ed143e2878511004d219634d86990116205a3cbc76d0daa12cc3cb935910c952ce04280bea963011402482e4a95f1dbc3b88e26a95b1ac4107828ca957181c34d821d056552a68cb82bf25c1529e8f0817524b552960a881f8a93b527473a859d1d21528e0a98340a943446c0cb91baa1d345ac874817d22a5527e00b801902d552762d985a11e29526e0ef81eb168151f641e884d28f950ee9af889691d71dac4754833a87620caa4cc72f0d5a1dee3b5877aa92f208c407c8bd101d52561db8942a92705f4822549180c2017ca47c5e703ed52369b083eea5b3089c96c548b84d24fda9bbc26926ed52268e1817d2245521e14986a0a7cb470c891817d248d23ae3bd93e511d5218e45e8862a90b520c88c817d2475520e0ba8189221d5206474884b07d950263b594090ef5226e107889aa8ff0c64195547d91ee501aa3dc32b113b227445e8822a8f309941ba93f691371cdc2fd86b105de098c1c3860f051a226c46a880ca8ef0c5c19c5393a7261c0aa3ac241211951ce965860b2651228e9c7884090c3228c46a8860a8e322f444e47e1807a236c3f080b08fab23343ea8054a8df10ac26542d385a608daa36c87d0fcf236c3f3546b914a222a461c8e311861c0aa34c4ad0a962772a33c0f3024951960a38128a8c70cec478882b91aa20aa5c7c389071a2e3aa30c737118b23544628702903f238c40f487f919a21faa2fc8db0fc15176452883890d321a43eec8dd0fb9516e5178a3100e5516602a821327421f4aa2bc5770faf01543eb88808bc3116409f85e10aee138ca2ac87f119a21aaa29c04505d5295e52a8a5700e551469b083ec82df054c039416d82de006c0b6454386ae51242c7453b8a761c2c2a1544f880a0ff429c544d80de13d2a25c323064218929f5c7750dc64faaa24c83d109a223aa23c7750eae1b6c3d454458ee20f0ca0d47cf8eaa1f3a9f7c77327dd510e2cb8d2aa88303ac0fb5439a8721ea2a1fc8890aaa21de46a8876a863225443243458d921d341a25427909a20f2452c8bd114923ae47588330f231db43c886fd06a550869c788dea7ef1dc41d593f6a83301c41895403875e4d92a00c1c103e54fa63bb87850e1a0d9a93dc5fd280146b6a0c876d2841331607080be8f9f048419f47c5885e18a23c5c5e30a71080e31f86ee8167080c616827b0eee1f143e78ab307a60dac0e88777040630b413d83670e1a34f405982eb0d0e1e2a3e7c3bd03be34f466286c1171a0e343e74cc58f8a1ddc9ae88ad9a1a1fee2ce8d228f8b0dc41cd8b8d0f8a2acc1de81df1a7a1f3e3b686c905fa4e0c9f447c587360dc43b68cc5076e506c47587cf1012210445a87c5040630b41e98b8d04f6262469e80b305fa) (q (ReplayFast.packedGroup 6 0x1a54252562b8d86559ab14c5d903f1589e0a8858aac4b4e3ca2cc84107dd191e01786470c7e51623f0c0770fc1588e0809464ac4303ac188806d03f1587e07294a4ac3b11443ea561b80e20c42ab0d561283a5866353873307161deab0bc1212b6248cab0ac3f50dde22a442356138d1a1a7c1585611892a126c350560f827a03cc2a581268a6314ac2988722ac1b01a4334560b820e01ec1b18170ac1322943ed5607820e1c8ab02c2010439580e12682348c331864335560180d2199aaffc0fb022d57f603d809cabf713d4afcc0670b1557de03c80dd017d1e469af938f0f2157d6421884126f24d7c3c855f38ee21be4457883911e61e4237cc6f90dfe57c69fd95efa6f60d4aaf6c255043957ae12b821aabd30c5c19555e7834e04dcaea80f50fca1fac092538980724e22af2c8730ec5578e39a87370e523432af0c3891a89577e3b7876d1f2d57763a487471b35576e3ec88ceabb31bf41a955d7819a032c94255d580ee02c2ae9c0d9019e45da270c0672745136e26d805309c1574622c90dea117435c845862721c5573e03780710691571603495c4ab9b13fc27d8f16ab9705141a44bb5ab9630641bc8bb4ab970e3c1ba8e4eab93571c6a287391e7d571e395872d1a1d57160338348859709a416555c380de0d22471c45f11c51d2e3a5940729aa570643988f0842307ec10855bf853e086aadec01f274556de1c483eeaa2f0db4a8b8368ab0f09d4adb9586ab770534a5b55b984ea0daaadbc70d06d956d6191836cab67039405155b1828604baad7c0df018556b636e86a0ab5701ec0b555a9904e2072ad3c08102d5569636b93faa2f706b48bd55a38d1e0db2405c80b1085568639c959f862e5676088832cab170ed4ac554f38bfa53caacdc3d504f64fac38a836eab330da41b587150d2e1ea2acbc31906e60d52acac1211c29564e0338310ab2309ec1b7558f8dae3272ac6c7430f25562e09087552b0523061ea88c0ab130d0c94655878d820e6c3c2486981aa138c4348094ab0b04040955583862e0ceaac0cdf5099e3782464c379119155fe1348542aafb0824198557b8412183aabcc6dd0eb610f4319557788e219aaabac20f0e6e183aab9c317118955c6341835aaadf0f443c9556d86fe22caab5c745118955a613882e6aacf09c43505565841e0caaab1cced099e33eaab0c38b07dd557e23c86d9096d55761b18722aab35564955555b87224a8aaacc35f248d1f363e68684aaaf01e401355558daa4e5aaa0c31d2a81554e3aa87491ec95546090842f0aa9553e0a08128aa9b0f0472648ed8db223b2aa5c63d0c6955264398764aa8f02b436c82caaa8b04c4a0a810306d1550e39387311e6d550618b8cdaaa7f04842a9553d89fe13f4781553b863a0d52a9cc147025d54cea998d3f06fa392aa99c397070a336aa87c8250e05519e23e85d0982b18f430e48c18dc609ec460439987320e5c1c98c14873334fc1cc8b8a95932b24a338dcd077a3694a87953303be37243a1879311ee212c2d08d690d7e54569ae837107dd519ea9994670f565452a87d50f1b4954de03581f6aa6b1cfc21155339b96168c6d255318d06163aa97c14f069154b62098538aa57019c27b552982b20d52a93c35f02d90aa615486a0aa4b1af4311552380ce1632a90c37504ca0d5aa8fc6e50d4154764398836aa370d7c1ee551984ea0d9aa8bc27b07c154566d895138b2e3692a88c0830189543603e93a2a8cf3694a33950caa1f16746c3550d9b4a168c6e594350b4235a2a85c3bd283d10062008420aa131ad41c7877aaa0f0ef43c95505a8e21832a81c63d085618caa80d32b0a96488aa7fc5650ec153f641a877aa9f71b7c31954f984020862a7bc3fd087d53d63bd942106a953ce43d8870a9e31b6c3ab846308e218caa77c6db0eae18ec31982530cd5519ea3385a31b95519e2ce9466a9db142429c54eb834248b2a74c4230a71539e1298234a9cb052c1a054e3881e20fc02a54e18e521832a6fc7c50ec221d643a88cea5634ad4958854b2429106e35d841b0c35531635c94c4a9bb020405e54db91c22342a6cc0230881535e12f8664a9ab1ca43208762a9a71d944398888914f11e427f88a1114e1f1ca18887b0b1e12dc0d68554a9a30b9c17482790471533e0a58114a99b09ec1b354cb81020312a64d3d30229531e20f85388fc71ef43f154c58e76186aa61c41f0a1215e439f8538a9831394a5fc47d28571aeca1554b5810202faa55c6bb0e7e107c30d54838d724fbaa33c73d1b0d50e607180c2a86b1afc3c1541b81da07c29eec5590b154ece35f84a4a7531cec35c8782a70346040d49168a6ef09541105373820204a29b1c25d0cd123b613188ae91c70ff422148dd8f721f0a46dc5690ec123561da94348a871dc42a143458eda0d12469c0452969233630094aa919705249ee467180664ea2337c6710cdd23263b59372918f1db49b145e181b217823e2c7510f8923063ba9438917b1dc49c048bb8316520a459c77126ed22c601f946685a70124169422d84f208b244fc76d2835046e019811a9133039c9d943578ee20d5a306c5fb0c1918a62fe8628842700bc1094211805e0842207c031081d02560158094824f00fc0934125807e0492091c03f024502be01e80ae816300f4058422b808208aa114c0410451104601884108867) (ReplayFast.packedGroup 6 0x3c04782572585ae0c42b91c01700ae0272b90c14b0b0d426e03c80c0a11b5a3c3775083a106426c121908ca107092c1229082ae03118cb80571fa046152c806571d830241123edc3430fb55c5e2fa87828fb71c2436087db0f0559d60e181ee8fb759d42f687daadff0524a5b56eb8c02180c79b8f319e5218fc7984e6f9ce639bc3208e6ca8db0494a368572aceb59d483056d381f60462b3ac191031a05ec7f490191462412a7cec63f1a7928c69d580592dc523360a096d28fb728c436087db119a3e74b85906eab8711343e84f9d8c02180cb7f967503f201bc0368667216d23363ed8a31119a1c7430086070c0a1c2436090612dfe59d4a5281f9216601bc0368149043a14f480c84250a465bc478c47db946223343ed86010c061b04b7595c320de5c5c51886c12dd61f6cae1906f119a18047ce55c38c02180c12f95c30ccd28c61a18a3084af18043038256946328c40c88fe894635c2c46687db068628c2b8dcf9d2e2f5c5c7cd4f9d8c8219147ce5719a71e2072518c603216e28c432097178c9e3e8a518c601146206340bd90192dc6412ab84c49f00360272466c8cd2e115c563059066a073010c01f9038ae1f06348134f018c02180c78086411dfd2336360970f119a1f6c38e86010c061c24b7594a503f201bc03681430292199c29e9713216615ac2b88f011dfe190485b57138e221c7430186050ac65c4625d8440ae1f180430186070d825c24b7596ff2cea52940fc806f00da052410e86670d321c7430086050e1214f4212849f2e1e5c44867907f21ba409c246860b0a4e39b2b88c5db215d5c3e86f85db21c55c362388666ae1307acb84570b8c02180c330570986864182b83c7a10f695c162ef85dd21b95c0e869852521c9233602f806901d203bc46657018c0618142ac8442adeb4de41a956ef88ce108ab71c0352dc51f6e38486c10fb61c74b7a96eb2dfe59d4b7781f9029214f42d486030c02198479b8f291e6218fc85b56ff80be01840fc56f5adea018c030834b03d64182b7ac6012dea165cb7f8f8f0c7e3e02b7fc6031f115bd630186010cc25bd2afdc5cd0b9611b4afd56fd829652dab7dc055107e1042b7cc46701d2126427b56f791de4de41aa56f5a0de05ec0c696e520ae40a402c93aaade706340c88fdaadd30ec4b7456f1a0ee182c85556efacea5292b76d6ed1fc205ec0c68fdf2d7a3f6ab76c191030a065c82296bd20215baeb75814f00be07e2b72c17b2dc91ffe3ff87c284af095c10e56ebacea58d2b74c3b71aa15b9e0ad8e1cadcb415c0c6819120523fd4b71c0fb00f6205a332c6010c0601bc0368664aceb01a407580e51199432603481f88fb71f6c7d44f9f82c2565a3edcf770c0618043308fa51f3e18fc1cd8e311a56058482b816d0fb63d542e581d31f620ec486447db863218047cf87370c063e943a884ff0c7e1b1c352876f0e1217ec36088c50fb622e4a38860f041259d41cd8e3102c25b8ab3ac69b0d8259d415856e3911220dc2c7868306b20dc49ba56e181de13d2b6fc73b26e95b761d594791147228c1f856db8d921d0c9fd47d78fae15cab6cc6870d1e0b9ab6bd3d92d9a5b5635e861aada703e408a56d187fa1092429c853110109461288238ad9f03e40a0812cad9b07f410c56cb8e7a50d2b64c0e727455b1e127825d0c715b16190827f06cd5b0e0a48114a9cf18eca738632ad83188c12c861aad7f1b0c15b56bd829a4eaa306c7290c195aee07284a4ad7303aca5256b789fe163ab5ac3b7113e5526aa488f0ad671d3c9fd565dacba233ab58c25704415abe4678764ad5b163c3e588f529715aaea7e878ead53083ca8747c58bfa1f12b53c14302555a96a8484390f91191e1248646a9bf1b2c2fe864529bd51bea378554ad47193c3b053c58c064f12b50c163240d4dfe39f937ead3f0edc9fd569d8c7e1b1c3e4569bacc61d82b4cc81f11a15a5e9fd96958cf60d4ab49c82110e62314196851b0ec95a463b1968f90e622e2b46c2fd05191f2635587c8ad17193c37743518cfe0d44461568991562022b43d5c127f55a1618c88c311a21d8aa87d5e9062e543ab41c25904415a0618b87d8acff1b241d895f2acfb0eaca3c967b91460fb2b3cc2fd07d959de1328352aceb0bb437756738c7a52aab38c7ab27dd59be27293f8acdb0f3c0da565facbe23ca45bc1df077a4e0c9fd4895912a22dab35d5e511e159a6327860f2ccf598c3b156658a12162a306c64f0c19598e44a88d0aa0b541446b557ba8e255eab30c1512835597e45486eeacbb4d7c3c7565b8e660dfc3bd5659883e1502b2bc3c3186959562f881f0ab5b110c21f93cd2b5904160968103820a040c391565380f203749d1809d2bee02f4b28c47d0dca58aab27c2332c9b1b7c171564bac861f0a254c6870d2a128a250c4a90d1a128242ac32104fe0db208bc149022d1ff63fe8854ac93189c11556478d7a1872b22c42508421aec9e156438fce1ffc0918229033e0aec05e5641805603543e1481b8d1e1a7c25247d387f2103a181c7d310360c0a328c3bb075a0ecc6ae4647808200bc0fd864704561ffc3fc87c30ca2084ab1cd6390cd158fe07784f6ac7b03a427a563b80e258e6036858aac6f584427b559380da564a004c123001208a2b1ac14f03f158ce38287130a7958c60a896272c5f01ac0fc562d8d0e)))) (q (q (ReplayFast.packedGroup 6 0x5aac0bc339058e60569f1882cb027604c1d883ab1b19604e7059811876e352ac07c2f72cbd603607c812ab0171cbcc04968f2fd96026327974ab00f1d0c3a78d88b00b05dc1f8574b8d9a5d2ac01c6c3094d13a627584e8b0031d0cbfe47cd88f21f34aa357ffafd62152bfec64f2ff759acb6d57f5ab9e097c335565f8d921a94b6d864f2cbd5c661b9820f06f65c64a3f483386e61a94bfa883306f55fe6364838705fa5272a56c38705de098ca5657f787664c2abfac20f04ca5a32bebc8df0cf65f5abf9c163284a1e4c33d86790df6150abf8c465087d080e17b8202afdf1cdcbf6c64f2c6d5fae00e802102d55fa636b82f727065092b44c2f104c65a241475691ad221bbabf3c6b10e6e193cb1b96632ae94fa6360827527d15e6e1e696372f0b5704b6d565ba95a55b640888e8a9fb53f49fd5421acb65084ab6567786320df4a94437b86320decb3b4f258c9e3c92b1bc7490ec520f61bb883c914317f44505617833e585a22ac0e92c6d103e22a840eaeaf112cbab573180b65cc2b5ac7432d69440e025910288731a9c21c574b8d4e5e6ab1cc3752e95553e3a197848d0303e4aa743518d020d4237cc4712c7119de33b86f8afbb1b6cbee56b38d925acabbac0cf2ee902c606780b0a9bb115ca6e544d82725132108c241042159261229648a9ab1d14a6a429f81ce0a7abc1c4812f05186612c86188c1b1a94306574183a25d023e2c6d10f89561e1cd9586ab7f0954adf55d7819e575aae9c0db2ba522c609a88b085a7093c169411b8292046abf2c25b11315d4e03c9752afc70524aff408381c2020ab68c45f2da1426e06e909aafc31afc9ae54f788be53da9edc45f27b54f3e01b93ceafbf1b9405d82eaafbb1d5ca7357db86e60bdcbed548187160bdca409618a8ff1cb4a3f57d99e3a1a9478c86ab17b21a9c79096df07363804bec8f1d0d4e3c843558bd91a0e1a9478c97dd1e463c7c39696df0736380418c83710e761dcc30086a91cd61a8c33a8353106e4e3c410884128fe0fb410482ed05ee188c63b86e304e258ac24b82b2afbb3c743538f210d4a3c649d4878d0f695f6e1d6967b2e9d5f661d58d80afaf4e3c1a957d583be0fbabe9c1df25155f46b668f0aaf9f06341f7483d8762058441e83568cdb19b433a95f0af9b11c42c6416f84b605babe5c6df0c6d0a7e12a829f06255f2612a821890a7176c42957c781d2028abdec73f0c411ff622b860b013a4e8c244828308221ff4bde57c58d7e4dd2bcfc3732f3d5f0e23084bb088914de29785370e4518e63ad8638af83008409657bf807e04e43ea57bd848a182c0fd8212af770384060808326b15ee607184c12f6f0744a5a57b58dca132abd9c0e72f154dbe9b784dcaf6303b40fc57afa9de1982bd6c1a32e795eae07694a4af5305342c657a78112021c35057a581da13dabd1c089090d5e869f08238ac0703bc27841fd83fa580abcfc3192e9e5c64196485388a61484246840f90a6103abcec6e307b21ea2b3ec3752cf910e617e950908721bc2bcdc2f70ddd5e662308440abf305240f742e980d657e2170c2e90d2e0b82bcbcaff1606172c7644aff8b8a16f42e08afeadbf1ae4b6f57958d1e4dd2b36d66d0fee5e4e47b9396af035e0424f57918c0a1804212578f81be52d2bc6c0e52f1701ec9d156cd8b2e5b32bc4cf0b2f0f16d47bc54df8ea215a4a6f57858e4e5aaabc1c09704ee022abc0c6c327461282bbfd35f29714af610792bcad9b168c2ce8f208aeb4d6c4408574ac0f10fcb66844282130424b03577d8cc24dfe35d937ea19301b4864429985321a82bbdc06d00d207babbcc1fb04515dde2318072aeeb01dc0585773898e0724afb5771833e07ba15cc19f03e10abe157868f05715dbe1a192e4aedb0634940576b80364e8a429c8530ae55da62358424aecf054c2388588aecb039404e576381ca4e8aac2c3fd08be10822c2c4690b0906ee0dd9584aec3118c21f575f83a2594abaec07901ba027249dd281032244ba49cc93b127201ca338c07b0ce15876021961caeb7004400c8072ac470734b11575980ce01ac2c585090b19228646188a10c595d5e02183f929c55b3636e863480fb01f403f86a0849b0934b6640b1895a02c2a6ec3f90c4e10ca0e7c1cf29b95d5639e8786aea703749d1575180660394039484f88da17bc27b443188960fe4218840f109e216aba7c373075a22caba6c7270ef55d2e1d882650f2152763a783b728a24fea16dd49d0b6a168c2db8e6885a30b4416d86a0ae930734ac2544d8a960492148c06728990a2e1458675052118662358618ae8f01ac03484252e8b009410e5743898e10faa9bc1512a6e589aba0c4c729695cfe033806b0b11020e04182d101815cf603b80ae917722ec878817921f15cee39d821cae7344dc1f29138ae6f0ac415b80e701395cd62a5903eae67020440b55e78196579ab98c04500ae0bac18857298196400ab93c6eb20d53c963228f24add7180cb9396eb081a3ab4755c63f1d555c9e32786411d5210347974d318c02180c6988d350c8a34caa3ad72721a2114c86f5081ae5251d48404211864e0842813c13f0276409ab97c0dd00f202f2b96c03700660adaaf6c6010c0e57b27cec06f2c5d34ee7ce8d3aae5703940fc47db8d821f6c3849374ae5309241229074ae4f116c22b90cc9e03) (ReplayFast.packedGroup 6 0x4fb605a93ecb08701acc19c06f03dd4be68e892830a4617cc97c54a1a34e060491b50fba94206340c890faa34f469c0bd91b4b0531d1c2b487648c3b18f4104861ca7db0dc49f657a197222ea45448317022257760ef832d2b3f0fbca69c81f108552c6925818502f60604896927f023647329f6d85d306e1454ae482fd07da2114410932f8b3a349cacf8daaa38f57749f68c1688431674693426b8b3a3d3205ac26b016a1eaca6940b584d602d41d491c704ea0d9c1b5871f06464cbca589829309e1b041a19851084205ac36f8089278d52c61d4827506d60d9c0b394b130c14cbe1d4827506d60d9cc218167265e52c638686c12f8a5cdcb02806904aa027415a51c7875209acb6280b50a2a52c47e28c1d265e09ec1b58d47043e083c1c396d3238d4cbe65d83b31ba5108628a86612f4210842f997e3265e148c8ef54b1875252c4a66870d2f8a577abd0c64f1f714af61c392bca96352c4bd0426b84d660ccc2d581b8d56098c322981ab09303a4bc558338b8a6124c1954dfa79e0b8c175825529bd61862ce8f98b0b709ac3d7569d8d4a18fcb4e88952ae9616626684a08257051c09558558cc65f9e07581eeac8b097418955dd85fa0bbc65a4fb98c8a3ee2a58d85530ae0ecc5bd8cab2fce30c2317cf611a362facbf38d9c84d71e043d5877f016a17b42f285e904d609ecc2c426bb0be0ea4317836f06861454ae4839b0eee5774c2195df2c8a52c42dd826ab06b022403d84a4a963610c2eb94b10dca11f42b490b30d41591630186df278a1a842eb80890eb604240b555dd87520dbc28a95c90736170c0b281d130b209ac3bb86030dbe1a8417582e7009208c4119831300be1894aef462f86861454ae4839b062a1c5438f872106420c8c317984330a24baca5885bb04d614543bb86df0d42577402596d12bbe189401984a0abbf16cc2ce8e92abbb1b7c31d86330ac608c4335806f025152c659683b51b3918be19183210e3e1c5418a85152b921ddc2e185bf30b218bc13595df1fa637447cb8ef71f9e3db427e86cb10e14bae28a95cd0e8e15a43b290b52162576a317c6df0d424bac31785b31d6518be1a1862ea5d752c402592eb098552c636f863b0c660124118866b25d70194312462f8dbe0ea431784030986121c035807101720c4c173462f8dbe18ec31982310cd601ac18985130ad216cc7434513a5d60f9c94a40b5abba02d4b6f4421a6260f9494b4401a9ce1a5420440b588021eac1cd985b04f60ea428a95c90d721cec3bb84213046170c05a826b30bd0cce077831284d7591413598350d8e1b44779426b84d6350418b8dcc84d7615c1999844816b180436f86a12962144c189805f00ae02d4175862f046609aa289c65f04aa1872203c4070a2552c630086df0d4252c4171824d0c5e08cc3118723007208ba210c5152b921ae439d8601062a0c84c15982f08421b1436f9645306a617e2ce8f96b06b60d4c2ec59d1f2560d63a285fd0c8a615cb1b88d711a222a4c1a87c917ed616e3d59859b0ae0ecc2ce8c96b0af16746d55855996a0ecc6e658378b3a2fdabd0ccb907663742b22c59d1f194fb617b8b7a998b024cb444401adbe1eacc21827b07361ae439d860107521ddc28a984d305660bc200871506de5e8466286e50dbe4fb41709753010252d40b580e3004660da662c6a105c60bac04483ff2c8a3312bd0d7a10c5f0934317861c88030e6c1d487ab3086145420053ed8e761ae4c1793632f924fb2c29c01f017d61466e883b516b9613e6e683b516b1100639d86b904f66134c1787ab0bca17a4200584d86425fac1b7440184f61ae439d86010eee60ac01c984d06de1c8ca4f8109045e10040b586a100f658b2c26c6b90e7660ac30087210646108437286df0bae4f6c2b1812900da086433493ec884300e413d87770d420ffc210944b30970124a295843b0860ee41da8c40b0872a8c1d98aceb07b19a430e5839ad8219a430d582fb05601c4235982eb06f58b4210582f84321872a69d82f075260a4c1c827506d660dc1a185ed0bca17042de94d2b0731ebc1d485ed0bca17042de983904f660dc1a194d306d560e68ce830b307a610c2b492f307ca4a1aaeec7af305e577413a9837068660e2c23d84707660ed45505839875217b42f285c10b7a534c1b78323026260e4c24c3b50b3a2ce2c22c7450d8e191431588750ec55776c1787af2bba46741859844b08f2b341dc8c3eb08b60f42f285bd308615a41a192eab0872cac1dc8c88b0831aac147583f8942129401c8624b07b32dc1dc8b5ab0771f24b479636abbb60bc1d487af306e1cac13d85ed0bca17042de95dd0686534c1b78315064604c4c1c83b516562ce42b48765216260d446854d3abba1cac0ab941530720ed45858b2b167211e42b484ff29a560e65668d9b0ad248840d49294b06f373c1da8b5aa9a7534c2c758358ede13f446158338b3a36a29f0d3e126e318749b88622b0631af414e861d0c4611ac9b1582f8b8a1ebac16c6452d21537e070831291431caca6f48718eaa17f421788a110e20cdc43d8554b057188cb6082188c5b2294316582996be0ed46e958278e861d347825825876e5acac11c27b07a60dbac10c3bd2849607e03d80a0b03b1ca4bf6951d2a75606e3e488ab116955ee32787290d4a597cb6d82ed11e655ec15858198112)) (q (ReplayFast.packedGroup 6 0x444bcf508d8d4a193c84697ee858f4f8c45482c70dde088caa5464784d20bdcb3d835286a31b6c3ab8634821f1eac044810f30ce1eac08783511c9e3f446a18c19075e0dcc17e967b06f50d463d5810f073e6244c3c8771075e0c641b9835106f6565c28d8ba686a31eac41b938f10820fb41a190a32d261d245d382fd1b95043e3d5810f1c9e350c18c8b5b075e350c9978b5a821f0a0c3d5989315ca2d5c55a831906e62b341d58351106e0d4c08784fd16710d461d5837331160fb418097db06321cac323410f87560dccc4583ed060262543a497db06321dc4395867f06a21c0ca87882911a220940875895afb60dcc18c872b0756622ca9d83ed106e0c04323c821105621cca3f810f865a043c3235893b12261e41d78319265d61e63d5987902b6389ac3cc7ab03be62441c483a130f162463d583a119be0ddc0ac81df30f314541a1925130f25b4c8eb588f8ee2222444788c5284e19fc1ad451b86e60c641d7872b0e92622c1f781a1067620a44189379103e23649fb832d0eca146c1a8588b8e920dcc18c8771108a210cb4993790cfe4fdab49c72b2d25191e3a496370c8e51dac33cae530ce2b32453c42f114e1f12c3dc15931154c96992987a856f1a3434f82b6adbb0bf4b6e588d88f2150ab3ec2fd2cf9619ec33967d150d622e1bb83af03be6226b12953ab10f09e41198206b10b00dc01982aeb1075fb4b31860cb103088c31a448b89161bc2c3fc4e530fb11f4252568b8d4a5a2abcac10902e555ce2fd96a8aa8f1d24ab94bf5a146543a409c3b903be0fc235bc0930d6e0a3a05ad5472f2a1f1c4094089816a02243d08bf4b0eb06648315873862e4cbaaeec3ff090d4c96291852726494cbe39c8111071257725fac51517ea61d428a8a6b06864cba617cb5705ee2a825fac7ab17ea0d0cc398c2f04ea1454c3e96d302224762617cd3f05ee30bac3ec51506de4cbe1918119265d61ee8ed852123b961e694585f30a464c42c3bc389156961ce3d08bf50a2a61ccc3ad6d306864cbac39c2750a2a0dbc1b5832330d20d0c08c82a130e344e48ec817d24a561a61a192e6af2b13f4bb7c4790b1d50ce3659432a5f319143774bf58f561454c348bf505da46741ea827b0dc617b417396d32ea643ea5fad7950f564be41ea830b2ede0e342ce8bf4a5f361a4bca851525f253342e285ed2da60c8c0b5807b21f54be6c3497950f560c2c97c92f10b8a077cc37c38d150d61a6bca87ab30d246741ea986b84f60daaae5c0692b9561a6bca986907aa0c2c1a1986ab0db0e1c972586b8a2a52c2c34c36b04f60c2c1a185ed2795619e5ab82fd150d61967e88fbd9f7a19047e458638c9e3f32bcac7ab074d564624b849d0d414ec69d8928294d70f54ac8408994d602243d75669a4ae44f40bb9292a7db564cbf3408981124fb2af0c32302324ee29f6c27507361b049ba870d06da350428a96d307125e529dcc34323ad473e35296688113473cc3085152da60e6c1a195c90fb61b0413a96df26ea4fb438686a506ce0f4cc2d95e10c9e4ee4176830505b24f1c04498632e6e11f4c3286cb0dde22e443997ed07123322c32c3891a01618ebff973aa7730e6c13a86c126ea1c341b383d32dbe1f6c3bb85f9056a08249ec96532772198430791df28e2148c46b8768b0b70b24c2d5861873609d4360836d0e1a4dd2bb6c07d01394f2e98592e707d24a328e7d1cf073609d436093750e1a0d9c9e583e0ae8f5cdc03d82b6a7970e6cb6f95930b0e145413a86c126ea1c341b696d327da0d9c0b281bf2bbe613caf093cb04aa0a7c188974701de12829e5c64f05da09d41cd86c12e5a1f6c15b80e70622016c9e5825d040e1894a0886c5112a149c8ef48958d4a193c44a860ca7db34dc979c3892ed9225644a86eea39f17e4104827507361b049ba870d06da5b7c28a95c92da6473c35292f305ee32e4618864f02220e24307889d06614bce1cd851504ea1b049ba870d06da5b4c1b392f307c206fc1a1819324fd473e69b8cab0712044417b91ce94d729ac3d751e981ce028a8e4c6870d2a127a535c0b527da29ac8e495df2f8a1c3418594cd07a614548f4585b8a2a475c2938523261a4c44c28c469084947a63318587296e47a4c2a984fa3ae063494556b18d7e59ba535ca6b23925ac2bfad7ed07da212c46c57a188161832b58c5152da65ac48f492f305fa3504bcac3432edb04448eb52f3a39e148c97985f32ed95ac66058c171722306c327811123d2478cbfa91d6ab3f11ac33554a1af2a0db2535ca6b23d30e341c48b9094d729ac35f95dea3930dc43c091e923914cbe8ec818d0a464a342f9931ca3d30bb41f6884510421454ae4932ea3a3494c0c091d8a3930dc428a8a6b06be5b4c8f491d11a823efc088820f23925ac48ec51d18a2a5b4c17e92f9031a47428f4cc0b182e2e4460d864f022247a4bfa91d894d71454ae48a6b2f4252846a08fbf16b2044410781df2b3e0cc2a50d84f2f41469e8d3818d29415e8628a95c92f4150b636686ee94d71454ae487772bbe6144c278d411f7e29ac5348fd30222083c1988823104a203c46c94ad29aa32d47e5827b3046180c36f942cb09f1454c2758518a2a57246058c171722306c0888ba92fda0c5c468881f0659613e17e834329614fb69f696df0f5d0b2600f82c8a5f3145494197e325f1) (q (ReplayFast.packedGroup 6 0x1f12ca0c1612a75141e05d82e4800715cc3eb887d0006141ac9fc571202d64f636a8cfab2771b549fd59378dae64dac9cc75b0dbe18d2c9bc6d518dd557e056955eb26b19b4a7e59338dca559ac98c15929e964be0b08b2eb1031b6c3ab9880b25b208419555a783a2569aaa2c1cd2a8964ae36486d51dc564a6023804503b5649e01c8033094d649627e84fb1e854e4e08887d92725540e23a86ed2a0612c2438c6d110e121e608181308c5b18b443c56afad025aba455c26911555a6e327969b0c194e4e40e832c8c57089c31548bd87820c743b884fd02c6623c2c7867d8d0619f49c988bcb11f0f0418e8163311d648e3228628a86f1d0ca1b592189e610eac8fc6c9087562f69bd96daaecb180c33090e690af01ecbb245298ad213ec395885710e662f429455f1878e1b5c13495f0b17b62f446d591da71e225a69bcd370b1d22ae36c8475115562e623c98b8b2371ea437085d0ad2f4d7c9c796969f37193c7cd59198f6e511ac1ec07b02e560be10c982f3079645e06f80beb22b64546754b4383be2d0ac8acd2909a233e2c89c7590e452026b1c8808b2231d0cc7e590f8a264c72c86c039006a4c92a97c2fd2a5d642e36a84752be56036366889482830504c0655a5887a1d6c36e94e6a5070edc1dd8c38a42f0eecad25189a506485c0d39188b2130ecc6b25903b1da2feca97c2ef1939096e12d952eb2030e441bb8e32a02f405c1c498fab15f0ddc66a5017868664043b69903076e63ec80b90b9315e23c444f5017a02e1ed2c83c873314d64169bd96f4b1f31db4c7c59038b3a367ac80d0170b3a3deab0dc4fb2c3663863b8937931c163fe36486a729f963f61c388c6b1f7167468e467787621d0c3b6831906e619dcb4998f7906e63dac7cc6770e062314a1398f791e25a5a33bc67f0ced63d6a24858eb1e70e34463408b8172022a5c3cb871a5a0e1c5ff4b8787160e3c5c358f18d6a0e3ca7e589d80ea032404a57878a2a5b34bc358938eea1b8ca175795af4e5e52b0dc8d130515786035961aa02f16d4c49859d31e21e3480b85151ef2347470e8111071257845f682fd06864784c4e92eeb1271674c4958f18b3a3dd2c77d69311c96316c62836eb1d70d9435058e18dfe230abcbc3af06ad2c0ebcb8b030b8e2c8abcbc19f0b9a5e5aa58c47d09454c062338428a02f16a480b501b8bbe4c0280bc0890f6e638435f87750e5614542ce8a13142a3dd468e989302220e2470e95e117da632c7b8860129621b8c13d86a10902512c53596d31eea2fb417e8d1d071204441a18d9f239a405c80d96c9315e43dc42282b0a9633dd428a87b71a3a04441c498931c3a57845f682fd06160d0ca5855e1873609d4af0834331d563b617e82f716e163ae8eb96d306d9639e1d598e7318d63a63d081dab1cf236442583eeaa3b5474b7a5879af4e61e20cac19522116396ae29634b1c302242d498e0b1c752940a8806b0b19624e3958d1d06ee0c64c49882511b260a47a185cb165e0ebc99758e18b66167474458df87365462a8ed51d318d6376602864118196366c6c98c6b1b705440fb5837af9a11c4c1b58d9ad02233ac6bc3d529995a063a49680abb71dc418e87492bb6631ac6ac6db0c65559e36087db2acd50b617b942cb1a711a421458d18d72188ac67c2f70d9a1bc2c66c039006e188ac65c38728f563260f383b507dd631e3a48764915f17f43688479115d55ae2fe956aa72b098c17786b68cdf0de43b583ab063a1d5433793950ef5631613a83a6b1870564b7a46ff8cfe1bfc1a958c1874e0daac5fc6bb094506d60ef81b4b17b18f4205861ab17709ec1e9836ab1731b64457580584ca0bf4a909805308162de024804b0c7562d634f82b2900b1ffc4b54229845220143f642cb85ee1b34c4f82cb03460fc297cc6c725f162ce1da98aab1632fc41778c90b15f1d2418b9692b15b0ed4b3c58ab87225f52315c6c70c8a1d1431558a984f2081ab3cd509283a59e23ffc6bd0c3d0c7e19d833d063e01043ff822a811316d404458a78c8a1d143b158a58d76187ab3cc38f2cf1617e0b083773149043e36586ee8113043c044985e900f4f4c08c47c1900e1f02c52d6f51ba561763b8831d28f21d549c94089821e0224c2e58a382c2627ac50c17507dd627e1d6826906ad5bd61d5953aad2b0fb4b4a88430cea5bd220ac025082a60aa46dc72b11b5627633194b6ad2b0fb4423884311524de4b4a86eeb1371a0c1ab58298e5660a2c4cc6cb25d5625e0428486b1270c64ace5891881a1832a3fc37328fd622e0df81ee91b71d1c46d513da27a123489d5879821205c2c2bc06f306f01b4335547b8d56083c32791cf0c1e1bf4a3d57f58d4a193c37652eb89a21bb2044c10f0112615a158c19107e90226158810f011259f4c1b4d378cfa2312044c10f01122fd62ce8e288563043cc2b810f25d60a0c1d582b106e21084c45989507b705ec1f742b1a5d60d0c08787af01120f6c13883ab0d821cacb6f8bf504120ac417683772fea0fb4c458d3697eb1d243b8872b239e34dc1b9947f17ea209428b88d90ec90f6e1d5834307b60ddc985587382c22cea975c10f01123574c398ce106860c5c97554b1a9625b4c8e652eb8e5617942df92eb1c3561ce044810f1aba2b9c1da987319c1619e0ef815b2479043e2e2810eacf71b1c322983aaa97) (ReplayFast.packedGroup 6 0x37cacd3c2fd286562861dd97e89c6f52ac71b4d559aaa6282cd0c7430f1d35567108d553107168c7224d55b32e38b4cd08d550af2142439e85391c82102c7218729310566962ce8e20b347165c71659a1b33a3882ccfc3170e72230accec59d1c05666e17b83f0b3330bdc1319840ad3f1d3cb4f58a19c8638dcccc96df06e21cec35c98a111e2355430e8cd8b143172c723874331424fec1db8d54b33364b472259978b2e3882cc9c7ab286965961b897e0b25b168c71058a19c821b242e58e46af9f16846ef48db91b65f2eae0843a9007218c25b40098fd6200c00456a980ea02bab4ac2a12f6554162348039008a03840b754d5a9aa1904a82461d8e5a208443995e90c3a6572ad4c39b32d556761da97d4aa3f05249d5551d87ce4c829fbc0a10146607c8f495b30036019c08a91a6811709ec045482782ca209c33197b3275643da413d12d239a209cbc54d37a22e065c8db44219a6e108285ec08928693e3604490169a6f1cac1a183171a5e0c5c3958749103a209446c98c732ca405c04490bd2172145c3ec4d2f8712567260ec3872d513006050981f05020db246ec01b104f019c08a4703b25a2392283c27b2a3d114e104841d8c7a50321fdc10d0a81000e1fd800307b60ddc20e83ab03d60fbc4219379328216bc7cc441d87b60ddccc98fb287f7000c1fd83db06ee0eac20e81eb07de210c9bc947932822fda20ec3db1f5a59f460043fb80065f3c1ed83fb0e5a107469781eb07560fbc42193793282349a20ec37132d50fee00183ab07b60fec229841d271e21041f781eb1ef510761fd96f507f6114c00197cf07560f6c18e87b52d963a4c1a18d271f263dec26c841d265a631cb1b98a709da15ac31e8f8d2af23d32229c3ab1a6e65040f5962487f71b04be7837126b9000e1a6834306ee000c1d087af2629000e1bb834d0ef2000c1ce8c1d0e525472001c3db06ee0eac18e874900061bd43968d410c8e30c41388d27063a0eac6a08647186261ec55b994102c220dc41d938f10561f2c420833907da088c17685072ede3402001c377068617641d5831d0a361dc41a6874930f6000c41b938f105621cc420833f06760ce4c63963707de04e4122845d03d200042a488c5214e0f740e9817b2091000ebe783db06ee176469b987b16760f6c2ec8d372dea3e4c9fb826107561bfca4580030d824d7439e831d0ee21d246938c971f0a1c0c27c841d318e58dc2b283fb0a7a088c08683392b520cb220ec8d111b2207c4258417b1420cb21fdc63d0c8a5034a628f8d053a105c20e99392f96141c21f40038bb234dc1d5831d0a361dc43a485fb07f620dc9c7882b10e62314420833f06760ce4c63963701ee0fbc1f68137048611742a481e900050fee2ec8d3707560f6c18e87492dea4fdc0ae815f0cea19ec1368f932fda193c8e788d711a2233c46c9695005e091ca3888a931c2209c42583010c1a1bb419f833b07de0fec229813711b9664e393987b07560c7428d874933125fcc414884311a20cfc19d833907de0fb4b1b8137048607a422e9993000166562d08bc6aa3b176469b83db1f2659f45fb4d37b0f60eac18e851b0ee21d24ca08161106e20ec9c7951d105621cc3e58841067e0cec19c963707de04dc22e824503d2000427f8d36800351b400087d6af9f146c1ed8d0f2b923c5c1bb83ab063a650441b938f10422104be7832cb327152433759918a76142c211598f8c7a6572bf9c3792fe566362b598c6b317503412686348e071cb438188c3104a2344cc54c1d87b63074b3e8fbf2dbe3f5260ecc1d2dbe302acc5c32b0c3a1d8acc4c727318e2344bf9d37911c24fdc33a877aaecb0f24bf953958c025d92581c38d27292bfe57f8b02882b1aec20a584d84fe6132c07c3bb301d661e3a6993aaacf1dccab355758d6255d29f4c39b27d166162f996b8ac970104b2554c78a1215e4a6359838c823efaa2ec37d07022e42315d48b28ba18aacc0c0852bb963563ab98d48cff222444788c5284e19fc1ac597f88d21622cbec4cd094965ee2d9859d19d165de0379976b19b1ae4c6651ed8a4247b2277c06709dd548e0359522b2f31a94cb9c64f2d465a3ccb9597780ce13c2cbac6a729e965ce36584d50dd9639e0818128b12b2d443228b56afeb079c95a451b8a36639aa19c6a92865586e2ce85b51f31511636584d52fe9146e18e87490756167428d83772c3616f42e294448a370c743a483ab07b61674cb9961b1f263d34b3e8d27312a146c2df8b3ab2e70dcc69358e7a02e0ddc2b8872b03d6639ab0dc72b2c355116c3d8b2087b70f6ca22597188ba1f5acb7cf0b0ad63beacb6c373065565ae360935cb2830ddcca0553b84e608d21edc8f7109623bc9bc83c306ee0f6ca9d596987fa108aab8d3790f8e55c2cb3c73f2da93c8680b8f20b2cb1cac2b898c6b2c7136435486f0a9ff1cfca55841f0c7a53fc29c546d827251b226bc4d709610cfe020803f067d10ce42f8432aae355c42c7596184460b82cafc695094d65763969636b2b7056459a5959844664e45f459578c1a5a8c20585650a7165560cd819322355a8e39496a2b2a721ccc7b595189aa136472e594f89b2338ac99c773326565362348540b297102c2a05949a02e3c72283c6e50a0d5fcea5e937b2fe5651ea1388f710761f2c27f93fb328b19e42c759438c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c7c793e91a7a304c18b839306860edc85386af1e6e5b2c7bb46af8ede13f439c93928d0b32c49d48fbb28fa3ab43428c130d820e6c3c446858d5e3e3c23b85fb0ede098c3428811160551f67c796cb2a891ac67d88ee51fa232c46e486b128f934be39c8d2eaa8b167479b46b1a81e23cc36b8f8f0ede074c2e18eef08f2618460982ef0d623eecb6f8371293951f66588fb11b92503c4778ee51fa20f343a78f8f0ede16fc7b284ff1a7a0d0c85398fd333e304cad48f369f6317147e94fa5863a0f0c1bb8354913f227c6e4435b89fe651cab8835b11de19ec9fd4f778b423ab27aacfd11dcb168c7c74e3196aa056c7c74db389fe5dba695c82131ed2cfe2308442811f023c7bb4a3d89f61d34c7c443d86f64deccc3408f811e38c40b08b3f1f620ec451e8f5528fa3e943ad8d2b2b2e20dca13882b11ee5514c9d8ee5087a1b7431d822328ee36caa3ecd2b167e3ec40478e3107620584a3e9596aa8b2cfcbeb8fb0947b2cfc7d88a3d0f96023c7188c9f87621d3427f837702c2163cca3989a967f28f43e5808f1c6257647728479193e2cfc2e595451ea9327e6958c9f011e38c40b183af2b2e4e3c42097d4abb3173459f808f1c6261ec6d9554589fe05842c7527b8c06180433348eb91d649ec37b95eea4f74fec37988eaa31f0f0cb594e9b875e59da64fc08f06ee38c25fec6a70ef528f641d8f77011e38c41bb81612dea36ca51dc7cb11ea223ca1383b12bb10e5e31d863508065fc2194c32104fe0dba047ca3d011e28ec1cb83d306520d0c0bd9252947b023c51d839707a60ca4c11834324a61c7c38a870d0eee4a340c281812272232c8ec4397872e2ff464f82ef147a3a6c7d886d7293a36ca7d7c07d01353ea64078f1f83220a3a74dc34314760f5c1cb8bfd193e0bbc047830b25cd28f61cb838d17f928ee1a181f3167e0ca40ef923902b63dda194c3291eed28de8c781a724350ca61948fb1072e2ff41c68a3706be0f5c1ea8b3f03e6327c0ef82ef06164a0251bc08f072e2ff47d4834305fa4b9cbd9866322724eac0cb91d8904f063419643298f1a168c2ce85a11f5e3c7c74d820b8f6a5b2a08fd35f110a13fcca2843a811f34ac6d98343147228f41da8b3f076e3ec4cea8c9f011e0e5c1d3811f14d6059c0b2881702ae0c5c2e58f550eaa3ddc27f876f0dc60dc413d83a917fa17340e88ee505ce0bac23c82ed2d92088c2c7888b1112203c452820b01263a6c35f98930c4a08cc7d286d124f5082e1458fe7118a0ca4413411f947a28e41db8fb11eee675464f808f0e2a1c7c9f587813126512cc9a408fb3aa327c13d83a9072e2ff451e8a39147628dcb62836706d60c8c6d983431a560edc1da83871f622cfc37185cb02ce5514a0081d11eaa009c90d928b05ce463c1fb811f03d25b24be49137258a023cb54820b0fc567561d98db2982b1e0460a86eeab6b0464b6995b4aac30ed40ef9560872f0e5c1cd99d4872f0e5c695834333b63ebc3d8838b2629676e1cb97d38d824ee63da8788872f0e5c74d8d2b06860e24be985cd1dca13b47d484d1261d0e5eced8d2b27725f847d783970f6267761a19314b3b734ac9dc97e11f5e0e5c13a8a3d147236cc1a190a533b6512c1b383d72fa72cfc0f997d2b3b734ac3619893193e3ea4cecc3b329014ee669587771e3e0444cec870d0e2a1c7c40393b8b3b334ac78f811104ea0db4b6993b99a560e249dc59d780f6009aceacfaf0b463ddac9ac5a11d355f5e3a78db2a79f19b4c9a97d70ef511969e7863b08ca18d2ce9c2fd14e9674628d8accb39f2b6428d8ac0b39367246cd59cd83d64a52ce5cdcb0a36392ace4c51b1c315fd60f997f4b3130de4cc459c7adea0ebc3a4831d067606841f759c589fe058c2c759c1b382163ace1c7010b1d670644787f7037164c61c29930a5d71b2c97546b18bf61ac2455c7711155183e06687d0850b183c14286eeb37f1a7c24f578f837a5e3acded4db2e9966ee28d8d60b373212cace57858e865e12cdbc3c7154166d66b883db1bd95e16bc296a2b3671d0c364864f3362526472283e3300166c63a195e5abca2392cd7ce01335b0f6c6c052eb8c9e4baacd5c5a31d7166a63278f30b34b0f6c6d446b18d6223b2cd1cc6f0b763222ccec3bd076e2b02ae0c743286e5704b515997876e227ac96c16d2bfa09d415a4c3d987a0f0c62958b98b36381aaecd4250f2619ecaec58ab84d262e245ec755117918b631685548dfb0e140ac94fd0dfa53d2c41c63f169d5f3e3649424914f1d44453577f81121eda232c46504b219aaa0ed41d315559ae36a878e9c8b1a943278e44aa2b0f3c6ac4fc1aefe233a798c7432cd650da723c6cb0d9a31c2722c6ef112a22e429088732d45390e7938f370c823cba720cf251e6138b647388a92e953886322863f1f812b7e7108adf3339384e23184429aab0bdca194adf9c422b7ccd14cd9877a5234ac64bb181d60c4a56fcd5519b22b7c720992d1c8a1eac7238e43077a1d0cb6d88f71096077c7018bb10d825452701c6c905fa0e3445b4d559c423554c414df3893214ea6efc73f083e1284b6084e89aab5b2c6ef85a11c4133666aa8e13332e38b42e28df31c8e3884478874d10e65f3c7218e0319b238de39687629c07390ccd28e031c8218f43278e369be7665c7168d551c2617142e18e472972) (ReplayFast.packedGroup 6 0x668205bc0b7328a424a05bd99f218e05148438041005a1a4434d86030c0a0bb412181c305ca0754094801b2b96535c03580b701be038c2209067219a432c09d95c2a9af0514ccf90c70d361a4417681c305ca0754094801b2b96421c1218041005a1804301967520ce04eca6b5675828a667c863869b0d220bb40e182e503aa04a400d80bf025e16ec0fb55cb818e036c05f84c12199070eccf90c72b96031c06980d7019a3fb48338fff00f2070c05e55cba10e090cae5999f218e421c020802d0c02180cb3a94d78fa21124b8a94d721a159d60a2813b2cea419acd0d4d728e9667eca2909321a60f9c83381c5330717b40f959478c02180c375866121a165160a28586b2770914b8590d0b24f067cc938fff01c20b5c0e7904f034264d69de9066b24f067c0d39067029e03ac0fb85ed21a55c56224971508a2157c86558fd8be6434ac7cc36f073963de150830a838f071ca2058c580f25b22c4dc079013530ce1db8c32b0e7190431f80caafab5f540d081a31fed60561da83ab15cd5fee19b90349f9705ec8254fb99f72180430186611f955fa630186072d67093c11c5453ad660124348869b07a6514cb594fb99f721ebab59c71f2d652d0e0f58b42afaf037cafc57d5a05e06b47fc5645806a181c302808101f6009a9c9c35f074141de0ac98729f733ee43ed86011816180c60883430c0e087c83b8fc70c7e198485b509183aa042a7dcc6010fb60d0c303821f20ee3f1c17e909127260d0c7dc90b6a7274e4cb2257c9adc6015cbc557938b7e1a02bbbc6010d12181438493ef286a109a844d08921a95cceb9990689f97439c7dc86010c06032ccc18fcaaba3574422e845b21b95746ae890e2a113437c3139088ae674174313906eae4f14f4bc8571588ae117486757038c06181c128507da196182c83e507fa0fe14948094fdb9fda3fcc2928fdaad67205cc1156778bb21ed2b37d4c720dd205e0b28167102d50fea1f90989f8f3efc7e38d40ac0331041da8aa286f755d4c8e837a9e6f097c79b55ef84ba49eaaeccfed09224332ab7c6010c06097c2358666a0575c0c81555559fc2417c143905aaaa766f43b1430980c6017c18455458932108a2afc6030c0a157c2215075a0ea182c843553f8a663f3aa63d71520b551f62d18b3aa8df0c641bf832aa87f40542929092a72f070c0fb53938c02180c03596009f73180c7dc4fcf88d25e427dccfb90c9e18fc7e74fb98c02180c7dc8fc2a57f1bac84f4fd381be07ba7e8d06f2e4e417a7e3c20f182d3eee34c871d0c021a24302870908ce11a4252853d084d3e968338fed02ee413a7c7c4ab01853dde08097329ecb548c7aac46d09e93bbe777808e9e6f11bc93d4f358a124afa777d0171e453b967729247030a448a772c17b0322444a718ce31238606448804e31831a38c2756c5af2d9a16a478a4e49a02e023a718c1972245372635a974c9a7b343c79a8be11e765a747964369b18a0da2658c9fb0b5228ca609c5df0bba4d425aac2ef05fa25ba532d14d24da05f48f74a63ad961632469c6d53341227e02c805d0b1521ee36d8757316d204639386a70d921d0c408887b07c65a4243dc727105f1d0cbfd48118d4e1c9ccd8974c8d630e240f597e88d0b1d3c1db94768bc3108479d447b8d8659ba219c08916310b4616888d2859f012cbbb42cd8d3e1a3cc9342c58e1a0d9a112c6c126e907863e79815059d032e7c78597019506e61bb9764819737247c785e116aa06dc0658eef2aaa11e447787c703c206e47b284ff02b6163a0f0c59d1f1d06e669e83171e6e06e47248ee51fa2023cad48c130e7a14242bc853d021a06dc2f08b5501963bbcaaa88ef0f8e23c44108f8f08f2056c1c9858f0b421bd4756832f298e20420dcc1b70bc22d540658eef2aaa23bc9bc8f8f02c63e92065c08f019616ec7b240cb8bc22d547c7815b0bc22d540908f8f09fe06dc1e780cb037267043fb86792f25032e2f08b551f1e13fc0db83cf014a032c2c787cb11ea227a065c0cb19621b942f08b550242023c7c784ff036e1d3c239867908ee4e5c75688f109ca21dca3740cb8bc22d540908f8f09fe12ac0db874f079e299453186d72ade23c447788f510ee1f1c3fa953f0aaa113c0f08227044a38c4b36858f0372032c09f847b086601520f0c1b70bc22d541e781210e9e55bc478882b067906de7e98f551c923ddc7b28dc92aa606dc658808f1f1e17845aa8dc902421ac41ea8f8f09fe566ca2385c102ae3f1c7778479085e50fc2c741b7811e3f4c7aa8e491eee37240db8f3701120aec7c785c11dde1b643428fba836f14542f08b5507723e3c7b284ff14ca298caa981211a7a0c5c19d882d105e4f8c3fa887b2a7e15542279393036e07840f2857711024d6c11282f3059a19ec1625393811e17845aa80ad272538c62f08e30a72717047774fbb8b363f427d8c15b33813dde04785bd1fa53d566e485e116aa0ebc0478f8f02c63f4c18e85bd1eca554c27f81212ae220a419d45e18bc2023a475c6d711d52c0e3a699468bc317847248f8f02c23ec41d88b03284e23dc44f4b038762565c69e4811841e3eea2f0c5e11f611ac63d585a31fa11abe1a193208bc33d5435883d3102237241db874f1f1e34f41a183170712429c35785a10b863bbcb3588f7109617a42f283ef2636178498e48119b92)) (q (ReplayFast.packedGroup 6 0x40de300860500de01b403381512f22421c2114e63814a1a4434c86010c0a398c265846701da108c81b8151215540de34c8691014a398c26585eb2f6110de2cb84369cc71a6430086890c0a117c21184bb094902c600586010c06181407280b127b6117c47184230b761724b8090ab03e102c60058451209e3fb405890d520a240dc06784890302408ca9f904121ae5e4422c85db212213740cf87e110cd02c6228800b01ca02c42f394a481631a647f68691014a132c82780e51cc6122483d80cf089a424c0cf81c5215607e42ec84dd10d6219c3f5945f2eea02c482a902d000a5132855c06f00da421cbc8509381ca4244c199790a123039438e87092bf214f2843c71d0e12106429e81492eb60452731c0e501461f6c053d087014e398a843c5a10b6e3b72827d04f20f73fb48298181204a0524b9590678bda4382827c60309564f6c07284ad21b642b42f69634a0831064b7e90aca06f03943008605084e108c04e846900364084a6790aca0431c74384853c9fdb180430284672a89396e2f897aa8377050c0dd487f808e040409344df8c02181423384230932396a228c45100161c7430086050e12137c2339791084614f424c8e9d0bc60704b3044df88a2002c30184df10fe4f6c47185bb280121fe0e0887f2042508c7f69790a0431c7438485ed0bce14f4bc8805d1f76049c080904090ff1a6434880a509960704388871d0c02181408e8fed2f22109c7e78449284612242b185d90bda5ddc86d90e1019e12b426e886b10fe439409c854b0ae616d47694fed83821c7430086050e123fb4211853d0d321a242f38151094a03940f84fed8e3a1c24766c4690a79137e228803d00161a6430086890c061814808906b019e3b3423497012c46108c9e49069205e12242529835033212b409a90630136417c7f6886b09be3ffe3308fd09fdb00b430086070faa08fc123821d20b53b3622880a500161a4434c871d0c021c2476684cb0a7a5b42766d06b20da11447f6800b0e221c74300860327b641a42568fff024e04042b1902f0a963b2c766902120de190476850218e3a180430287090a7a5da27ffc4511d3b404472dc1971fc111460058e5b1d3a11427f6d06b20da02943488699008e012c7d2902f099651a48344e9d8d32180434486050292070474e8423274e129274ec149038201ac0f74e5b9cb617ac2f490709cb711443f4c1490382506a228d3c120c1073e72d85a11da9029e2d18e588017002c74e904e8017002c0bd90668017002cc7e81ce8017073c005902108a21fa407d904f02f6029c83347e98e121c7429c800b2042045c8338e9d0fd1114674e87090e3a14e422887e920cd11463448699093e002c81097e3022e0b6c827801b0fb602842284fa58e221c74023804b0ac53e3e02295569d3b002c81093c121553a460a6846d0b15073e748808f0b2e073a748c6010c06198486881cf0b2e216e30086032e351f762d185970b423a720eac49f2eba132a0e7c00b2042073c3ee8a150016408434c871d0d121c24bc38f791e1616dc29c8e89029a127c25380e92dc6075482747dd8d321a243ee885b011a129c59fc5ad0b5e3a4242dc00b20421c2438e87dd1d5a14e40a686990d123fb42d685af14563a44b71849f209e03a40eac17b03a91f760059021039f1f6c3ee9067039e3fb4be487e982f6413a0e7c1cf0fbb002c8108149280207e482780e508a306147f644379e8616bc7a541d583f2419a0e7c19120cd05160a497b082770114b2241298c06181459f400b801642aa093c6070c0a00ccceb40b7849e0b54963400b80160634833400b801603b40a781f9014f17d4869409585ae073a005c00b27420434016871d0e3e181c3029703210e010405b81292126090c04a906702760f9c86380a705760afc7ff8045024e051401980dd00f2009c84880bc828b049c04a8fa4824f04a48499703210e00b4020800b274202dc121809520ce04ec1f390c7014e0afc7ff82bb039e037409340a7a19a651c05387d50fca1a643448303050605147f697531ffe5eb4827849f303d025604a86990d12127c0c08197209e57f47f640958252424cb81908700164e8405b87dd01ca037c7f68fff028a01d4aec80948387053cc4541458c02181c14182872bd641ea094c129032e3fb2094d7e50c0e1804adf907b2e06421c00593a12182084414196c900f605fc827412783123fb205bd0cd0c02181c06d80cf01aa424c7ff8fed313656fcc6290c120f60a0c10840a7889204a2005d703005a421c02080b7206e04d4c9d81450fa2002c0e190cc8017002c84380b7206e04d4c9d802d008205143e880c701e6049c15d80c70fd2216c236846108de433c86590d1289a152c313819f014e10dc7c78ffe8017421c05b9037026a64ec0168041028a1f4406381c3001643320e1c0db01b2424c12d9066801702dc0a29037210e200442d812708da118423790cf219643442a596490c4e002c21a4127a10e02dc81b8135327600b402087e9028a1f4407987110e3e1c5c3018709024e433cb8991032196583ca268337033e431cc93909301ae64d2093d087016e40dc09a993b005a01043f481450fa2054c09385450bc6162a093c15301e604d44588127033e0cdc86399272126035cb2a9066828b180c302844902523cdc86884512e22432a094c6010c06) (q (ReplayFast.packedGroup 6 0x3f640e486571fe215840f885d90bce3f6c7f9848d0a96103a0f8c1e91fc2031c0f8465783d23f843268fd9039217ac0f9464d83d23f8406380cf1fe217ac0fc8561829e3fa2228cfdd03d23f8422885450a963fcc2f385611fb2033c7488ff08ac307a47f08149018e12f60e481f688a3002c1fc84511fe2033c7ec81e91fc2052402780c700160724429948f1fe511460f48fe100160fe47ee804f00a611447ec80cd1fca00ec7fa87c31fbe03d42b081250fda214421a86270fd111460f48fe1018e05240e485eb03e102f603c82d7017908a625e80b08247002c205907d0c4e41d2058c6030c0a5e6201dc46f2bdd00b611481228017193401d97010162195c005803b2a7e405406b845109121a64344902310de129481285df089a220c271886b1f7621fc8068137203255bc814824b2c3a095c01648838cae002c01d953f202a180430186eb0cc240a2437c00b007654fc7f696f301611fa6bf48fe28caf002c01d953f01625bcc7dd96950c9a064c80f464d831a02c2321c6010c0e420cadf90808aeb0384bdb403b8162064438e8709001615d423397910a7a00ec058817b1fbe4f047f445758162002c30086050d1200ec34c84a5084601bc228819102f64eac7ef44dd8956175a01dc0b100163fb401d80d901ae1fa484b80790136064c861403b80161c74384803b0a7a5e44035805d0c025b44b858fed016200e4b7284dd02f6063480744ddae1e409c38e87090a7a5744b8287110c02180c43f978b0ac640e43ed84dd1e0216d47af8f631422190c320857489bb5c3c0c6971e80773ef4b85800b1fda02c434886991f7604ecaff887f2dc614540258fa52e46132c244803b200e08443f089dc8077012c43f8e632ba25c1426e8577007621bc44184e321ba435481d854b0ae500ee01d86010cae190432688fd00a9195e01d86010c06291447f865700a915de30086030c9e191452244dd809621fc73195d12e0a23ec43788830aee437480290d7095a137247dc6990d22012c2658049007621fc73195d10c063f2c841805511f6240447f8d3121113f2e43f8e630c02181cadf9695210201540c9802f20f13eee1a18fba9f7b002c38e870900de5e4429e8113299e28c47ddcfcb01613dde22c84dd28aa15ca792c05b24f53b360d0813c9cc704fc09b903c9a77152c3eb4d318dd63fec256909490b717142e095f68ff31ca4a6a47e981b25ca2016c02d005e404a332cf1b0c823c6205ec1d90179157e6e1863f1b790846871973521b1075e84297fb215103b63018d310fd261cc3278d388163002c42d80b1042203b40eb871d0e1201bc0a89726842303b410844df8b4639e222dc0f5035e51b2076c6010c0a01ac07642118292075e2f681f8827b03d4a3640f18cca07e2058c0b100163fe4078956f20c103c626f906f1a76416c124802f20d6116c078953f20da04f482f8fd101b6075cbdf88cd205d075e06d886b2a7e41b42ed84e309121244bae8fe0827b03c4b90906081e341bc835845b2022075c7f080d5042203c409e90612a0a41b2078cd3b20b602dc82e81fb20de09240178039292602dc82e80e1008a181c30280811eee009c81780f12c960cdc04a90648423075c8378d3b0d36180434486031fa255541598c0530e630320ebd011008a00e40eb8135042240ba0ebc0450c0a181c01c8079004e4044835906f1a76416c124855f01b6417c0eb82d701ba08467bb971c81bb419482d80b720ba07ec078807901ba404438e869b0e3e40bc08583372d2a590c83183670ff20c9c10883811979075e02286050c0e00e403c802701ba404438e871f017a075c0858867ad2a61d22afd75d20de34ec82d8249005e41ac22d855f26b622043ea886b0c02180c2448e6320c25d4ca8287db10ce3f447de85af09c5398e808845b0e3a1804301870920da14f42ed852309c63c942bb455f8e3a18043848043007e41a4817845f2da2157c29e4d3b84ae4182433cfd10195137e26f84672f223fb47f0871d0e1214f409d81852089216e058885b20e1219612f93d089bf54fc26f901090b7002c42d81c9201103b6076842290b7402481b8fd281db1a6434480ed2d751fa63018d3b1a611f9e42d808e8fc3437c25690d88f8717ac3f4456181da06c40d68feb1fba17ac0a1939688a31c7430086050e12109c766842281f30394afc40b1814a002c22880b1208a03e47f6906b019e0604808953f20da176c22c87c30912158483484ad09ba219ca2f9775119a5f522b0c0cf014a180c9ed88e3095613742b088672faa1f823e1cfed20d6029434886990c021814211806b08be028c26590690fb61f0a07cd045030a3f82058c451001602c407c4449a1ce4afc87042b980b207e207cc0a500721a6430086890c06181473193db206e0ae402e844908ce11a47dd8865094a03c407c84272c5e17b42ec85150d121a6425287090f061f9c0c28fdd1fde3fcc0d6854b28d91f9e82890530f8712b405342b98d32180434486050846129407682b90be2529215cc6890d3218043028423094a03b4bc88515206e180c73193db0e3a00f405280390e1214f4820805b047e219407880f9209e41547ef9051205a113c01580c90272152c3e187d70fce176415c944ca09f03b40c28fdd1fde3fcc0d6854b089e58a4a365041af221a2434c86010c0a108c25280ed210d) (ReplayFast.packedGroup 6 0x27fc39383910f6e27ec5fe88e9109662cc2e28914824f045c1ea827b024e1de409d81230ef25dfa09dd77f2b35049e08b86e307aa09ec02f8033001e005401c8065024e0dac1b7959b0e3e5dfc3d587810276624c17384c509ea1284243413b80be018c1cd8312824f09ec08b83d502461e6409d8127017b0e6c05e413b80c601841a4806514da02242c694011e4264fcce641238dc6018402f806300ca511c9ce812305d504a6467851f0fb1049e371805f0026018c03280c3062619ac17382e32e8218cc11c41238022569a08bca011352108453740f193522804537851b137d03762068610818f00d401c85790a75030e39d98cc817b09c4360972c816f0124022869f0d2a0baa058c45f32d102ae0b28323304502560d8973c80a74f7cab4823480a30ef41d78c56809f1dcc3bb83a0809b14b429a8722801b013402781e9001a40bc06380f0809b0034029800b08161a64344804d009e07a4006902f018e5294006903f009e07a48178053018e002c205871d0e1240f422085390a4204a404887db2f1640b4780814503025c7a027c1e9001a40bc2f5800d00a6002c20586990d12013681d80cf009a3fda006c00d009e17ac0298095018e4e8c00d978b00a20034005840b0e3a1c24a528539022e412c0c09018812b003406394a50016102c384871d0a721f6c048cead2d9a5e22028c00d009e17ac0639634809f0034029804f0016102c34c871d0d121c2424f85412b661f6c16d404f801a014c063800b08161a6434497092d85003602981e90016102c34c8689001a41ac0678ff9009b127cbae400d83d2013c82280f5016e014c063871d0e3e003400c801b02164e8c05e804d08de21940f49060809b07a4005840b2cde002c38e840b0c021c242da85af0b463c343c58f70801b07a482280530c02181c0488ff9019a01dc82f95bf0076416cbf480b1001607a483483f920de0134028803120ba5ccc0fd800d0f7a217c40094dd015608aa027c05303d2002c20586010c06181c027906b012a049c048804900963fe4066905f2b7e00ecb379733148902560f4805301f6030c7fc80cd012a417a061c1e9009e5ee4835409590ce4042027c05303d2013c02880c70c02181c04a40b780a607a40278051018e180430380b7018641ac04ac0cf01b63fe482f8091027656fc04a80dc8187014c06380b72f161f6c0f4800b08161c743008709018603ec80885410a4e3cac0cc9063054e06f2061c1e90c06049c048805d0092012c5308ff92e660334af7905e816f014c0f4800b0816180434486070e1202dc09180911ff2033482f95bf007659bc06193752fca4182061c03b018602c625d80b0824702dc0f4904500a6031c005840b00364e8c3ed81c703ae07c4091970b2cdd07c6005906d088214840948f070a9641a20ebc1e90036031c05e93a2838f1c7402980b7003607a406393a30fb64114005840b0e1214e409181c7017b0a9c05e41c783d2002c20581bdacde3cdc83041238c023e0c2cb85e31f4102f60c39062816f07a48228053018e1a6c38f906b019e036c7fc905f016e5d4cc4d905d0fb6418c1b680bd20ca0cdc1a78d5a81874114bea86010c06181c5a58fb703b60b4cb9940918066181c3028f8e80a7030c069805303e2158422081290246425481880d32132152c0648ffb03d2417c0638091029212f2048c0d301923fec0f4905f018e002c2059015287e05f40489047086206f425594b4824715840f88441025207a4005840b0c02180c01d81232fd2096c817906d20de5ccc834854b1eb2095ca6341238ac207c402980c3019207a40e390612fd200ec22081292bda051409141c7a0c208a4bf48ffd038e075a220c7110e3a11042b14229afd200ec384800b08161c7403781492e2614fcaf68129024640d4859822908c2401c800854b1e0108a638e800b08161c2429f90b308c242dc3008f01045204840e48b1488c3002c300907f0a4a64fc814971f0c163d72091c71d0016102c384853f0c02180c091907f0c9a422c23090e2824718043018d831b0a048c85b464d80161494c9f971f1b31158602980c3019203540f480c720d6400c857814f097907c606180d503e2438406a81e920d6034ccc2909688c3182c6dc41f1818e014ca5281f08453002c20596f083e311b402980c3019207a40638ff9098213d2029c0c300a6178c06a81e920d617cc8704053818603540f487110e3a014c2b185bb0162419c8354053818607a40f8822908a2118402985eb205d11862f5906c88a3002c20584358d321a2425340538bb2034c06481e9009e014c00586010c0617ac7fc905f20d200ec05b83f90a965ccc21a8e7f1eb22164206887d0ae508a60f880c301aa002c20586990d12128c81d90d521ba152c86e800b08161c7438485390926148473341f18186032406a86030c0a04a422384c72005030e7ee81f11fde08a40f48fe1018e002c20586990e3a1a2438497010bd63fcc25385391fe2123429080cf1fb20724ba08aeb01863f7a114c1f11fde07a47f082292e0207247ec80cf1fe204a4220c4612e2508a60f88fef0c06181422081290452111a220c1f11fde5c040f48fe10c061814a1184412e2608a62638ff1019e3f62061c0c7035e06b47f58fd90452131c7f880c301b60b5c7f241f188a2002c1fc8fdd03d23f84027840b0c9a)))) (q (q (ReplayFast.packedGroup 6 0xd2c1d3872b001e1db401a803921464c348eb89a70a4a147cc6c4347868e018c03084610696083c01a8033006e47140cb91248aa7071c25ec9fd0b3a2892230c989001e1ca43a18977076e5ff44c243478186260c06181c713ea0184031834b0506017c01a8033006e018c08890f7238a0a1c18991cc866b0cd42d980c3038e003cc0389fd13ea265c39483b72ffa27ea19ac1c713fe29b4395800f0e861db40308035006600e403189a7131e0d1c19a913b21ee3f9c28f85252d5d0cd60e389ff00c601841a3898f006a00e4249811123b5095e17393df05c1071e19a81c70e4e154c12b9508838f11840e385a11451095e12b800f33620cd212bc461066a071c0078039006e18f4bde84bd04ad154e2308335038e003c3c6806300ca154c2d287af0cd6193425ec59f0979193601980392696124c8a846079306193c4c245a5806e00e4bde873f0c4618f435e89531022255a2a9c0370072154c39f86230d7a25222a9c461066a003c12bc257143e204451444bd94a6193c533446188c200d401c853b0aca030c19a800f097a286450f89492b525e141d889ae897b16840e3446181860cd40e385a11432095c34f4335838e168451241c7838e00d40198039066a11844e94335838e003c01b8039066a12f44e580c32f7a275c31e89d10e4e1b24063c743006a00e429d80c70aca2714be58760866b071c01a80330072118439485fb001e1d0c32685650af20cd446796a313a10cd64e2800f0eda4d7c43689c909fe154c3c987d9066a26520e3c6070cae071c00785a50e5266a44e846578c0e1694304865704ae169430481c7001e1e3402f806300ca19ac27b87b50e6b00cc01c91512696123c9a9469f933625fcaba966332b9195e2d28607001e164c32685652b8228ca326c035007214ea303c1c7011e274c2b085ab14d916962d28607145d16962d286078e7e07c22d2c1c7139616ac52985618e7a07c212dc3b707d9071e007878d04b61ec412d803726fe018401c8063038e1584529834928e515860e3822b006e4dfc2b08a2f0c9e28ca2b0c1c70a5b08ac01b937f0b2a095e50f864f143108ae12d808f14da165451241c7806e018c032937f0cd601840318347266503c639383272aa5003e01a803700c60194078800f14de29a411581c713b24dfc52a866b0e52095c12d8a71132212f43d691f5259e0c9caf29498897b00d4019803908c314ec1a7c5e3094107c60308035007201940f8425b80c200d4019803900ca1cf4b65853b0a82128428485ef0b15071e078800f14d2018c03281c7018619ac537822b00c200cc01c8063068e4c9c249914084af03c40078a6f0e9226a20e3c0f1001e071c538422b80c2017c01b803900c6019431e864f2f7a295a0f8c53b2cca15020e3c59f1459049e09384a6836b17eca304173876a06d2007c035007214ec007817300c201942e3858a82e71704007c00f02e61714488822b018e246448e847909fe071c2c7888f284e07c20b9c25b04ae003c0308035007201940b9891d0b2a248212dc0c3001e096c48e8a13144a277c50c85cb140615ac3a39979143d096e39e80c3001e00d401c825b1262248c11585fb0e52242c1a784418a1215021a7c921123215ac27f95db120d096e0308035007201940b94257801e018401a803900ca24d40b9c5cb0b1614ea008c7210a81003e01a80390a76067c03080652922003c2a0855702e5003e008819f006a00e429d9465292208ac03080650e7a003c0b9c58b0bca00d40198e30801f067c02f80350066004400785c702e602fc1d081df0a2243a40d6923b03324692115c061006a00e4032853b04564fac2f2858b0a12150439e87b6845700d401c82298e0a1c4c2a041fba47a45ec90741f19216241c1bb96f4838f05840ad890a824f11f427a412386ea5b72078c123024e03c209dd0f9237205dc8d541278246049c008800f02e1049e0918061002a0194093813b13fa26ac0f8858d13e607ec48a85cb07b227b4a2385cd0ad627dc22181c713b507ee0f889f300c2017c0cf89f102c607dc0f3924683e3265c03080110b7a171409689ed122a0484b5089f0827704ec0f889b91346023c2de85c5141e24c40fd8a6d0b3628920fdc0c3149e289439a88bc83e304ec0308065202e16f42c485c503f6146c0f841fb80c2004409680350066264c4d6890b0ad204848d0910502fa480a0f8c035006626642b481d7a4e247cc0be914e8277018403285d90b1a04ea0e3c42f269904ee09d857100c2018c1a49330837b13549a8413b8b222892093c123024e04ec4dc89a3011228e40de8a390dc61edc0e385c7141d071e0618a4f0e6a17ec27d85a530ba274c4aa847d2acd06f64f3806100be01942ec858d09ea032c26a83ab0f4200d401c933b267e14948f3413b8246049c09d89b70a36268209dc123024e3e34091812700c601942d381bd0cd6182409d41bd8246049c2d3806100ca17642c68571006a00e409d864f23e2149c9a3413b8276146c0a2c9b5018626f209dc99d0186269a093c7a11356265c03080350066018c1d5834930e1048e13d811707aa049c4fe812306d60dc44be872d0276030c1cd89fb13ea51ec4a3413b932e048c09d959a82470f5413d812300ca0184031805f13fa0d240a280c30f5627ec4fa866b03f227cc32781eb252d05164cb813b93fa) (ReplayFast.packedGroup 6 0xa1c96547e9806a00cc8e6818922591f0e031800f002608d418680c300ca1c0e36d87570cd618d234fc035007214ec007990d12c627d44be889b128d169639b95648b3346d41a3c19722290c3606381b7148607ac030805f03f200d40198063069634da0dbc0c3036e003c4b580c700c6018402f806514ae16940198a49068e272c2cc89f527de1b042e0830d129e278c27882f1012613448984599818606dc50c83470b32272a1a3c1b7018628642d296cb0b3a27d20dbc5a5001e06dc4b3834712be5b2c2ce8962868f003c2d08966836f0d1c0638a250bf617640db86a50d3e16744fe469f8d9a28943b785a52d964fbcbaa89d30d820dc423b8cc512a90d1e007805f00c60c44394834705ee0bbc2d2803712a61b042fc93ef130a26dcaa589fa8caf1b6c3ab85bd087e539a1a3c5a50186031c00a806300ca19ac32b8a69068e190452c98d50cbb17042de843e868f00d401983468caf193c98445a58186031c007805f006a00cc03180650f5625d452a8a6f14d20c4433582f70c9e0d1e899819723a505161e388b2818f19740638657018e1974007805f00c60c442d28347006e17e44a999111309031e32e800f00be018c18885a501860d1c0638037301e1a7c0a285f9129e64444c1469f868e1974c0785a501865f6c4c1465d868e1974a0789a28cbb16940618a4f001e017c0318311068e00dc479880f0cba26e42fc8955295a262232ec34711de4de4ba789888caf1d0c1a389b7130a19361be852c8b4b031c533834705ee19340638a6d0b4a0184031861f86964bba2d2c0c714ce0d1c30f8a530b4a597a30fc05f001e018c18680c714ce0d1c01b80390d7a188c30f87250c7a5e6c4d3464d8f1a1eba2d2c3cd134d14b618c95f08953018c030834b006a00e499289aa869f018402f80350066252c0fc81eb291255621a3c00f12de003c4ac800f00be018c188800f018e25cc4b386570d9200cc01b8347127a1b042fc82b312ba098441e4347801e030c4b58737319625c215bc03700726292115c6c3006600dc01c82b7094d031e063800f045616d44b1422b868e1694353834f13260e14115434f8c9a16921a3c0c7069e0d1c2d284310a5a12a44a1864d85ee19321a3c7250e621cbc1a389f48953169429682f104c60d3c35386c9006600e432683bb2a120e3c21c98f12812239c2668741133e12a4163464d869e169435386c9006600e4a0788f311526164378452d8b4a0d3c21880c70d92003c4b1895b127a1cc43a783b731e110c6007805f006600dc03186c304ea0c44159434f8b6a031c2db89c284570f1c32640c7818e16943bc878d00c2017c03180650456122427b87ad03e21cfc33587350b560d3c047422b818e08ac2d281f113a61c9439f99a913950d3e327945a8457017c03280c7007200cc25084f5095600dc9bf80350a76159428a87790f1a018403187ad0b1619ac2a2822b26964eec218934e845700dc9bf80c70b4a018402f806300ca08ac29695c128b5031e01a8033007214ec1a78035007214ec2b285b70b4a1b2401b89d30e4e031cae0863d2f7a272a2d2c0290b49195e007874312e116962d285b5006e27ec4e8898512a64dfc3618a490d5a197432b874301951976007896f079a268232bc733001e25bc36b942129fa26dc1b882752e59193613488ea8b4b16d4007803713f625bc4e8898504c64dfc1c5937d05de596c52445538e4e1ccc4c44525801e004c4f28a0b2b4a296228fc317036912f64ab80c3129d11861db82fd28a260921a3c03700721aec3114335a8a25092192c11123c1096e36486ee838f4d7c40e4129a5fa123c89a40bd8d921f22014c59f143d003e0e380bd0aa61c9c0948029001e265c4be937d072a083c18b8702801f003c05e859b1335003e2a98029017a003c3b68743025217ec12d859b12fd0c7e03080630691096e9be8395062e63ba014c00f017a154c09487272a1223a442588e510e620ac1c786b50e860aec014832513420edcb1b98c704b650241f7845d027e092c17d865d063e224c01f8054864b018c0308349001e02f409482830ef21e3402f82fd0f5e0c4c9774129817a154c393800f006e00e419a8129068e66cc408894f0c7a187c35d8324868f04a44a943258b622512094c335001e02f43bc878d00c200e403187af068e04a436186bd13a229242068349265104a61a3800f0f1a02f43bc87af04e20cd42a987270e861db4019803705665cb4176837102522924a4c88e91096096c4d0412980c200d401b803900c6187c31e834b130a47843b190b926524b2c1928128868f09c400780bd0aa61c9c3a18033006e00e436486a7068e0accb9682ed06e22ff4a7e88e711521bbc31e864f0c3e0edc4ce4347866a003c05e85530e4e1b0c35e99b3066a02f42d889ca866b154c05e81c7001e00dc01c894713f6204431e864f0ffe27d205ec1c7097a0cd41a384610a3e030c29280bd129e16941a389528b4b1cb40078743292a5ff2292c1c708c2030c19a83470a3e14940318061069600d403289b5135626dc335864f0222477a292c00f07b619dc4cb451f8186003c0198037130625044bd82710d860acc05e898505da25e41d8965e88c3003c1a38957006609c419a89d70d8600dc1598a670d920bb4b5f8371293a269a1a3c347131e0d1c53681c713fe0a0c0308063070e)) (q (ReplayFast.packedGroup 6 0x217e3ba9912909f0ba442748598bf61cdc18b88c28e171c7438987190e1621e2429d73b0f0921469c081b303564852408c1390a9612b47bb46b187761ac232bc6cd0cad0d6e3a6835a900b1a949754801a02e66ba3ffc6c911b51fb63a4833a8fd31dbcc5542038d4a080a031c4d100c5141e3bb85068f9b1ccca3747c38b2e2cfa39ac3b730290e5e34a83968117059c04547318da2229a1c7c38f1b91090612097788e071b2472340c981925aa21e2c38130090b2e1e282ca8d471dbc3e6469f8e5a636232bc6ab2d11189e1d5981c88030094200461f8e5a51ea101c6c70405181e2a2961689af1b2c26b4561863265b22a9d93f32dd1496394969a897b1cb4c6544a98d565a3221cc72d2d0110c6396954687f71ca48e7434f8e5260021a5c7292fd90d060189756865f0124b984327add6002a18fc3ab32810c3635e873f083e4dfc1048215065e0fec184c00f083e14341878625012e129a171d43728761832166c6870d1a132a15bc7050e16158a144c13f0ec908de26484c50d4108ae115993f011e159c594422b96262c3c2b58b1a83ef50c445f404d809a56ea00ac0151f2a168475840158b6e00520dbc06b2c1904a63a386cb085e191431488610961049639387311e25045e58885b51671031e35287470ad665ca061c6cb1152218c268950280cb21cc415874932ba0ce431e988080c711d436584b080c313c4233853a80bf003c38d944b285d00e618b85a4806f547494c403582720492019c4d909a237ba014c27b05c500562d18e8e8027170421f400f8186003c0098063022e0054014863d0066299c4eb82b714a618fc1848a5e806700a431e800f00be018c18880150186031c0308037007200cc4af89d105ee00d44e597bd13865dfc30f4035802a00cc4e880290c9e274a019c0290c7a0adc032803312a6253c3278954806700a431e82b7001e00cc4b7896b0c9e25c2019c289006a1b3439980330072616421c403580ca00a431e82b7001e017c03183110512030c01b8a4916aa0e9c95e4029801e017c0318311002a0a2406180c700c200dc014803513a201944a9889b16aa29241a5937f025227ea01ac029001e017c0318311002a0a2406180c700c200dc17b803513ae01944ab889b14a64dfc1a589ff02535dfc9774065801e017c0318311018610c40db40359c5a5862014c00f002a07dc14480c312e625bc4b0895f0e661b2cb52893d08620e841154015802a07dc007802912c2279436680c313d21acc14480c7006e00e4b0c82f711ce22a437886ef09b218f44f0808913ce276cc0497bd13c50056007805f006600e40318035002a0c44094401583ee00a44f2803509b2278402f8065091213c408b80630dd61cd400a8668806b07dc01489e5001e258417b805f001e018c18881f700be019424484f1260900a6014800f12de1b2c14480c312e61ccc2688035087224f201ac00f005225bc26886cb018625cc359847500be01940fb848909e2045c1448013006e018c186803511ce218c45484b10dda10ac31e82cd31aa08dc4b6862725710c3601c831f264500d635987330ef6124c01a42cd801e00dc01c863d0c162012014c2cd018600a453342cd80be01940fb848909e21344007805f00c60c7c18882f725d100d601a8033006e43f4193912883ef07dc08bc0c714d2030c538800f12ea0a24b0c88e711525d2c31e803700720b3452a97bd022d0b36063800f12ea030c538961911ce22a4ba5864f14dd07de00781f7061a25c20fbc1f705ee0b32186c2890e5a0b340fb80c3001e004c03182f712e658644728873314e25b411a895b331e0d42166c1f705da0a24061800f14ce032c1868b550716254c2e6892b059a26dc21889d1283a4db2166c2890186299c007896f006600dca1086a30d660acc16689d0861b003c4b783b313410abe0d581b3241107de14480c3001e018402f806306220abc4b98a6703ee0d044d383b325ce0f5cbed89bc83ef0abc2e080c3001e25cc49a83b900be018c1888061147e07dc0f393b0855f0a241c587330ed6003c02f8063062212ac030801306960abc065896f211e08d44d08a1f25a20ecc11383ed0a4a211427f9546855f0a24b0c88e91096018c030834b0716003c02f8311006a00cc8e6912d03120fd2144c0c3001e00dc01c898f12b2261435386cd05ee25dc1d989890aa61d24c0596792d22260c4a0863d0ffd00560078013002a019432b41b787426212061c1b701861de4007806100be00cc01b806300ca19ac188834b055e0a244aa84bd127a254c17b864f25d90a2606181b7006e003c02f806306222d541448a4f257a2622144c1b700c60194061866b001e017c1888b55051201841a5986d0c0d0a260198037258244cc14492f4861308d41a841f18f061b041ce41b7861a030c007801300c6019411a8703036e15840f8806300c20d2c0db80c300ca1634658806500c6199c999990d1c8107c60078063061201841a581b700ca1dfc0f8858d095264344b1897d2fb627ea184c06300c20d2c18681b70186003c009806507360c243bf866b03e2163411a83510d3e643472089fa861306dc030805f03f2003c1cd830900c60d2c0618779006600dc01c80650f86199c999834f24fe49d488b928f050e182c25e434f80c601841a5800f07360c240db8033006e1fa41f3834f2286) (q (ReplayFast.packedGroup 6 0x295606880db01a6447a093c46d0a825d640934a538c7e193c6e14a4f85d250642c54a4988da049a522d8ed13a20bdc17e859316cd28ce5198b490c8a2d12521c46327b928fe3848864947b4c6c90f833725b528e619b9278945f2bc45178b2e83f75cbc2e6909a81b303640fd4a338c9e620a008c70d002128be2cf8b40945b164c2d58b3894531a3ccdf4a25835e48ea50fc2fd14fd2866126996727b1284e17b99d2942319a4330825931a127f64f489fd322a023c25e8a7e93c3035c4f049938dc653420fdc1fb132645ac0d991f693f727ec8df49bd937a2782292c08f16461d1c04785251679283e1f391d88f3746fc0c0924086bb1dd43cd835d0e45282e1239274937b036c4de4a0384ba26e2500c24b048e4b244ffc23f2dae266a4fecaf309b22cf24fdd1b50dd647024fbd27f0dd64a5a305c403087d00be017860b08ae5bea4fac0b107fa56b24f9d1910352458a4f8d18d249e06b490c49eda51246340d3921890a321448cb92ab034e48b213cc27904e208624eec9dd132b277c0474955808a255206cc993132a06ac0d4915c81a327b406880d9226127b688a80d5250927a626c84d515d1279e18785410216104a4f2d247230206b490a49e3a332069c91849e1abae574c8c549df8c8a3e6a4eec9990c9e65424edc5dd20352766238858a93af177c98249d38302493a4e8c2fd05ee2dba093c12709ed272e17b8b7693930bf417b8b68938b467c8db81a722ad26fe4df93149387488c92d81ad232526fe1f4929885cb09f49ac82e4937b03348bf49b98cd221ec039445f8096117c03949b7832243f24dac64f0c7e303a4d7c03d22cd1016a7b843f080a1502436c03f10d926b602280c131520c3a4d5d235034e466a49fc2fd05ee24fa4d4c2bd058245524d3c0e909ed268e0a3812c934300c4a71499f8eea174a4cec7a10f61266e4cd824b04864b724cdd2d1048a4bb245dce491e39063e09d818f1175266606584d909aa39824cbcdb1079a327219dc33b02721d921bdc64510c1060e327837a82ff05fc0c190f28277521409d4995a3fe48f40d391729327264c0d881a5035e457a4c9c1fb034606848b24005857e00124c8d12d239a05f4925498f83961ea2209c413004d0786113842f03c1262609681da930f066c89149858302470a4c1c163110a4e3ca98936492ff0bf45b5497d801e141a4bdc625282125e61cd826692ef09c44bac6010d7a1a8202fc71f00bd25ce36f95669007023c2cb8b368f9f03ecad541e1815a1b643e781e1105a1a0c40141ff83fe08624b8c70d0e4214e2349c6930d3a132a4b7c6990d22132a043c081010e0b9a4b6c0df03925d0c263985292d70b54bdd49679476327a4b1d16f246e069c8fc435b82c20d6a4b0c4fb0eaa5542102c2050471257e9568493223d2576344878292b705845704959a0ee2b9a4abc319063a332247fc06f022a23fa05dc1db0176173a4a6c3191299227626c889c92ab0384039495392a664bc56d495382b25b9a4a8c6c93279253e23e86dd0995253618b8d5092974decbe749498092094c039421f8d921b5c5ba42018402087a4a3c319123122762688bcc8c23169444e8610928b00ccac08e2e806700cc6ee84d51ba9250e927926d0dd649ca4a0c68f0d0e612a49ec031005e00ac893492b8e9e0ce248cccd3062e353a461cd5d062e338207bcb89071203dc4618baf075224646058c05180e5b6c47b884b07de0fb40ef82f7125524d61c4949c9263077c66c492b96e60f4c54048c39232302c1ed8ba08a33426c0ed43f38e7a14e207bcc05180e24646058ba1076e03dc3da86ae81ef24646058ba10e9e0edca0588f110e624c4b1b863d318e24ac601882b11de1db407b8bdb30522f9c5c483430d0a0c5c8538223118618e428c96d1262d03de2ec891918162e843a783b7281623c443989312c6e196432d98c711ee212c41588ef0eda25344a8851517120d0c18b9583214e230c09c80f70a921f5ca3681e506020fca498c72d171124ae48c8c0b281623c443986451c6e2e22491c3b325b1246648c8bee86af09a41e3835686a70c641b983529243092c3eb491d8e4614e4205800a9233168c2ce85970b4230245ed8bf9178624563d596ca8ec30ed418b876f09fe048446188292b0518a63a393fd10e655ac31485470ec124463c387890e1a568a245c6c904ca0bf41d883752c722024af988b50915242e39c83191479241e037952a920362dc52e41b5863206d247fd94d0a7923f61d893fb26f6565a47dd5e31a6a1ce479448eb84e254ea449c73f0a79103e2ee813f081d1f763ee8e89091216dc44948db876e5234ccb402d8ad25702004c2fd05de3182003c5a91c91001612180090fca02bc0028007005916160a685330b0922fe3808354917b365c2e48ac89013099436482fd101261023e0c20907f5090639e853e808301043e08240804304540108218916700ac018913a914f119c2784647875a191a44dc7c5130e52e2449c7dd0f863de2007c00f28a5205e0078816859f003c1674883801e377a274c00f09d105be007816e90ff003cb72450f801e143a117c00f045d21f6007944a8907003c2414625801e1892187c00f061d21e600793b6804f003c0134073801e01ca437c77702d921b609c8d3a90cf30f41e683c71ab1219638e994b00152186cae8439119d) (ReplayFast.packedGroup 6 0x293c16a4e21adb21e7c1ce935c85ab17043d081f305a924ee49d8193033644526efc7ab0b0537262e683469b8711f49d9409f80f6027a6aecfcf1b2d1da6949876925d10d1e1a38d5c8a574dfc295942a91d72d2447549a394de5df21a3c5e5068e00cc3d085d105d24e8c00d978b2ea652944d181da95872b9c561818703364422573c19315cd300e57c85a315dd2f6e0c98191228927f63008b728b3316640c8818d21e9213e52a90b68bdf17bc7484347868e14d43ba85e50f322dccb1896ec827705b409d452b849a0e5a288d4f7083e53ba1aec18922210d1e28880331806213c39e87ab2fc21afc1748a4f181e28fc1ce8a011eaa14ac23494f7083e0d74bd78346909f300c42745118a221eac2f9884f80660e9c318451185d2529431887b70e7a219417494a50f3a1e643d080330eea0e743c089fd08d214c42c5836306c2051c350884f010a144405f484f80660e743cc87b70e7a21943ba87a10f3a0ba4a52878113fa14c4190836129ee293c42786f905ce539a4fec8650022150428585d113fa0ca41b7992905020c3a4fec3652f461a82427c033073a1edc39e886505d252946078a4f0f3a1e643d0963b109e1dd423494f70a62162cc6a836329f24dac0a394d131d250344fe8bda9b2f1a2434c849e853b469c375829c882718942098af097131dd40848b8930f128a6c6a829729ee28a26cacadb14ba27da6bcc7470e921d146ca487f90fe41ba6aec5e50b0500ce2f280329a770534aff49af807e26ba662c071198934d602e80590b1134c62388669198b01b42c44a49abc2564c2c440338066160a4eed4f113ba6352500ca49094106561519486831f280495d824925d905fe1c4928a8277063c09d817f032a4692658d10d031246a2630c37707222b92605c17502ee43fa019c5e500652cfe3ba86030eae2dca529d1cd07d2475a4fdca531aa51f763e187dc83ab27ec59f85990dd6065c88f403380661b846058c610e121a2434c800b2e0221942058e9103a9318617486e10eea1edc39e86c126ea01f414d93c3013930f60d281a92409302e3cc87750f6e1cf43ed8c0f16e6302a607c1532b9e162a605c0330b9a1edcad48c031a6e05b40f5818d12a646a2604d70112dd301e23e9802980b0644b9c4c038be658c25fcc5f303e52ba61278204947b0da41d0403380661794cb587b6932b2a042d7899493bb0d4421f80250469157e57489dd147a157a5f3d9511dbe65442688e949787064c9894b8987ae05aa5b3c07b01f605c2579cac315cf06440bd910e958744640c2923a947328e40c88193228d28e6890819b254127a6bf087b6935b5e0404e48eb91d6064c0c691e291d74a840cc91c08c6323ac3188199033643ca475c193031a064487c4631a232065c8dc4015950200542db80b98c9e191475040338eea17943cc80330a6a053408a93d30fb61eda019c5e505d23d543ce87a10eea28fc01982a1055a0a9c03e809d26fe296405c94a506860b568d3829d0dd62d9c949429d853a06340bd91b0853b18c44fd40b980660ab451f879d0f3202e45f34297a9e2182a05cc73d2b52300a019ca3f0bca0ba47aa879d0f322f9c39e95a90d8252945fc8c03017253c42c5840500da6354a77863b006626b430c88ea806702e43cc879d17ce1cf4a7884050c7653bc2f2858b02a628fcad486c118062fe417494a51eaa1e8414e8b6b05aa4dfc06c98e921f659a401983ab13d102e63cc879d147e2f9c39e95a90d82300c5fc85e505d252943ba86f901725314a0694ab052e1a842e88511b30263a205cc7990f3a28fc5f3873d2b521b046018bf90bca0ba4a528f550eea02e44d684690a62162c03696050a2263a42e849ad8d821cf451f879d0eea12842a0850b0ba263a45e185118d822bcc159956704ee030205ccbe70e7a56a43608bf90bca0a742e885e516d61be43cc879d147e300c17494a51eaa1e84c7482d5017226b4a828bef132a43ec0f58b890a222b9c51c8ac2935b00444d6854098071dd4c3c4bf98e7a28fc3cc8775028e04125f7cb55238244840be9244971307ac5c491be97cf17943db48eb8d7a23ac1594bdb81b214448d390fb21d228e41608a8c97870a5cc4b86a0975f118c22242a9852e0aa25d0c53109412e26920817d223d2dce0a694c896d7564caf0858a96d307ac4ca4a5d94ba4bb2318c1812489182e3ba835131aa182c3184b678dd61da61f3931a8ecf1b0c25246f38ece1bcc3b44b55831a064487f4b4983be28ca5a2d121032e47021a3cb2913f64a4c59f86eb068d2cfe4fd819722412cf639a8ab907622b3a594c18d141d272e17e89ca96471cfcb234aff85fa0bdc5b04ac3811e13546bc49e993d22b0a155d21b26160cdc96b429985560a62579c68d316926664cc808e95e3009c187840895b72b6c9494ae9932a2a0432786450b2a3df2573c9950c9e191426a8eea95b74c6c1f2930e941f283c8e64a819c42618c7db4a7f8e662ff2538c29d061529be238943c909f17bc4274a55932a079c51949fd94c227f49a083e7260503460688a54935f010c4d74a6d8ab20ba49dd4a698bca213c2e384ec94cf171c2e5854513d2299c2688afe94cf27a45784a61b1d203645194a5fb22a1354ca74a5d87ce4c7a52cc4710cd65ebc0368a42949f198c52749fdb1d203644fe4a578c063ffa068c0d701a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b42c581470f365be424d8a3f00222614286810a8f3705e4a9b879a90cb58ec0fe801502f21744019877510ca0b5c60489bd02f254dc00a85d1006626e216bc7752ca607ec16b8962937b2dacb288a4e937352fc61e486582f254dcb1d82e9002a174423e80330ece0c4c4328a59083e62fa432c94310ca0d1a4c2c45500fa54341398af092d706340bd819121e118860c68511930a491a1a4d1c904521ea20bcc17903fa0f645b541fdac76005401996cb288e1be4a5581fd029a0d24251c995266507f600a8033288e1be4a5582e92d9652944dc41798c4257ecb1d801500665b2c0bc814d0a6a162c4ec94f1083626540fe81cb06922f0c1a341fd80660054b658179029a162ca7889d90a6a106cafd89950c422764b1d82e9294a0d246ca4179806658ecafd89630c420ba42e680150eea25ac3d287a703960f640bc94f10a22277452c937f0d7607f431d8397087e128c14c95bc82f31be40bc496b8c4257ecb1d8033288e1be44b586e329a207240bc496b8066511c4b549b9932a47d495b817524e5188600a86210f4a1c5401996cb147925ae01986f92bf6250c17494a5068e25ac37c8347128658ec0ed81470692283a310c033002a5b2c31083d707411886b1880150066511c37c94ab2f3a57ecb658b6b0c420d1a4b5c1fb10cb05dc6ef46218df258eca51899514b9182e91a92190dd648c22c4c6eb268915fe343995e8abf27844de440580b6104a14fc37707120e345bf4297a3de06049364293a30612b4969412b866e4c8200ac015006604ac14993990f121b04662973f06263722149c12b05b509e660185b71806168459c425f937e4bba095c2790afe16042f38033002a0a4c12f829723d2039c14f82a5052a5cdc501801b02561014384811510c9101614982790b82179c2c0857f04be00cc00a97550eea0a5c8f4972301ce57dc14f82a5052a2c8cbb6860b0f4e566406c8c61146605bc989425f94d200540198bef080a097cae289b8898f447c0cd929c880b26fc944817b249d0a5e573898725450a4e2e28279802a00ccbaa87dc82f30d1c4a1817902ea479200ac405029a52dc2c482970afe101429a8b3f26c627942f38293028200cc3ba801527524fbc263868916e61e9416840158b120a5c2bf84050a6a2cfc9b189e50bce00cc13c80151459131e5198a2c84f314d459f85330eea18844fe983114e2095413c87a506c10b461689247242a06bc95542978b121014149814d0b16508c0a0853514d200cc3ba8a4f05461e0c2e8829704fe1e9406c84c68527162453484050b9a17140a6858b29e22764b1d82e90a6a14cc0198775149e2daca7282a105465b54bce86e307b21e0c38896cf294a0a4c4b5855f145b49cc8a88177256d1626202814d00661dd45d093a9145a11c433085892e161d5c605c53516e52e86202814d145a11c42c4970b0a6614d42388b3f0cd209643ba8b73167e1e9433096c12a4a1a3c1b04a2d806629a45d08a2d12852e860198a69080a05344ec894318160ba4c6d8ba0981710140198a69181607240a689d917dd302e202858300665b3c534963b05d2302a6efd13522a21bac8a64c0b92c614d43ba8b73294a1e940ed4bf98e22646a1aed3e51692302c1ae91b285a30b4493281a9240d0b460d294ea852f1b84b1d82e90eea293cb9282a332361c441684293ac76293c5b582a305261b8c1ec82eb052e076c11c81472f81291652291d4941f05d4507440580662fe42c185e71bbe10125fcc033080a2fe46efc9e51c610b4626282d097f3179c5fc86e316d5101620282db080a00cc9d48dc9806629a466295771286160c516c5e7174110160198a2d0e7a4ea43c1868717f2372453480330b8215fc20297af17dd3726516873d00661e0c3438bf9275229a461eca5917dd2fe62f38af905d211a4114898f31b52fbe4a18ba182f60d1a57cc5e72c4d29a623685e314c3241c2c54a45a3ea1bac8f74a2f8346465a516c7dd0bc6179c2e285c1006654e43cd95f70bde029c24184d118051e6e0198e308907120c3cd49e5854247a22f7c9e50bde45d40d3920693cf1b8cab349638c061804b868448909f007c00e97612fb917be0d181a122d112ee4b184bb034606848b044c7945e28b457c859515dd12ee8bb81ad241112e618593eb0745120e0c6817b235d0d86c6083a2868f4ed494442dd947e2e82043c18d032605ec8d540338066377c1a385c1012100ce04385ef068e1704043814d13b237245fc853500661dd43cc89fd2c76293c2c594f10eea2dcca72884f14ad09fe6048b72824f0d84140827f13cd021e1a385c10b06049c3cc83470b823724019877502da021c25c82dd05d229a4bc597e10d7e129c1b18a3f0a61021e09383471b921e643d085c100660b7452785c12c761cf4a4f97eb05921b843ba8a3f021205acad38483010e5e9c26582350d72118c52c960685bb0d1c2e087b685ab30f493181a1245508de9529211035e4902093c3470b82049c6ef87b6824f08dc2368347098212ec25c85c11b9207cc3d086e100661dd451f87b705d229a42c5873d0d7e051c350950d024e0b5420f8a5885ab6354a558a6117dd08de1a385c12c76528c1a385c10f6e372451f8033149e1e643d086e10eea0b5452c86f90d7252fc5228e21098e08dc16e863a948b07cc52291a685ab0d1c2e08dc90066) (ReplayFast.packedGroup 6 0x3052000c13900011bf6a1a84f08db30f2437e46a38db21a8a345cee909a23a7a157d189055e45840d4917686ab0f241aa45898b124d0a298c9b902d901461dc805083fb01f40fe435592960d52103c34313ae14c43fe855b13ae081c29a8533136e1a2c3ee877312ba2dca3fec57b0ff9081e298961f040d275eadd9523294a081e4db820708fd1ff62e4963c8a6327fc3ee820713ae1ff450789b70a6614d42bd877312ba2dcc3ad8a110a61287e0c88ff492bb1c244ae4a0fab76275a4ffc7fd13ae053425084690a6616323fec7fd0b9213b23fec9ff13ae1ff429987b7086a14d485f8a0b8ab62dca4ffc9d708da5ea23fec46d0ee65ea429a85332d9610d43fe8b7293af275c4db89ff040e282c2bd97a50afa07e403487dd2752283a505c9d7136e27fc284820710ce282ca528069141f55dc2984a0b9cb6275a501ca0318be16846464a038b5a165c62e49ffb1c6275e1038864936b15740ed4207936a26dc4eb82070e7a5b2c3c182ad303d081e2e489b50afa4eac10349fd8ab61a2a103c9d70fba587c4da857b13ae58f44eb807b2c1626d42bd857d136e15641d383a1054e0a6c04c8165040e0d1a4ebc9b50afa26dc9d589d693ef60dc1a349b59a7626dca918091275260dca5289b5068d200604788011ddd27b60e98037806e4bba071c0e31ea905c63b9839b02e1278e2cb85ad0b5239a24f0c1eb0fcd1ff63ac87b482e31ff40b8418f93fe063a4eec77f0f6d26fe2e387b493731ddcaae49b78b961ed24dac5c91ec926ae15f912a93271dcc084807b2f160e6c0b841fd83fa4e8a4c2c47d2f01121e38d871f16e5049e093836e84ff4ea4234827f31a5101624385b53355081e9bf89492aee081c20248678e7e596230bca0b24fd0efe43386171ca20efc6e8461790ce32e205cc0b90c2d238eafb972f2eba5d4c23e993285bf0f6c6d0425ba8160b7c12d465f8162197c471495fa27a12442499322802b00544af4217842e2c8a4bac9f725251e6e2d7859719291a7617b82fd16d90c1e183830500e5021e34e879b010e061c8d2469d8f36021c8dc468b9b2e2dcc345869d093d25ae23e82cd093d131e5ed84c691d71234248913a90cb25ac4329109032e4692432c185030243ca3d3c5970b5a358a0eac59905ae1bac0ea818d136d1be60fe9848853b0a7424146e18d4a1aac07b46179d563a922e8c47130721982298cddf030a250a24cc499114d14962389362822f045c2ce85a31639144628889b9238514460c689928997085431144879d86167476e40db819e036c8c64463948a06044a144018d8259c216bcb5516890b4e2369602852b26d407b425f8c261982117d52708fd07c62368a6081a7034c06a930482a7042c39e83a0821707c41d0409f996205dc0ba90f6806711b425040158922123488e401380265af400a4013802a00cc3ba89ab00260744bdc95f70b8258ecb2982d717f1004e0198015021626ac009973f013e5e2c2318d31288e549c36d8cc52aee11c493d8d350a4a054c0b682d32c25027e08580131a621d5c36d8033288e3314abb85830b825cfc00a89ab00f61dd404f822f052a25d42438397004a4f52117c10b00265d9c00a803308c634c4a23952708e22be412f41538d7a1d5c36d807b0eea186430b821505320424bca8027045e130c1ea8400802700cc00a810b08c626ac51f815310ca1d5c00995aa894707fc350401388e21dd401181090e7e296400989be82a700544d5807b0142042c00a89ab006628fc0a9446383a61714a2386f882a701ecafe8069036e55dca2386db0eae1cfc35e8b88821700cc0a9810b0bc6179c00a89ab00f65b241a3410b8996054c2f185e70b82128c00a89ab00661b0c514816d02160d1c169d69511822922085c07b02d6041cbf580990bc6179ca558a3f0a2a01ecb118775068e118cb4a95bf05a61e9429888eb0215132e01980151356054c2f185e72bfa039c1a3c347031a2912231c85114664adc0c691f482a7128c4d580150b0628fc4ee946702a611b4b1e86e106931494c24415386921e9c25189dd28ce160c01996cb147e58ec17480152c461744a9384cb08c6290c57c81530a4a0c4c4c283470a224cb42ef8a1e8a4b1b0c9e3816c8693160c4ee94ab0066128c00a96230aca511c1a4840b08d22be44288a330a4a4adc2ef93528947005401981d30b8a57ec2c189e106925b2ca55803308d2162c0a99447094527862e289dd802a0ba4afe89ab802a00cc4d58e3093af070471849bf88e25eba4dec5c502d926ae0e085e72a6d14461a389ab13da1bac28849b9832647924c9c19925450f2e0b383218642009a0f0c3cb03c126161a389d7170e4c523fec7db021114464f192b282174adc93b92af0ffa49f200ac0150216178c28889850f4a56ec29985351b2e1dd45b9498582161714288814d0bc6179c2e08015130a57dc250853332fd26160a08033288e21940a694b701b2511ca558a3312c749cc0bd92b690cb11c4698866904b25df23cdc199010e060491d4621a88e264a288c10b0bce00cc23f44b9854212e223fc6210a2205ec8d9427f89421afc9d484a508fe1092085c10b0b0507f6361829b0d4104d609a922282f311f4bda410b802a05e42e8877503fa1e940858e910a6614d413f8d972ca61282085c89f05d200540bc85d108fa1b843ba886508da)) (q (ReplayFast.packedGroup 6 0x12e625c85dd0bbe4cda289d3cb07c649fa287cc13256a176c95944cf8bbe176c28992a6899311cc2c744c58f96163a25cd29f0bb64a721a2c5fb0d4a0d12249c5a31ef511b64a688c488d3168c70e40e181c238ca22bc3db0a363cea071c0e32b2d112e6d580031c510ffe0658e4d000637321b0c09708250d7671a80031b6d0cbe2d785971f2103860708fb2860f2fb4182c5a117810b7674f85a11ef50b061dd948d242d0afe2cb85ad1d190af675784cf1de50a8e15182bf057a0b0487542bf935643b2151c2a302fa0afc15e82c122d90afe8b982bf24910a8e4d491cb057e456213fc6bb3055094e0058493091a3fc20ecc74307620c64ca9936683ab47ec8b881a7247100ce234803282df002c22b844b21b1038e41b882128fd03861ed8db481070ec41dd8a8e80770eec5504015863a0c6465f40118022020c30186010016102c01d96b90a4a03842e58d9713ca038c83780150171038e300860303a9038630086030f6a03849ca403b802211b4b7085c7002211b4b70963f01061a6401d855d0f6a298a01dce5b0076180430187b321ce03865b4907081070044041877301c2038c284873d2d7205bcb6593a913ca094c2ad85c92af22dcc298835c82df26fc07040e381c2171c0b740e181061dcc07180110aae156c07085cb04fe1cf460585312d7207644f2886483b31dcc35f86f903b109fe07085cb01060044add96b904fe27942c6839b02da219213fc011010603842e5877301c61afc37c8faf04fe206c25284a113ba1e841ff858d065e6144287983081c3156c041877301c600442b2816f18165ae43da93a92d96279415180e082df0044add96b912ae0a840b742a3933214ccae08be6845f08bc8f041d99f5e21920c4c6a52d2105be3da8e3081c34534959818923dd020e0088083012215ec2be87b702de011426484c501c20c1c1d3416f810602443db801103b21a2c071855b0ab21a4c60585a71c61038607080452bc20c2c0b7819483b31724041c0910f6e0044b5c80830ab617543ba84b9181638c2041c5590ab6004404887b70afa15ec2e582dd008a038404181d90aea25541b083052d8e0a8c37342dd80225ae404880e312c617444da82dd0fb9258e0088963054263dc1e983a292c7074c00896b90f6e3b92373c16f0dce5eea16ec57d009e0e849d583630ab60b724abc58d00211be637198f72c591a2e0a894408c371b8c13d8ae905d51636331952328321632299c5330d16135473245d1ad2a587c4da45a7ad2a11fa071c01108da5b84b1f847d01c6171c2ae87b508da298a2aec6633266564a071c01108da5b842e387b30aba598404880e30afa38c49d58ee48abb004423685c92dc1150639e858c82df05bc85f453389b21a2a27bd4a9057a0b048c24487a3d6452c0be92648893112424381af036245a2243d1750366481a224d197245a06b49324349811e405c7354341aa3a4bba117c1892285081ec4a8b5a83c709244cd93d925750046008822f0c0618040f186610891078e117800b08160044103846d03c6121c21a97a483c7257400586010c06427c8389395049607a43f38a331502078c2d385ab0682156486d40e38aba1514074963d134e126c07184ab08fa12fc1a481fd20b241cc82195e72015121e07298da868f1a0471840e38982038a080c1012b5509feb65827f094108be11787dd068e1dcc24395ba845f0d1c117801109ee14cc29a89fc89ef0244b6595ba868f0d1c3ee8347045e081c0f98011275227dc2bd85090e7a1e0c2a086c10846007c0508e30868f13dc28488670022081c0f9822f0ba20d1c129d57704a619822e8c4f70a12219c0088207045e174452c85d48ba307cc1a344f78022081c0f9822f01224ea4b6589f6845f081c008822f0fba13dc236814d0b1a14d410385d110de282a2e8c4f708da05342c685350a66081c008822f03e61be42738ee50936174430d9579132a258a2e8c5d112924ffa37cc46d040e00440f9963d1dc913de008820703e608bc3ee846d053a21bc71884952c7a12fc37c425384a64ffa14ec1f308fd08be2368773045e255c23681f3053a4ea423681f32a4613dc35f847f059205b421293e930922802117c77308da08bc4abc14d0b1a121e2ad8c0a853b5b2c4d38e30845f07cc117401180221edc3ed829d147e5c1cb5e869b0e3e63e214ec0110f6e1f6c3da820703e6180c30086612a46171c7b28d5d14ae028c0eaca55143d004610387b50eb2255c284801113ba14c2008c7b5040e07544ab87a10eea1d64605857d03e6004414e886514b2594c39f848683ab081c00881d50f6a255c28487590eea07cc4ee87b716e614c43c0854110ca120c53387751346219c24b86db2aee01a40fe49578f6a075423882072f9a60dc03680590a1e19a242fc08f202e2c4a287c6db0eea1d64add952303e627743db878110be2194bf597a70a1d217e03e976d03fa4eb424b862283ab1ed43ac877503aa142410381f3002227745b985310539075610380110f6a1d64add952303e627743db81d513260a72243d8e701b10046103801112ad0136243804c802314240f987b513ba1dd43ac885f16e614c400896f910c9255e4df8f648a1f143c29844878e1a121a1e5c165079522be3b788ae9187255c461448b8d52122a07ec0fd299d252e1c495a0858f1b3416347fd8e76) (q (ReplayFast.packedGroup 6 0x640416685cd011e646449145018bfe140446249238d4e1c9c3bd87ad91ce22944914469b20211a4166808f0e4e1a9c3bd88df271e1eb2491c5a30b151eb62d18629991a522c6cf45d18c7a193ca558f708927168c64643cd8d9a1b1c64d42dd90e61cb4322995d0c52364204fc09f079a0b741058eee879b027c249430787121cb4af442dd813e0b72178c8f311de23dc40787c710960fc438e86731e3d09fe7ab8f791b663b9a070c41f0e7e60aa05dc0cf26de575204fc0bb1a26027c0708f5304fe0bc215ac72d305909fe689876d073609d42e88d91062e0ad477e95b5324a0e2413f9824856b0e6c13a8d91062e1b0436497e1304a0edc49a88f105da0bdc41582b5190624acbae83d332c102ee1838f751246027c18380e11a523dd41e689db0d7e1eb405d97e08f5b64ac52486e588fa25f205dcbfb07263dd43a6878f11e220ac3728db1076e24d4ac188db2a5e04740ee83d301751b963a6878f11ee212c47787c711e6203c5fd84ff146a1ddc0ab881706ca163c341867308e611e43508ee30dca3274c8183bb0f590f361e689238b3a3c721e6c39b2fc2275a183c3cd060e248cc7d8d0692471b2421d88f11042248cbfc8e491b01248e5ec894b173d20d62d08e6a860f03841838d1d0b42082c675430781c20f3410583072ff235942d08a0f17d918563279574879b038404f839b2fa509fe47887390222407446240e18122038413f8f531a260bc65f297f91b2109fe0708b87013e0bc416687dd0d920f4c2e8876d079a36d46968f790f1e13fc47788590f8e3e8439f841f26fe52ac30a827f2d820ca44c981572ede3b9a1e6c6c90f1e20d451642f18ba22e1c3b687dd059a248c6da8d2d19423de45ff940f079a0bc427f86ab11de096c42c863d29563e82491ca49132d038604f877701c2003c3ee96510b9d038652480e10b463eac6da8d2d14aa3282070ca4914ae3dd204fc0e1013e3924700489fb04a071c4a5484f86ee259a061c6a90185157627d855c8f5b3c7c1f840e1813e038410585a68e3b05ec2c7409f813e0f6c38e467f86321cb433f471d9b3e3644b748cc10de705845818f9e8cff1dc433f458b9e863dccca18ed48b0b32346418c6906bb05846d94357a6f60c7a0a3c7110e390306a7b853e813f0d740474033878e62f41ab4029806616140a383d700260ba4b1d96310de60ca452783130b9a528c04f82390f5a1b8c014409f87ae1b6ca7880c10b161e7c0a69753013d1bce01980131ea63dd427f808f0e8e15940ab85cd1dc611e42c7888910ee21cc2a8842b085e3e8c36d87570c6618f437947ad9b623e8c64e823b1245027e04f89fc828f00cc00985cd1dc63d4c7ba84ff1c5e058423c858f111e509c18f8db081830ba4a78858b028e076c42780c08b0b00cc00982cc859f5bd46d742cd947a3eaa0f8c479297501e60558114806701e42c180330e7a0ba4b1887b52d963b943c186c1014501e62c180330e7a0ba4b1887b52d9607c4afe85cf03a21e0c71882cd029a290a019d63105d21eb4b1d85cf00663b9423f8e910b0a053416787dd130a01e44b54033ac62227c17487ad01c2173c3bb963b03a6205c3ee80332f1659446078311006d00ce7188033029a162a4eece2f13ba058413483ad0a852806c4f8a008abb1ce42ae4a59a3ca4a8c0ba925e94af323468e8d9f14ab0bdc49a4a4f873656e2524c6c92b1d265e4cb88ef11c228b451ec5a31ee928b653f8a298b4634724cbd91f132e509250fc39b044928461d896f72849283ebfc8d9e94035bd461c4429885245224ffd4ab1c55039eb4a80e72fc257f24fed1b7222e05f491c49fb80f605c4bc549f7a4be05ec95144f389e6327a4eec3771c5d1e1639e8784848f44dc8eb817d24a1078e0f192c9048e4bb22c4c58925f5276e7ba89d78b423a622b8ceb70ae23b420d8c1b12375078e12581e2937f052c331990e936f0c3ca09491db322504a38ec7090e3e1c7448e42178162085c22f49b59a4615ac68849a9936a26a24d3ce070ad637f211bc9a7046d26a673385711d05159e4d485710ace345a4d4cd030ad634320d8d153036246924d1c9a3252925264d4917890ab494c1f3924a86d721541b58281082511ae2358948936b15ac2b38e729357491c8c081b1255526a691c81b12519010e021803d22f9144e289928a934f269c0d281a12451269e93081a924010fa689683e9226d268e98883e52639266e5a085a3165d009e187952d004d246600a8918913b2f0444e8bfa8927124c7d940e181c2124c2d18e1d07b6367a265c6bd099510a60c892a2884f10a421380712e89149e29391f2933304e490545538aa63c4a09bc1372441265627f84792d59264e12681ff2fbd261e389853892c7064c4c3495793b6255c9424955929a25524abc5db250d14ce07495fc857b14cc15e43cf879e0f244fd4955959255345ac494d95920f0c4a6439597660e5466d45df8bbe176c2ee92a4929b0f3c57046f9b0e638e2373cf091b3a146c7b645dfa67e177c95346938a3637121e8c69315ca0f4462a4693879266da345c7432cba1d8a2e8c74d0e9e36422d3ce1d0b4237722c6c6c93242163a2bec38919b115ee0c8929a8abb0c641b998e08ab7344433b8f488ab339e42458be2836b1dc40da455795aa2b742068ad08a6314cc7d645258d5a5aaa277c06f09dd) (ReplayFast.packedGroup 6 0x46ec0e7911a88a733a44c08d23170a112e9bf94ff042a08ca203c74d1cb24e2c62c42c78052171416342b5856a0c7a1e6c4ff02c262321cbc4ff02c255fa04fc31d013e66221bdc72717fa641c4724357a31e0ddcc82426f885e1b443a885fd09fe11e41ae888b1112218c4528877096e12c426b87c50aa2155437484d30c925efc3f488af0fca09bc05742c7858e0d5a1accf6d000636721abc3571e9a168c7b7435786b23d2c76986d51c32366c1e1874f06ae4fea1acc3590b4638321acc5a3060b0f6c6c742c7858e0c1477c8e531f320d74447942730bd0cae9c783ad0dfe22aa182c5a305bb112c7cb42d79dee000c6bd42c7858e0b5c6fc8e4b1c9e50dc47787c71c4e13fc23c871d0b1e061c46d8d5a85af0ddc51d8c9f33490b1e16382cf0d4e1b2421d88ef11c20e442d1974d1c490b3e2d18e22858f0e143a683db0b460ec400a8cbf0e664f3a15ad44906b90ac6354990a84ff18f432794ab1f09090627f81610cfe0d72119c6c3061108b6439872d0c9e1d8a0e7c8cd0a31027e33797f30a9220a43f64029813e17340479017013e09fc16383d7005208b49f49447039e1b8c13d93eb2b361c4c0e8879f05d6198c9cf824f275608e4189802500d606dca0682331e3a3c6c6838bd92d3a3c62119d6cb084609020e7d0173206073cb658efd1e3a3c6cbec8d070e8e0f3415a41cf93b60f340e782ce845b023c80b809f04fe0b1c11982b105ba0e6c1168bd91dfa3c7475d8f1b2fb2341c17e87470d960ad2116c09f058e09fc047823305620b741cd82cf001e1e04c4983d726ae1dbc1a1822d1ea63b8c7d18db11a5213fc217872d062e21c498c422d813e09fc16382b10e7a023c11980ab05ba0e6c167800f0f02624c1eb80b704f61b8c3ba830500be189453581d103821e7c175822d1f5e198c9cf831327564dc40db89df05ad0c1618284530b4233ac74b872d2cf50b7637183d731ae62ec0e8861b0f3d0ac6119808f202e0e5c119808f013e09fc16383d72b52640c18582cf0ede0d0c84792e70b420cacbf0837105620ecc64e8c83193630a427f837a839f1dbc2d08a03039e3a5c5e084790bfa606a167cf431eea3dcc3a386450ce508ce047809f04fe0b1c30186db0eae21ec16e8359015608cc16786bf00be624cc6b8a6b080e1dfc4dc42cfa02e20d2119c09f04fe0b1c1ac834307ae0b743ab86db011e00a4ad482cf10f61d5c30187750d7e08ccc4942cf93b60c1422981cf0d9611a42d08ceb0e5a4234c1d82cf1d2911a627682ed05fa1e7c44e81c90ed1114e2d08d6486b3027c13f82c707ae023c80b83591e3a360463b83b305ee0d0c68392e707125fdc1cd830a86b30b741ac8f531b22320c1d982f72b520c2cc3443598ede023c27f95a932060c2c1a192e7211e168419597e106e20ac41d98c9d18522dc425e88612ce63262158c76f1b6235cc61c8b9f08f21aac4768657108e0ac2195d90914050b763ab86db011e3d0c76a8f751b3e1d1c16e8e890186208c46b8d1d06960c1ccae84531ee10b7680b8f0b1eea1744ad48672859f18f4cc542c7813e173416382cf1ea6383c7a88d910ee21b1c18e8f43011e0c7c41b82dd1a250b3e163832b0ede13fc1678e2f15be35442fe808f0c8a218466a42cf858e0cac27f8161011e35e41bb82cf06b236c47718469063d0d662fe816109fe1dbc32284c906b233e2167c4ff1dc20b3c234c47931e90d6623c8468865711b404740418c8a1d142fe87710e5a0c6471b84c9308a2344281850526f2207c1ac832b04de09b402044c98e5a5a12236c7471eea3dcc2c58645114a235c71b8d1c88d3163ca359942872f3bf478e97d91d763c6c63b99430c8a4ff445c942c858f027c1638f531c1e3d0c2e68161013e0ddc7648d91063e20e441b883b10e61f2c2ce8efd08f21d5c36d80c30b1e023c73d84f90dea1bec31394ff1e9d0b1e04f85cd013e09fc43d87570db61dd4014808f202e1d1c163854308d213fc2368e2f1c0237bc3658397111622a40618ddd0f5a08cc3e4897317590e5e6f784790d96405c70085a70e3a1eb41198973175a1aac17e961484671cf43018397090208cc31293d3136d11b63b7808f202e180c0b084c908f2163c4458889111e509cb7a8db1018635946c086bf011e1cf4c3c834319824124396846c899305847718d732cfa0c7c5e6883b12e61f2c2644469a02e38747ba8f0b1b3e59f418e83ab17da25cc1cb8223067220b441888d908d23472163d0170a8618a427f82c71c02191c62642c78bfe0b1c41d87cb0b0918a670e8f751b3e18a464646739eea3b545f68d1d0d961aac17e872d2d21150e1b883771c025f842d342c782c20eb413498a30a8620e433984791dc60bdc163464789fe191c41c88471116628c7178def05ee11e4491c71d07e9191e3a386471112223c4399427314638bc6f780c312463772323c4ff0e8e191c23c89dd0b1e1c7417b816107ea169c422887312471eb471b8cd48f5b18f432789fe8c8f37bc77197db19f118a618e864680cb0c5c03245ff8c520584500427f859a09fc2ff8fa7011e19142fe8f790ede3d5c27f8d2d10c236d22ffc27f011e027c2e68a290f5a586213fc09f04fe0f5cc8c40e18d760382234ced51b3e030ccae85d11d1109fe04f84691c6636d42e68f7902c209fc4479427063d11a604f846907b2)))) (q (q (ReplayFast.packedGroup 6 0x12cc3758e3682271b2c01984c90f1e23c443981131c2e0c2471b8cd0861318f432794ab1c21044e01984c90d961e3c47787c711e20b1c23c876f005213fc38e830902250a1635587290c9e0a141a2430990e65f841b888db197a38dc116863d2956354a089c4c90d961e3c47797e1073a26ecbf086bf19ba114c71d937f083e0a9c10a8883094e1894184811310cd114e42c8d5886fb5f841b8847906fa394470d8c570e8e13fc17b8ce1085b101c20bc8451112248a203c873045a38dcb398e3e86fb5f841b886cb099212dc47888ef11ee212c1be8c4905ee0eec1f6437d8f8e5f841b8847909fe1c741be88732fc20dc4c508c21078f08b471b9673189d0f169bf94ff042a0c221bed8a118a50d761ae85a11bcd0d7623c86cb09921e3c47787c706fa13fc1ae81870b1d0df62d08dd886bb1324365878f11de1f1c23c84ff0b421c7446d8d4886b723bc0c3888686b30ac4365873d1c523834712843b099223cc478882110e60d646ed97e106e226c41ce8cd30e5a251c71b830d0c9e387a1acc8a9100a387c35c96df1a9e0dc430e8cd2856337ec6f5874d0d9237dc6f6843b11e216846ea8ccd10e608b471b96731be100ce01485c5006509ae76d851b1ae105762d08e5e80670b1c014803302b909a6aef82419e2e168473b415d82ba0904134826b1e1109a6ae483972b9a09a42ce87711a4e3e5c18c87471a5e20743ec85fb27523e12120c24106b20ac42ce855a85631b541ae424184820cac2ce82b0865733cc682811f8daa047a158c3db197d09060ae82410b3a0ac43a683b10656661a158c6771db5090618c835b1e2105760ae86e706ee0902134cd0f1e7e3c5c762837d05610576364826902ba0d7408f855a86bb047c77d415d86ba16740ae83db0cee32fa0aec15d1a450d763a686c9066a0d743e588f509610cd63648f131a0a0ddc1d883192d2e20744208334805b348c0168d1e84d309a41acceb70b3a3b1a195c55d11dd05761be83b1121500ce019815d07fd09b61ed8da482bb032c3a1837702ba1b541d893fb11e223bc47b88210f8e212c19a8d2106ba34520aeced91d9e33ec1d886f280670b1c019826d073a5f84b6f851905ae057431743059a3612f47b0415da8ba057216bcd2717ee12f47c2426db2d60dc41ac824185ae0b7413680030e8e0904664426d86ba223ca13831f1ba1057e43a98a682bb1684203411f82c211e42364063acfe1bc4046847332f900ce16380330d92067c031839d2fc20ddc08f815d08a6156208fc6c9023e52e447988f111de23dc40788210f8e4de4425835d02be0ec419a83c51709057e1d8832a823f1b240af826d02c2047a136ce5909162f2a0afce6109162f42031c6c932d60dc4031815d08a60c120aecec71da233d40b085a680c765ac1b886c904d252e447888ef11ee20843e3884b06ba018c1ed8335197d018ea5c88ef0f8e0d749bc88f3115223c43a6996b06e21b2428a82bb0ee2348c5138a2307620c6447e866d06a6057c0ae868304da018c74783c71f0252ac9bf841f0c7a0a9cc2c86ec878f288c5138d230ef21cdc28087b9112216e2031d4b911e622a4431874d09a2018ca198797085a0c043f180ae84d31b24cda84f30875047e3a68269023e168440e8841066a338a134c8fd19ed05163a1874f1b3100ce0a2803304d20f1c20b859d1921105e6328c7518e60d743e588f52cae661a134c033028a09a479d859d1a4e044439c979e84d300cc0a286d704d2032c3a1864d082e10f62ce8d20882f20f478843cd8b663a321cbc0891e7500ce0a2870300660e5c1e3cc970b3a31fa1cbc703072e0ddc0b087030c361d0c41e868308d10e5e63a8c93190215a4ae08c8f2dbe0dc420b403380660ddc1e6403386ee0f1c13495f50ba200cc0bd999a86573d2476d8bf3087a348a0a2c14506ee032c1cb8ef3196a3da47c9847906550e5e1bb8743072e31ac64886d508a50e5e13486d70c9a20f4690432b875a0e5a0a2c1452fc20dc419585ff18e2322c65c8c970e8e090461845ffafc20dc41e6d7db075a09a42ff8d27079a346a195d7e106e21c0c19584170c35114e0b0847908d1105e1d896db11e223bc47b88210f8e212c19a8c25193e309a19ac3b10e860c64396841711f90caebf0837109121c0c13483c70f22233c2e8874300661934af881610dee0e743a1828308a6603c68f414586ee05141958c630b42325a158c7470481051638182b10c361d0c3b881450d52189c0b0815f02ba3204633896512d2309c1d894b909a211d418c872d03b2642c3cb88f10a0220bc19a856f0ada09b43de865b0c1d189e47e85a1184d05160a28c5a8c3731b46438c9314760d72158c3c704d217443a180330c9a058467b82b119d117461e397cf271a23bc0b093792e9e348a195c5d10d5217fc268832a8bff5f6c68045d1afb633c2195c32b116a633a2d3c74311f9101e3a38e651d2609046784145880e52e447787c726f20d7462e814519d1162e2d08e268b0b3dacce48f068aab452c0cb91ea8aa32a04c32435b87620d6a2a1d9bb1ccd027e1d5809e8a333acc2d08f968a0b168c6a745038b6e3a32163c2c709af170c01444d3877630ca264c7430e9a385a25bc43b242e3122258c3b127f5027e393809e88db0ddc234ca3b338628420e7c47909fe661c47787c70b1e1c740ab8181030a) (ReplayFast.packedGroup 6 0x3ee418d96d327565af402c8663004e593c3ae85370bd21282245c3e7032244b20c7d13903224a32052c0290066022c26b835d0efe017c082836506c60d7c1a180891f721e043bb981f04820d6446693ab2d7a01bc03680670266198c4df84f10ed2034422c81d1068a0b843ae80a50cd209349f08537135e063c49e895f28ae2f1c757846999e212f4753435986860c6e69b818d032243da082c3430616471c18d978d2f1649fc033818d2756473202fc35d0112114c1ac85ed30461c8438a83d3065202ac7dc87810efe1ddcc94862500be1b7c234975303b6179446681050a7a01b4c178d3c88d31e042f484a486b30d7422983d301560d0c2f6835910ca0454331846902f611b60c2911688d3215491c445386860c2c8e3924b02f617b493f443ba7d2074cac3435db0c20e6c0e982250e1a637a1adc35b06b900260048bc4885b0d0c01b44179f2e36ac2108f16880f2dbc6488c27192612f464744058d3a32121e2c9d119210eceb69863087330e241c68b8d17160df61a780f686b70d6cc79836187122e121aecb6f186e3244bfc8c2686b7485c47b884b0776231c1f689d117e10c6e1858343238e44b40c88185032e49fc92591cd03da4eaa17ac38d08c105163a68144811700a42e1808a85e30ecc1f6427f87760edc61b40e1844e0ecc18b9816811700a42e2808a814f2ebc052d44f088d022e01980a501c209fc0538d471ede3be423c84ff14e60f4c13d876f0b423ad404583a7318253340ab8dd30e1a0f2c2c78755082a222428f8fc481173dbc6a385a11d6a0e2427f8a730ede374c3aa831701162224410851f12963f147a08fd70e5a0c32045c6c31ede3be423c84ff14e60f4c055858f2c36055c7a0982306521c34390887d00be23fc36f844506c2022c20940a781c2029417880e1014a00cc13f87af09fe003c3bb80a708f252e447787c70b1e1c740ab81850302608c38687150686478494c88cb2285029e3a68cff080a029c778991f11e221cc77a8e37045a18f4a558eec84ff0384052827f1df232ec7ea82f71a8e0e247b7847909fe586c2d08f411d6a3f5c3a3872d082e21cc11687632ce63f1213fc0e1014a09fc178ced31a320e2417a427f8e9a029427f80e10f5e09fc1788479233a0e9c185831b19660e6490b83bb11de4bc43e381cb0e3a4a0218dc3a706b64bda178c2f117a509fe27f827f08f252e447787c70b1e1c740c3831b1a7e0bcc6e5431bb142236c61f427f8e9a33fc4f58405014e3bc43618ef5323e1cb44788873045a0f1477640e18b46029601980e11e963b7413f83d304f634941c48da91f320edc0528f9084ff34947cc8edd0daa32546d48f9914aa3e42109d4b911a63d22070c0e11a4e3d342348dab0eaa16d478b8f971f26586413f845281c31ebc0198029072211b407083a907a6084c1d381cb03a627da109c391063623bc470949906fa23c441082131a2228146c78f450e6616d418b830d1df5084e1c8831b11de2384109835d1a41084e1418391063623bc470949906fa23dc42588f110e6208439985b514fe084c788937f041257a46d2437d91de2384203843a86371b54a5c831b27f503860708d8f076e1aba070c37d072211b4a5c88ef11c2526421683a72d8a4cd42da83b70916347c0708d04891723bc470937d173910b61c894b911de2384a4c842d1302347c65f85b5076e341499a873f083e4dfc26582a704661e2c250442da97223bc47088f110421ccc53f8da5062e209c46d437d88da10b4a5c88ef11c20df2236c39119ee3b1c76c874d0e6611b221dc5b719d24df45df42f1871a13fcc9b8c6f08760eec13182ef05e10c6e3a78d8e85eb366c179c479062e665c46d88f111de20843e3871d0dea209a052d4b911e220ac47988630e9a1b54a4e947705da088cb2682e11f16029444d842f0dd612d2109cc8f07761d347c08a1b142e4d9c19a82c10ade15b417a82f3031a1f44196833127420c6c109446db1fe0edc6b844698b6e3a4a229d4db1c6d101e216840705b510b62db8e78880f52e43a688f111de208443988e10b6e52647478ce918ba3a2c3938e3705821cfc31e818d2afa591a1bec5032c3216dc67441f189fe07c4469435b89fe0d6cc8f435d8d921a9cb0c954f1a450d6605080a32ea6006c0338988868b1b7c173433587120fb2019c0290b8600ca184cd8f1df6146c7a442c79afe31d47878f130c563c42158cf170e9a0cd2089ce312d7a3b92019c0290b8a00cc08982c70066044c15883090b3a3812184ce0d1bfe032c39585692d6a355a158c11300660ac4163cbf51c150ac6019811305620b1c2ce8dfc858f13fc364843b11de1f1c16384790b3a163c38e818711b6352a163c59d1bd10ac601982c702260ac47068ded0d7e52e44788dff1c4a15a4ae08e1f0e765b7c2948371031a236c6a742b18066044c6f682b11bfa16cc6ec42b1a97223c443982b10b6637fa158cdd73052378a089c033058e044c6fa8e4d1c2a1b543a6878f11de1f1c15897e106e2388c23c84ff0e3a236c6ab42b19bc216847114113858e00cc158835906ba0df40898e51068a386c3a397e1073a338418488d71c6d0d1631e864f295638fa184c4792fc20dc470d874709fe338421682ed0e5a1b2c43188a5080e650c422888915be163c38e86df03020fbc46183a9065a55a441280a511b2)) (q (ReplayFast.packedGroup 6 0x7ac61398a105ee0dc4cb18ce903a75f8409641cfb23e23cc45481d1039e165c36481d327e20bb4cb18ce90d7e1b920e9c5d90b9d07460e8838903d6236c2cb8d8e83a30e240f588db2a260e240f588db0f4e647c47988a90d621b241c481eb11b6165c0e786bf0bb24ee41cd8c370d7e2e7417e86ab0dca1bc426a8d70839f07ac0e781d11a36386c7a6838902c2074a0e8c1cf03a2165c7a341d1839e010c0e781eb071207440f583b107121b24a46942483b7241cbd841d382ca36720e8c8db1a99073eb3b81cf031e278a0e7d6cb0b2e16a46ff82b11e21063e0a9975482cf165c2d48f1682cb0eacc44415d8b5a165c67441458b5a165c73c41339a0a334c28d8cbe825b165c2d48d04820b3c3c28d8da281df176421b40d185be387a055c26d1c4501862d785971a49017e2d685971d25010e2cb8d10805b107c9bf82a7180d009ead984f108fd00962d785971f31003e019808b0002135c1ae83712752003cb6593ef0d0e1a3c0128043004e00b40ae85a100be33b2016c2fd27ee00b423c80610b423a0c73e84bd19cd01860308181030a440403c9134805b00b43a6991f0b4223c472e8e61045a338a030c4ff0b19010e021806101963dfc6909911041e101c1e994df06864b2a030c0ab05fa4fdc068809309a244d48a6807901de0b4c03040d19d1e33a425e8e8a81573b5c76d8cf7097a3b62021cb8517e603dc5f8873733510096055999500861dbc27f80250bf603440658d411f8e1d1c396950f1b9903462d08eb3097a33c2055cf97014b0b5c7c9405f8b420bcc6b44027804e16845c085a105e62e52013c5a1177100962d08ea6801f022c000803306e2135c1ae8027001e1674012402d9da233d425e8eca804b00949d49827005a11e436a966b11e623c4477947111521f1c02f94350e1a02946868d091a160a1468140a5b04e029427f953d1e0a185477f40a58b1e1c740ab82c1304631ec63e822d18f1017ec13966b11e622a4a3886d508f216847338e731cda0a14738402d9d7e3b04679861f1d7900969d480f70b3a578c5e48bdf0daa1a2c3278bdc801f4ea402f80a50156003ca1a8725004a03440168d1081a3009417e86d501a23d247a287431c890346a5c88f1104221ccc1481111f02083c198400f80be02ac052800f0b6639e2007c74d32f6003c2d98e8e8157029476b8edb19ee3b1c10795e3022260a4b4c8330814b341475c8f0d042623c441080391afd017e5c28bf317962f5c5f187390e8615a4aa48212804f00cc045800106e24ea41ae84170ede009c2ce95c91e7e343c7848f2d1b1a1d1cae6957280873da41828f6c804f16745f04025819634847a38743001f15a47e09366800300a4019808b09ae0d74000800f004a17b4004c34300120f4ca66870d2f8a607c3188079180a144a004c34306160024bf096d303a6144c0c68a5280130c2c0a28157303e24ec264835b0b420022012c0290066022c000800f02ce0d7404496df004e07b42f985f52f1a06fc9d580252d8a090448e805d136d009e04580010052135c019835d01125b7c0078165068604141e994cd0e1a1c8410097c526ea607c120868d128218c447f83cb27565af403c944f081201b403388a70cd6017a012d7c510360b12007c5ed06ba62ec229800f2dbe4e1c04383a909e20e64579400fafc2021c2f495b5296e0a04270881a800300a42f680270066022c26b835d039e000400780252f660292012c0330116135c1ae8027039e00040078025278201e424f40258b321e5418d400f87a602ac007975303b623340968663234d003e43280790961000601984d70052022c1ae8027039e0f4c13d87810efe0bb41e2800f2ea6607cc24978b05ce0b841a2855f090201ac03480672b8a472412693ab16521da49f0861700864a44226819f27be5d24012920b0bca1094c8785150a960002007c0330052022c26b835d004e073c1e2836307a609ec00787810efe0dc43bb8359119a4f04b6993ab2d7a01bc0368133137e0bb40ab82bb028a063c2f481d101a21da417382e1068a1164362962d049a4efc3ae86690f1e4f844d7853711e2078c47588b310420c0c6b48ced00723a8a0c7c2fd03e20edc0c741f1973a2e5c5cd81f117490f1617683d3015609ec194834308da5d4c17382e103b64f7c036812c839f0c2c0e783c5080a0296bc580672b8a4eac0524405861616649e0849e878b073c18583710962469cba988cd03b60ea40a294510f25073e01984b502ae0d7c26483c507760bbc5f88bcf039e2fa21e2c3c5080a265463544c993921a744e881f1139512d6045802906e212d406584b72ea61d0c185878106860d6c24588cd03b60ea42f285e90f26157c47b884b07de05ec26444f18142237405144c9aea6495c8b891fb24b216842ce88110012120492a44b7868611b225acaff05fa0bdc4e489d105e62d8a24fd12d032249fa240d4f7093e12049e6806b274501e6185866300f112c6258819102f6442a258d237030a4452236c46d032205ec886446d88da48e2245c48b031a05ec8d4448ba47206048db40a5a4fe06348e6405f8962122c0c74027805217b4014803301160d743bf805f020a0d941b1835f02ce05941a187810eee029401397532f666124bc5834505c2019c0db824d27c24eac59484b192ea3f1c93a44a5a3b2063494640278686) (q (ReplayFast.packedGroup 6 0x5248f29227266a465499c925f1162033c04a422f82ce0f1209ac135060a08bcb4a931487974a640c89142878b4a640c99314877f47840cb914286b30d641aec19b033244021a2c345030e06648d9435b84ea54321acd149032e47921a2d25f03024792117c22f2531001600085bf000904d694c818b23c1001619790c902ce067ca0081c9038a072c1a2804f07420e9c194836900a61c3438a871f25de488c8c992df0416033409591e1026a00121a2c16705be4c5204ad38501290cbe0b389ed05d10c16a53929885d3059c173d29902f6496a16fc00f2b7205c216bc41f0e7e14fa166c32f05990b4e301875b04150b1e3b995bb0a6a257450542c589da0a44b6594b6857f475415ec18d25110ae627b92fb25aa0b0c8c642b196f62ea41138c10854713c4b6582808493158c0588538805f09240174247a37a060491f412d848e0e24096428595864d741d94281a96e0464033976a84e7125caee426d8bba65c20aec15d077e1944620800318ad09a63bb98ea848f0e24c57424185360ab43504205b04609ec1708345040908ee61f85a3186d049e4a283b1024d07ee45d85a90b2e3c420f8c6c10d7e607a0b3c16703c716fc00041d38266348a0e7c07b2746607cbf09522837f04fc4cc41b5876e1d3ca31969e82e30e445c7416780861ed20aec3b109a5049e15e8530801f0e2400740edb3963ce2060c6450c9e328a030c4590fad010e2e580008013004415f89da8003000402181eb001203041a1929880130004021800100c2030400485cd0bb26394b1893310ace5b2c01281272659031e0f5955a80c3018404540c1818e176400480010b9a1e8406080ed06e20e341bb815d02ce07441a181712fc213b40938ada82e317642b385831345059e2cb8b8482bb165c66940ed818e0024076815c824f176452f956281db030406381eb0bb20024093940102ce05c4301860101da1984837417181821dfc06385d928021afc00087a10f3a1e6400487752f4e61e40b88343036a3ebc03c831a82cf1764bf0856702cd049e06080010f42031c00481d3024e1c7c34d87db31f1049e06080010eea0024063879d0f42074c35f8127068606d47d7846c836b165c69089b50026643a093c0c100021dd400480c70f42074c3bf87990bb263940e29631039e082c2cb812d197e26d4a148127263a0eac669406180120182088c3432515030606080c7800200a43d5808a818317643db40098686031c00496d3000217142c180c1005207ac8db92950222165c2a940098002171401480c100120d0c077c1eb253100261a180c7018200042e2802903d600241c487750f321e743d099290916418494588070efe07b2063c0c10002171401481eb06864a641a18001071200242e2802903d6030406381b50b9a1dd43cc879d13d206fc9d5806701de1afc39e89fb05221144c3c89b90a5e1282077c001071200242e2802903d6030406381b5039a0d0c3cc879d037e4eac02c806f2d7a27a41d083a7102e50449e6920b252a4a442a580ee837f27a43ba87b70d7e1cf451f987906ca0c6c4fd82e903c5031e3d083d7018d06d606080010b8a00a40f5834325320d0c06099290002171401480090eea1e643ce848b119a63a40da81ed0e7a11b40fd97532ace1f6c150849516e6133c3b441b583d605fa063d6cb037d030600085c500521734004963131ca07040e481c5039603040639447036a03940fc806f088a07c2109c7050f0507c6148933123264cac9969501095a15c20dad6ff31ca05f68f0925b02fa450a063d6ff039e6394b1883890eea1e7406381ed0efe06d407281f900de0a440f890371b2d07c607286bf0eea3ebc03e81fd2ec64eb424b84c3073655a4992862329de165c1638dfe836b165c2d48553227e49640be91dc818f5bfcc7296310712429404886bf24a2475c9888247022201f4bb185532b7205844d340c1800217140e781cb03826394004838901821e643d196cb03da4c52060c0010b8a073c0e581c9038258c42e680090eea084c063898f2d961a441d083a706d20ca4bc1870d0e420c8c209820b0181031e1098001001217342e28029038207240e281cb039e6394b1887750f3a07b435f873d028e082c0f894132852049c29d84f9073a106420f94f729de031cab482ed03d60e241fa859723a2211c42288a5036a0eac56f8e231c4a3834ca18dec836b353c6d38d8f1b421d1c0da40c7a1926394b10823b13220a8c2cb8c9318ce324464080c7191d084e00085c531ca0e2498a8001001217144f441f18a7a01f40f8976284170524a644201ad06096435d84a283e30c3c13981e283db0e841d3836906521c7c191897a83c74084ac8853a837f0e84951400980020024021c5c5005100260a2800100120d0c1c485ad0b2e278c15f8e8f1ac6004c39693690ad60c5c46890b1216a1a7c40f84f9065a0434a09402589de5ec2004c7c3011500060048001004a022a004c00101160024030400f86ee0e4466f40098002022c0f5838911b616bc2cb8da88003010c000800f04ce5d5413480430066135c000800f06ba223448881bf001103863a980e083a307040e58a4e839f015c15c40e18da603820b3c583253d017e3a1831907625a5ca2c40438086017c02185d90416059a021c1d1008607440e785971a41073e0e881cf0b2e647c47988a90d92) (ReplayFast.packedGroup 6 0x4243ed813502fa5c1c1b7417d8016102cc0f98491b2d042603e8109026a1e8403e80c700f21c7c1b48a3102f904d603e83432175042600081f3045d01f60638079000204240e7807d026a07cc1028239010d0816adc87a12b0d04d603e81cf0212031c0008205026a08e627897e10501081603c8109039e1ed4ac3407d839e031c03c8777073609a411c82a30efe1e043ce879900fa081211cc2690002073c03c81f307360424063877704721e043ce807d05364e8a134c079039e0e6c06387b5054608e600081f3021211fa115c9ab035606948ba4205840a4e8a0e7c7b7000207cc084834305cd0426063823903e200040f9807b00f21ddcb298109053a4dd49ae87890e1a5c1c3ce98d731be09a4bd981cf282e0a44115429d800207cc3da97552da61442084c1f300f61ddcb29835f2d2a0e6cc0f978b30921afc035806900ce571414e941705561dfc3ce879902110aae35f87832d9618842a0850f04550a763da8036852312e44ab83e30bbd08e600081f3018e08e43db82858f9e1442134c777309214cc13a961084731edc063969500f20d7c00081f3085907560cc8a44818f00040f980c7096d06860ea81a122f206b490541a1834606848b1412d898250e2063c0790eee00040f980c7025908be30086030cc21ed487389e120e108ae1859903055e217a110c313006d04b600081f300f204b431888cd27564f04b6996bd00de01b411082852dbe5d54bf095a90d1e615c3da87a1120e198c1b38a392d8a131c49d89710dd602c40658ac929de637411c838d055508863db81eb92c610a2096c0790eee00041b1835f025a637c0f582210f321e043bf879d02130424c0c826884430d7c1b198df03d600040f98e3127565b4cb5e806f0e7a1e0c1648687037e1c4c3d441eb800207cc3da8e3127564f040bbc663006d04b600081f30f6e38c49e083ca818f5bb40a396d32de63a72057d6d31c6101e6057839d055a00040f9812d018e05dc09680af073a0ab400081f300f105debf08176818f02bc1ce829f055a00040f987b72546497ca4d80c712a505de1408086825b02bc1ce82b0821708841178a25241902be156800103e6042c05787db001e413483181eb12a502be14e88cd02160ab400081f3015e1b0416288e302ee1ed43d0879d0f32036416395bb10be08ac09684b884570a7446681770f6a1e8408580af0d820b143ce8799058e0d0ca5b95bb055a00040f988e301b20a442e3822b025a4c42163c7732fc21cf4102976c82ef02bc360810b0f1102be14e88cd02160ab400081f3001e0b1416387752ca605dc4ce80d9015d05de1628001055a042c14e88cd001e0b1c3ba965303e605da163c1f30f62174c2ea90c52546497c91385450956594caf39194858b042c158c2ad000207cc561429d82160ab4000813583e6021a085c04f07421f6c085877f026a0a7440387990f690a76156800103e60d0c24541358742042c3bf86c10fb6013c15687b50f321e7414e804d068604d42e394ed056209ce120807d04e504d61d087db009e042c3da87990efe0a74a64806706861e741568001026a0ac600081f308d90a7608587b50f3a0e843bf86c10fb6013c156800103e62194120807d053a171c1398440853b0e843ed810b0f3a00040f982ad10ca04d414dd5c5091507e60b08ae282574b84095922c82170e843ed804f055a00040f9810b02a64ea4382829d009a52dc03798571dca07e414d82b10a1e254c047894332910ac622a84bf05890a76156800105390ab6000816c846b28dc94541bfad9606fa117c1a9034a47f2110d29b244a068492e41bf8e7a4ea4a744137837e04dc94a420580ce53220ffc0fb307907160e28ae283f30a8415183a483a301bc01041cd861e0b5a0e5c6c309ce61f20e2c161166d05f651f809082ef17bc057416783fe4fd41104135855a267c12094672ed9049e56883db157503be51980cd95922d641ed8ae0815f266c2cb85af167101e62788086806b1d0cb43876480030d0c00040258d7e61fa003c0cb0bc23732002c35f0739000600085bf02ce001403c90c903960724a0085cb0ee6001c0e88329043200d41028235015e5b2c39e80252b6605f499092cb25de4b7c8a182d325060a1c15840af8002059c00285bf00f250040e5800703a25bfc0be80e501460d6c35f836f0e1a1e0a012c00102ce00142df85c900f2500400381d12d960094ad9932d02fa0b1c2ed933080ef0cdc96f4035a1922ec2003c167000e0e7414f9314800f059c00280010b9616fc2e480790396500401a8077000e604c9904077a7ae052436096cb0f0a00944f28a65024e121a01ac167000a00042e585bf00f2072c0e281c9280215140cf92ef24b6488c990919301ea19440668077015e1f943f588b1006a4784163933080f30cbc002816701de10ec09a8e31087601e209ac2a3026903be0bb8167000a00042e585bf065e03bc718818f2da505de0b380050002172c2df832f01de5a545b3851081df05dc0e682a10d821e140778800839b0e7414f82a314b105de94c925b02ee450a075c2a308fd001600281cd038a0ba204ac8cd010d00160028167000216fc04a83a7054208bc075940103f205240be422f812a00141d382a102ce0f2a04ac0010b7e172400281670a8a067c117962101d63e74a0081c903960aec0fc96e105be))))) (q (q (q (ReplayFast.packedGroup 6 0x8b4b6585bb0bb2022c2e0835b07c21554b00827f0b460ef4550435b845a13941e485f70bb25b2c2dd81b90116530428a848901ca5cbc07c81ef0a760f440378143093a0e04c2b835b278a104c0609353269e466c91a814726a90f2611696cb0b8253041e4422d8b76128c11687ab2d62102cbf08371298212d46558cb5197212f461844b5800212d406584b992622a7225ac2fd0d9212d40ef83bd096f4e0cc1044b595320b8c54f422d8b8206e4a6087af2d62102c25b822d18ae56a45bd422d896a08b4ad48b6c896f3144ad48b74845b1d34c8f88f1096a56a45b080f7045a2dda25acc4f05c6314a251c5c10f5d11ee6478c91192e0b8c64943d18e0e1c6429e40c1818261cc656864f195d0f262b283c90b4632a46598cb72b8232ea1e4cc8f1922324cae08c968703125c62541b98b8606e2060cca7018232920dcc4ab094606e41e485c107010f260dc8283069a13946e196cb2fc202343d5837106160f7c1e48aa3192e471c028816302da49321e4c3c92eca084464843c984222a721c0c34d192a2a8465d816307a20e04a5e8b03334506e625185c103722dbc53a8b7b16f26594bb241b98b820d34a60847b081606e45518c97195632d465c8c3100a21834c8e8f9e837306e454b8c8f19220f241a78c92837305840dc8a9d0d922a7c2d38a8a8947168c2e08c97152e5304647872f0d5a324436486d8892f168c62a448f95460bdc5ac4487a0ee0b9c71444819b523e5428d8e2688af17ec39b81ce850f0a1c1e4951515c511567888e230196146c6d2426b84d637b2229c7492b0511464e898b0810b02141e143578196378c6b5816106ad113617b897e888b077c2be4441a8a25b6a21bc39b086d10ee3a18f12886f5ffc36082752b0e5d1c429825580d20954c96443582b6256a0fcc15b03f110b60ad816115a910a65728b5b33a22c720b3c15b02c22b92004c00902cd09ce004827284030024100424180120902105c0090415106600494c8809b002402641fd801207f220bc0092ed906560048194882700244fa429980120a62154c00905510b9600482e4881f0024ac8440d8012141a204c00927e5101e0049892880b0024b2843e980125d7a081c00902050f8e004965287af0024ad643cb801258aa1e2c00928210f0e00486a0875b00243914309861238321b1cb37339e2c421a4cad316122bf428d8abc8677032c4698b06866f15d401b42d78bb20b5a076c0ed01950cbe0ad81591c4d05be380816e865306ac90e43278ec624843b2413d8fda04f4c634313872261ba187cb3700062b02182d41510a102ae0558f9285a70ed43f6415f82be1d1416942e981f6569a173c15b12b10b7ea8d885085b7361c22b8e0485a71b1cc9142c781122c72162d77f16350ac675984d11ded0aaebbf8f3c850f2b8c1e18aca84d30e44c3b425387ba0362115c3a90455017e1b9805e82cb0dcc0b24217842e56120e5c099039508161cd820483b30dcc0ec400d8d9a0032108c375101107a6a5f852a83b71d2419d41cf8eaa1d820b7c7510c59051e067881081231aec441400d875a4f9a005c521081d002604881cf001a002c20586990d121c240a393752c3e58c42538008828f00340488e5b039e002c2058d970fb902460e7800d0e2e051c0488f9d0c02180c864866712ba07cc3ed87b503d205bc0ed95b321c6437c2ed82b083d3002c2058d97086a1734b1e41cf839e0034005840b1b2e17d42f882aa839f003400581cf0be617c41638286839f003438b86010d12180c384814705b61f6cb8b95b30cc20b9c0068ff5032e061481497e320ad0036006807c82df180430182690b5a16a4189400d83d2094c2f185d90e2e051c0e7804b0092011c005840b0e221a4410882df086a190c00682d30aee14848458900801b05bc006800b0062438c81f82c521b1094e0f4800b0816365c17483052e46094a182c6010c0627544e7864113990ba6022804b12de002c2058d97039e437c803848d0fc22702108c717028e08420f4c1e912ba17a40f4895d0bca180c300866110fe0b9e38b81470016102c6cb82d305d2148418241e985ce178c0f4428785d24e520f4c2e70c0618140f48e130af20a1a0f4d70b0016102c6cb81e920de41ac24682e98c06180405c8ea330e63aa20f4c1e92e16002c17385e505d2145416385d90016102ca3a8d970c02180c87390e101720c3a174c2e70bca002c2058d9705d24e52187c00b0c02180c246830f1d463aa44359873109a1f4c86c42878016102c14343138c02180c737430f891a138a182c48d21b90b9e15585e905cd0ba630086030aa20b4c19385b10b363a2a173c00b0816365c16dc717028e0b6a16bc5bf01150aae38b814705ae5bf485d4211808e012c0e78fa50556084430082df0aee0c9c52842df9f4a073c02580470c02180c5068a4d14b661cc10842b180161f9c158834885af408416b42b18562437a16bc00b081640ac9ca82d38c02180c72086010c06390a163c48d21c10b16290886c8563123c7fa42ab801618044e389ef081a281a14ed7932d9d0a6e78a8ec31e663c1c3988b1c852300040f942879b2e0b6a140c5d90b7e00ca134c08f202e1992117c3e9222d073e02e8f2482fb452c966828725f504d66e883ab1ca101de03b922282130c3c29e40c7a0b205ec839407d80fa1a6c38f80c700f2) (ReplayFast.packedGroup 6 0x18f43a386cb2d2103465ac8a8915f6024c55b872d01722d3435c873b05fa1aac1c480d10412503431e80d5051e19ecc1d8ace81ab203430e8ace81a3024c39682fd07120a2c406880f1042211c198818d07e902e655b84bd16b902a6054878d061d02a60b0811f16122c1c3a186c911fa2aa2030c73d00fa16ec0dc85bd29da02e4be2841f06e202a403080d501a23e144988b3081ab0dc47cb8b371db60ef40ef950b11de23dc9bc884b07e20bf45f9839b1c4a3a6c69140d18e7a53b420582e30c1a51c446b834b1b55018603e873d017250d42f685e903725f1479a86810b76176428a854501aa056c0ef91f72482490c01f813901a203bc884802b00c208fca72923881df056c34081df06e2043404695f7033a03643f783a910920fba068c0cf01a10356054807d0e7a06e4a7680b9083e102c2de85bb01aa2c2458682e316090356054807d0b7a03545ae811f15c661845658ab32ff22a1206ac0a90d9601f439e80b9286a17b40dc94ed083e1afcbe2840b0b7a3cd42dd85090ee603545a686a5112a1fe424782fd16a61b7c544875b04e60eb407e846c81ab02a439e807d01725f141b881b929da107c20582e3023e2b74c308ac508c203da054c73d00fa02e4be28371286a17b42f481b929da107c2448f350d0216f42dd85d90a2a151408e80a916b22c1c19d8b47023e23c4570882130c22b245588039150502a60ad81df23ee4904921813908b215cc440885d09c6136c05480d181aa45acafb9108817301f42de80b92dbe0dc4068811d01de168457a40ef80fa16f405c96df06e2034408e81df0b4203bc757411d966a3e4c0ef80ef91b62b22068c07d0172520c2f685e91e6a1a042de85bb01a261841a180d389e211b2068c3dd01a20b74cce99b501a61344930817b2549034e6ed8e8f0006358a068c3dd01a2034c2d08d6d0006379a069c5a1024e0ef4c3340d187ba03442d0835681a30ac411b8b5c817301f479a86810e7a06e4a76840b0b7a142428a854501a602c43ad81c1039202e416e80d105c6389459b8da702b20c741bb8354817302e417381f902c2056c1718adc81730f7433080b901de0a1c09a40ef8cc20f7405c85d9042e03bc939926924de17b42d0844f023a049c6b640ef8c8a03bc1e78dc68173498c2d080b8842f000c56f84370e6a498a0e4c6610196255456480ab086a0f7400192630df22b7a0e0c1b930c213c41a1846d0bda05240f7811500d612d208ec2d52426491422d92a881eb000c56440bfa55628bc9324085810a0b9405f40db876a0eac57040d38a12092205dc30b005d01c6131818280ab1c144c3403188b25902017c2bf251200040f9802f243200c414e91d48063060492781c1057900be1a085eb260a428401780db01a60724260402f8bb217ac0e085e7260e0fe48ea802f260a493c01884c70a2a046a018c4590272493c07a811d214251b40cf89f10062124426040319eee12ac264402fa60a493c263854b25fe15140a4924f023a0394bb9918d01b627c40178489091a028c10b92fc805f152c97f854d0a8a116409c8149007e02ec25594f725fa14840388879261200bc9618031048a4b5450c96fe806300fc09c802f00621164bdf805528ae21ac41f84e307f610421fbc01f080626b2038c071047e10fc1fb89a087f307044e9421788be197c10b41c18382547c8ea41c1832e44d41fc81c0899357dc263c18522690d0694482bf83ba0afc0bd924f03264bdc9e08191226a0d041af8b6689830f8c89a43f9829e4bba0e0c1c1274d002e1fc800a828f148c0a344bf9992343c2108d44896b008c0df44a995be37f46ff8ad50e6237a2251c6e30f510a5617e829489432d3c28d8b16893b3eac2b580ca886f191431f8e3a85970de45fe88e711be23a49f1938f10960b2a146c979086d0a2614483ee84371ad410d956d051911ee2a785472465104e9a68549245d040e081813087d70ddca944029893a341c6c0847b1e46077c0148bd9071a104c63b82ef04c60ee407083eb1e36023c1e4884482ff0e1ca5694970b4900a60cf81f303be00a470097d10736341c1a1817e88f711ec24ec001162511ee78e841318ee341c0ef83893141104e23d8d8100022c4c0ef84131e460dc446d447b80022c4c68381f30712077c088441380022c4c0f981df005238041ea8d81076a5622014c029335a3c8a014cd81005261ec58940298b9600a21e8d38f02c60ebc45f898283071aac17e817d901e22a40be4145828a3a1c7418e8100022bb41de81df2db623dc42595b719cd05160a2818307a2170472b4183828a137c74285c50f56060c6ec8437177a35841ea8ce7288e3a0c73f872d2cf63a021e8c14509be3a142e287ab0306376421b8e8109be3a1462d82f7028a17145768d61076a39e43d58bbd0616098c355909d0d45060e6738e83028a171457683af09be3a143d585430802520c5de8e7d03063a021e4c3b500c90e06393874331fd0d6ecdc88f6828b051473d427f80ca2112062c26d07dd0216a888085018908b6322873084371ad43bd41f1876e29e20dcc73d0bca1e0cb6580270bce044a013c6c103e2009a0bec4a9011708243fe406989ca08b42dd96cb037253042ec847d011617041e485f706b61d9c250830b08160e0413f814903de01a41f0847b309a168c10d8cbb16f22a841de817c84ff)) (q (ReplayFast.packedGroup 6 0x2a601486bf037a02a4703806306e62f7c0e38c7d0a5a5d3cc1394270b7623dca0f8ec0838f1dcc2028ec1023e011a054c029037a1dccb6d88f71096000419a95b705ee0bf40ef8a7d15aa2a4c20280a8837b0ec4c0840b38d9202cc0e382170e8600041198935071206f2119cd0915560ef4b2f4217838e1b24047820d80020e2458d83bd03be22dc1f89827108216ec9af950b1d81071e05982ed05fa080c0478bdf11f617e410483891b1260940e395e884071afc3a182fd05da00041018a7d162a1f042fc420385fa0bdc1de81df2db623dc42595b71706308c6848271073655ea059c7bb01660bf45c18bdf000229f40f6c3bd03be5b6c9b095b681675b7c36487bb06e206740f680b32ff236220f6c6c90e86118400081bd916e2afa0cecbdf00021d0c45b8a7c80e30dc403840299ce200a473b819d11e221cc6af81bd03da2eecbfc8ce483db076473a8e711ce60d2c3dd8e6c837b357c0ce88ef26f2375c18f8046833b39c4014819d1ced00a6672820315d606f401487ab03da39d2101c5c5005300a40008aea80530d0c1018029135206f473880131abe0ed4b83931c837b06f41a1820c837b17147388203002600a44d485cd1caa13b40de420d9ce2080c0098aeb041a00a44d497f4841b17045758e710406399c0098d5f0242488cad8812f040b65dc2fb41ed9ce2080c733961903da2392101c9e30b7a00a20f6c82b2b16357a0f2c1e5064d07662d18046833b60946af413f8e521d0c1d883730632017c0ec97190a5a5a5c102813f1082233c10683ed1c6e035c32a8302827b0f6c5cc40479a0a04f41b880471bfe0004588817f875e077cb128e9a827b011c6ff819d1e2a5b7c7868f13027a3c5c1d8834f1e2104f60ce8f15027a2f5c36087891e2634140238dff06e65b7c78687730f5600a478886a50c9e5f6c63a804304062c440f383af07de211c42188a926f21bb433d8352827b3c4402382171bfd04461d7831d07d5011e0bf8d0500022c440f68f17008e3c541c481df022207cc09e87ab051a39a45eb8093068656cc89b404780022c440238c7507723414a408f1083db10ec0238c751a0a0e2400081ed162105fe0238c7506e205fc78b80011e262c443a181ed83be0b020bfc17f00f9073622880ba82ff011c63a8d7f02fe3c541198f1082ff011c63a839b0f5634145eb831702fe4ea4786404783da3c5c68281cd1e26011c1cd8bd700fa1eac9d48f11097a3c32023c047118107b66bf8f11304a23dc42581ec84676764682415f8e4e10bc0af4217acfa35fa102c31907620dcc69585608407136426a8e69080a3ae20f6cd0500020e24ace8b10839b3c540cecd7f1a0a000458895611e21012e02583ca820f0bdc0174017802e041a0c6c017089505e600b81cc8213005c0844169802e07b206cc01706d502de00b983e8123005c1194073802e0c3202ec0170121016e00b84e880b3005cba84057802e4e22025c0170c49012600b8072808f1eac03e40458b8201f200cc5a31581005e03e8001293e005c02380d900b2015c0258049008a016c02e8019000224bc47c891b127221ec2e08927123e244c137842f121a02dc10b8905121224dc113820525c60c4449f82928033000400b804701b2012c022892f12361b243a680191226247c0b489170f1e1684479890f1152253c0bc94c1124e2414101892482d3036448f81690b42243a0b4c0d9002e246c4978047009601144a78933124e19143ff4019802e1e3426e401781b2006400b818d02d205ac48f80610b3a245a0c6c5bf00f9011e03e819d0bd2063402b804b008e01742f185bb056e1bf20cec05900ae00040f78059003204540ce8001002e00640b5807d10ca5c8c109c4e50bad06760ce85c500ae01742e684f4833b036448f80d9123601f443d80d9124e24bc26685c1122611e40948932831b05a416b818d042629020c6c5af0b4628520b4c0d9042e24da06cc19f0032005c0228047046e03640b4823f046e016402b8019002e06340ce416982d2094a11fc0d90f5e08dc0cf8045008e527c2f7419db0c24e8c08a886481b308dc00b8019033e05ac0228047033a036211bc05900ae5dc210bc5a3123d084e2cb8a2a83ef11ec20941c98f8e5ada05bc3d5016e250420341c1a68612b499e419d8f4217ba0c6c19f293d041e083832102d1034605680d082c30e441bb8e4e827b1eac133413584fe0bc208ec47d0239049e18e83790d4e1c9c04f97f329ea20a446896370cb204f208ec6c3078503f62d18e2480cb586403288e481df1aa471b968f313103466aa81f70d9611d426884b2816b20646a1808f0ca61e0c39e88ac8167000404786530166351403e828d171a02d4616821327d502d60008ab31a46056c32996711a1a0ee413182ef016a170467e408f9a4603bc66e808f171a168c2d08d4319de0e6cbf0898c811f032c6918597011e348c17e94051a8a00041c68ab301a20ef43df40ef9a46262c40c8d431a461fec68697e106e203bc6a287ab288503be0778d2281ab11e406a40efaeca000455940638d921aac17e82652c720dd410888b500c503561bc816307a20ebc46f88c917fa20ec37a84c481a346b455940b996b22a2417e8b5d017207cc5a187b525121e5494c40b996b22a2405c8b4d0e760bf43558ab70e5a034485e8b1f29865304a558b2d161a) (q (ReplayFast.packedGroup 6 0x53c0f7405984e609a400098432ef601640f783be84ef09dc0c28181220109de8d98197222509ce134800130865dec02c81ef2a3e496c0c2914284d30004cc14263857201dc54640b7afd602da0f7c00103dd091e7a385a31ecd08860fc99dc840314ec28596ee83af0e44cee41c189422b7a018d45f006106fe0ae91f3032e06048a7978d24e105de0eb8523220206148d9415d8a4647b20a9c1c1232d03aea55841f0d7650ac253846f2c79028e12680a2805b11f4a55937f005a080436e8244815f0bdcc0640a38c765fc431a40a181423b94050897901d5028635f878912f20d7c05796952f16571401b406b80d61b043c1873d02b901ae244806b03ba028403581dd1c6201ac0ee80a31dc9008e39e87730832008c233805481474eac033806d2782122403581dd01460004a93822081475d5405183b31585028ec0f82a3010d0286c0f80ea80d716842d9848900d602840df8046814301ac05093c127565b4cbaa815306be05da050c48900d6607c718406b89124ea41318ee52f8e028c15180a1090601ac00f848d0846091a131c5a10b6600040f9821d008d09762f5807c837f547c00093a9022b07ccc2181b91239008e08a94b7004614340df41fd84ca023a0bfc37302fd07e6000826880830dcc020412b83fa105a03bc077025507160e281f902b2389212ac3fd07ed059e197816684a710d4cad8e2282cf059c59c41efab8a07ba031c28300c504ee000813a849311bc2738048848b1aec39f841f2d8252ac9d293f880af097402b41e18686428a0d2c08d32aa15ea0bac949034a06ac8b8416f83c20484217816e80bf1d0c396831900be23f40ba832c847f1cb41d8882e846f1714146423381123cb2106c74717d5040e1068102843b08742f696ca843b0004c21873d03721dcc10e820b0292045438980230bda06fa10ec001308606e448e85ed2751085e8d384b1119a5d4c25d40d38686034c245420daa721a04b1941fb83ce07ec79d8d0b00022c6422280ca83f7079c02381fb275201f46858f2700022c646c384570b7a3c0a0fdc1e70f5607ea101c2752e8e5ffc12a821c83cf011c2d080a8839f11f420641338162567ca7d40ef80fa03bc09987ab0b1506c603288e5320e2b7a077c1b101dd071e2a2856b03ce4ad4a9c9214837b19043228e388363063c0aec5b30b42011a099c77901dd04c644787f702e503be2d085b71c4d02f60a09539026204bc385853d0a76008c037953480f3393c6ad8e1915ca048466f83430e5a073c2fd90331c7a0a74a9c870b11250046629801118921d1c610807918ae312c0778c4718a202f43d5813318a902f6628807918ae03bc6238c4b017a100424b4133ac32167c4728c4310e60f1a077c59d189501e603c8c4a817b018c5b24079802231246298c210e5a3144c8f8f3111e218f43278873189e60a462394ab0b42310a008c01118ae01e42de8c4c80f3165c6254011802205746298c510f1a01e462a813318a6314456f86451152314c3a1878d017a2d9461080ef00a2310a008c15d18a2314c3ad81b111a623cc625807918aa314c62688a9288a313c39d87730b22164c6238c430a125f8420f83ad002225c20d8c75b02ba314c628874300f231543b981b111e623c4a3888a9104221cc625859d188e142479a873d021a655c1d68c4f062a530cb6f8c4306e21aa4c4c8c2126ce1d7c19641b182ba234c629415d80fa16ec622413391e60574b6d411b91e650da03cc11b00f2313208dcc5302661e34628811b02ba0e02099c5bd18ad046e3bc800e80f31654625406385fa02ea028c48900a20d0c000807900c60e6c4bc97e1011202a203cc051068600041ee848900f2046cb6580a9097e5bfc192411b80a20d0c00085ed00c501e6243816d2472494c0ef8b3c80c71ed45a181f325310146031807900c6000408d97e100a205b4030411b80c6000424480a90236227c09981ed0b3a369a099cacb0cee2ae208dc0b50b3a04ca059caa707b62a92031c39b2fc209d4ada8343091202cc05a92f300c502ce059870d31be0ea439d839b2fc209d424486c12af602a4b6d88f11042046c2ce81ed1a3d046e0008ac512962aba04dc1b92b75020e17f87d4809b4e4402694b70232158c03794d880c301842eb40518ee610141cd8051004a0f8c0b683df0d8211f404c81fd0dba025c04d82a709ca046c3bf81bd26fe4dc403681ef296e071c0c0817b0362020c8dd41bd804a13941cd809701361b043b9847d013207f436e816d023610141ef83710cc217b402881bd041a080c060405180a2020a106c17b2551080e0bd98a08237063c9d4866108c6046c5f741c7902a48f20dec661247a2d24931419d84ee12141e1413d8cee388a054c063015200a2059c39b2f8902a600080a91b1a12fc58f83892b3a211441088731e7e571c18397ef2c6e082420e8f2c81530d0c000807d0f56664c38280a912f24fac22680ba8153011c0b6842d24b5023e0ef81592f2e0ebc451406380fa1b240148063011e02d4054897917be0bf4106408f80c64ea404782fd0e8600047018233097a2c52047c02900c6099c1b893a90d92023c4bc82030339023e03193a90152333c68483b1069d018e0148773016602a40478063027a333c0de8c23080a0caa0dec7430d920bdc1bb8001116e2aaa031c6bf00c6333a09ec13d1755) (ReplayFast.packedGroup 6 0x33c0228abd334e043c55d937f054d033e1bc808e8193176404185a31739020e1bc872717fa23a442588df271e239441599c7019101e62e28079174e61ec5434079acfa09941ba82fd011e2b32032c02b0bb2033c3d5802b00ca03f4727406580521eac015806501a201e45728d5b076a00ac3d5806506860a7c1cf808680f316f43938343053e0e7c5fe88e711ca23a4a3888731096020cb1b834b314e18f406a8adf295601e41da83c92cf22dfa041cab91726020c17e921b07ea06a41f640d595ba01d4c5680f681a3032c7258d5717661d24393838f11ca03bc41588731bc258dc31e94ab037a2b7c1a885c5044616f457080db2b2a0cf2032c5c500561eac03280cb1c9e2b8c6ac95610169019601587ab00ca14146ad40658f5600ac03282cf1c95021e3d0930a80cb00ac3d580650e4e1cb466f406580561eac0328079076a034404380ef1bc903460778cca810f06c4b0c407981de2b42032c02900561eac0328ae518c22a9c5fe831711ca2084439807306962b72032c0651c4e16f403c4065876a019446888e12c32168c66940658e920d2cc53818d19ae019456f40298f1a022401587ab005207647044029810e03443c680890f561dd406c8ac9157e362c353872706f21dec16588df186a4e3c371804706f20ebc06a8163280635bca90859f04c22e6408e802881b3021c068878d011200ac3d585d901b261ec21440d987560c743a4872706f2027ccc497f31052210c46887ed03b60cfc1f683ef2c6e092c06b845d0fae3b34cba89f8810f1eac3c680870555034601585d9019f172c01940c98756049a05ec5790025020e00981410e1602f4433853b2f4201d2025c31d078213fc33e99c509fe623a015c5ed019e0d0c3d0879d005609ec3cf82eb049e012cc35889908d9012e06787a10f3a00ac3cf85bd0b8217142f485e506861e342ec80c922f24a4c946929508b2012cba4920b036602249d591b701e651b40cb854b222e4a44b4a94f7251614ec041404b8f420d0c064928d019e45e43ce802b0f3e16f42e285e50eea198ca0a920b02aa06cc07d804a819316f42e285e506860324068941502a9034606787a10f3a00ac3cf80c90cc616f42e283430eea050407d80bf0097012cc0c81948097033c3d0879d00561e7c33185c50f561dd4b62804b04f103269d5878d0b8a0d0c3d080cf0b7a5d2405f80890f3a00ac3cf85e50f560344a669429161e032416382c50106011c55f8aab14fe1dac0f084ff0872237a068d69501fd00ae3ce85e5019e0d0c3d087ab01b204fc01580d127562ca418581f906360a84c2740d18b8a04fcac980d1026e055407d9819074e0f1413c41378b7a17140a08b28805717143d08343019e17942f480d9027e45e4949802b02020d0c2e280d90f42179406785e9027e1e340449179252600ac3e791b7252a116494685bd0b821eac2ec920b308e03cca36854b252253dc29d80c9157e2aaccec8a9280574a542e285bd0bb2445c248831b028204dc015927f2b264eaa09fc5bd0b8a04fc8bc928d0366482c0a08101063504fe2de85c5017e5d240a09593094a06ac1f3918681b3033c1a187a101b225240ba92530346464206cc79d0b7a17042e285e50f421eac1b483230e421c3408b82790a7205a4a7b80d88233000456440cf8686033c2e097b700ce216c07fd3ab0635034628993cb07ca0f9c97240cf8686216c23640c98f1a10ca061d6b305d502fe4f981a70651026e0339372810f02240ec40838f1a02243d582c707162aaa026d4b70232019c07f801b2da6026c2fb877300023b949d1809d080a1254a1a89e712e61c1402685d680eb36ec041807d00ea359c6de80bf1b8216f43d589151b26004c6c183430ad24cc203ac0bf1b8201d43ab86db010e36b42e285bd0b821eac5628da11b2635d423b80d1018630ec44593eb338a354a043c5931b4101d66dc80bf1b8236f43308645019201d46df87ab010d03261a19332817f330c0008ac503da36f2043cdad0b2e3682041cdbf00eb168c6d040718c9e062201ec3e30bdd00c611580be805700f422c802b05de0be401880c8805701d401580cf007a627443480830fbd018e340847e807700ec14e96b108160094046800104fe1e34031807102da04fc028839d04ce08e42f68086827f2b84494892d129a094c071813f0cee08245a3937f163101c613f800100760a7435f8743039e01c454e98f3150656a42ce8b1880e300ec35f829d039e000413f8025011a5ac4205806307121e340288a1308820eec034859d03cd018e35f80010e861e3455886c900a229dc10882fd154e22540e78aaf00c62a2cb6f921700e223ca14ec27f000200ec3c6829d15522ac44a888d300a223cc53b88a9071a118415887c8853b09fc000872d07120a7436a82f30d160ac62ce863d03f652ac153cac90c9e2b1214ec00107121e34583805114f6118455e42218b3a07ea01dc00103f200ec2d18ab516160bcc566403b8b76168c13f80010f1a2cac4278ae50eee1ebc110803b074e1b7413a811c80772ad4396878d0f5e2d5c1109895009e0e9c4178405007509fe000827f0527168c5ad42038d8261841cd87bb040509fe000827f0b422bda13fc001019602d43c68051150a5fe45654269800201ac57b859d2d962c6a10ed66729c1034e39e8a1f01a607be10e81f2829f)))) (q (q (ReplayFast.packedGroup 6 0x38dc31e98dd10560eec3a1876d1746147c22986850a92088c5f493ff0c722f3c2158bf10b7e557c5414065adbe03dc3a18ba31716019431e80d91c6d01960718317076e1d2c60687290e861db441588730a3e1fb434298c70a92656201fc02b2dbe00cc01f806507620df2032c03f002a000c01596df0d820ec403a980f0c9e55ec11f8271183d00fe01596df002a00fc360822532d60194028807280cb0d0c11287250e1a1b0436496df30c209d4c6f83a92af65b6c03a88f100ca20842b2996b2da61b04b6f80512e8e08242138307264a3422039c725000201cc66b81ed15b901ce3a1980f0d4a193c00882712af60ef42ab821c80bf0edc1a7403f800200acb6f8033019900ae00087810efe0dc400a80ab00520d0c1ee802b00be00fc0f68ab8807f1cb436487430eda60941db8317293a019447888f7069e429c41781b52d26231418082ff0c3a212c01f81390a9226cc062405f997a02cc1ad9824805702ac014837100660054001802b01662df4bb2807280570ec4b6d88f110421b2402f4029805600a42228ae081571e043bf83710066287c06a80ab019b03341be40d59716111454140cd877a07c2055c0ab019a2df40f68a78819b609447888f70c3a212cace8a7681572e2c5648a830c3a2114ace4033815600cc1b8877f0f02000456480cd01de0352066c0cd01ab03cc55840cd819a11145a340cd8072035440e40c1871a5672019d6df006602ac3a1876d0bb20d0c06e80d701e2033433080f5070e6444985931301820f4c08c831701fa292c5238b471f6a1b3ca03864b293a01940da88f105f604e409088732d260c9a07ec317070e02ac3a1876d0e96307430884f90816147479781b907e503d6699874b1a7103c6394872d1a65035e1db8118819b02ac06680f1070e644406b40f18e8663cc61540cd81565b7c06e80330e861dcc13d86df02320334386873d0efa0d9c1b683c307a6055c23981fb01e22ac4690950709fa52ea078c7430eda0e1c18b969301c503762fd81e1070e34ca066c0ab00660464be28343019a07ec06e85652d690376b6f87430eda03746768ea3070e03d460e40ddadbe03c43ad958d2d6a23cc2b494711a2a03747ad40f1a6ea1a3c34396df01e256d499240f58a2e4c42066c0ab00660464be281b926ea1a3c34396df0eda0334078853909f25634478843119da168469040f1816204cc118863a819b1d0c38a875b00aa0d9c05883d32b1a23c441588732c6e18f431b82230d0a0cf468a8121156100ce055803305061d0c3b680151aae0edc07885fb0c121ca43a58adf019a0d0c66d9541183a0e1cc88820f0c2213e400892c50816147436f846505b61c140dc8538819b00cc0558d57002a0dc414080cd01e7077c46d40f1806602ac6ab8e390d721cecb6f837119b603be30e80e391e2665a06cc8cf01ab4d7cccb40ab85ea036405583bb077a035413d80011519036606c86c9006632f41c384bd00ea5b7c0c1811a81b3098406ac11b01560eec1de86ab05fa1b2440788a90dde4be431e864f00ea5b7ca06837104120a2ca06873b0d720a0c3b9824d0002024c5638a8d15761b7cc9c8637083610541eb40ab8d560bf43a196db2cbe096c47988f700ea18f4407884b2dbe50341b8820907e206441454033802a000c1d8826500661b2417e96db2cbe23cc03a80d52dbd00ce00a800315920d342ec80330a8a02ac08f88bd1aed00ae558802b19b5035e00084b881ab1aac1b8817c803f01640a885152dfe0004c21828d275206fc212801f05925d8c0bb4087839e0c2a026c087097a3892013c39b0cc60004c2a804d03724fbcb6585f7004e03460118e30809b00041cd9855014200041cd9855061601348f48e30819f2b8428d8b1881931ebc00a87b6817b200c03cc07916ba09fc59b4079966e0a4c03c8269166d023ec21977b0cd1021e1d78832810753cc4b0407f80e600542d18d4700a216846784073997e00045568d21002a349cc1288ef26f201cc0888cd280e7005469080010f5e01441014065876e00d2022c015072d00ae0cf802981ea00563d5802b00ca005401440418e920c743938379013e6624bf988291086234419f833905120fb41f796370486035c2de8a0904d900a606585c51592036c014872706f2027cbf9884307de16f40ef8b26805361ec5ab401580ca00541d587ab00560d0c1bb83a1010d00563d5802900ca011403c85c50082331c55287270d4e0ebcc9885a30029010605e83730e5a0c6402086a72e9a239c472947110421f341968209021a14ec205860d00ea1cfc03996470b7a18f407887471b1e167c0a2404186321cb4bed8373017a1dd456689a5187e0ebc6d486e304e2058c020959701c6371441c8837271e0824a38882110820cb41f6810d05da14eca14840b310e183403a873f0d7a25dc084807f056501e62e287ab0056019403c85a31b4e61ec59b40799b9e17145ad816102b2630c41d87f50b7a05cc7b5404580ca00a43c6808900561eac0228bb500f2373c60c83ab28f2099409186ab05fa20e40ee880f051e02341d181df127606945ad83d9061501e603287ab005200ac3c68089008a2ed403c80830b462fca041c6a728f2099409182fd1f5220e203ccba504ca0bf42e2808f1595011603c85c50bb2020c1bc872717fa239c45486a70192099417e821b0412) (q (ReplayFast.packedGroup 6 0x16fc014803b28fa2d7a01dc003005216fc01a802b967200ac0018391167100d600185bf007609e2014c0290b7616fc01a8ee504ee00fe0a482728073441c0d69112806b57dc2f780e500674ef492d818101f200b68d181ad22b500a62df802900c500ae00185bd0b7616fc2d18279022e2cdc59d8b0129861d0c39386d50a4a2cc2014c14300b1009e00180c8804b000c7e6869315bd008e39f80228007000c03e4023a6fe10540514007817e482c8bc81b3251900163da99dc8007001c013800500022cd4690800302fe388c11b81cd07aa04641da86ae800f009c00280030046009402380070d8200043c18705005600a4251402b8006001c360878927520014011800102da009401385bd002600ac2fb96ff00b24fb4c2b8462805717ac09680631dca17bc1508107152d00a61b1891903a60ea499740078046000c00340258006063a011c027000a000c11b81cd0b7a4fac00985c10e0a00942e29633286a00ac0f78029004500960028003004e08dc0e685bd2b365b4c0128343077d009e0028003004e16740fd80010b8206e4200802b03de65dcbe380d0804f000cb658220803f033c5644007873a0a7ccee4005800e16740fd8005000200aa002c007000a1cf411040058006007c00296d30f061b0415196ff1dc9001600187830d8250d400285f12f8e044a002c005000650d400f9301000607ec0ae85272691007e0019435000a06e400f82010a79007e0dc80030f061b043c39435004617ac036997702960ccc2e1818f006e549c0694007800e00b40008005004e00ac023801f014900ae00181b903de17da00fc033000667741ce8515003e00ac1de81df006a5b6c1e6403591e623dca38884b2b6e347c690989119d100ce1c68360804f001c0008005166e02d45f98f810726000c065804d05fa6774013802e8057000c015400780060004003402d8002000c0168007851a001a016c003000200b40358e9319d22bbc2228e8e805b17ac00182672d9602841ce401f803e0282003c0030002063c003802d00d63a4c7478ce903da2bba016c00304ce01441ce4007808e001c690813d019500ae0358aee805305341024025b0925e2cbc6973f0bed00169d48003802a00a400283ff005200940008005002a00b402880031bce005400280290b4238a2001c015005200ac0028025000200b40018acf02fe01fa016cbb7151205fc5c8402585fa0a0c01480050056022400a839d00025b7c01f80b908d24fdc0ef85ed03e900160158029011200540228371073600040028f3b1a1e02a45f08b1f097a0bf40ef823307ea01c4423400580520114000839b06e200540028c171a822d640168fbf1b9a0304a698038800b00143b98029005601143bf8781073606e401a8001002a02e401982fd06e2073c0128069011a204c4059998800b1dcc014802b008a1dfc3c0839b037200d40008015017200cc17e806503de01844668005275603ec0b5866301020aba032c001002a3cd42eb402d806a011400080150ee600b2019c001002a2fdc0ad8033005b00b4a6185d680672fdc5c8872d0dc203dc01981cf17aa11e4032840b29da175a032c64f0c1a087444b86fb110a163a01ac029008a0e6c3c0877f06e200ac00a803500ca2e4400080b900e6211430e8ba880cb00a40228001002a0e6c03280b903be00d43c0877f06e200ac17e80750b4233c41fa88450c3a35b203ac029008a000400a839b00ca02e40ef80350056349c17e87810efe0dc41fa8847108a18746b680719152203c355837101261adc145867b01150196014801500c900d6014801500ca00a40228001073600ac00a80b903be01c417e846927ee00d2038c029008a00541cd807080e756745d44071978e16845fb40458052022402281e70052000400a8089008a00fcb6f877303721cf4ad4935d01721a1c0ef80710e2a25c4a148419068602c411c820b0cc6615c24f8a390c660a52038d5a90e7a0004b6f94a1180201c431893c12756198c945819b045d01c6a8f8114808b00a400a80452fc2019675785a11f2500ce3948c17238e2dec05786cd081601c4a76820c8057032c0008079002a00a40448f3f0e7a00ac50f8c1b05fa077c019878100ca5d4c9fb807300ea0014073978b01360aba03ac73d143e085c043806080e700a400a80891e7e00040f74065802a00a40448f3f0e7a00ac50f800100f2077c019878100ca3acc2f680cb00f2077c00a8c1b05fa01cc10b859901f617a405b4073816a005460d80891e7e198c2c3805d1f864ddc107927480cb032c03c81df002a306c17e8035812617b488a86630b0e445a019cc1b071a032c17e97e11d664fdc04981f530aa44ba015c029002a3e5c01480151ca2032c000807902c600ac60d807f03be05946e8402b8066032a014c0290056000403c402b877a00a4065802b05fa00d41b886c903be12da015c03506e200ac014800100f2077c46d8ba4807f1224bf080a8806b00a4000807903be0ef401596df07320d0c2f6928a80670ddc17e81fc805700a4065801500020144101834300020a1c1ee81c502da494a014c033068600d401582250e1a65ac01f96df002a00041c480292a2e07ec13a95b530b500d6015803332d600fc21e8d0a806700fc0198b8b0e8600cc01f802b00ca2dd490b88f110e623cc43183bb043e5b7c07b8729006a) (ReplayFast.packedGroup 6 0x88c00680ab095e100c32e807c8007028401480c1004a22a4a1686750172039c00180bf01ba007c09a8078804b01f400583a91116211c01480c10142170401280b308f216f406796b702f6061cccd402980fa170403e80110b7a033c01280b301560ad405f4025818a168c580401f818201e405480e1017d006e02999dc8033026402440158e7e107c26580910a7100461ea800b802a002c25180370e0a17142de877500221454081801901962b2406d922d0036048404d80411c29006e06d8515014201045704019802a002c25187050b7a1704a2380110b8a1dd408187130dc6004c29c96330032030c01582d10bd6052406f9917296609f41e1825f2fce16244a181af0c15006600a85bd0026002c25187050b82511c00880a70b8a1dd4081803701ae1d0405e801b03ee006456c80b316662c0456087270bfa650c18e960880372c940678ad7070a0dea00cc0150b8a511c00c85a3015100662e085c50032168c062401980161b8c00a85c5017a191400884a30b7a004cb1987130e0a14e42e09447014e1dd423c842f00324d3c0a481b70cc2006c23580570c260212008c0150016128c01b85c5288e16f42e08011005201841a48111003e057c05e401f803e032a00cc015002602f42fb84cd0251004600a800b094600dc3a085c5288e16f42e080c30022004c015801901fe00c4012810f00da19140384025804a00cc05b88a1019100ce0b1926524e20f042b480a48063044c023401981ae00640238309024a09ac27d80310066369c7c4831d010500ce02388a1020900c656f88a11c49006600c98b915be19142cd84a88033058c93283c10b3636146c48d6f045a35f2008c0d70e82032c56480ed2a861154008851b00963c0a008c59b1c09002e2e2801900160054a2385bd0b820044564401980160054a2385bd0b82006401980310b460232018c0310b4601fa019c5a3011500c608d80331591006600585a30141004604e8b348017171400a80190022002c7724011802a17042de8013006a00c4a2393ed00226134ad8823d029e098a008c03127da005401785c10b7a511c17b80108033006400a85c10b7a004c01a8031029e4fb400a85bd0376511cbf5823d04c5002e00a85c10b7a004c01a8031288e002c2fb80e500ca06ec9f697eb047a4ef41314065802a16f4009800b0bee0394a2393ed2bf2023c231400b806216f400985eb003201a400a85bd288e5f0c07485c1093217ac3ba847f01b2122424d849502561a5c031806512e20dbc005811702f6168c9588b20801749c4903924724d6499c2a5800a80d317ac00a99dd030e064c923402980d22c3a00cc5bd002600c400c80150b8a17dc0148e30803300542de85c50062511c0a089bd309a4f0411e8077003202fa018c0150b7a004c2e0819f006a511c07980310bd6048cc2693ed059208f415c8447020201441da8152824700542de80130b82067c01a816d01e5030e00a85bd033e03cc01b816c8023004454a8a9b152e240c1378a90813b3d1c6488ed900663e1a021c7a5006f01f42e080150e2a00dc53585c50086030cc26809c81875e3c19b409d84f61b8c3ab80c30f3d010e03e80370b8a1c54535827b0dc617043ab95c52f6e613412882ea806f0d0c03e801500861c542e0809d02461d5c01b939b025900c61828030825b4c848c992df2532037416181ab024f168c54b4123806e010c9f6403780861d6403e8015068600dcad887150b8202743ab81270572048a093d84d0479048e03b8100823f4c848c981b3244503ce01895b1089103c6a6d998c813b047ca65836e8067089c369816e8037015c23582e0802f09dc23f80e5013a006cbae80f1002e0004b53803301e5036600b800102825d7407c85ef01e502ee06c80ba823f09eca88411d810e0c740494003800607e208dc003048d04660018312822f000c0b340ed800603b2007c003001d0456001849c8227000c2404111800610a2087c0030535043600181708213000c1664101800608ea07fc0030b0903f6001953281ef000c10340f580061e6a079c00304f103c600187dc81df000c9c940e7800630ba06ec003308d0366001919c81af000ca5740d580061eda069c0030f6503460018c94819f000c59540cd80063222064c0031bf103160018b0a8183000c55040bf80062b3205cc00316b502de0018e4e816b000c7d540b380062ce2058c003163902be0018b5e8157000c57240a980062d42052c0031b9d028e0018ca08143000c5ab409b80063d9a049c0031b9502360018ef08117000c659408980063f52043c0031c9502060018f9080ff000c7e4407b80060e9203cc003156901d60018a8680e7000c5a5407180063cf2036c0031e6501ae00183a080d3000c2de8b210b362caa032c003022d01860e08ac680a7000c1d340518006319c2d18c6e809b009c00b4035a87256bc2fb402baf725e3c2fb40298006045c6f98278802f16ec2df8029005600d401d99dd0332005ca8f835c802f0b240b6807b2f1a1f3c07280172a32070c8f04035800600ecbc797eb02da549c1b2804d2d2a5e3408080e52ef64ef412b80530069013601d951f008b053c1df403b80766774a938045068e38c41748850808b57dc080885080770dc41428962806b0ae403b823a8057000c2df802b000616fc2de85a3006a2d7a014c0030b7a))) (q (ReplayFast.packedGroup 5 0xc0088075000a04642304011817e1af403c8389002220844a580b10e7e187405c401181c6000a006c06b03ad0026013802500121e3400a85c50022009c0128009002a04042e08051009a003200ac0f50926028a008c12700050036002800d01a25584613400d8b46056c23c80cd02625ada004c02700fa002400680050576004408340138722006a008c5c1000a004c2e280352b264fb4097803b0bdd003600583a90b8a00143c68003017a00343938bfd05ee52044748aa510960bc2004c5bd00f9001600285a3003d00160048f47019600147ba801f0e4e369401780f1002900160028e231b4a00247a380cb013e007a002c0091e8e007c06587271b4a0e4400288df26be1fc4ccb8f93002217042e28c911db2235459a4009819636940008b35076a007c1c88a1d1442151400487270e92001447288e910e6212cb1b82890eca63241f683ef08ba0792002c009008e007ca4c877b1efe1acc00240158012011c00f94990b563dfc002c0051d1900262da801e800b0054002937f042a02444334005802a00a49bf94ab04b2107c00282290a761604537805b03d10016a55800526fe005420f8a6f0a7500160028029002a002434a80ea8013107c1148022800b530423e937f2956096400282450dba0022002c029298211f400a937f2956096435d873f042a006403786690dba102407e82ad000a0004129801d0532067415481792c4e04ea00ec7190e36008200cd37f042a5304a558259083e1aec4ec824902f2025ca584015803252ac9bf8259003a19a436e94c108fa005400440058e1e1d5c15480048013007c00487770eea00ac03d8004802b0064a55937f04b200740e58049029a0052010d3af075a034c82c401d803252ac23794be803352ac00e801908e2005200cd37f003a0854a558259083e1cfc03e80910a72053400c805c803b00a49bf94ab04b2007401086690b9e1d5c36d802280434dfca55825903a100769bf94ab04b200a40e8937f2956096420f8669003a01540a68020803b4dfca5582590432007420f802303d215fc27593a2805f0e4400f402b872a0dfc1c18b8a8053530c03e401f82120134049801f0002028200fc19f0052007c04440298102026c0ad81df02e659b43f986790391007e00f809b022a032c05a80a11592048406a81c72a6e181a012c04327d5007e2e0808d01362b24050808100160ea409084ff08f2007c1ea808b015a3ec200fc4ff0242021c08e81632ae220a416980ca801b1e341c88003815e00a407380251152028406086cd0172000cb458072800700a40738027005e578405d802527c6028406080030c7a03dc1a898d50db6) (q (ReplayFast.packedGroup 4 0x2e0f180030bd25ee42f5800b0d022142005c00b03c6013400d82130a65006e2f485eb1c61006627585e903d607fc002978a802700e48774007833e018c01e8ee4800b002400d800700b2052412e807d0bda0d0c0268005000209d43bb83e105b20efc00982a5081e006200dc343000e01640a4807d0bda006c000804d2b62047c0014005800e01640a18149000207cc1a180030bda006c00289c2803700043bb83e3077d001600283430002000c13a8009003603bc08f400786860004001877700fa013400e8021003e008c003835f046a066c0cc91170f9e2712011c00107c60ba418d4021800606841f1846c803f000400f800301f6569c003835f032628da00fc0030eee0c6c24583e3000e27141af818b146d007600088cd282a122a00dd9dd009a0004288835904ba039442b86710d86006430c81d480334fe42eb4015830200b2009c0590292019c00b95fd06be0d62008d62305bd003e000816d00d60044009800f0002000c00a80950215005600087a107b9004e03582910bda004600799dc801b043400d4003800a000c006800900222adc39983912c3223944108acf2bd208244398b5d004e1084bf79637163e2d3431e8b230025004636480030d4e0e44aa780bc801b009c0068003800a004403980bf0006017c05c4011817e) (ReplayFast.packedGroup 3 0x9c03e800103c6000c003886f001200142fb800b0a2238c41f48010801701f400080050bee5af40034005800a547c0034005800e0114bc68005001d001e03e81e30006013400085d9000e179cad89843001a5f5c4b68345009e002a006c1e30006001cc21804d2b62179c2ec801320b200fc1a28277001603942618255088610fc36e82410019004e0018015030a03e4009400b8006005c14b827709120f8c00a9207236649c4935814722e9000603e85eb0002000c03e800b000d0026004816c800f031c003400b83c6002ca9385e90bd614440f185e90bd667744b180190a65)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35620 : (runProg 6 (evenMask 217) (s35620,get4 s35620 0) p35620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h90 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z6074,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4586,Z7182,(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5177,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5544,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3729,Z6394,(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),Z4915,Z7424,(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z5277 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2734 53),(R Z5676 u120 120),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3958 u120 120),(R Z6747 u64 64),(R u65 Z424 65)⟩,⟨(R u32 Z1202 32),(R Z5004 u109 109),Z7673,(R u32 Z1202 32)⟩,⟨(R u57 Z2097 57),(R Z5372 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2928 57),Z5756,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4284 u90 90) u109 109),(R Z6945 u64 64),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u14 Z1508 14),(R Z5076 u90 90),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2281,(R Z5466 u91 91),Z2281,Z2281⟩,⟨Z3199,(R (R Z5825 u109 109) u124 124),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z6138,(R u65 Z31 65)⟩,⟨(R Z916 u90 90),(R (R Z4635 u109 109) u120 120),(R Z7243 u28 28),(R Z916 u90 90)⟩,⟨Z1760,(R Z5194 u90 90),Z1760,Z1760⟩,⟨Z2610,(R Z5561 u109 109),Z2610,Z2610⟩⟩,⟨⟨(R Z279 u78 78),Z3786,(R Z6492 u64 64),(R Z279 u78 78)⟩,⟨Z1116,Z4935,Z7451,Z1116⟩,⟨(R Z1972 u110 110),Z5296,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2752 117),Z5693,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z512,Z4094,Z6791,Z512⟩,⟨(R u121 Z1279 121),(R Z5021 u109 109),(R (R Z7704 u28 28) u64 64),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),(R (R (R Z5393 u90 90) u109 109) u120 120),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2944 121),Z5772,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z706,(R (R Z4354 u91 91) u120 120),Z7048,Z706⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5096 u91 91),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z5482 u91 91) u109 109),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u111 Z3247 111),Z5841,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3614,(R Z6230 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4668,Z7301,(R u4 Z973 4)⟩,⟨Z1814,(R Z5221 u91 91),Z1814,Z1814⟩,⟨Z2668,(R Z5577 u120 120),Z2668,Z2668⟩⟩,⟨⟨Z330,Z3833,Z6538,Z330⟩,⟨Z1137,(R (R Z4958 u91 91) u109 109),Z7510,Z1137⟩,⟨(R u111 Z2012 111),(R (R Z5320 u90 90) u91 91),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2788 117),(R Z5714 u124 124),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4126 u90 90),(R Z6837 u28 28),(R u68 Z574 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5040,Z7785,(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R Z2187 u110 110),(R (R Z5414 u90 90) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2999,Z5788,Z2999,Z2999⟩⟩,⟨⟨(R u111 Z735 111),Z4472,Z7080,(R u111 Z735 111)⟩,⟨Z1565,Z5131,Z1565,Z1565⟩,⟨(R u111 Z2435 111),(R Z5498 u91 91),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3325,(R Z5860 u124 124),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,(R Z6306 u28 28),(R u68 Z165 68)⟩,⟨Z1023,Z4704,Z7364,Z1023⟩,⟨(R u68 Z1851 68),(R Z5254 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5660 u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R Z6670 u64 64),(R u68 Z366 68)⟩,⟨Z1176,(R Z4975 u120 120),(R Z7604 u64 64),Z1176⟩,⟨Z2054,(R Z5339 u90 90),Z2054,Z2054⟩,⟨(R u117 Z2846 117),Z5733,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4210,Z6905,(R u14 Z609 14)⟩,⟨Z1478,(R Z5057 u90 90),Z1478,Z1478⟩,⟨(R u111 Z2233 111),(R Z5445 u91 91),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3073 u64 64),Z5806,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u32 Z764 32),Z4526,(R (R Z7127 u28 28) u64 64),(R u32 Z764 32)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5156,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2472,(R Z5528 u120 120),Z2472,Z2472⟩,⟨Z3382,Z5970,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R Z6098 u64 64),(R u1 Z15 1)⟩,⟨Z864,(R Z4605 u120 120),Z7190,Z864⟩,⟨Z1706,Z5181,Z1706,Z1706⟩,⟨Z2560,Z5549,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3737,Z6426,(R u65 Z219 65)⟩,⟨Z1093,Z4920,(R Z7433 u64 64),Z1093⟩,⟨Z1924,Z5283,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z5680 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4064 u91 91),Z6764,(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R Z5009 u124 124),(R Z7687 u64 64),(R Z1229 u96 96)⟩,⟨(R u121 Z2112 121),(R Z5376 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2932 121),Z5760,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4302 u90 90) u124 124),Z6973,(R u14 Z663 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5082 u90 90),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R Z2292 u124 124),(R (R Z5470 u91 91) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3208 u110 110),(R (R Z5829 u109 109) u124 124),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z6162,Z35⟩,⟨Z938,(R Z4642 u109 109),Z7259,Z938⟩,⟨Z1764,(R Z5201 u90 90),Z1764,Z1764⟩,⟨Z2634,(R Z5565 u109 109),Z2634,Z2634⟩⟩,⟨⟨Z290,Z3800,(R Z6498 u28 28),Z290⟩,⟨Z1120,(R Z4941 u90 90),Z7459,Z1120⟩,⟨(R Z1976 u110 110),Z5301,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2756 53),(R Z5698 u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4105 u120 120),Z6800,(R Z540 u91 91)⟩,⟨Z1308,(R Z5026 u124 124),(R (R Z7711 u28 28) u64 64),Z1308⟩,⟨Z2160,(R (R Z5399 u90 90) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R Z5776 u124 124),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z711,(R Z4366 u91 91),(R Z7057 u28 28),Z711⟩,⟨Z1553,(R Z5101 u91 91),Z1553,Z1553⟩,⟨(R u46 (R u14 Z2361 14) 46),(R (R Z5486 u91 91) u109 109),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3259,(R (R Z5847 u120 120) u124 124),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3618,(R Z6249 u28 28),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4678 u120 120),Z7323,(R u4 Z986 4)⟩,⟨Z1818,Z5226,Z1818,Z1818⟩,⟨Z2673,(R (R Z5581 u120 120) u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z335 4),Z3840,Z6594,(R u4 Z335 4)⟩,⟨Z1152,(R (R Z4962 u91 91) u120 120),(R Z7520 u28 28),Z1152⟩,⟨(R u111 Z2023 111),(R (R Z5326 u90 90) u91 91),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2808 53),Z5718,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4158 u109 109),(R Z6847 u64 64),(R u68 Z583 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5044 u124 124),(R Z7811 u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2193,(R Z5419 u91 91),Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R (R Z5793 u109 109) u124 124),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4482 u109 109),Z7086,(R u111 Z740 111)⟩,⟨Z1569,Z5138,Z1569,Z1569⟩,⟨(R u111 Z2445 111),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3335,(R Z5864 u120 120),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3690,Z6322,(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R Z4718 u120 120),Z7381,(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5261,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z5664 u109 109),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3879,Z6716,(R u68 Z373 68)⟩,⟨Z1180,Z4991,(R Z7637 u28 28),Z1180⟩,⟨Z2067,(R (R Z5355 u90 90) u109 109),Z2067,Z2067⟩,⟨Z2871,Z5737,Z2871,Z2871⟩⟩,⟨⟨(R Z646 u78 78),(R Z4223 u109 109),(R Z6916 u64 64),(R Z646 u78 78)⟩,⟨Z1496,Z5062,Z1496,Z1496⟩,⟨Z2245,(R (R Z5450 u91 91) u120 120),Z2245,Z2245⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z5813 u120 120),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z4546,Z7143,(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1620 32),(R Z5161 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2488 111),Z5532,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3424,(R Z5986 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z6110,(R u65 Z21 65)⟩,⟨Z885,Z4613,Z7196,Z885⟩,⟨Z1738,Z5186,Z1738,Z1738⟩,⟨Z2585,Z5553,Z2585,Z2585⟩⟩,⟨⟨(R u14 Z243 14),Z3742,(R Z6450 u28 28),(R u14 Z243 14)⟩,⟨Z1102,Z4926,(R Z7437 u28 28),Z1102⟩,⟨(R u46 Z1939 46),(R (R Z5288 u109 109) u120 120),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2742 117),(R Z5685 u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4078,Z6777,(R u14 Z459 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5013 u109 109),(R Z7692 u28 28),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R (R Z5382 u90 90) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z5764 u109 109) u120 120),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4310 u90 90),(R Z6983 u28 28),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5087 u90 90),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u46 Z2349 46),(R Z5474 u91 91),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3233 u64 64),(R (R Z5833 u109 109) u120 120),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,Z6186,(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,Z4652,(R Z7282 u64 64),Z950⟩,⟨Z1787,(R Z5207 u90 90),Z1787,Z1787⟩,⟨Z2658,(R Z5569 u124 124),Z2658,Z2658⟩⟩,⟨⟨Z303,Z3809,(R Z6513 u28 28),Z303⟩,⟨Z1124,(R (R Z4948 u90 90) u120 120),(R Z7473 u64 64),Z1124⟩,⟨(R Z1998 u47 47),(R (R Z5307 u120 120) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2760 53),(R Z5705 u124 124),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4110 u124 124),Z6823,(R Z545 u91 91)⟩,⟨(R Z1314 u28 28),(R Z5030 u109 109),(R (R Z7726 u28 28) u64 64),(R Z1314 u28 28)⟩,⟨Z2176,(R Z5403 u90 90),Z2176,Z2176⟩,⟨(R u57 Z2952 57),(R Z5780 u124 124),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,(R Z4392 u109 109),Z7066,Z719⟩,⟨(R u32 Z1557 32),Z5110,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2365 46),(R (R Z5490 u91 91) u120 120),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z5851 u124 124),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3635,Z6266,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z4684 u124 124),(R Z7343 u28 28),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z5231 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2678,(R Z5585 u124 124),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z345 4),Z3859,Z6622,(R u4 Z345 4)⟩,⟨Z1158,Z4967,(R Z7567 u28 28),Z1158⟩,⟨Z2033,(R Z5331 u90 90),Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R Z5722 u124 124),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4167,(R Z6883 u64 64),(R u68 Z590 68)⟩,⟨Z1464,Z5049,(R Z7836 u64 64),Z1464⟩,⟨(R Z2210 u47 47),(R Z5424 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),Z5797,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4498 u120 120),Z7109,(R u111 Z746 111)⟩,⟨Z1573,(R Z5145 u124 124),Z1573,Z1573⟩,⟨(R u111 (R Z2449 u109 109) 111),(R (R Z5507 u91 91) u124 124),(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3351,(R (R Z5869 u120 120) u124 124),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3697,(R Z6346 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),Z4730,(R Z7391 u64 64),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z5267,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),(R Z5668 u120 120),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z3883,Z6732,Z387⟩,⟨Z1186,Z4995,Z7643,Z1186⟩,⟨(R Z2079 u120 120),(R Z5362 u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2883 u64 64),(R Z5748 u120 120),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4242 u124 124),(R Z6921 u28 28),(R (R Z650 u78 78) u109 109)⟩,⟨Z1500,Z5066,Z1500,Z1500⟩,⟨Z2254,(R (R Z5456 u91 91) u109 109),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z5817 u109 109),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4558 u109 109),Z7165,(R Z806 u78 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5168 u109 109) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2498,Z5536,Z2498,Z2498⟩,⟨Z3460,Z6006,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R Z6126 u28 28),(R u65 Z25 65)⟩,⟨(R Z911 u90 90),(R Z4626 u109 109),(R Z7237 u64 64),(R Z911 u90 90)⟩,⟨Z1749,(R Z5190 u124 124),Z1749,Z1749⟩,⟨Z2602,Z5557,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3776,Z6474,Z270⟩,⟨Z1108,Z4931,(R (R Z7443 u28 28) u64 64),Z1108⟩,⟨Z1963,Z5292,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z5689 u120 120),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4086,Z6783,(R (R Z491 u78 78) u90 90)⟩,⟨(R u57 Z1242 57),(R Z5017 u120 120),(R Z7698 u28 28),(R u57 Z1242 57)⟩,⟨Z2138,(R Z5388 u90 90),Z2138,Z2138⟩,⟨(R u121 Z2940 121),Z5768,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4334 u91 91),(R Z7026 u64 64),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u14 Z1520 14),(R Z5092 u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2353 46),(R (R Z5478 u91 91) u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u111 Z3243 111),(R Z5837 u109 109),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z6206,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R Z4662 u124 124),(R Z7296 u28 28),(R Z967 u91 91)⟩,⟨Z1797,(R Z5215 u91 91),Z1797,Z1797⟩,⟨Z2663,(R Z5573 u120 120),Z2663,Z2663⟩⟩,⟨⟨Z321,Z3828,(R (R Z6529 u28 28) u64 64),Z321⟩,⟨Z1128,(R Z4952 u91 91),Z7495,Z1128⟩,⟨(R u111 Z2005 111),(R Z5311 u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2784 117),(R Z5709 u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4118,(R Z6830 u28 28),(R u4 Z555 4)⟩,⟨(R Z1363 u28 28),(R Z5034 u109 109),(R Z7758 u64 64),(R Z1363 u28 28)⟩,⟨(R Z2183 u110 110),(R (R Z5408 u90 90) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2956 57),(R Z5784 u120 120),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4410 u124 124),Z7072,(R Z731 u47 47)⟩,⟨(R u32 Z1561 32),Z5127,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2369 46),(R Z5494 u91 91),(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨Z3317,Z5856,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z6292 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4694 u120 120),(R Z7348 u28 28),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5247,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,(R Z5655 u109 109),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z352 4),Z3864,Z6646,(R u4 Z352 4)⟩,⟨Z1164,(R Z4971 u109 109),(R Z7579 u28 28),Z1164⟩,⟨Z2044,(R Z5335 u90 90),Z2044,Z2044⟩,⟨(R u53 Z2822 53),(R (R Z5728 u109 109) u120 120),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4190 u90 90),Z6892,(R u14 Z602 14)⟩,⟨Z1472,(R Z5053 u120 120),Z1472,Z1472⟩,⟨(R u111 Z2220 111),(R (R Z5428 u91 91) u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3037 121),Z5802,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u111 Z751 111),Z4510,(R Z7119 u28 28),(R u111 Z751 111)⟩,⟨Z1599,Z5150,Z1599,Z1599⟩,⟨Z2454,Z5523,Z2454,Z2454⟩,⟨Z3357,Z5954,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3721,Z6362,(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z4906 u91 91),(R Z7412 u28 28),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5271,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R Z5672 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3898,Z6738,(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),Z5000,Z7655,(R u32 Z1193 32)⟩,⟨Z2083,(R Z5366 u90 90),Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z5752,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4258 u90 90),(R Z6935 u28 28),(R u14 Z655 14)⟩,⟨(R u32 Z1504 32),Z5071,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2269,(R (R Z5461 u91 91) u124 124),Z2269,Z2269⟩,⟨Z3158,(R Z5821 u109 109),Z3158,Z3158⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4573 u120 120),Z7176,(R (R Z810 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),Z5172,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5540,Z2507,Z2507⟩,⟨Z3488,Z6042,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z6078,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4590 u109 109),Z7183,(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5178,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3732,Z6402,(R u65 Z213 65)⟩,⟨Z1076,(R Z4917 u120 120),Z7425,Z1076⟩,⟨(R u117 Z1909 117),Z5278,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R Z5677 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4053,Z6749,(R u65 Z427 65)⟩,⟨Z1205,Z5005,Z7676,Z1205⟩,⟨(R u57 Z2100 57),(R Z5373 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),(R Z5757 u120 120),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4290 u90 90),Z6959,(R u14 Z660 14)⟩,⟨Z1509,(R Z5078 u90 90),Z1509,Z1509⟩,⟨(R Z2289 u124 124),(R Z5467 u91 91),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3205 u110 110),(R Z5826 u109 109),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z6142,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4637 u109 109) u124 124),(R (R Z7247 u28 28) u64 64),Z917⟩,⟨Z1761,(R Z5198 u90 90),Z1761,Z1761⟩,⟨Z2611,(R (R Z5562 u109 109) u120 120),Z2611,Z2611⟩⟩,⟨⟨(R Z280 u78 78),Z3787,(R Z6493 u28 28),(R Z280 u78 78)⟩,⟨Z1117,Z4936,(R Z7452 u64 64),Z1117⟩,⟨Z1973,Z5298,Z1973,Z1973⟩,⟨Z2753,(R Z5694 u120 120),Z2753,Z2753⟩⟩,⟨⟨Z514,Z4098,(R Z6792 u64 64),Z514⟩,⟨(R u121 Z1280 121),Z5022,(R Z7706 u28 28),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),(R (R (R Z5394 u90 90) u109 109) u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2945 121),Z5773,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z707,(R (R Z4358 u91 91) u124 124),(R Z7052 u64 64),Z707⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5098 u91 91) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z5483 u91 91) u109 109),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u111 Z3254 111),(R Z5843 u120 120),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3615,(R Z6232 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),Z4670,Z7302,(R u4 Z976 4)⟩,⟨Z1815,Z5223,Z1815,Z1815⟩,⟨Z2670,(R Z5578 u124 124),Z2670,Z2670⟩⟩,⟨⟨Z332,Z3835,Z6546,Z332⟩,⟨Z1146,(R Z4959 u91 91),(R Z7511 u64 64),Z1146⟩,⟨(R u111 Z2014 111),(R (R Z5321 u90 90) u91 91),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2789 117),Z5715,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4130 u91 91),(R (R Z6838 u28 28) u64 64),(R u68 Z577 68)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z5041,(R Z7786 u64 64),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R Z2188 u110 110),(R (R Z5415 u90 90) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3000 57),(R Z5789 u109 109),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z737,Z4474,(R Z7081 u64 64),Z737⟩,⟨Z1566,Z5132,Z1566,Z1566⟩,⟨(R u111 Z2436 111),(R (R Z5500 u91 91) u124 124),(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3327,(R Z5861 u124 124),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z6310,(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R (R Z4709 u120 120) u124 124),Z7368,(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5257,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2714 u120 120) u124 124),Z5661,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,Z6682,(R u68 Z367 68)⟩,⟨Z1177,(R Z4976 u124 124),Z7612,Z1177⟩,⟨Z2056,(R Z5352 u90 90),Z2056,Z2056⟩,⟨(R u117 Z2847 117),(R Z5734 u120 120),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z615,Z4214,(R Z6906 u28 28),Z615⟩,⟨Z1479,(R Z5058 u91 91),Z1479,Z1479⟩,⟨Z2239,(R (R Z5446 u91 91) u109 109),Z2239,Z2239⟩,⟨(R (R Z3074 u28 28) u64 64),Z5809,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z765,Z4530,Z7135,Z765⟩,⟨(R u32 Z1608 32),(R Z5157 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2485 111),(R Z5529 u124 124),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3384,Z5978,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R Z6100 u64 64),(R u1 Z17 1)⟩,⟨Z869,(R Z4606 u120 120),(R Z7191 u28 28),Z869⟩,⟨Z1712,Z5182,Z1712,Z1712⟩,⟨Z2576,Z5550,Z2576,Z2576⟩⟩,⟨⟨Z225,Z3738,Z6430,Z225⟩,⟨Z1097,(R Z4921 u90 90),(R Z7434 u28 28),Z1097⟩,⟨Z1928,Z5284,Z1928,Z1928⟩,⟨(R u117 Z2739 117),(R Z5681 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z4066,Z6767,Z436⟩,⟨(R (R Z1230 u96 96) u120 120),Z5010,(R Z7688 u28 28),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),(R (R Z5378 u90 90) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2933 121),(R Z5761 u109 109),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4303 u90 90) u124 124),Z6976,(R u14 Z664 14)⟩,⟨(R u32 Z1513 32),(R (R Z5084 u90 90) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2293 u124 124),(R Z5471 u91 91),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3209 u110 110),(R Z5830 u109 109),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3575,(R Z6166 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R Z4644 u109 109),Z7263,Z940⟩,⟨Z1765,(R (R Z5204 u90 90) u120 120),Z1765,Z1765⟩,⟨Z2635,Z5566,Z2635,Z2635⟩⟩,⟨⟨Z291,Z3801,(R Z6502 u28 28),Z291⟩,⟨Z1121,(R Z4942 u90 90),(R Z7460 u64 64),Z1121⟩,⟨Z1977,Z5302,Z1977,Z1977⟩,⟨(R u53 Z2757 53),(R Z5699 u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z541,(R Z4106 u120 120),Z6809,Z541⟩,⟨(R Z1310 u28 28),Z5027,(R (R Z7717 u28 28) u64 64),(R Z1310 u28 28)⟩,⟨Z2164,(R (R Z5400 u90 90) u124 124),Z2164,Z2164⟩,⟨(R u57 Z2949 57),Z5777,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z713,Z4382,Z7058,Z713⟩,⟨(R u32 Z1554 32),Z5105,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2362 46),(R (R Z5487 u91 91) u109 109),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3293,(R Z5848 u120 120),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,(R Z6250 u28 28),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z4679 u120 120),(R Z7332 u28 28),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5227 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,(R Z5582 u120 120),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z339 4),Z3841,Z6602,(R u4 Z339 4)⟩,⟨Z1153,(R (R Z4963 u91 91) u124 124),(R (R Z7521 u28 28) u64 64),Z1153⟩,⟨Z2026,(R Z5328 u90 90),Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z5719,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4162,(R Z6855 u64 64),(R u68 Z586 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5045,(R Z7817 u64 64),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2198,(R Z5421 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z5794 u109 109),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u111 Z741 111),Z4490,Z7098,(R u111 Z741 111)⟩,⟨Z1570,(R Z5140 u109 109),Z1570,Z1570⟩,⟨(R u111 Z2446 111),(R (R Z5504 u91 91) u120 120),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3337,(R Z5865 u120 120),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3691,Z6326,(R u68 Z170 68)⟩,⟨(R u53 Z1039 53),(R Z4720 u120 120),(R Z7382 u64 64),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),(R Z5264 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z5665,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,Z6718,(R u68 Z377 68)⟩,⟨Z1181,Z4992,(R Z7638 u28 28),Z1181⟩,⟨Z2071,(R Z5356 u90 90),Z2071,Z2071⟩,⟨Z2878,Z5738,Z2878,Z2878⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4230,Z6917,(R (R Z647 u78 78) u109 109)⟩,⟨Z1497,Z5063,Z1497,Z1497⟩,⟨Z2248,(R (R Z5451 u91 91) u124 124),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z5814 u124 124),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4548,(R Z7144 u64 64),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 (R Z1627 u28 28) 32),Z5164,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨(R u111 Z2489 111),Z5533,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3425,Z5994,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z6114,(R u65 Z22 65)⟩,⟨Z887,(R Z4622 u109 109),Z7200,Z887⟩,⟨Z1743,(R (R Z5187 u120 120) u124 124),Z1743,Z1743⟩,⟨Z2598,Z5554,Z2598,Z2598⟩⟩,⟨⟨(R u14 Z248 14),Z3756,Z6462,(R u14 Z248 14)⟩,⟨Z1104,Z4927,(R Z7438 u28 28),Z1104⟩,⟨(R u46 Z1942 46),(R (R Z5289 u109 109) u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2743 117),(R Z5686 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z470,Z4080,(R Z6778 u64 64),Z470⟩,⟨(R (R Z1234 u96 96) u120 120),Z5014,(R Z7695 u28 28),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2131 u109 109),(R Z5383 u90 90),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2937 121),(R (R Z5765 u109 109) u124 124),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4314 u91 91),(R (R Z6991 u28 28) u64 64),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u14 Z1517 14),(R Z5088 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 Z2350 46),(R Z5475 u91 91),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z5834 u109 109) u120 120),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R Z6189 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z4658 u120 120),(R Z7286 u64 64),Z956⟩,⟨Z1788,(R Z5208 u91 91),Z1788,Z1788⟩,⟨Z2660,Z5570,Z2660,Z2660⟩⟩,⟨⟨Z306,Z3823,(R Z6514 u28 28),Z306⟩,⟨Z1125,(R (R Z4949 u90 90) u124 124),(R Z7478 u64 64),Z1125⟩,⟨(R Z2001 u47 47),(R Z5308 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2761 53),(R Z5706 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,(R Z4112 u124 124),Z6827,Z546⟩,⟨Z1352,(R Z5031 u109 109),(R (R Z7732 u28 28) u64 64),Z1352⟩,⟨Z2177,(R (R Z5404 u90 90) u120 120),Z2177,Z2177⟩,⟨(R u57 Z2953 57),Z5781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,Z4397,(R Z7067 u64 64),Z722⟩,⟨(R u32 Z1558 32),(R Z5111 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R Z5491 u91 91) u124 124),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R (R Z3314 u96 96) u120 120),Z5852,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3637,Z6270,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z4686,(R Z7344 u28 28),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z5232 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,Z5586,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z346 4),Z3860,(R Z6626 u64 64),(R u4 Z346 4)⟩,⟨Z1160,Z4968,Z7571,Z1160⟩,⟨Z2036,(R (R Z5332 u90 90) u109 109),Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z5723,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4174 u120 120),Z6886,(R u68 Z592 68)⟩,⟨Z1469,Z5050,(R Z7842 u64 64),Z1469⟩,⟨(R Z2212 u47 47),(R Z5425 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),(R Z5798 u120 120),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4502 u124 124),Z7116,(R u111 Z747 111)⟩,⟨Z1593,Z5146,Z1593,Z1593⟩,⟨(R u111 (R Z2450 u109 109) 111),(R Z5508 u91 91),(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3352,(R (R Z5870 u120 120) u124 124),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3710,(R Z6348 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z4732,(R Z7397 u64 64),(R u117 Z1056 117)⟩,⟨Z1871,Z5268,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z5669 u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,Z6733,(R u1 Z389 1)⟩,⟨(R u32 Z1187 32),Z4996,Z7647,(R u32 Z1187 32)⟩,⟨(R Z2080 u120 120),(R Z5363 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2914 57),(R Z5749 u120 120),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4246,Z6923,(R Z651 u109 109)⟩,⟨(R u32 Z1501 32),Z5067,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2264,(R Z5457 u91 91),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z5818 u109 109),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4562,(R Z7166 u64 64),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5169 u109 109) u124 124),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2499,Z5537,Z2499,Z2499⟩,⟨Z3462,Z6010,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R Z6127 u28 28),(R u65 Z28 65)⟩,⟨Z913,(R Z4627 u109 109),(R Z7238 u28 28),Z913⟩,⟨Z1750,(R Z5191 u124 124),Z1750,Z1750⟩,⟨Z2607,Z5558,Z2607,Z2607⟩⟩,⟨⟨(R Z275 u78 78),Z3778,Z6486,(R Z275 u78 78)⟩,⟨Z1110,Z4932,Z7444,Z1110⟩,⟨Z1966,Z5293,Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z5690 u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4088,Z6784,(R (R Z492 u78 78) u90 90)⟩,⟨(R u57 Z1244 57),(R Z5018 u124 124),(R Z7699 u28 28),(R u57 Z1244 57)⟩,⟨Z2140,(R Z5389 u90 90),Z2140,Z2140⟩,⟨(R u121 Z2941 121),Z5769,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z4338 u91 91) u109 109),(R Z7036 u64 64),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1535,(R Z5093 u91 91),Z1535,Z1535⟩,⟨(R u46 Z2354 46),(R Z5479 u91 91),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3244,Z5838,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z6210,Z88⟩,⟨(R Z968 u91 91),(R Z4663 u124 124),Z7297,(R Z968 u91 91)⟩,⟨Z1803,(R Z5216 u91 91),Z1803,Z1803⟩,⟨Z2665,(R Z5574 u124 124),Z2665,Z2665⟩⟩,⟨⟨Z327,Z3829,(R (R Z6530 u28 28) u64 64),Z327⟩,⟨Z1129,(R Z4954 u91 91),(R Z7501 u28 28),Z1129⟩,⟨(R u111 Z2008 111),Z5312,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2785 117),Z5710,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4120,(R Z6831 u28 28),(R u4 Z557 4)⟩,⟨(R Z1364 u28 28),(R Z5035 u109 109),Z7770,(R Z1364 u28 28)⟩,⟨(R Z2184 u110 110),(R (R Z5409 u90 90) u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2977 121),(R Z5785 u120 120),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z732,(R Z4412 u124 124),Z7073,Z732⟩,⟨(R u32 Z1562 32),Z5128,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2432 111),(R (R Z5495 u91 91) u120 120),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3318,(R (R Z5857 u120 120) u124 124),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,Z6294,(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z4696 u120 120),(R (R Z7352 u28 28) u64 64),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5249,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z5656,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R Z6650 u64 64),(R u4 Z353 4)⟩,⟨Z1165,Z4972,(R Z7582 u28 28),Z1165⟩,⟨Z2051,(R (R Z5336 u90 90) u120 120),Z2051,Z2051⟩,⟨(R u117 Z2843 117),(R (R Z5729 u109 109) u124 124),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4194 u91 91),(R Z6900 u64 64),(R u14 Z603 14)⟩,⟨Z1473,(R Z5054 u124 124),Z1473,Z1473⟩,⟨(R u111 Z2221 111),(R Z5429 u91 91),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3039 121),(R Z5803 u120 120),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z752,Z4514,(R Z7120 u28 28),Z752⟩,⟨(R (R Z1601 u91 91) u96 96),Z5151,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2465 46),(R Z5524 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3359,Z5958,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3722,Z6370,(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),Z4910,Z7413,(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5273 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z5673,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3930,Z6739,(R u65 Z418 65)⟩,⟨(R u32 Z1196 32),Z5001,(R Z7659 u64 64),(R u32 Z1196 32)⟩,⟨(R u57 Z2086 57),(R (R Z5369 u90 90) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R Z5753 u109 109),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4266 u90 90),Z6937,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1505,Z5072,Z1505,Z1505⟩,⟨Z2270,(R Z5463 u91 91),Z2270,Z2270⟩,⟨(R Z3180 u64 64),(R Z5822 u109 109),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4574 u120 120),(R Z7177 u28 28),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),(R Z5174 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5541,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,Z6054,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z6082,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4592 u109 109),Z7186,(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5179 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5547 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3733,(R Z6406 u28 28),(R u65 Z214 65)⟩,⟨Z1077,(R Z4918 u124 124),Z7428,Z1077⟩,⟨(R u117 Z1913 117),(R Z5281 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z5678,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4056,Z6759,(R u65 Z428 65)⟩,⟨Z1209,Z5006,(R Z7677 u64 64),Z1209⟩,⟨(R u57 Z2102 57),(R (R Z5374 u90 90) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),(R Z5758 u124 124),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z4298 u90 90) u120 120),(R Z6970 u64 64),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u14 Z1510 14),(R (R Z5080 u90 90) u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2290,(R Z5468 u91 91),Z2290,Z2290⟩,⟨Z3206,(R Z5827 u109 109),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,Z6146,(R u65 Z33 65)⟩,⟨Z922,(R (R Z4638 u109 109) u124 124),Z7248,Z922⟩,⟨Z1762,(R Z5199 u90 90),Z1762,Z1762⟩,⟨Z2613,(R (R Z5563 u109 109) u124 124),Z2613,Z2613⟩⟩,⟨⟨Z281,Z3789,(R Z6494 u28 28),Z281⟩,⟨Z1118,(R (R Z4937 u90 90) u91 91),Z7455,Z1118⟩,⟨(R Z1974 u110 110),(R Z5299 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2754 53),(R Z5695 u124 124),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z515,Z4100,(R Z6795 u28 28),Z515⟩,⟨Z1296,Z5024,(R Z7707 u28 28),Z1296⟩,⟨Z2151,(R (R Z5395 u90 90) u109 109),Z2151,Z2151⟩,⟨Z2946,Z5774,Z2946,Z2946⟩⟩,⟨⟨Z708,(R Z4361 u91 91),Z7053,Z708⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5099 u91 91) u124 124),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u46 Z2359 46),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u111 Z3256 111),(R Z5844 u124 124),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3616,Z6234,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4676,Z7305,(R u4 Z980 4)⟩,⟨Z1816,Z5224,Z1816,Z1816⟩,⟨Z2671,Z5579,Z2671,Z2671⟩⟩,⟨⟨Z333,Z3837,(R Z6568 u64 64),Z333⟩,⟨Z1150,(R Z4960 u91 91),(R Z7512 u28 28),Z1150⟩,⟨(R u111 Z2018 111),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2806,Z5716,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z580 68),Z4142,Z6842,(R u68 Z580 68)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z5042,(R Z7796 u64 64),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2189,(R (R Z5416 u90 90) u124 124),Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z5790 u109 109),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u111 Z738 111),Z4478,(R Z7084 u28 28),(R u111 Z738 111)⟩,⟨Z1567,(R Z5134 u120 120),Z1567,Z1567⟩,⟨(R u111 Z2437 111),(R Z5501 u91 91),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3331,Z5862,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3686,Z6314,(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R Z4711 u120 120) u124 124),(R Z7369 u64 64),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5258,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u120 120),Z5662,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,(R Z6686 u64 64),(R u68 Z371 68)⟩,⟨Z1178,Z4977,(R Z7633 u28 28),Z1178⟩,⟨Z2058,(R Z5353 u90 90),Z2058,Z2058⟩,⟨(R u117 Z2848 117),(R Z5735 u124 124),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z637,(R Z4221 u109 109),Z6908,Z637⟩,⟨Z1481,Z5059,Z1481,Z1481⟩,⟨Z2242,(R Z5447 u91 91),Z2242,Z2242⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z5811 u120 120) u124 124),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4538 u120 120),(R Z7136 u64 64),(R u32 Z766 32)⟩,⟨(R u32 Z1609 32),Z5158,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2486 111),Z5530,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3385,Z5982,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z6102,(R u1 Z18 1)⟩,⟨Z879,(R Z4608 u120 120),Z7192,Z879⟩,⟨Z1729,(R Z5183 u120 120),Z1729,Z1729⟩,⟨Z2581,(R Z5551 u109 109),Z2581,Z2581⟩⟩,⟨⟨Z228,Z3739,Z6442,Z228⟩,⟨Z1098,(R Z4922 u91 91),(R Z7435 u28 28),Z1098⟩,⟨(R u46 Z1935 46),(R Z5285 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),(R (R Z5683 u109 109) u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z4068,(R Z6768 u28 28),Z440⟩,⟨(R Z1231 u120 120),Z5011,(R Z7689 u28 28),(R Z1231 u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5379 u90 90) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2934 121),(R Z5762 u109 109),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z4304 u90 90) u124 124),(R Z6981 u64 64),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5085 u90 90) u124 124),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2294 u124 124),(R Z5472 u91 91),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3211,(R Z5831 u109 109),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3577,Z6170,(R u4 (R u1 Z37 1) 4)⟩,⟨Z944,(R Z4646 u109 109),(R Z7264 u64 64),Z944⟩,⟨Z1776,(R (R Z5205 u90 90) u124 124),Z1776,Z1776⟩,⟨Z2639,Z5567,Z2639,Z2639⟩⟩,⟨⟨Z301,Z3803,(R Z6506 u28 28),Z301⟩,⟨Z1122,(R (R Z4944 u90 90) u109 109),Z7462,Z1122⟩,⟨Z1984,(R Z5303 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2758 53),(R (R Z5702 u120 120) u124 124),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4107 u120 120),(R Z6818 u28 28),(R Z543 u91 91)⟩,⟨(R Z1311 u28 28),Z5028,(R (R Z7722 u28 28) u64 64),(R Z1311 u28 28)⟩,⟨Z2166,(R Z5401 u90 90),Z2166,Z2166⟩,⟨(R u57 Z2950 57),Z5778,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,Z4386,Z7059,Z716⟩,⟨(R u32 Z1555 32),Z5108,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z5488 u91 91),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z5849 u120 120),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,Z6254,(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R Z4680 u120 120),Z7334,(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5228,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2675,(R Z5583 u120 120),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z340 4),Z3854,Z6606,(R u4 Z340 4)⟩,⟨Z1154,(R Z4964 u91 91),(R Z7538 u64 64),Z1154⟩,⟨Z2030,(R Z5329 u90 90),Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z5720,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4165,(R Z6873 u64 64),(R u68 Z587 68)⟩,⟨Z1447,Z5046,(R Z7826 u64 64),Z1447⟩,⟨Z2199,(R Z5422 u91 91),Z2199,Z2199⟩,⟨(R u57 Z3011 57),(R Z5795 u109 109),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4492,(R Z7107 u28 28),(R u111 Z744 111)⟩,⟨Z1571,Z5141,Z1571,Z1571⟩,⟨(R u111 Z2447 111),(R (R Z5505 u91 91) u120 120),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3339,(R Z5866 u124 124),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3692,Z6330,(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R Z4722 u124 124),(R Z7387 u64 64),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5265 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z5666,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3881,Z6722,(R u68 Z378 68)⟩,⟨Z1182,Z4993,(R Z7641 u28 28),Z1182⟩,⟨(R Z2077 u120 120),(R (R Z5359 u90 90) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2880 u64 64),Z5741,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4234,Z6919,(R (R Z648 u78 78) u109 109)⟩,⟨Z1498,Z5064,Z1498,Z1498⟩,⟨Z2250,(R Z5453 u91 91),Z2250,Z2250⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z5815 u124 124),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z791,Z4554,(R Z7151 u64 64),Z791⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5165 u109 109),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u111 Z2490 111),(R Z5534 u109 109),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3427,Z5998,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z6122,(R u65 Z23 65)⟩,⟨Z897,(R Z4624 u109 109),(R Z7201 u64 64),Z897⟩,⟨Z1744,(R Z5188 u120 120),Z1744,Z1744⟩,⟨Z2599,(R Z5555 u120 120),Z2599,Z2599⟩⟩,⟨⟨Z251,Z3763,Z6466,Z251⟩,⟨Z1105,Z4928,(R Z7439 u28 28),Z1105⟩,⟨Z1954,(R Z5290 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z5687,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4082,Z6781,(R (R Z487 u78 78) u90 90)⟩,⟨Z1235,Z5015,(R (R Z7696 u28 28) u64 64),Z1235⟩,⟨Z2136,(R (R Z5386 u90 90) u120 120),Z2136,Z2136⟩,⟨(R u121 Z2938 121),(R Z5766 u109 109),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4322 u91 91),(R Z7000 u64 64),(R u14 Z669 14)⟩,⟨Z1518,(R Z5090 u91 91),Z1518,Z1518⟩,⟨(R u46 Z2351 46),(R Z5476 u91 91),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z5835 u109 109) u124 124),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R Z6190 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R Z4660 u120 120),(R Z7292 u64 64),(R Z964 u91 91)⟩,⟨Z1789,(R Z5212 u91 91),Z1789,Z1789⟩,⟨Z2661,Z5571,Z2661,Z2661⟩⟩,⟨⟨Z315,Z3826,(R Z6515 u28 28),Z315⟩,⟨Z1126,(R Z4950 u90 90),(R Z7482 u64 64),Z1126⟩,⟨(R Z2002 u47 47),(R Z5309 u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2762 53),Z5707,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4114,(R Z6828 u64 64),(R u4 Z548 4)⟩,⟨Z1353,(R (R Z5032 u109 109) u120 120),(R Z7740 u64 64),Z1353⟩,⟨Z2178,(R (R Z5405 u90 90) u124 124),Z2178,Z2178⟩,⟨(R u57 Z2954 57),Z5782,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4398,Z7070,(R Z728 u47 47)⟩,⟨(R u32 Z1559 32),(R Z5112 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z5492 u91 91),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z5853 u120 120),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,Z6274,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),Z4690,(R Z7346 u28 28),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5233,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,Z5653,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z347 4),Z3861,Z6630,(R u4 Z347 4)⟩,⟨Z1161,Z4969,(R Z7577 u64 64),Z1161⟩,⟨Z2038,(R Z5333 u90 90),Z2038,Z2038⟩,⟨(R u53 Z2820 53),(R Z5725 u109 109),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z595,(R Z4178 u124 124),Z6888,Z595⟩,⟨Z1470,(R (R Z5051 u120 120) u124 124),(R Z7848 u64 64),Z1470⟩,⟨(R Z2215 u47 47),(R Z5426 u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),(R Z5799 u124 124),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z748,(R Z4504 u124 124),(R Z7117 u64 64),Z748⟩,⟨Z1594,Z5147,Z1594,Z1594⟩,⟨(R u111 (R Z2451 u109 109) 111),Z5521,(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3353,(R Z5871 u120 120),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3716,Z6350,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),Z4904,(R Z7400 u28 28),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),(R Z5269 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z5670,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,Z6736,(R u1 Z398 1)⟩,⟨(R u32 Z1190 32),(R Z4998 u120 120),Z7650,(R u32 Z1190 32)⟩,⟨(R Z2081 u120 120),(R Z5364 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2917 57),(R Z5750 u124 124),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4250,(R Z6931 u64 64),(R u14 Z653 14)⟩,⟨(R u32 Z1502 32),(R Z5069 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2267,(R Z5458 u91 91),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z5819 u109 109) u120 120),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4566,(R Z7172 u64 64),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5170 u109 109),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2500,(R Z5538 u120 120),Z2500,Z2500⟩,⟨Z3465,Z6022,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,Z6129,(R u65 Z29 65)⟩,⟨(R Z914 u90 90),(R (R Z4633 u109 109) u120 120),(R Z7239 u28 28),(R Z914 u90 90)⟩,⟨Z1752,Z5192,Z1752,Z1752⟩,⟨Z2608,(R Z5559 u109 109),Z2608,Z2608⟩⟩,⟨⟨(R Z276 u78 78),Z3780,(R Z6489 u64 64),(R Z276 u78 78)⟩,⟨Z1113,(R Z4933 u120 120),Z7447,Z1113⟩,⟨Z1969,(R Z5294 u120 120),Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z5691,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,(R Z4090 u109 109),Z6785,Z493⟩,⟨(R u57 Z1248 57),Z5019,(R Z7700 u28 28),(R u57 Z1248 57)⟩,⟨(R u46 Z2141 46),(R (R Z5390 u90 90) u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2942 121),(R Z5770 u120 120),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z673 14),(R Z4346 u91 91),Z7038,(R u14 Z673 14)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5094 u91 91) u109 109),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5480 u91 91),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u111 Z3245 111),(R Z5839 u120 120),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z6214,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z969 u91 91),(R Z4664 u124 124),Z7298,(R Z969 u91 91)⟩,⟨Z1808,(R (R Z5219 u91 91) u124 124),Z1808,Z1808⟩,⟨Z2666,Z5575,Z2666,Z2666⟩⟩,⟨⟨Z328,Z3830,(R (R Z6531 u28 28) u64 64),Z328⟩,⟨Z1134,(R Z4955 u91 91),Z7502,Z1134⟩,⟨Z2010,(R (R Z5313 u90 90) u91 91),Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z5711,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4122,(R Z6833 u28 28),(R u4 Z561 4)⟩,⟨(R Z1366 u28 28),Z5036,(R Z7781 u64 64),(R Z1366 u28 28)⟩,⟨(R Z2185 u110 110),(R (R (R Z5412 u90 90) u120 120) u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2978 121),(R Z5786 u124 124),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4414,Z7074,Z733⟩,⟨(R u32 Z1563 32),Z5129,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 Z2433 111),(R (R Z5496 u91 91) u124 124),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3319,(R Z5858 u120 120),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,Z6298,(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R Z4700 u124 124),Z7353,(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z5250 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2689,Z5657,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z361 68),Z3868,Z6654,(R u68 Z361 68)⟩,⟨Z1167,Z4973,(R Z7586 u28 28),Z1167⟩,⟨Z2052,(R (R Z5337 u90 90) u124 124),Z2052,Z2052⟩,⟨(R u117 Z2844 117),(R Z5730 u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z605 14),Z4198,Z6901,(R u14 Z605 14)⟩,⟨Z1474,(R Z5055 u124 124),Z1474,Z1474⟩,⟨(R u111 Z2222 111),(R Z5430 u91 91),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z5804 u124 124),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z758,Z4520,(R Z7123 u28 28),Z758⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5153 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u46 Z2467 46),Z5525,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3373,Z5962,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3725,Z6374,(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),Z4911,(R Z7422 u64 64),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z5274 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z5674,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3950,Z6742,(R u65 Z421 65)⟩,⟨(R u32 Z1197 32),Z5002,(R Z7666 u64 64),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),(R (R Z5370 u90 90) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z5754,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4274 u90 90),Z6939,(R u14 Z657 14)⟩,⟨(R u14 Z1506 14),(R (R Z5073 u90 90) u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2272,(R Z5464 u91 91),Z2272,Z2272⟩,⟨Z3195,(R Z5823 u109 109),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z840 65),(R Z4578 u124 124),Z7178,(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5175 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5542,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z6058 u28 28),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3505,Z6094,(R u1 Z13 1)⟩,⟨Z859,Z4600,(R Z7187 u64 64),Z859⟩,⟨(R u65 Z1703 65),(R Z5180 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5548 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3735,Z6418,(R u65 Z218 65)⟩,⟨Z1088,Z4919,Z7429,Z1088⟩,⟨(R Z1919 u109 109),(R Z5282 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2737 117),Z5679,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4062 u91 91),(R Z6763 u64 64),(R u65 Z430 65)⟩,⟨Z1211,(R Z5008 u120 120),(R Z7681 u64 64),Z1211⟩,⟨Z2105,(R Z5375 u90 90),Z2105,Z2105⟩,⟨(R u121 Z2931 121),Z5759,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R Z4301 u90 90) u124 124),(R Z6971 u28 28),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1511 32),(R Z5081 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2291 u124 124),(R (R Z5469 u91 91) u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3207 u110 110),(R (R Z5828 u109 109) u120 120),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z6150,(R u65 Z34 65)⟩,⟨Z935,(R (R Z4639 u109 109) u124 124),(R Z7256 u64 64),Z935⟩,⟨Z1763,(R (R Z5200 u90 90) u109 109),Z1763,Z1763⟩,⟨Z2623,(R Z5564 u109 109),Z2623,Z2623⟩⟩,⟨⟨Z289,Z3791,(R Z6497 u28 28),Z289⟩,⟨Z1119,(R Z4938 u90 90),Z7456,Z1119⟩,⟨(R Z1975 u110 110),(R Z5300 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2755 53),Z5697,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z4104,Z6798,Z517⟩,⟨Z1305,(R Z5025 u120 120),(R Z7710 u28 28),Z1305⟩,⟨(R u46 Z2154 46),(R (R Z5396 u90 90) u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2947 57),(R Z5775 u120 120),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z710,(R Z4362 u91 91),Z7056,Z710⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5100 u91 91),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u46 Z2360 46),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u111 Z3257 111),Z5845,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,Z6246,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z4677 u120 120),(R Z7306 u64 64),(R u4 Z982 4)⟩,⟨Z1817,Z5225,Z1817,Z1817⟩,⟨Z2672,Z5580,Z2672,Z2672⟩⟩,⟨⟨Z334,Z3839,Z6570,Z334⟩,⟨Z1151,(R Z4961 u91 91),(R Z7513 u28 28),Z1151⟩,⟨(R u111 Z2021 111),(R (R Z5325 u90 90) u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2807 53),(R Z5717 u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4150,Z6846,(R u68 Z581 68)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R Z5043 u120 120),Z7810,(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z2191,(R Z5417 u90 90),Z2191,Z2191⟩,⟨(R u57 Z3002 57),(R (R Z5792 u109 109) u120 120),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z739,Z4480,Z7085,Z739⟩,⟨Z1568,Z5137,Z1568,Z1568⟩,⟨(R u111 Z2444 111),(R Z5502 u91 91),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3333,(R (R Z5863 u120 120) u124 124),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3689,Z6318,(R u68 Z168 68)⟩,⟨(R u53 Z1036 53),(R Z4714 u120 120),(R Z7376 u64 64),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R Z5260 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),Z5663,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,(R Z6710 u64 64),(R u68 Z372 68)⟩,⟨Z1179,Z4978,(R Z7634 u28 28),Z1179⟩,⟨Z2060,(R Z5354 u90 90),Z2060,Z2060⟩,⟨(R Z2857 u120 120),Z5736,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z639,(R Z4222 u109 109),Z6910,Z639⟩,⟨Z1495,Z5061,Z1495,Z1495⟩,⟨Z2243,(R Z5448 u91 91),Z2243,Z2243⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z5812 u120 120),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4542 u124 124),Z7139,(R u32 Z768 32)⟩,⟨(R u32 Z1614 32),Z5159,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2487 111),Z5531,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3422,(R Z5985 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z6106,(R u65 Z20 65)⟩,⟨Z882,(R Z4610 u124 124),Z7193,Z882⟩,⟨Z1734,(R Z5184 u124 124),Z1734,Z1734⟩,⟨Z2582,Z5552,Z2582,Z2582⟩⟩,⟨⟨(R u14 Z236 14),Z3741,(R Z6449 u28 28),(R u14 Z236 14)⟩,⟨Z1100,Z4923,(R Z7436 u28 28),Z1100⟩,⟨Z1937,(R Z5286 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R (R Z5684 u109 109) u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z456,Z4076,Z6769,Z456⟩,⟨(R (R Z1232 u96 96) u120 120),Z5012,(R Z7691 u28 28),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z5381 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R Z5763 u109 109),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4306 u90 90),(R Z6982 u28 28),(R u14 Z666 14)⟩,⟨(R u32 Z1515 32),(R Z5086 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2321 u47 47),(R (R Z5473 u91 91) u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z5832 u109 109) u120 120) u124 124),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3578,Z6174,(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,Z4650,(R Z7277 u64 64),Z947⟩,⟨Z1782,(R Z5206 u90 90),Z1782,Z1782⟩,⟨Z2648,(R Z5568 u120 120),Z2648,Z2648⟩⟩,⟨⟨Z302,Z3806,(R Z6510 u28 28),Z302⟩,⟨Z1123,(R Z4946 u90 90),(R Z7467 u64 64),Z1123⟩,⟨Z1990,(R Z5304 u124 124),Z1990,Z1990⟩,⟨(R u53 Z2759 53),(R Z5704 u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4108 u120 120),Z6819,(R Z544 u91 91)⟩,⟨Z1313,(R Z5029 u109 109),(R Z7725 u28 28),Z1313⟩,⟨Z2171,(R Z5402 u90 90),Z2171,Z2171⟩,⟨(R u57 Z2951 57),(R Z5779 u120 120),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,(R Z4390 u109 109),Z7062,Z717⟩,⟨(R u32 Z1556 32),Z5109,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5489 u91 91),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z5850 u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,Z6262,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4682 u124 124),(R Z7342 u64 64),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5229,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2677,(R Z5584 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z341 4),Z3858,Z6610,(R u4 Z341 4)⟩,⟨Z1155,(R Z4965 u91 91),(R Z7566 u64 64),Z1155⟩,⟨Z2032,(R Z5330 u90 90),Z2032,Z2032⟩,⟨(R u53 Z2817 53),(R Z5721 u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4166,(R Z6877 u64 64),(R u68 Z589 68)⟩,⟨Z1450,(R Z5048 u124 124),(R Z7832 u64 64),Z1450⟩,⟨Z2204,(R (R Z5423 u91 91) u109 109),Z2204,Z2204⟩,⟨(R u57 Z3012 57),Z5796,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z745,Z4496,Z7108,Z745⟩,⟨Z1572,(R Z5144 u120 120),Z1572,Z1572⟩,⟨(R u111 (R Z2448 u109 109) 111),(R (R Z5506 u91 91) u124 124),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3341,(R Z5867 u124 124),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3696,Z6342,(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z4726 u124 124),Z7390,(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z5266,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z5667,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3882,(R Z6730 u64 64),(R u68 Z379 68)⟩,⟨(R u32 Z1184 32),(R Z4994 u109 109),(R (R Z7642 u28 28) u64 64),(R u32 Z1184 32)⟩,⟨Z2078,(R (R Z5360 u90 90) u124 124),Z2078,Z2078⟩,⟨(R Z2881 u64 64),(R (R Z5747 u120 120) u124 124),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4238 u120 120),Z6920,(R (R Z649 u78 78) u109 109)⟩,⟨Z1499,(R Z5065 u109 109),Z1499,Z1499⟩,⟨Z2252,(R Z5454 u91 91),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3122 53) 57),Z5816,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4556,(R Z7162 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5166 u109 109),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2497,Z5535,Z2497,Z2497⟩,⟨Z3456,Z6002,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z6125 u28 28),(R u65 Z24 65)⟩,⟨Z903,(R Z4625 u109 109),Z7229,Z903⟩,⟨Z1746,(R Z5189 u120 120),Z1746,Z1746⟩,⟨Z2601,(R Z5556 u124 124),Z2601,Z2601⟩⟩,⟨⟨Z264,Z3775,Z6470,Z264⟩,⟨Z1107,(R Z4929 u109 109),(R Z7442 u28 28),Z1107⟩,⟨Z1957,(R Z5291 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z5688,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z490 u90 90),Z4084,(R Z6782 u28 28),(R Z490 u90 90)⟩,⟨(R u57 Z1239 57),Z5016,(R Z7697 u28 28),(R u57 Z1239 57)⟩,⟨(R u46 Z2137 46),(R (R Z5387 u90 90) u124 124),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2939 121),(R Z5767 u109 109),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4330 u91 91),(R Z7008 u64 64),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u14 Z1519 14),(R Z5091 u91 91),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R Z5477 u91 91) u120 120),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R Z3237 u47 47),(R (R Z5836 u109 109) u124 124),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z6202,(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R Z4661 u124 124),Z7295,Z966⟩,⟨Z1790,(R (R Z5214 u91 91) u109 109),Z1790,Z1790⟩,⟨Z2662,Z5572,Z2662,Z2662⟩⟩,⟨⟨Z317,Z3827,(R Z6526 u28 28),Z317⟩,⟨Z1127,(R Z4951 u90 90),(R Z7488 u64 64),Z1127⟩,⟨(R Z2003 u47 47),(R Z5310 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),Z5708,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4116,(R Z6829 u28 28),(R u4 Z551 4)⟩,⟨Z1358,(R (R Z5033 u109 109) u124 124),Z7754,Z1358⟩,⟨Z2182,(R Z5407 u90 90),Z2182,Z2182⟩,⟨(R u57 Z2955 57),(R (R Z5783 u120 120) u124 124),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4406 u120 120),(R Z7071 u28 28),(R Z730 u47 47)⟩,⟨(R u32 Z1560 32),Z5114,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5493 u91 91),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z5855,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,Z6286,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),Z4692,(R Z7347 u28 28),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,Z5654,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),Z3862,Z6634,(R u4 Z351 4)⟩,⟨Z1163,Z4970,(R Z7578 u28 28),Z1163⟩,⟨Z2040,(R Z5334 u90 90),Z2040,Z2040⟩,⟨(R u53 Z2821 53),(R Z5726 u109 109),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z599,Z4182,(R Z6890 u28 28),Z599⟩,⟨Z1471,(R Z5052 u120 120),Z1471,Z1471⟩,⟨(R u111 Z2216 111),(R (R Z5427 u91 91) u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3036 121),Z5800,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 Z749 111),Z4506,(R Z7118 u28 28),(R u111 Z749 111)⟩,⟨Z1595,(R Z5149 u109 109),Z1595,Z1595⟩,⟨(R u111 (R Z2453 u109 109) 111),Z5522,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3355,(R Z5872 u124 124),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3719,(R Z6358 u28 28),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R Z4905 u90 90),(R Z7410 u64 64),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z5270,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z5671,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3886,(R Z6737 u28 28),(R u1 Z402 1)⟩,⟨(R u32 Z1191 32),(R Z4999 u124 124),(R Z7651 u64 64),(R u32 Z1191 32)⟩,⟨(R Z2082 u120 120),(R (R Z5365 u90 90) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2918 57),(R Z5751 u124 124),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4254 u90 90) u91 91),Z6934,(R u14 Z654 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5070 u124 124),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2268,(R (R Z5460 u91 91) u120 120),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z5820 u109 109) u124 124),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z809 u96 96),Z4570,Z7173,(R Z809 u96 96)⟩,⟨Z1659,(R Z5171 u109 109),Z1659,Z1659⟩,⟨(R Z2506 u110 110),(R Z5539 u124 124),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3467,Z6034,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,Z6130,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R (R Z4634 u109 109) u120 120),(R Z7242 u28 28),(R Z915 u90 90)⟩,⟨Z1755,(R (R Z5193 u90 90) u91 91),Z1755,Z1755⟩,⟨Z2609,(R Z5560 u109 109),Z2609,Z2609⟩⟩,⟨⟨Z277,Z3784,(R Z6490 u64 64),Z277⟩,⟨Z1114,(R Z4934 u124 124),Z7448,Z1114⟩,⟨(R Z1971 u110 110),(R Z5295 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2751 117),Z5692,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z509,(R Z4092 u109 109),Z6787,Z509⟩,⟨(R u57 Z1250 57),Z5020,(R Z7703 u28 28),(R u57 Z1250 57)⟩,⟨Z2145,(R (R Z5391 u90 90) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R Z5771 u124 124),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z705,(R Z4350 u91 91),(R Z7042 u28 28),Z705⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5095 u91 91),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u46 Z2356 46),(R (R Z5481 u91 91) u109 109),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3246,(R Z5840 u124 124),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z6226,(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z4666,Z7299,Z970⟩,⟨Z1813,(R Z5220 u91 91),Z1813,Z1813⟩,⟨Z2667,Z5576,Z2667,Z2667⟩⟩,⟨⟨Z329,Z3831,(R (R Z6532 u28 28) u64 64),Z329⟩,⟨Z1135,(R Z4956 u91 91),Z7503,Z1135⟩,⟨(R u111 Z2011 111),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2787 117),(R Z5713 u120 120),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4124,(R Z6834 u28 28),(R u4 Z564 4)⟩,⟨Z1367,(R Z5039 u124 124),Z7782,Z1367⟩,⟨Z2186,(R (R Z5413 u90 90) u120 120),Z2186,Z2186⟩,⟨(R u121 Z2980 121),(R Z5787 u124 124),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z734,Z4418,Z7076,Z734⟩,⟨Z1564,(R Z5130 u109 109),Z1564,Z1564⟩,⟨(R u111 Z2434 111),(R Z5497 u91 91),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3320,(R Z5859 u120 120),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,Z6302,(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),Z4702,(R Z7361 u64 64),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5251,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,(R Z5659 u120 120),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z365 68),Z3873,Z6666,(R u68 Z365 68)⟩,⟨Z1172,Z4974,(R (R Z7587 u28 28) u64 64),Z1172⟩,⟨Z2053,(R Z5338 u90 90),Z2053,Z2053⟩,⟨(R u117 Z2845 117),Z5732,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z607 14),Z4206,Z6902,(R u14 Z607 14)⟩,⟨Z1476,Z5056,Z1476,Z1476⟩,⟨Z2224,(R Z5444 u91 91),Z2224,Z2224⟩,⟨Z3066,Z5805,Z3066,Z3066⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R Z4522 u109 109),(R Z7126 u28 28),(R u32 (R u14 Z761 14) 32)⟩,⟨(R Z1603 u96 96),(R Z5154 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u46 Z2469 46),Z5527,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3375,Z5966,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3727,Z6382,(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),Z4914,(R Z7423 u28 28),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5276,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z5675,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3954,Z6746,(R u65 Z422 65)⟩,⟨(R u32 Z1200 32),Z5003,(R Z7672 u64 64),(R u32 Z1200 32)⟩,⟨(R u57 Z2095 57),(R Z5371 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z5755,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4282 u90 90) u109 109),Z6940,(R u14 Z658 14)⟩,⟨Z1507,(R Z5074 u90 90),Z1507,Z1507⟩,⟨Z2279,(R (R Z5465 u91 91) u109 109),Z2279,Z2279⟩,⟨Z3197,(R (R Z5824 u109 109) u120 120),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z843 65),Z4582,Z7179,(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5176,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5543 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,Z6070,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35620 ok35620)
