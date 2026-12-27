import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s34471 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244301) (lf 127553281785876) (lf 548869)) (node (lf 855771350710796430) (lf 95666437718062) (lf 120960775340120) (lf 855771350710796430)) (node (lf 1135011022429913260) (lf 1144046257351557150) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564335777) (lf 1130507971215212582) (lf 14564335777) (lf 14564335777))) (node (node (lf 5033287691) (lf 3440955) (lf 792718203121172506) (lf 5033287691)) (node (lf 11342766245) (lf 17046757452) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 1144031964773924910) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241449) (lf 846758103201513484) (lf 15638241449) (lf 15638241449))) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 120958896865316) (lf 7674638256168252850316)) (node (lf 91276186993368266130636814) (lf 139648580173852) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405666967751) (lf 139652204494924) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762097385646) (lf 127552744914956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14563942553) (lf 117653515763719) (lf 104465953177656) (lf 14563942553)) (node (lf 93091568007182266614972436) (lf 1135033558256893980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002018649834406036) (lf 1022408384810631188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 118756785979406) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204363) (lf 3227927) (lf 990879889018322966) (lf 1204363)) (node (lf 12013838499) (lf 927840488210939956) (lf 12013838499) (lf 12013838499)) (node (lf 105015911243935) (lf 8855274919476792344620) (lf 105015911243935) (lf 105015911243935)) (node (lf 59930430971941) (lf 1022421581366280248) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 42334217805837) (lf 3162439) (lf 891797394923503642) (lf 42334217805837)) (node (lf 3959808043) (lf 1035944469373550597) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 8412643138097551884340) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 846761401736445964) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 963865983540641820) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396576851988690042896) (lf 8855401038958056620110) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132506789224625) (lf 675618015739559950) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102264984453258) (lf 17046757404) (lf 13289095238) (lf 102264984453258)) (node (lf 9002857885867424759956) (lf 6862972508620426952734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1022418280549646358) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443580633) (lf 7674539170375017906196) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 122887) (lf 3326241) (lf 103364160110614) (lf 122887)) (node (lf 99517413531813) (lf 927843786880041018) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926021586976) (lf 1144039661221216300) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731273252903) (lf 16845881406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 96217938927759) (lf 3260753) (lf 7305703374689027883040) (lf 96217938927759)) (node (lf 26941055082509) (lf 1035953267547095140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 963872580610654266) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 6494001588452941152268) (lf 7584194637) (lf 7584194637))) (node (node (lf 954862087049461892) (lf 3375485) (lf 118758396592166) (lf 954862087049461892)) (node (lf 91882494582086001678942224) (lf 1035930175722176540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 680003) (lf 1144052858045300820) (lf 680003) (lf 680003)) (node (lf 679987) (lf 7674584203072756809742) (lf 679987) (lf 679987))) (node (node (lf 52229017165847) (lf 1080950780913909790) (lf 14765506622) (lf 52229017165847)) (node (lf 11437512784544167936022) (lf 8412553054010376405022) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1549287205854937112) (lf 1022421579353014298) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 25502392436) (lf 7231862348601457147924) (lf 25502392436) (lf 25502392436)))) (node (node (node (lf 1646727) (lf 3440943) (lf 6493974574551758274586) (lf 1646727)) (node (lf 783718705347707014) (lf 113254932774917) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042086981) (lf 9297996778346138517550) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 14764761182) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 3359067) (lf 7305793446681575456800) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 139654083944560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 1144031965579231290) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 972880883000999948) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410071) (lf 95666571690012) (lf 990899681972748336) (lf 3825410071)) (node (lf 3959857203) (lf 1135020364117164060) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 792710506875322380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 7231979438893234110478) (lf 1728691) (lf 1728691))) (node (node (lf 86441664369572064459407374) (lf 954857684640038917) (lf 990906280519008326) (lf 86441664369572064459407374)) (node (lf 105016045559979) (lf 9298086841542593069086) (lf 105016045559979) (lf 105016045559979)) (node (lf 6375956507) (lf 15235022880) (lf 6375956507) (lf 6375956507)) (node (lf 3162371) (lf 972880883537870868) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 7231817313704694988822) (lf 155659)) (node (lf 2214846489) (lf 1035923580733145134) (lf 1802334) (lf 2214846489)) (node (lf 138551150149804) (lf 7600842279266732589100) (lf 138551150149804) (lf 138551150149804)) (node (lf 14765654176) (lf 1022435873809694758) (lf 14765654176) (lf 14765654176))) (node (node (lf 13624254603) (lf 3350935) (lf 855787293628678170) (lf 13624254603)) (node (lf 11879653541) (lf 1026933973798649934) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 9298239972726016966702) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 7969660049559096819724) (lf 909421) (lf 909421))) (node (node (lf 5570207763) (lf 3457383) (lf 104464611000356) (lf 5570207763)) (node (lf 91277957943849737030778894) (lf 927836086473162780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 1135024762163740748) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856716849) (lf 7674512145478718750734) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080612379) (lf 125353386082332) (lf 12348801080) (lf 2080612379)) (node (lf 101716973740197) (lf 139654889177116) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721043) (lf 1022424877485293588) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798679) (lf 127552879132686) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3277083) (lf 7305658333195195957270) (lf 1597587)) (node (lf 1351717) (lf 1026919677798285319) (lf 1351717) (lf 1351717)) (node (lf 105015844126878) (lf 1080958476085723180) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280612) (lf 16845832248) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136398098436) (lf 3375437) (lf 120956614590490) (lf 81000834017453136398098436)) (node (lf 11745468587) (lf 1135023662652096517) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 8412670159695316156468) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 990876589812301836) (lf 2056431) (lf 2056431))) (node (node (lf 46732801122323) (lf 3482023) (lf 8560118003799113007142) (lf 46732801122323)) (node (lf 8781505959783715651726) (lf 1135002771930857500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448521) (lf 9298194954321929224270) (lf 14027448521) (lf 14027448521)) (node (lf 1085498367919390896) (lf 7010456380421731205134) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944730714125) (lf 783713205506916382) (lf 118759873036376) (lf 15944730714125)) (node (lf 3825623079) (lf 7895990176750040891422) (lf 3825623079) (lf 3825623079)) (node (lf 118211661586583) (lf 1022424877619511318) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306680024) (lf 84672327663636) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1171591) (lf 3227941) (lf 104463671476246) (lf 1171591)) (node (lf 6641602578041397330052) (lf 1026922976333217797) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 1144046258291081260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777095) (lf 15235317828) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113811198697611) (lf 3424597) (lf 96767761055776) (lf 113811198697611)) (node (lf 11068532857727317475340) (lf 1135032459349426276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 614467) (lf 139650459598906) (lf 614467) (lf 614467)) (node (lf 7315693613) (lf 846773496364531724) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 846777896827027504) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 113254932774940) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 9298239994716249522262) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 990883187016384526) (lf 2007267) (lf 2007267))) (node (node (lf 17044242358287) (lf 1134993976576671774) (lf 990900782826569796) (lf 17044242358287)) (node (lf 466985) (lf 1144016570537164830) (lf 466985) (lf 466985)) (node (lf 14564384981) (lf 15234973722) (lf 14564384981) (lf 14564384981)) (node (lf 139104664395965) (lf 846767999343181844) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1646725) (lf 3375413) (lf 7674566195271317061658) (lf 1646725)) (node (lf 1035923583015338118) (lf 117653516156935) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377182403) (lf 1080959575597350958) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282128667113555558440) (lf 15570108515) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436088337) (lf 3490139) (lf 108862389141536) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 139654889267324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 9298194943326812946490) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 7969849200743446724620) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 102258473926661) (lf 108863462883376) (lf 5972893717)) (node (lf 12550840499) (lf 1080980466318344220) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785989) (lf 1130488178395004942) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 7305793436785970806798) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 1080958476085460997) (lf 972886377472131142) (lf 88521357582479)) (node (lf 105015911276699) (lf 9298113863140357341214) (lf 105015911276699) (lf 105015911276699)) (node (lf 190221015138330) (lf 138001327095844) (lf 190221015138330) (lf 190221015138330)) (node (lf 3416479) (lf 990896381558767636) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3424531) (lf 84672461881366) (lf 1138821)) (node (lf 10805829785) (lf 139649654046725) (lf 10805829785) (lf 10805829785)) (node (lf 4228341791) (lf 8486285994806401679404) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 124807187660848) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3506497) (lf 7231979445490303877146) (lf 11476885643)) (node (lf 15637815465) (lf 1135020364721520718) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 1144016572013559860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 5682272791614206427148) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 3309929) (lf 120957285679140) (lf 10403094675)) (node (lf 105015240155303) (lf 1080958476085461020) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656526) (lf 139653412601932) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992432) (lf 5903633721598635327502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3959644171) (lf 126452897726492) (lf 120959031279678) (lf 3959644171)) (node (lf 103916265447589) (lf 7600833264370896437278) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 124804502634516) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 7305586274501646270484) (lf 2023655) (lf 2023655)))) (node (node (node (lf 106501) (lf 3490077) (lf 7674638250666331865110) (lf 106501)) (node (lf 88253503491431971867082756) (lf 1135006070465789957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650795946142) (lf 1144027566593130540) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108474179749) (lf 127558584074344) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 94567664820356) (lf 3490125) (lf 846766900636844064) (lf 94567664820356)) (node (lf 11745452195) (lf 139652204912724) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 1144031965176578100) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 6493974566855176880140) (lf 1859755) (lf 1859755))) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 103365233852454) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 963869282075574300) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595473) (lf 1144052857642647630) (lf 132505178595473) (lf 132505178595473)) (node (lf 958563) (lf 84671925010446) (lf 958563) (lf 958563))) (node (node (lf 1279038238836817932) (lf 86870478913566) (lf 127555966140510) (lf 1279038238836817932)) (node (lf 7986470969) (lf 810734799445983262) (lf 7986470969) (lf 7986470969)) (node (lf 1108004270019068054) (lf 16845553686) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 135255501242552) (lf 846764700808249364) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 204807) (lf 3375405) (lf 891795195900248086) (lf 204807)) (node (lf 8412526040113757855876) (lf 1080966174076698682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 1144013273075974190) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 15235334214) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 882808891795603488) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 1080990363332509798) (lf 103915460059301) (lf 103915460059301)) (node (lf 113263322349706) (lf 9298086856935755857978) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175177957) (lf 7674638245168773726220) (lf 16175177957) (lf 16175177957))) (node (node (lf 711652314142883974) (lf 9060319237) (lf 891816092124102704) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 126450682920988) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 1144046262049177700) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 7674638246268285353998) (lf 2023651) (lf 2023651))) (node (node (lf 52228882915343) (lf 783720896249823239) (lf 936856480941473860) (lf 52228882915343)) (node (lf 101716906541208) (lf 1080950779504328734) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384921) (lf 1022413883174158368) (lf 14564384921) (lf 14564384921)) (node (lf 1139548161054572732) (lf 7305703368091958116372) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1384601) (lf 3522869) (lf 87971265249306) (lf 1384601)) (node (lf 3825541159) (lf 126450682920965) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 8486430111093989425198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 5903597691702104670220) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879456911) (lf 3318163) (lf 10738188320) (lf 11879456911)) (node (lf 26941189349391) (lf 837756396002066460) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784527) (lf 1144052856300470330) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194319) (lf 990899679556829196) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893333) (lf 113254932381701) (lf 120958090985520) (lf 10268893333)) (node (lf 12550824083) (lf 1035945568885194780) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 1022421578547707918) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 107761669537806) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031895) (lf 139649519812613) (lf 13288325190) (lf 105014032031895)) (node (lf 9224227824150619963546) (lf 1144031963700183070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376054863) (lf 936838889090973732) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 107762072190996) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 7010483406417541988374) (lf 1138823)) (node (lf 2885984291) (lf 837768490630152197) (lf 2885984291) (lf 2885984291)) (node (lf 4228341807) (lf 1144013272941756460) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 11811971120) (lf 1892579) (lf 1892579))) (node (node (lf 42333143932939) (lf 3195205) (lf 855768597904474138) (lf 42333143932939)) (node (lf 3154485291) (lf 139651801792519) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1080962874132234292) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 990874390789013516) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 3457387) (lf 846773498109362214) (lf 12013723795)) (node (lf 131404458762415) (lf 837765192095219740) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434573) (lf 8412670173988967317582) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 7010438366023221690382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 837756402512576650) (lf 138547525812252) (lf 13154877508) (lf 837756402512576650)) (node (lf 134702591025301) (lf 8855211861385427648542) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317907479) (lf 1130488178931875862) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781975) (lf 5903651739295679725588) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3178785) (lf 855787293360242710) (lf 1155205)) (node (lf 125905424130211) (lf 139650056749063) (lf 125905424130211) (lf 125905424130211)) (node (lf 3825606689) (lf 8855401020266358947884) (lf 3825606689) (lf 3825606689)) (node (lf 8707908163813707907236) (lf 138001460740158) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81604190059559036492267526) (lf 3490127) (lf 846768000148488224) (lf 81604190059559036492267526)) (node (lf 12550758539) (lf 139652338728965) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1144046258827952180) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 7969714092754625363980) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 117110136316053) (lf 3252619) (lf 104464745218086) (lf 117110136316053)) (node (lf 7583703087) (lf 927843783054671900) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1144039663905570900) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7674566188674247294990) (lf 974931) (lf 974931))) (node (node (lf 34636831121435) (lf 1026907585385365534) (lf 891817186132803646) (lf 34636831121435)) (node (lf 7986470951) (lf 1144013272002232350) (lf 7986470951) (lf 7986470951)) (node (lf 48934106603593) (lf 1022408385213284378) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056379) (lf 990879888884105236) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1106053) (lf 3506477) (lf 14765178902) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 139650459451397) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 7896044228741662457902) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 16846028880) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3211609) (lf 12617777184) (lf 1140973581)) (node (lf 103915728511117) (lf 139653412855910) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 1144030866067587130) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 7674674273965792755724) (lf 15906676909) (lf 15906676909))) (node (node (lf 963857191810515078) (lf 94560953008133) (lf 7969849220534656024624) (lf 963857191810515078)) (node (lf 1080961229026295952) (lf 954876376337989660) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486623812) (lf 1144052859924349040) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 101164599672846) (lf 2056403) (lf 2056403))) (node (node (lf 52231030431767) (lf 837764097616855084) (lf 14765555780) (lf 52231030431767)) (node (lf 1414164371814563866) (lf 7896134291938117009438) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564368585) (lf 1130507970812559392) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678910) (lf 96766955749396) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1006739467) (lf 3473719) (lf 846773497304055834) (lf 1006739467)) (node (lf 7046766629) (lf 138547391594572) (lf 7046766629) (lf 7046766629)) (node (lf 47834057990211) (lf 8855392014166615818286) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145189) (lf 7674485122781442850828) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940557) (lf 3391845) (lf 7674638258362913259556) (lf 14026940557)) (node (lf 34637904994319) (lf 1026907583170199580) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 139651801792588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 118756651761676) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780629) (lf 116553869918213) (lf 127555160834096) (lf 10805780629)) (node (lf 31339638464533) (lf 1035953265466703900) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 15234875406) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007221) (lf 108861181181966) (lf 2007221) (lf 2007221))) (node (node (lf 720663361889681550) (lf 810743599364210734) (lf 120960238469200) (lf 720663361889681550)) (node (lf 139100906021045) (lf 8855473070163815612446) (lf 139100906021045) (lf 139100906021045)) (node (lf 1576312102153994270) (lf 1022413883576811558) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3260681) (lf 118757188632596) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3260685) (lf 5903651740395191353366) (lf 90119)) (node (lf 1318945) (lf 927837189676056622) (lf 14765719640) (lf 1318945)) (node (lf 138551150198964) (lf 1144052854421422110) (lf 138551150198964) (lf 138551150198964)) (node (lf 14765719760) (lf 1022424878693253158) (lf 14765719760) (lf 14765719760))) (node (node (lf 9597722763) (lf 3473723) (lf 96767358402586) (lf 9597722763)) (node (lf 11879653543) (lf 954876379626373198) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 1144039661355434030) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145161) (lf 7010429357724455305228) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 3359079) (lf 103365099634724) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 783720896249823260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1026938369496236108) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 5534689832924518449166) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 117656804573212) (lf 114361557975096) (lf 14564139161)) (node (lf 11363716796102272647188) (lf 139653412601884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9002984002601856041108) (lf 1022418280415428628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547829) (lf 120955809284110) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 3277079) (lf 720658410059857942) (lf 1335435)) (node (lf 11476983971) (lf 954862082686615557) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 1144016571476688940) (lf 140200551866543) (lf 140200551866543)) (node (lf 64328477483045) (lf 124806918553656) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 114359544709146) (lf 80999653353768227677749252)) (node (lf 3154468875) (lf 1035944471454072916) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 8855364995867386429492) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 7010456379322219577356) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3408241) (lf 96768163708966) (lf 1220629)) (node (lf 7010555477762724118670) (lf 1026916379263352860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901283135817486237712) (lf 1144031966921408590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587536) (lf 82472901722126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 837756402512576650) (lf 774706000279355397) (lf 114361826525264) (lf 837756402512576650)) (node (lf 9002839869819446395028) (lf 783713201681711134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 124807187447830) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443580601) (lf 7969687075554907602964) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 188423) (lf 3359011) (lf 12617695254) (lf 188423)) (node (lf 125905692598437) (lf 954865381221548037) (lf 125905692598437) (lf 125905692598437)) (node (lf 175925618933792) (lf 8855473077860397006892) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563847118798918) (lf 1022425980218163268) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113810124972175) (lf 3293521) (lf 7674638256163890004000) (lf 113810124972175)) (node (lf 11068262641749675245580) (lf 1080989262411497477) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302231115) (lf 1035930175722324026) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 846767998806310924) (lf 7584194605) (lf 7584194605))) (node (node (lf 954862087250813060) (lf 3391869) (lf 120957419896870) (lf 954862087250813060)) (node (lf 97318524526761) (lf 1080966172666970140) (lf 97318524526761) (lf 97318524526761)) (node (lf 679955) (lf 1144039664039788630) (lf 679955) (lf 679955)) (node (lf 13651122103079349665842) (lf 90169483231246) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 34636831121423) (lf 1080950781048127518) (lf 12751454270) (lf 34636831121423)) (node (lf 1515577) (lf 8486340030305348829214) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 1130507970409906202) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 25502392428) (lf 7305649324896429572116) (lf 25502392428) (lf 25502392428)))) (node (node (node (lf 1187973) (lf 3457327) (lf 846764701210902554) (lf 1187973)) (node (lf 8486285992611741450374) (lf 116553870311429) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 1144016571610906670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 2056412) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473613) (lf 3391835) (lf 7674728328156437577760) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 139654889177093) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 8486529196882861523002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 120958896668684) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893719) (lf 98959536390149) (lf 107763951239216) (lf 5972893719)) (node (lf 3557187619) (lf 139651801792540) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486509076) (lf 1022418279878557708) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9224480056518695862450) (lf 990896381156114446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357615255) (lf 1026915279751708677) (lf 936857580453101638) (lf 88521357615255)) (node (lf 105016045559963) (lf 1144027565653606430) (lf 105016045559963) (lf 105016045559963)) (node (lf 190221820510282) (lf 16845635616) (lf 190221820510282) (lf 190221820510282)) (node (lf 3227907) (lf 120958896734228) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 7305604289999667413014) (lf 548875)) (node (lf 2214830105) (lf 1080959577006932014) (lf 15571058792) (lf 2214830105)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 14497218720) (lf 15235072038) (lf 14497218720) (lf 14497218720))) (node (node (lf 10403045515) (lf 3375425) (lf 120958896783386) (lf 10403045515)) (node (lf 12416524453) (lf 1035941170838618117) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 1144046258425298990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 990873291277369356) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3506535) (lf 990899681167441956) (lf 1812127763)) (node (lf 97318524510375) (lf 954857684640038940) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416656582) (lf 139652338729036) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722695761) (lf 666610816484802574) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959660571) (lf 126450682527749) (lf 882809993186279486) (lf 3959660571)) (node (lf 101716973740181) (lf 6420241643651337650206) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 1022425976996937748) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 5682272796012252938260) (lf 974951) (lf 974951)))) (node (node (node (lf 1597603) (lf 3375389) (lf 91269531746326) (lf 1597603)) (node (lf 55528894275619) (lf 1035926879268028468) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650796044462) (lf 139649520074796) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598382910851810972958756) (lf 124807321976894) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 774698310208405636) (lf 3391821) (lf 14765211674) (lf 774698310208405636)) (node (lf 11611234467) (lf 139652204494853) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 8855392017465150701620) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 693631314737446924) (lf 1958091) (lf 1958091))) (node (node (lf 29139004497941) (lf 3506545) (lf 101166210285606) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 139649654046748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595529) (lf 1144040763014561870) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367650955440) (lf 7231817309306648477710) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888187405) (lf 783713205641134110) (lf 14497054808) (lf 18143888187405)) (node (lf 3825623063) (lf 8855220868584682405918) (lf 3825623063) (lf 3825623063)) (node (lf 135804116066455) (lf 1022431474689376278) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 6125039689778361270292) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1237127) (lf 3309861) (lf 990899680227917846) (lf 1237127)) (node (lf 8412490009117514285188) (lf 1026922978548154426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1144052855360946220) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 16845930564) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113811198828687) (lf 3473749) (lf 990893083829141536) (lf 113811198828687)) (node (lf 11068532859376786243596) (lf 139653278367749) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 614411) (lf 7896134307331279798330) (lf 614411) (lf 614411)) (node (lf 8389501005) (lf 7010555458514021908492) (lf 8389501005) (lf 8389501005))) (node (node (lf 118207768879251) (lf 3506557) (lf 990893084902883376) (lf 118207768879251)) (node (lf 132503030849681) (lf 116553870311452) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 1144046261109653590) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 91268994875406) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870935) (lf 139648581017630) (lf 891820484667686980) (lf 34636696870935)) (node (lf 466969) (lf 927828389892030494) (lf 466969) (lf 466969)) (node (lf 14564384981) (lf 16845586458) (lf 14564384981) (lf 14564384981)) (node (lf 139104127525053) (lf 6789194534027151147028) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253521) (lf 3424565) (lf 7969714100451206758426) (lf 1253521)) (node (lf 1384489) (lf 117656804573260) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 139649654292526) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960214593576) (lf 15571116136) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5436219409) (lf 3539291) (lf 114359947362336) (lf 5436219409)) (node (lf 8707709976289488437388) (lf 774706000279355420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 1144040761672384570) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 990896381021896716) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 102263641554972) (lf 990906279042613296) (lf 3825475609)) (node (lf 12148170915) (lf 1135023662652096540) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785941) (lf 1022405085873045518) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 7674728318260832927758) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282391) (lf 1080958477495304236) (lf 118760544075846) (lf 105014166282391)) (node (lf 105015911211163) (lf 1144030864188538910) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297153620230170) (lf 1022421580024102948) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3449251) (lf 104463537258516) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 6493974572352735019030) (lf 1204357)) (node (lf 10805829777) (lf 139649654759470) (lf 10805829777) (lf 10805829777)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 811075) (lf 1022421580829409328) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3522881) (lf 7305766421785276301338) (lf 13624369291)) (node (lf 15637881001) (lf 1135020364855738446) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 927840484519936052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 5903633720499123699724) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3359083) (lf 14765293604) (lf 12013707411)) (node (lf 97318524477583) (lf 1135001672419213340) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416623758) (lf 139654083772492) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225344864161882050265136) (lf 6124994650483552600078) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85231410240267290920763402) (lf 131950321729564) (lf 12752224318) (lf 85231410240267290920763402)) (node (lf 103916265447573) (lf 7822194193255813709854) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 15234924564) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023639) (lf 7969669061156398088212) (lf 2023639) (lf 2023639)))) (node (node (node (lf 172037) (lf 3522845) (lf 990888685111476246) (lf 172037)) (node (lf 88255274378863047984037892) (lf 1135006071070359604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325425) (lf 8855392013067104190508) (lf 4228325425) (lf 4228325425)) (node (lf 130307497435301) (lf 1540195) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3539277) (lf 990882088712699936) (lf 1171471)) (node (lf 12550791339) (lf 1035945568885194757) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 8855464075059188760628) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 846764700271378444) (lf 2056395) (lf 2056395))) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 12617826342) (lf 83418980732527781374738436)) (node (lf 62125695688749) (lf 1080962874132037660) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 8412679184486756958292) (lf 16174948553) (lf 16174948553)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 1302559) (lf 927828393717252126) (lf 1540190) (lf 1302559)) (node (lf 3825524759) (lf 7600869293167915466782) (lf 3825524759) (lf 3825524759)) (node (lf 9076770979996205891734) (lf 1022405086678351898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134155989614776) (lf 7010483405318030360596) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 598023) (lf 3391789) (lf 114359276273686) (lf 598023)) (node (lf 1368103) (lf 1080966174210916410) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 837765193303277614) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 16845946950) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581174406) (lf 3473751) (lf 972880884343177248) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 1135033558256893957) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 1144027567532654650) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980517101) (lf 990888684440387596) (lf 16980517101) (lf 16980517101))) (node (node (lf 7895918115861830975622) (lf 138547525812229) (lf 120958896963632) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 131948912148508) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48933972369477) (lf 1144052859119042660) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 990888684574605326) (lf 2023635) (lf 2023635))) (node (node (lf 52231030431771) (lf 783720902222528556) (lf 8560226106682844512324) (lf 52231030431771)) (node (lf 1531963) (lf 1134993975838081054) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1022418281220735008) (lf 14564384969) (lf 14564384969)) (node (lf 1139548160517701820) (lf 7674638249566820237332) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1646745) (lf 3359031) (lf 738675007592628250) (lf 1646745)) (node (lf 7046766631) (lf 131948912148485) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276495052932) (lf 8855364992568851546158) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 6493893502061884063756) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940559) (lf 3342687) (lf 127554087092256) (lf 14026940559)) (node (lf 34637904994343) (lf 86866519113756) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 954876376337989708) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 107761535320076) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780631) (lf 113258623778844) (lf 1044956071641022512) (lf 10805780631)) (node (lf 837768498751226002) (lf 1080981565829988380) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307415701) (lf 1130507969604599822) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072821) (lf 7969885230639977381902) (lf 2072821) (lf 2072821))) (node (node (lf 105014032031887) (lf 139649520541740) (lf 127556637229126) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 8855464062964560855070) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376054815) (lf 124805576376356) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 891794096388620308) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 7231844335302459260950) (lf 1204359)) (node (lf 87650737709102135901454371) (lf 837768495663366196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228341791) (lf 837764093791649836) (lf 4228341791) (lf 4228341791)) (node (lf 1859779) (lf 15235153968) (lf 1859779) (lf 1859779))) (node (node (lf 24740957921293) (lf 3227973) (lf 104463939911706) (lf 24740957921293)) (node (lf 3020251171) (lf 139651802259534) (lf 3020251171) (lf 3020251171)) (node (lf 5973286983) (lf 139650056945716) (lf 5973286983) (lf 5973286983)) (node (lf 13355938164704931299370) (lf 82472767504396) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14161207443) (lf 3506539) (lf 7674638259462424887334) (lf 14161207443)) (node (lf 131403519221903) (lf 95662612267036) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523155985) (lf 8855392031758801862734) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856721) (lf 7231799294908138962958) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86871821664394) (lf 17045880837) (lf 972886383780364358) (lf 86871821664394)) (node (lf 103915996881045) (lf 9297933719155262193694) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1022405086409916438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577798361) (lf 6493947549655459119124) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1220741) (lf 3211553) (lf 891816090379272214) (lf 1220741)) (node (lf 99517413499043) (lf 139650057429044) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441185969377509408) (lf 1144031964639707180) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003056068993060733092) (lf 1044959920871243838) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370651179753903570950) (lf 3178833) (lf 91270202834976) (lf 81605370651179753903570950)) (node (lf 1417261) (lf 139652339114070) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 1144052855897817140) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 720652912501719052) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 3449251) (lf 891803991993270310) (lf 810731505810817156)) (node (lf 7583703085) (lf 954865381221548060) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 990879888481452046) (lf 974899) (lf 974899))) (node (node (lf 52229017165851) (lf 1035914782559158277) (lf 114361960628286) (lf 52229017165851)) (node (lf 11437260579666500304918) (lf 837756397210255390) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 48934106603545) (lf 1022413882771505178) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 720657310548230164) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187975) (lf 3522861) (lf 10067099670) (lf 1187975)) (node (lf 127004935774371) (lf 139650460065850) (lf 127004935774371) (lf 127004935774371)) (node (lf 55530505150531) (lf 8412553062806469427246) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 124809066037336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3227993) (lf 990896382364074016) (lf 2214731791)) (node (lf 130304812916909) (lf 139653412872294) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386436) (lf 8486466146488078221370) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 101164465455116) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253401) (lf 94566925828124) (lf 990896383437815856) (lf 1253401)) (node (lf 1080961228892078224) (lf 963883575726948380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544182333624451366932) (lf 1022399588180606988) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 120958896685070) (lf 2056371) (lf 2056371))) (node (node (lf 52231030431759) (lf 94563100622853) (lf 13154107460) (lf 52231030431759)) (node (lf 1414162721943142426) (lf 8412643126002923978782) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564368537) (lf 137999447474208) (lf 14564368537) (lf 14564368537)) (node (lf 140204511772862) (lf 101165002326036) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1812045835) (lf 3522871) (lf 7231916395095520575514) (lf 1812045835)) (node (lf 3825606697) (lf 17046274053) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 1144030865262280750) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 639588119208902668) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879587985) (lf 3424613) (lf 990888686051000356) (lf 11879587985)) (node (lf 25841409253391) (lf 1035914782559158300) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 963886874261880908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 120955675066380) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393365) (lf 116553869918215) (lf 855787295641944120) (lf 12416393365)) (node (lf 64324987297813) (lf 1080989262411497500) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 16845488142) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 990906276760911886) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802187414) (lf 837765197128482862) (lf 14765654096) (lf 855771900802187414)) (node (lf 139100906021037) (lf 9298194927933650157598) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832836817) (lf 1022418281623388198) (lf 14832836817) (lf 14832836817)) (node (lf 3293449) (lf 120956211937300) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3162383) (lf 846761402407534614) (lf 155655)) (node (lf 18144022470673) (lf 963865986829303854) (lf 14496284760) (lf 18144022470673)) (node (lf 138551150198956) (lf 6862972516317008347180) (lf 138551150198956) (lf 138551150198956)) (node (lf 120960776274080) (lf 1022425978204897318) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 10403029131) (lf 3506491) (lf 990893083426488346) (lf 10403029131)) (node (lf 12416524455) (lf 963883579015348302) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 9298194936729743179822) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145129) (lf 7231790286609372577804) (lf 16175145129) (lf 16175145129))) (node (node (lf 1543675923) (lf 3408231) (lf 12617809956) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 837764092583575580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 1035945568885194828) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 5682263785514463297550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 125351036682245) (lf 120958627856440) (lf 1269787)) (node (lf 11363716797751741415444) (lf 1135039055815114780) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002018649834291348) (lf 855765299705135124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443416757) (lf 14765113358) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3326231) (lf 87970996813846) (lf 1597579)) (node (lf 12013854883) (lf 954862082686615559) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866527) (lf 927836086473424940) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1044959920468590648) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 972862188216320026) (lf 81000833945388945089052676)) (node (lf 3959775267) (lf 1080980466318344197) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 1144027567130001460) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 7674539165976971395084) (lf 1941675) (lf 1941675))) (node (node (lf 29139004465171) (lf 3441009) (lf 7231952430489609371686) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 1035923578652311580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 1144039663502917710) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367919587504) (lf 5903651735997144842254) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888236565) (lf 774706006252159006) (lf 13960183888) (lf 18143888236565)) (node (lf 9002857884217955877012) (lf 7600842271570151194654) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022421579084578838) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443449529) (lf 990876590349172756) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 319495) (lf 3178789) (lf 990896381692985366) (lf 319495)) (node (lf 125906229469349) (lf 954865384644313146) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 1144040760732860460) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1022431477776384068) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113811198713999) (lf 3342673) (lf 990888685782564896) (lf 113811198713999)) (node (lf 11068532859376786292772) (lf 1080989263820882020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 630859) (lf 1080966172667117626) (lf 630859) (lf 630859)) (node (lf 8389501029) (lf 7674593209172499939340) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 3416479) (lf 14765309990) (lf 1237015)) (node (lf 97318524526737) (lf 1135009369000722460) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 9298194958719975735382) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 7305658328797149446158) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165839) (lf 1134993975837704197) (lf 127556100358206) (lf 52229017165839)) (node (lf 466997) (lf 8855274911780210950174) (lf 466997) (lf 466997)) (node (lf 1549287205854838808) (lf 124809334964250) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 208915598835820) (lf 90169885884436) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1253509) (lf 3522863) (lf 7010483408616565243930) (lf 1253509)) (node (lf 1035920284480454790) (lf 116557158711372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 954858784151928878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 1859678) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 3440987) (lf 107762877497376) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 139654889250940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 1144039662160740410) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584210991) (lf 103363489021964) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 98964972404764) (lf 7674737344151785357360) (lf 2214797333)) (node (lf 483379) (lf 1026937269984591900) (lf 483379) (lf 483379)) (node (lf 119311307530437) (lf 15234859020) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 855762000834707470) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615247) (lf 1035922479140667397) (lf 8560226107782356140102) (lf 88521357615247)) (node (lf 103916399648923) (lf 7896161313535881281566) (lf 103916399648923) (lf 103916399648923)) (node (lf 190221820510234) (lf 1022418281489170468) (lf 190221820510234) (lf 190221820510234)) (node (lf 3260675) (lf 103364025892884) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 990876590483390486) (lf 548883)) (node (lf 2214830097) (lf 1135002771930857477) (lf 15570108510) (lf 2214830097)) (node (lf 516155) (lf 7895990184446622285868) (lf 516155) (lf 516155)) (node (lf 120960776274080) (lf 16845684774) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 11476787339) (lf 3408193) (lf 103364428546074) (lf 11476787339)) (node (lf 15637749925) (lf 1080977169192976462) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 1144052855495163950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 666609716973174796) (lf 893003) (lf 893003))) (node (node (lf 82814444134824463330082835) (lf 3539303) (lf 7674737337554715590692) (lf 82814444134824463330082835)) (node (lf 105015240155307) (lf 963864884028997660) (lf 105015240155307) (lf 105015240155307)) (node (lf 936862535504150670) (lf 1080989262411497548) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129454063665) (lf 81373390077966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959676955) (lf 126452763508764) (lf 936853188714823742) (lf 3959676955)) (node (lf 103915996995749) (lf 6862963501421172195358) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317923927) (lf 1022431474555158548) (lf 65427317923927) (lf 65427317923927)) (node (lf 974935) (lf 5903633724897170210836) (lf 974935) (lf 974935)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 846773497035620374) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 1080962874132037637) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044446) (lf 8412643133699505373228) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076771388835266596) (lf 15235514556) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 79174300680324) (lf 3440973) (lf 10335535130) (lf 79174300680324)) (node (lf 12550774955) (lf 139652204896340) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 1144030865664933940) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 84671790792716) (lf 1958059) (lf 1958059))) (node (node (lf 46732801155093) (lf 3359091) (lf 855787294433984550) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 98961147199516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 9298239990318203011150) (lf 16174948559) (lf 16174948559)) (node (lf 1085497268139327664) (lf 990876589946519566) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1279039888305635348) (lf 810734803271188510) (lf 14765490270) (lf 1279039888305635348)) (node (lf 4228325415) (lf 9297942726354516951070) (lf 4228325415) (lf 4228325415)) (node (lf 1108004270019068102) (lf 124804636852246) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 135256306548920) (lf 6493974571253223391252) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1368199) (lf 3162407) (lf 107762206408726) (lf 1368199)) (node (lf 8412526037914533249156) (lf 1035930177802911802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 6862999539014284247086) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 1022431477910601798) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6420178585566483398790) (lf 3490133) (lf 101165807632416) (lf 6420178585566483398790)) (node (lf 97318390292645) (lf 139653278638180) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 8486430117691059191866) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 7231916387398939181068) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171548823) (lf 3539325) (lf 8560118009296671146032) (lf 118208171548823)) (node (lf 132503030833321) (lf 117653516156956) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 1144052858179518550) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 7010555459613533536270) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915351) (lf 139648581034014) (lf 8560181070686570725444) (lf 52228882915351)) (node (lf 12416622761) (lf 954849988058906654) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 1022407286104293408) (lf 14564384969) (lf 14564384969)) (node (lf 1139548161054703836) (lf 846773496901402644) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384593) (lf 3473717) (lf 990879889286758426) (lf 1384593)) (node (lf 2751782949) (lf 125351037075461) (lf 2751782949) (lf 2751782949)) (node (lf 954873085387358340) (lf 7822347324439237607470) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789404901) (lf 16846225512) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731956877) (lf 3162463) (lf 120957017243680) (lf 9731956877)) (node (lf 1433647) (lf 783713199668314140) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9298239979323086733370) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 855760901323079692) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 5100503045) (lf 114361021104176) (lf 5972959257)) (node (lf 12148170899) (lf 139652204494876) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1022418280012775438) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 990899679691046926) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282383) (lf 1135001672419213317) (lf 120959567380550) (lf 105014166282383)) (node (lf 9224227824150620029098) (lf 8855401012569777553438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353237) (lf 1022424878559035428) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 6789122477532624715798) (lf 1335429)) (node (lf 88521290481808) (lf 139649654046727) (lf 88521290481808) (lf 88521290481808)) (node (lf 516127) (lf 1144009974406823980) (lf 516127) (lf 516127)) (node (lf 811043) (lf 936845486160740400) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7674701303260138422298) (lf 7453250302387237781643)) (node (lf 8560118009301034123428) (lf 139651801792517) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 954862082686812212) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 6493929530858903093260) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3391851) (lf 11006623780) (lf 14161191059)) (node (lf 131403519221927) (lf 139649519812636) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071970524325265550) (lf 139654889177164) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510795824) (lf 6493929531958414721038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 102815008776339) (lf 131950455947292) (lf 120959433932868) (lf 102815008776339)) (node (lf 101716973625493) (lf 7895981169550786134046) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470487) (lf 16845537300) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 990874391325884436) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 3408159) (lf 96767089967126) (lf 303109)) (node (lf 88255274414891845003001860) (lf 139650056749061) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228325409) (lf 1144030865128063020) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229124) (lf 1859772) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 43433863553039) (lf 3440975) (lf 6494001599448057430048) (lf 43433863553039)) (node (lf 11745452171) (lf 1080981567373705302) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 1144039661758087220) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 7010483400919983849484) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 3506547) (lf 7231979452087373643814) (lf 83418980840614172431630340)) (node (lf 3288719401) (lf 139650056749084) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 8855401042256591503444) (lf 16174948497) (lf 16174948497)) (node (lf 958515) (lf 7010483402019495477262) (lf 958515) (lf 958515))) (node (node (lf 18144022454295) (lf 954849991481524254) (lf 15570796648) (lf 18144022454295)) (node (lf 3422871575) (lf 8855247890182446678046) (lf 3422871575) (lf 3422871575)) (node (lf 1108004270018969750) (lf 1130491477735243802) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 7674566191972782178324) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598041) (lf 3440941) (lf 118757322850326) (lf 598041)) (node (lf 56628003282983) (lf 1135009369000722437) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161633475) (lf 7600896323561772761134) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 124808529166416) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842271574514024582) (lf 3490135) (lf 120958896832544) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 1135033558861054054) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 8486457139288823463994) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 792710506539778060) (lf 16175177901) (lf 16175177901))) (node (node (lf 963853893275631750) (lf 86870344319004) (lf 103365904941104) (lf 963853893275631750)) (node (lf 8855234388183685070992) (lf 138546787221532) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 1144046262183395430) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 96766553096206) (lf 2023603) (lf 2023603))) (node (node (lf 34636696838159) (lf 810742499852582956) (lf 114362363281476) (lf 34636696838159)) (node (lf 1414164371814629418) (lf 139648580550686) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14564384921) (lf 124807187529760) (lf 14564384921) (lf 14564384921)) (node (lf 9335178535360133824700) (lf 990888684977258516) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646761) (lf 3408183) (lf 91269800181786) (lf 1646761)) (node (lf 3288670245) (lf 131950321729612) (lf 3288670245) (lf 3288670245)) (node (lf 1026937276696404100) (lf 9298086850338686091310) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257865) (lf 7010402336126691033100) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715085) (lf 3514795) (lf 6789149506826970382372) (lf 10805715085)) (node (lf 26941189316623) (lf 927828389891653660) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 963883575726948428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 108861046964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393367) (lf 113254932381703) (lf 14765391920) (lf 12416393367)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 936826794463068174) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007269) (lf 990900779202691086) (lf 2007269) (lf 2007269))) (node (node (lf 105014031999119) (lf 139649519812615) (lf 972891875030270032) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 9298185920734395400222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6375989279) (lf 15235055652) (lf 6375989279) (lf 6375989279)) (node (lf 3211529) (lf 936830092662407188) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 7305631311597431685142) (lf 1335431)) (node (lf 11208532131) (lf 98961147199493) (lf 11208532131) (lf 11208532131)) (node (lf 34638576082975) (lf 8412553061706957799468) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 16845766704) (lf 1859747) (lf 1859747))) (node (node (lf 42333143965709) (lf 3260741) (lf 7305793443383040573466) (lf 42333143965709)) (node (lf 3959791659) (lf 963886877416013908) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 7822347327737772490804) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 5903651734897633214476) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 3539307) (lf 990888686185218086) (lf 12013756563)) (node (lf 105015105904783) (lf 927837185984806940) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434569) (lf 1144030867409764430) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856689) (lf 7305586271203111387150) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102265185853586) (lf 17046741020) (lf 120959568150598) (lf 102265185853586)) (node (lf 6936804533563976614036) (lf 1144008873955655710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1022408384944848918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798329) (lf 846761402273316884) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1351813) (lf 3244321) (lf 972880883672088598) (lf 1351813)) (node (lf 125905692565667) (lf 102259682131973) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926021652528) (lf 8486529189186280128556) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074083391570215076) (lf 12751495230) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590043142) (lf 3211601) (lf 846773497706709024) (lf 81605370723245044590043142)) (node (lf 26941055131661) (lf 139652338728967) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 927843783054819386) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 87970325725196) (lf 7584194661) (lf 7584194661))) (node (node (lf 954846693886673028) (lf 3187075) (lf 108862791794726) (lf 954846693886673028)) (node (lf 7583703081) (lf 963872580610506780) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 1144040763417215060) (lf 696403) (lf 696403)) (node (lf 811091) (lf 720654012013346830) (lf 811091) (lf 811091))) (node (node (lf 18144022421519) (lf 1035914784640122910) (lf 972881979425620030) (lf 18144022421519)) (node (lf 11437512784544570687526) (lf 7600896314765679738910) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1549287205854937160) (lf 1022418280818081818) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 208915598835820) (lf 87970862596116) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1253511) (lf 3359023) (lf 127553416003606) (lf 1253511)) (node (lf 127005338443943) (lf 139650459451399) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042021443) (lf 8486340039101441851438) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 15235481688) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3277145) (lf 855771896439357472) (lf 3288473615)) (node (lf 103915460010125) (lf 1135039055815114757) (lf 103915460010125) (lf 103915460010125)) (node (lf 12248998395249496195084) (lf 8855401027962940342330) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1135039063399366828) (lf 855787292689154060) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1677910037) (lf 94567060045852) (lf 104465416306736) (lf 1677910037)) (node (lf 1466419) (lf 1026933971449659420) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1022405085738827788) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 103363623239694) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550798358) (lf 927836086473162757) (lf 127556503011396) (lf 86441664369572614550798358)) (node (lf 11584834533905444192282) (lf 8486430102297896402974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1777865) (lf 1044959918857977888) (lf 1777865) (lf 1777865)) (node (lf 140204511707326) (lf 855787293226024980) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 2885787659) (lf 3359035) (lf 7969786158045244817434) (lf 2885787659)) (node (lf 7046832169) (lf 17046741068) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 8855401021365870575662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388457) (lf 78074720927756) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027071633) (lf 3457381) (lf 96768029491236) (lf 14027071633)) (node (lf 34637770743823) (lf 1080950779503951900) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300615) (lf 1080980466318344268) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 14765096972) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877013) (lf 116557292929052) (lf 972880885953790008) (lf 14563877013)) (node (lf 11363716797751741530148) (lf 139653278367772) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9003002018649834406084) (lf 1022401787740766228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 114358739402766) (lf 16980549845) (lf 16980549845))) (node (node (lf 855771900802187406) (lf 837765197262700590) (lf 13959413840) (lf 855771900802187406)) (node (lf 139100905971885) (lf 1144040759793336350) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832836769) (lf 124807187578918) (lf 14832836769) (lf 14832836769)) (node (lf 3326217) (lf 14765162516) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548871) (lf 3211535) (lf 7010456384819777716246) (lf 548871)) (node (lf 2214846493) (lf 1026916381478387758) (lf 127558113624158) (lf 2214846493)) (node (lf 1135011022429913260) (lf 783720898263105580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14765719712) (lf 936839988602601510) (lf 14765719712) (lf 14765719712))) (node (node (lf 11476770955) (lf 3522875) (lf 101165404979226) (lf 11476770955)) (node (lf 15637749927) (lf 1026933973664432206) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 1144040760867078190) (lf 127007486173379) (lf 127007486173379)) (node (lf 8855486620552901755048) (lf 7674512144379207122956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812111379) (lf 3424615) (lf 7674701308757696561188) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 94563100622876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 1080981565829988428) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 5903624714399380570126) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 32437673631771) (lf 125353251864604) (lf 14765457464) (lf 32437673631771)) (node (lf 103916265447603) (lf 139654083772444) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022421578950361108) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9530228750) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3162395) (lf 90170020102166) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1026919680013271092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551768223) (lf 963864884029259820) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280644) (lf 15235219512) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 118757591285786) (lf 81000834017446539126980612)) (node (lf 3959775243) (lf 1080980467727859796) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 7896161325630509187124) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 7969687071156861091852) (lf 1958115) (lf 1958115))) (node (node (lf 46731190509587) (lf 3457393) (lf 990893084231794726) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 1080959575597105180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 8855473096552094679118) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 6493947546356924235790) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888236557) (lf 774706006386376734) (lf 120960776110168) (lf 18143888236557)) (node (lf 9002857885867424645268) (lf 7822203200455068467230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1130507970141470742) (lf 135804250415255) (lf 135804250415255)) (node (lf 15638143161) (lf 693635712783958036) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 581639) (lf 3195173) (lf 855766398881218582) (lf 581639)) (node (lf 125906229502117) (lf 963872583899070522) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 9298239971626505338924) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 124807723860036) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96217938911371) (lf 3375445) (lf 792721501656055840) (lf 96217938911371)) (node (lf 11068532859376786292748) (lf 1135032458745249797) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 647243) (lf 1135009369000869946) (lf 647243) (lf 647243)) (node (lf 7315693645) (lf 6789194529629104635916) (lf 7315693645) (lf 7315693645))) (node (node (lf 5838725143) (lf 3441021) (lf 11140841510) (lf 5838725143)) (node (lf 132503030849709) (lf 139650459451420) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 1144040763551432790) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 7674593210272011567118) (lf 2056437) (lf 2056437))) (node (node (lf 52231030448159) (lf 1134993976442454046) (lf 7674737355146901635140) (lf 52231030448159)) (node (lf 3825639465) (lf 9297996769550045495326) (lf 3825639465) (lf 3825639465)) (node (lf 1549287205720621080) (lf 137999044821018) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 208915598835820) (lf 6494001592850987663380) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1384581) (lf 3309873) (lf 7231844337501482516506) (lf 1384581)) (node (lf 1035923583082487942) (lf 117653516156933) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115941660810297348) (lf 963865983540887598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 2056286) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 3473755) (lf 7674737335355692335136) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 139654889177095) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 8855473085556978401338) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 12617613324) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 98965106622492) (lf 891809489551409200) (lf 3825410069)) (node (lf 3959840787) (lf 1035944469373550620) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 16845471756) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 104463134605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282395) (lf 1035922481221517356) (lf 114362497499206) (lf 105014166282395)) (node (lf 103916399583387) (lf 8855392005370522796062) (lf 103916399583387) (lf 103916399583387)) (node (lf 190221820444698) (lf 124807187562532) (lf 190221820444698) (lf 190221820444698)) (node (lf 3293443) (lf 12617678868) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 693636812295585814) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 1135002772535476270) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4228341807) (lf 8412499018511429255212) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3440961) (lf 12617728026) (lf 13624270987)) (node (lf 12416589993) (lf 1135020364117164037) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 8486340042399976734772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 81373255860236) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 3211625) (lf 108862657576996) (lf 10134659219)) (node (lf 97318524510351) (lf 1035922479140667420) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 139653278367820) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 5682272792713718054926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959644179) (lf 126450682527751) (lf 972881985733853246) (lf 3959644179)) (node (lf 103915996995733) (lf 774706002426953758) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775720983) (lf 1022435872601735188) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 6789077440436839301140) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1089541) (lf 3473693) (lf 7231916392896497319958) (lf 1089541)) (node (lf 55528894341157) (lf 1080962875541815348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196232862) (lf 8855364991469339918380) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132933) (lf 16846127292) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 94567463469188) (lf 3457357) (lf 127553684439066) (lf 94567463469188)) (node (lf 11611234443) (lf 139652204494855) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 8855401024664405458996) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 6125039685380314759180) (lf 1859787) (lf 1859787))) (node (node (lf 46732801187861) (lf 3391859) (lf 972880884745830438) (lf 46732801187861)) (node (lf 1450033) (lf 954862082686615580) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1144046260572782670) (lf 14027448465) (lf 14027448465)) (node (lf 974965) (lf 693632414249074702) (lf 974965) (lf 974965))) (node (node (lf 1279039888305635340) (lf 837756401169678366) (lf 1802428) (lf 1279039888305635340)) (node (lf 4228325399) (lf 1144009973467299870) (lf 4228325399) (lf 4228325399)) (node (lf 972895731106496662) (lf 137998776385558) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1108019664322756792) (lf 6789122476433113088020) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1630343) (lf 3309863) (lf 7674737329858134196246) (lf 1630343)) (node (lf 8412526040113556504708) (lf 1080966172666970117) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 810743595539005486) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 124807858077766) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600770206283894702214) (lf 3359063) (lf 855787294031331360) (lf 7600770206283894702214)) (node (lf 103915728511147) (lf 139653278654564) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 8855364999165921312826) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 7305703363693911605260) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171532435) (lf 3383707) (lf 101166881374256) (lf 118208171532435)) (node (lf 132503030833297) (lf 125351037075484) (lf 132503030833297) (lf 132503030833297)) (node (lf 963886882651390098) (lf 1144040764490956900) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056439) (lf 7305703364793423233038) (lf 2056439) (lf 2056439))) (node (node (lf 34636696870927) (lf 783720902088310828) (lf 108864805060676) (lf 34636696870927)) (node (lf 12416622745) (lf 963857187447865374) (lf 12416622745) (lf 12416622745)) (node (lf 1777879) (lf 1022408385615937568) (lf 1777879) (lf 1777879)) (node (lf 1139548161054703804) (lf 7010555462912068419604) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646737) (lf 3506485) (lf 720660609083113498) (lf 1646737)) (node (lf 3288670247) (lf 125353251864652) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 7896134300734210031662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257893) (lf 5682236762817187397644) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715087) (lf 3277151) (lf 14765260832) (lf 10805715087)) (node (lf 26941189349415) (lf 810734797835190300) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271347279) (lf 1144046259230605370) (lf 61029271347279) (lf 61029271347279)) (node (lf 17114734831) (lf 104463000387596) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 9060319260) (lf 118759067680816) (lf 5973155865)) (node (lf 12550824099) (lf 1026938369496236060) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 124807187382286) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564533) (lf 882783598598979598) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 1135001673023848492) (lf 14765572166) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 9298122870339612098590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244372) (lf 1130512369127571492) (lf 16913244372) (lf 16913244372)) (node (lf 3547567) (lf 990899680093700116) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 846764700942467094) (lf 1597573)) (node (lf 2617548835) (lf 139649654775854) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 810742496027377708) (lf 4228243487) (lf 4228243487)) (node (lf 1876195) (lf 1044959919931719728) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3490115) (lf 7969849208440028119066) (lf 1155085)) (node (lf 1400875) (lf 139651802243150) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 963869282075770932) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 7010438364923710062604) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 3441003) (lf 6789194543922755797030) (lf 10403111059)) (node (lf 105015240155279) (lf 810743593928343580) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 7896161339924160348238) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 846759202847375374) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102815008776331) (lf 138547391594524) (lf 107764756758596) (lf 102815008776331)) (node (lf 134702591025317) (lf 8412490003615593103390) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 1022401787874983958) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 82473304375316) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 3522847) (lf 101165136543766) (lf 565253)) (node (lf 88255274414894044227608580) (lf 139650057412660) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228259873) (lf 8412679162496524402732) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229092) (lf 2056380) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 43433863667727) (lf 3457359) (lf 6789149504627947126816) (lf 43433863667727)) (node (lf 12550758563) (lf 1135024762163740677) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 1144040761269731380) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 7674566187574735667212) (lf 1663147) (lf 1663147))) (node (node (lf 117110136283283) (lf 3539315) (lf 990896382766727206) (lf 117110136283283)) (node (lf 3288719377) (lf 102259682131996) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823360086160) (lf 1144031967324061780) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974947) (lf 7231844330904412749838) (lf 974947) (lf 974947))) (node (node (lf 18144022454287) (lf 963857190736281630) (lf 882809986878046270) (lf 18144022454287)) (node (lf 4228177943) (lf 9297969747952281223198) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 120956346155030) (lf 79791760605869320014184452)) (node (lf 6912598055) (lf 1135009369605242938) (lf 6912598055) (lf 6912598055)) (node (lf 8338874188302428700867) (lf 7822257252446690033710) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 15235416144) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3178841) (lf 103364831199264) (lf 1187857)) (node (lf 130304007577765) (lf 139653412601861) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 8855392020763685584954) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 96766418878476) (lf 16980484325) (lf 16980484325))) (node (node (lf 963857191877664902) (lf 86870478536732) (lf 12617908272) (lf 963857191877664902)) (node (lf 1080961229026328720) (lf 17046274076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 1144052859253260390) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7674674275065304383502) (lf 2056419) (lf 2056419))) (node (node (lf 52228882882575) (lf 837764092583575557) (lf 120959433162820) (lf 52228882882575)) (node (lf 1414164371814629402) (lf 7822347315643144585246) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777877) (lf 1022421579755667488) (lf 1777877) (lf 1777877)) (node (lf 140204511772910) (lf 792714904586289172) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 7379454317793767374980) (lf 3424567) (lf 6789194537325686030362) (lf 7379454317793767374980)) (node (lf 3825541157) (lf 138546787221509) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 1144027566727348270) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 7305550241306580729868) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 3375461) (lf 7010510435711887654948) (lf 11879456909)) (node (lf 61026184060967) (lf 963857187447488540) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364581849158054887438) (lf 1080977167783411788) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911055) (lf 114358605185036) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877015) (lf 113258757996572) (lf 11811930160) (lf 14563877015)) (node (lf 29140480991253) (lf 139652338728988) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 124804099981326) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007253) (lf 891790797853736974) (lf 2007253) (lf 2007253))) (node (node (lf 7010483411371519295630) (lf 139649520558124) (lf 118761215164496) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 1144039660281692190) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232641437727) (lf 16845668388) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227913) (lf 114359142055956) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3211543) (lf 7969714098252183502870) (lf 1597575)) (node (lf 11476967587) (lf 98964972601396) (lf 11476967587) (lf 11476967587)) (node (lf 4228243487) (lf 8486340038001930223660) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 124807187726392) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3342661) (lf 882790195668746266) (lf 42334217707533)) (node (lf 3154468899) (lf 1026937269984591879) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 7896134304032744914996) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 6493947545257412608012) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 3285391) (lf 792724800190939174) (lf 14161240211)) (node (lf 105015105872015) (lf 954858784151683100) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 8412679181188222074958) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 990874390923231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102265185853578) (lf 17045880839) (lf 108864268386374) (lf 102265185853578)) (node (lf 9002857885867424759972) (lf 6641611579735509680158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1022413882503069718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577667257) (lf 7010456383720266088468) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1613957) (lf 3277089) (lf 120958896750614) (lf 1613957)) (node (lf 125906229436579) (lf 102263641702458) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926021652512) (lf 8855464070661142249516) (lf 175926021652512) (lf 175926021652512)) (node (lf 1892455) (lf 15235268670) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3244369) (lf 7010555469509138186272) (lf 96216999387275)) (node (lf 24741897609229) (lf 139652339130454) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 954865381221695546) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389533805) (lf 7674584201973245181964) (lf 8389533805) (lf 8389533805))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 936839988267057190) (lf 7822230218758660702340)) (node (lf 7583703057) (lf 1026922976333217820) (lf 7583703057) (lf 7583703057)) (node (lf 712787) (lf 1144046260975435860) (lf 712787) (lf 712787)) (node (lf 811059) (lf 87970459942926) (lf 811059) (lf 811059))) (node (node (lf 34636831121431) (lf 1035914784774340638) (lf 120959030509630) (lf 34636831121431)) (node (lf 11437512784544570687510) (lf 7896044219945569435678) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 12691760790363645214744) (lf 124807187480602) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208915598835820) (lf 846766899831537684) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1384583) (lf 3408175) (lf 6125039693076896153626) (lf 1384583)) (node (lf 127005338427555) (lf 139650460082234) (lf 127005338427555) (lf 127005338427555)) (node (lf 55530505183301) (lf 8855274920576303972398) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 16846094424) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3342681) (lf 104464342564896) (lf 5435957263)) (node (lf 130304812884133) (lf 1135039056419192944) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 9298122885732774887482) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 882808890453426188) (lf 1957999) (lf 1957999))) (node (node (lf 2214797335) (lf 95666437472284) (lf 7674728336952530599984) (lf 2214797335)) (node (lf 434227) (lf 1080977167783411740) (lf 434227) (lf 434227)) (node (lf 102762974708232082422267924) (lf 1022407284762116108) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 12617629710) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572614550798350) (lf 927836090164428844) (lf 7969930297422576746566) (lf 86441664369572614550798350)) (node (lf 105016045559987) (lf 8855364983772758523934) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777817) (lf 10738229280) (lf 1777817) (lf 1777817)) (node (lf 1148555360443678910) (lf 882808890990297108) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1812062219) (lf 3391803) (lf 990888685379911706) (lf 1812062219)) (node (lf 7046897705) (lf 17046274055) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 9298122879135705120814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 6493920523659648335884) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202705) (lf 3506533) (lf 7305739405685070168100) (lf 14027202705)) (node (lf 34637770711055) (lf 1134993975837704220) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1135023662652096588) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 9396011020) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416458905) (lf 117653515763717) (lf 12617973816) (lf 12416458905)) (node (lf 11363716797751741530132) (lf 1080990361923141660) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8117540287063797563540) (lf 1022405086275698708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549813) (lf 972855591146553358) (lf 16980549813) (lf 16980549813))) (node (node (lf 855771900802154638) (lf 95662612267013) (lf 127557308317776) (lf 855771900802154638)) (node (lf 103916332548268) (lf 9298239963929923944478) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832771233) (lf 1022421580158320678) (lf 14832771233) (lf 14832771233)) (node (lf 3195149) (lf 9932881940) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p34471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10aa700c2570f6e1ee42158e00a683015c119925da4c61fd2700c2671c01243e43f8874846f08dc3388683267e1ee448793411c3a1c84423934d08020d1c1698df704da4974706534d879e0e446fb826d1c1a4a041a5925ca68309bc13a8e0d1bee0e441d3490f846e1e9c341933f0d52243c39493411bc617fc73153419cbe4d342a887b9268236542ab8e4b08eb00fc23a534d9c3a039c72f816d0f6e1ee49a08d391b2a00cc3ac87470b0600fc72f846f0896394c023849b26954d061c98402921f1ee49a0933f046e1c8442387a71cbe39643418d67269a243a9a8d3510fed4d4e46d9351927222fa9a6c0e50062129423a846f0aa2112c72980471cc615dc6ca81692697015c3fc891f11ba171a487cd671cb21edc72584d71a1d211e72c803f0072392c6b384d714dd08de3a786a90e8e1c0c39287230f520a3c07f84b9030639b49a582bb05b20b4c6b38df7006209e49a6866b121e24fc4238237269f0dd41e8534d893a128c7298e4b009e00fc03b534b8f7210129a4c04906594d1e020803100f2036405c8235268b2024424c93910914d0e5668acf00ed4cfe3ab86a90f721d1c33c933f0e4a18dc1698400833f060c03b419d833e00840ce534185b2101299fc7570e9e1de433c87ab072218da99ec34726771bcc194458587b2221c2f5457f8afe1d2c2c2533988a6112c2be53378d9a1f0a974c7b70dfa4ba2443c887112a23aa99ac7b70f2a1bd43ec531d8f1a4c72957c7b5255d234649d88d0917323d445c533383060a3c07f8076a663062c92a532f912a221a996c879265724a44845329a31a250295ac40d2569494e208818d264e0f5c34c9252a64f104490a532588f63942991c7b90f9e1d341f652bd8c224af2990c0f1019d4c7e1978440a63b051c1e0531b88f6190a98cc65f0e214c5e050846109c54c564a7888aa62712dc03b52398cba1c8a3e9c7b90fa21f4c3a69238904f24f4413529da53a015a980c5c926011fc63f88850a6231bcc394491992321a6a987c6ef0fad4c363798324a6171e5c3eb494388f647c23f4c7e912854c2628c8714a60f1a343e1530585661ae2981c0cb0a214c062a285b0a5ff1ee415984230dfa0fb43aa87dea5fb253c47052338f7248ca97dc6ef0fb94be64a1894511194bde08b8158a5eb1df42c052f38a8e152401652f18f7210943ef52a3a54621722dac0c306a10d5e148835086a70d5c03683528b5f16d43a985aea5df1bc435c52ed899e133401646478c22191a975c6cb0f8f1da43e352e988461f62973c287050218da972c6190c3a098a489c7f112261a6a48ac69b060624544a2885ea5c71a6c4a0894f12254b8645888f510b123a630b874d2436498414386368fdb1fb447448e3928a238a96fc02903354b761fd86db05c54b6e19d8710a5b3197c32252d78c36187401652d5929222be49488aea5a71b0c28c84c325a3028427052cf8e224b364a1894512454b2e42e894f12414b2630b877b0dae18da963d0df1ddf3fac0d58eee90cb032c159842106511fbe3f78864a58b191443092c39276241a960c2a106054afe14c83330605487690e869aa57b11ec32352bb921224a446952b98d36239c4948918a56f1ccc3e052b586ca0f52959c2a106ca0f72958c53b0b354abe2f6877d0f994ab62f192ab89c24aa6470894f11514a9e29f84c70bd54a9647092a3929e2502431c92910c54a8613086f904c94a7e02682610df2498294ec91f0ff1192e225848c862b0134325831504c50e9e01e8281043a09321cec39d0e9a0e9a055c03905b202aa94dc815253324fc41d5297822a044c3b1529586d20fb2949c03b0eee1de40a15291895a140429b528f8eaa1d842d6528d807605ec03b528b8c9e12c493c52898c32194435c5287843a092a942c7790741439e30b861b08dd438e141828105c543868708499092e438a870d0e7093e4382941c7b9055a1ae293cc04d24f14a06026828500ed49fe088813aa4fb10a437e842ca4f704440bd813aa4f30994015848ea4ef05fc10a5275809e12c403b50f3a1e61c34875527385b20d6a938c7b9085949be3bc83a4a4db0e441e8526b82220e5409d526987c60662933c0f50429499601c80aaa4c724fc423525f809a497a930c281009a0874132525f84ca005403b525d809a0a0c13348a1927a228292dc7f112821f1292cc87d110a1fc43f6894111d217942f3873324af1a343e2525587b6494e3a085e8a4a303dc056524f845e1faa926c7b50dae1dec3e7524b897601da923d2470f8a2504924c7f110fa24b41ea86970e85491e345868f0e860f54922c93112762202921c5d70c0d490608781408fd711843b680a10c1e18b447d87eb247f21544569227a44e1a64271491b91621a6c3f6891aa47b1bfc28a518d929e21f28c5d18b1dba135c8c652278d9e489a911c60f0ede1b24911523b878a10fa91cc6a507d948de1b483a4a46b185c31a523387de0fc43a686a50fa948c614e83d89f7f08bc0978fbe91271fbc449522f896a1ea2916c18d07b907760a381dca4571dac914c6cd0f7d48861eb8735244121fe4a2887ea44f0284164522586c20f52911c22f0c5948861ec868f0f7d487e402893d117548764a28914a4370dbc13252198a7a178a90bc44b09561dd43bb8470a42b06341ec52138efa1f52908c0a1035d483e035807106b5) (ReplayFast.packedGroup 6 0xda412b83a507ee0d444f9899d06623b047e381ab21694e46378852d0a254e3e02c8067002a09849c3803f080208dc6e58e0d80ca0dd403383d100b200541308a13159a243656c841306be0f1430786e90f16095c70683bd0cba21ec322889512194e3615092b4a717095c99f5225854248929c4c207007600e49c253878ce21e446f442cf859e1ae29c2cfbd1d7a06a483853838de214b439453718ce23ace3768724916f24a445b4ea19d423acc0d490629d4306940d58ea09b1f496c43e4931929a224c21e45558aae4dc22a9c76d0d92183c9ba836510fa22044a7893b11ee24c431387430aaa154c6c7537b845e4dea9b4c22f26d14e060328063084208529bfd32d267d4df63c7842ca6f71b24307876f06be0f14314937986fa23f647e892910d94dde47e835f078a24a4436837ca6eb0a7495a536b807200f41a382a905c94da63b7860f0d920cc414c8629058a4d4647d893b10a94cfe1af83c507794b163568728a4bb0c14922c8631105449692287429ccf1ba43c58257258a0c1a72fce490c4a39aa72cd36b00ad394e187831707e91f6637787d89c9700e401e87250d5a0b92706c03d007e43d48948625224937a637686569bc708dc5728dcb8f1e4c3a6d7d18d1115241e378852d0e45211e3c985cf0f51100630b84008e8f241c49d88b488031dd433c8634846f08dc20088470f6e29f43a38ae49b2b172c2d64747807600fc32e87b70eb21d1c46d87f91559359e49488fc91b71d9c36288418c1e11846e547f98bae160a3fbc7b70f720c5c217475b92721fdc02b474f918a083c44488408d6714949a880568803359c3a3874f267e211c34286a90ff21ca411b8de90d664dcc338865d0eb61c0c6f188db0f4e365403b817d1c1a1aa43948401068e36ba714c05724ba08c2706c7670d8a183c1d182290f7a18a26d8c8fb1276251a6d7ce290f6e1ee421584351c8136561a787b9080a38da46dce590e8e1d3c9b98de301d21eb472f84a502da149445f893911b6171c2e285510b0e36bc24780290896392c2ab8d9502f604f26d7ce530b16399a6b3c7470e9e4cfc42386850d521fe439486b326e619c438184e71cb2378c07493750f5a397c252816d1ace12447068e5301e2011c2758077251a05d46ca8db11b5e4da26b3ce591cbe129427387590e9e161c2e288db127222fc2938d671c1a16cc078925182ea01da6b3c48d0c96009472584d724a2359a9bace5926ea175403b80f11af613c4733537589ce124470680f11cd90c461888262a6e74d3450287aca6d304142c885c502924d9e46b881d927a20726d7c7b70f7206cc2168daf037e38e2736c5df00ed37de99588e6940b05fc73646b38d521acc024804f0a1e4d9c3d38a051c1a37da497c945125e1d0a706ce591ca613b46bd4df78eb2012c027874f0b662a1472f85911ca528160258db08ff308dc6f488470d0a197499f872126d214d43fc8a050e9e1d1c3d687670d8a183c3ac928d0b0611646e5c6270f7b23ec49d89470f791fe63a7874726d21eb439086710d0a187c70e8e5f140a01dc946815b079e05fc0ba8d951bc636c401980e7008638346e58265074e00ac6fb847104ea392c250855700ae1fe448f88dd26dd372e0218e1d01ce1edc35a86a90f720c9c192842d036607cc6e58e67034a163c9ab935b841e4d6c4104e0d8f6e1ee421584371c81281672f8e1d0eb21d3c35a86a900960124026804f1b6235ec70683271ca616cc17a859114094dc69b7813311b2205649f8814a6df12842e3536d80ae028c9b5d3550fe94da639087a726d603f471493691c39203643388f110194dae3d387210d0a38a470e936700ee06049b4c4391bc54d9e026804b1c5236c41d98e0ca6af04140a44de9908e1a1499f87b70e9e1aa43a38de90e524d5c3d68ae926c949c63db9270a53305dc0a847ffa5321ffa9b2c5df26c714d403b5357a6ae1edc3dc840d19e121de49d8876a6af211c342933f26ae4d949b183cf08031ee42008e36a6cb1aa46f485350e514d5e42387a70d5237a439486710d0a4cfc35a935726c603e4173926d05c94d8e3db8ae900ed4d863b79359927624c43a153578d6a1ee402e83cf02ea4d5c9ac8265043a100c171535f9272236a9aec839100b24f4402535b927220f29acc7b70eb21d3c35a86a90f720c9c192842d019616c473387b71a6217c46a653578f6e1ee49ac4de9908e08dc99f93571bd14d662158e409bd31a14338874f0e8e37a43d64e01a656220a6f4cde90f6e1ee46788c8d081e355c5748e009bd31edc57487b90c3e0d2c1a3807718960f3c2008251197608bc6f45357a67e211c34287b715d21c8435986a90bbe173c03b8d4d01e2144473385f11a6122f645e9355927e1ffa9a6c1811cdb03ec03b4847846e4cfc35487250e46211c01e803f1cda37dc3128e4a908f03fc3a3874f0f560a3c423807725021aa43ab874f0cae013c3db8adb1cda38343208e52a67f1d3c35487470d061c8c25c87a8951303f403b4237846e38da423c74f0e8e1ea40c187aa846f1d3c3a382370f5a4d3442381811bc5211e9a687470e9e08dc3d586830d0a1eb499f8de30c021acc35487291cb2211c07d807724ea0124729850f1af613b4544534d8e9e1d1c11b87ad0bbe1d1c3a782370f564cfc3db87b91c521a0c3429343087210d470e8e410696)) (q (ReplayFast.packedGroup 6 0x3e3f2800e8fcf1f9c00747e38fc6003a9dfc4610d8e1db4271809705d208a431652d98dc2184496c46298c1e18a2315c60f0c5518b6307862ca49f1b3c92753ab809e4eaa9cbc6d5272d4a660259298a64301249904de98c3237a211bc7b5046d4cf6154933ca5f71edc97d530f8f6e4c3a985c7b726150c561418314a53f0a0494f52a1809a4a82055c0f70155484e3da9212a5cf185c973464b809e192a96ec2ad25b9219637f8864a5ef012c97b52958f724a52943c281250d49ee01d927aa5170a1c945527f807649fa130c04d04c1098e026826284cb01341324269809a09a2247c04f091d124e0278492891b013c246448b809e122a248c04f09211f6e3db87da8fbb1edc3ee47d78f6e1f5a3efc7b70fbd099e0268266849700f4125521b809a486a1fac7b907e91f463da87d0815f00e405740ad807202b2113c61d044d115e30d8456828300ec0a0413d807604f209dc03b0275034602480d081ab012406a465b8c32196a920c03b2481054e025815282ab012c0aa4159809605620abc04b02ad034e02480d2819b012406640cf8092033a058c039016104fe01d813e82a3012c0a841438076050a31bc6170c6d18ee30b863a8cb3186432c46578c32195a32ac6190ca9092601e824884a300f4128424d807a0932127c03d049d11be01f846e88db00fc2364473807e11ca238c03f08e10fb63dc83ec87df1ee41f743f18f720fc21f9c7b907e518e630b86388c7b185c31e47d58f6a1f523e7c7b50f9d1f363da87cca74f01249d344018da210029b5c6d526d5439e01f90e6a42f00fc90b53bd8d3a4eda4a1c5f712854eee05b847b1ef14ee649e829f05461f863f0800ea76f1edc3c787d6811f0334046808f0d71311e02b8131102a1fd2609cc4706720cec6094c4799120cc462353b5891e186c22987629d273a4c7c681a920054ece35882b9056e1d8c9d8c54b0a9a00b29d7c6b1275d15560b480370aa94ebe357809525ad43fe86c917f0872455a22ac45509a200842a750f5878a4dec11790ff0c8243d29d3c0f309fe4e9a9d6c2a901e603e4193926105c94eae27e845109194ea63a487510f514e9e04780cea74b01240268326a7471dd49d0c6170c6e1eac1459134a73f1dd433c87a8a73b1b2411782c48ff31fe49cdc04f0b5d4e6630e86b1049a0b922edc7770bb61eb29cbc34f1bc54e568c4843921e14e4e0f6860a8c6b1dd49178634a7134e2421c938fa106069c76b53899fb6069484353878f2616c43a587aca7031e4c3bb85cb0f593fa60a685d51fd11fe63c985af0ff216c27f4c7930b5e16c425687f988a612323d9c7770ff11ec63d887450f653bae7758fe90356436a736c5dd1cd94c560d281ab1d514b960bb81750f59497e2ea85b2a4b71d543a691358f521eac0c183d0a0cf177c30545698eee15a43b1501b8baa16ba7facffb03563bea785cff51e1613b47f94fc79e4a39c40d48f069e6f3cdc80d81c920cd397e836902103923cea706c0190036066a2ecc7770bb21ea26f1c6f10a621ca2295c6f10d0614ac3914dcb8c221ba43c582570c8921f601d803f10b91fc63f8887c93731d2c2d087ac92131d9c36287be91c318649c347d99bc61f649b588e1046e372c01f840114b62b344f986c50ece363c9ba48e193721f646f182371afe0acc379803f08020194031803b007a019c0348a37159a1de41b483a30d8a1d9c70688e10ea21e443c9879d0d72497c56c8abb0e4613041968517016613fc54b87c50dce11ec4a488b709ed2386159836907ea004c008819b05660da41fa81850ece1b1401e877900760e8c032806300b2005c03380690f8a25244a08929129e24244708fc70c32497c56c832d0f16032c54b848d1bea186456c86e7007e39243ae860f1cbe18943d3931b0b5a2aea7e3c6b90ec6130429c85e89c1b44d44ce842127020f8c9c489ca9aff1e3c97449bd90da215e494885693731f64032837500ce0f449b58409007600f44c3d1051fce0de48bf485d8bae15fa3ecc03f080208dc4c3885d0ea218644de87d9137126f63a8930f08552636263921890bb261c3a88619007600e411b8e0d10ba1f6421289bd131a27e44d4913507c6257c1038d7f1aba06a46d9498d8c322174212898c937b01940318214931b016403392e50c32018c7e38e0b04ae28ac4de83f706a2279c4c68331040e37427e3c6191bfa44d412b8a2a90bb3f1c101885c9c1b261c11b87510c3200fc200930f1c19261e6f18237271e261a89ac03b007a43de3bc9236930f261c02c8067002a09849c3803f0802372c4dcc05900ce0054130803d007e284c5668ad90856296c209860f0dd21e2c12b913521ee0a8431292b51c0219124c3c05900ce00541309387130e080c6e5885d807600f45098a3715b2104c3bc83690dd2095c1d283a307ee0f0c4f9829906620c0c21d931510b9261e02c8067002a09849c38fc70f1e1f6401d803d084a261c4fc89a90ef20da41d283e32712257a4c3c059084a1bbc033801504c24e1c01f840100c600ec01e93930ef20da41d283f706a21c9432e939504ae496c4c389b9040e42ea9cac9bd13ce263419882072191496e3b386c50c1e1ba43c582570c8a496c48153939456095c85d8425135a081c4b25061a0c23eb40d48eb09f8f0164033801504c2018c01d8039007a284c51b8ad90ef2) (ReplayFast.packedGroup 6 0x1d541fa54fd8ed248a2a5bc6c7296d53ee1b083d6a9f3081ca7bc42d20c953d60358358a9e7114c2a754f1898a138aa77c12f0ac1170e94e85c2a9db4bf441554eb823e153c012819aa9d3051c3c694de8b8723742e154e78ee61ea2a72c6db07f61f3a45ec7730f9d029e45e80a6a9c71b2c3e154e1822e054aa6fc3c506be0efaa6ec6ad07e9536e1508584a9b31b6c3e754d78f0a1d8a659c06b027932ae3b88cb31955535637b879909121952a69c12f170d5346117876f0c5132ce3b68cb2a99f1a641ee54cd8ed21f02a65c77f0f9d53263b987aca98f0aa417354c585520ca2a61c2a90d7153060c683daa97f08bc1be54bd8a7a1792a5dc78f2973175c3d454b788c218b2a5ac36927664a52a59c4c70dd613eaa58c3e50ec552be86f94ad87c641c2a55d2ed0d711fbe3f7869aa8ef1f6c3ee875528ed511637b9444a9531e0c91a52e78eea4b9aa53c6950bc552960c48b86a807102c3ed45d9a702172c2ec9402a9471e3c3ed4937816e24daa50c76b0f89527e1af876b292952760a3847b0b3d526e0b88150a933091c31b549784ae0c0a996c78b04ae372c99683bca92b18443c59358a9270da41f745d980d21762733c6eb1ccd524615c83f0a91f131c2628cf6a91b1dac3e0548b816e1bac18254898ffa2502a43c75b1011521629f853d1a69520e1b283d6a90305dc0ab547f83be51f641b88eaa8f721c43a15479850a099aa3bc6ad07d951d62c0857f28e71e0423754718d3217aaa37c331087951b62a28580a8d7061c1eb546986d20e82a33c3e303390b7e16f86b8a8cb05cc0a85463902a1fcaa30c24728bf1b6431e545d86c20f6aa2dc6ff0d71516629d8558a8af0f8c216545586d21d8aa29c2b3086151463b387c4811b023406a544f855a4a52a26c2b925e5512e0bf8076a5cf1e4497354499296511e41881aea88b122428554438ec65106227846ca87f1e5437a87d6a87b1dc49ac543b912a22faa1cc207242150be0118372a5cf19bc32cc6550cb21a7437c92e7285e0982a1bc6f90ca908861108248a86b04bc2b094338f8a50c6466894aa85f087431b542d8896122aa15c7bf28534ca41eb542788c2156426d9425915e232aa11c5dd0cea1ea2a10c5450af9507e0da9048817f0ad405f8328a83b11bc2be541ba52e0e2c09d54198aae3ffaa0bc463113e015aa0ac6d70ef61f32a05c4af09621ea231ac67f0c6917663c985dd00ea01cc03785450bb249d425b85b328161ecaa09c2b306594fb636b93eca82311849ab540f81160332a06c773275a12f43d6540b821e0542a04c117280f05d40a854058a5e182aa01c7930ff205d40a89401a5664ffe014848ca7fb0a4c343490b851e0f4246ac4c70a7e241448588e3117223542f584fb0392167a9fdc5ed0b014fe62cd88d111c94fde0bd813aa7eb0acc1f653f3811603529f8d29702754e569ca9176a4d71b1c9355357a6ae253a9f7c46123b14fb63bd9234a643022c99053eb8116033a9f4c6fd276d4f9e2eb87b0a7cb19749f1c5b70f614f864a587c4a7bf1bf498553dd8dfa1f729edc62727b315649ebc8cd11fd4f5636587c4a7a71b5c95753d18d964f1c9e7d2a50f894f3607980d2a787131c9e19218a79722dc47353c98df64c2a9e3c53f278b13142f153c391ce22dc27c53c19e7e06fc79153ad8ee61eaa9ccc2910d0d4d9626385e2a6af1564998c8c911c94c6e0148150a57f045c0a852b38b5e16b42a68150a4e71974313526d8b9e1eb2935c4610c4d497e37d93b6916b22d4468859a9fd303c40694e67853223ea286c6ab0a19394e225848e940b1a743eb49b98df61f5a4a7c4c52431023e024808e928b0d149d6493f8c2e4e6249ec05d1fd124ee29993649273131499846358c2e18d249bc6111ccd24d63c4931a8fd71b3c3f549338ea626e2496c7b91ca524a60219356862301341884927851e281248fc79324bd23a602688e8923b05d41e849198dca4afa48bc419256524460bd926a92070a2c93648f981ee49ca313c60f0c4d04c601981308c8718443214233806a08ca11ac035046908c601a823088cb00dc2324463806e118a233c03708cd029e01880a6814700c405140a580620292054c031015105260218148826b00cc09a40b9808202e205dc041017502f602080bc84b3011412c4133806604ca23fc04708fd11f6023847c8903011c24046458c221912429c94510a522ae4a288aa91eb251447c47fd929e1ff210dc94f0435233e4a789029183253c4674873929e21ca007c91f001d227648f889c9007247c401480b923e202a452c91f1181228e48f88a48fc724e43f1489b9272226a410c9391041205e49c8816912b24e4451487b912a21ea438c89510e1216e44a885a906f225441b4833912a20ca224c8f50891235647a88d4919b23d446648b191ea22c2418c8f5106123ee494891891e724a4493410d92760432435c93b10d5232649d88c891e324ec47d4889911223ca44fc889113d237e44488de918b222446248a79112229a476c8f11221219e4788866909f23c4427484b91e2212a44cc93f11311f8649e87e0912f24f4476484d927a21323a1c9370e85210e49a8742902324cc3a147fd925a1d0a34dc91d0d351fee48b869a8893225c224421b9086086a086c8110219015e3fe80568feb1fec02b47f38fea015a3f2c7f300ad))) (q (q (ReplayFast.packedGroup 6 0x55aaf5c94911e61c3aaf4c4890f3216b2af3c65d0e1d50668ed94192409578622c8626abbf197c370910aaba30a241a855c796521c4e3b98712a6af0d4c19d9156a5b703fc1a8527386760b12885c6c325b52c8e10885d10c152c5e377930a9203244c42847138f6a1cbc58d8901163e14f4262910b0f9e49cc22c84611646579c20092350c7a178c593865d0cde08a447388e50fda1b04592885711e621ac30886e111f6571c3898b19053a2c0c1fe8b1706c2210c1be8789078649b459047138d825394581833b0596135c3895273a2161f3c58d84c512022c7c29e87b50e5e49cc34586cf0d821b1c5818b2716460ff4a7295e7162e2c642f1935706c21fb42db88430f0e4e7a939c901163e2c6cae88b2724e657745908793261e2caa939c4c50a7a1cbc2f1935711ce16dc6b395c70e5e4e7c3d492731645574688587cf163613144808b1f0a7a1ed4af095d11646579c2f188e7115e577aaf3d5dd1642173ca218b2aa80b084ca02547baa860d7ca3d55e58f26173c3d487ad052616c497283d0abc75104236844b0b59510e3c987a90cde19fc3d682930c2e497c3fc92e5123a240c1c394430c7957762f895dcaba31cbc313865f2ba22c92af0c4c511fe22c4aefc4db0a32577658e925f1655442eae3910aabb7359c473510b92022c7c58d86d71646118488587cb245e4662aecc6272baf136caeac8b111fd5746a1f8b2aa45f11d425b922ea217240458f8b1b0e5e1f343e8869d0d761b6c36b86d316062c8c593846122160fe458c937506ca103444188811ace21dc313865d0cbe2c943c886570f521eac12985cf07862c843c683bca2172c7c58d8b2308c2183c581872f162e08bc31688f711fe2334ae8910b0b6e173ca2c8b20a2171ea488595d3896e11d2ae8c72f0f0e1e4c590853b2b9b0d7c3fe510b8f521eb41498251221524062f685d7255e1aec36d86d716062c8cae68b17045e2404ae7c57d0afe1d4c2a493f70f592406591872f08b2572c31685811202048c438835f0705573659187d10e5e0fe4a018b1908b2572c9ba858111060e4c6b392730f611cbe3b2872f16461d9c3b6876f16522c7c58b87b50bae17b495787d10d3e500cae58581071e571c3b155cb8ea6151c3d495c9896e11baa01c57d0afe1d4c1c987ac8e5f2c6c3b2872f16521b5ca018b27255e493458f8771162e19e431b8391275a571e3c78b2aa8071cbc59486d70d824abc9268b1f0ee22c5c26283f907fa2c64581829d16561e3ca0186df0fad500e39a873111f6220ca0183d4ab8b19bc3d755c38da219e431b83950f611cbe3b48b1f0eca1cbc593867929762caa397c4c50ed22c7c2eb86cb0e6a1cbc399876516561e3ca5d87ad0cba19bc1e18b250dc2570c2f1925f0fb62c7420585190be21c3c59089250a8a16c443b8145077d570e3f6894b0f8557060c681472021167639a872f0e661d9443b88d1077e1674adfc3c30b6e1eb2adecdaf087956ee19d843cab730a741ea55b7853a2c0aadac65d065e1c42a26c7612b2651341f955b3851a1a1aad8c369246e0e7c0bd813cab5f1afc3e148f591ea248aad6c65f0c4d56ae320920aa9331b64a4c54b58f7252d2ad4c6850fb201daad3c119023655663d095588297009c010814b2a65569694b9590ab4705d43d2879f2b430554acfc11b02321d8a006c08301da02b2004c00d001213b405d847d2b3b229c407559b804e07a4a32559981de079410a55978ae25642acac557020a04d23a7c0e90e9e1482ac9c36f056e0fcaac8c1790279563e36c8636ab1b00c407287e4ab17041c0d28132ab130e5409f5341896e55aa433c5fb0e5121363c1863c8a27155c22384628a1b143428948458fea219c1a04233808a00d410b934104b2213442287e50cca08caac3c4bb097201d403983d10ef21ea2a7ac07129e956161ac828f05221ec2ac1c4b1092156063a287530b0155fe37e957d884e1f7244fc89f10354836386920ca68300d4330865f268155ee48182e4aaf3045c94c5577aa4a04f43bc9296aaeb01d41ac5573a4764be4ab8c6bf294155be36d877f0fa955b607c8025015955ae317846eaad3205c40455678c6211c208ec11d0ec555960828132aac70a0413055618262557e00480a2aabb16940aa555b8eea18daaacc79b0ec5555e088813caaab173c0aa5553810a02b2aa8c44b1ca619bc238554f80f202ec0528807a6aa201aaa6c5710279552e04180ed019d552607c80acaa8f0a2412655458516092aaa1c35f078a0df2410c1bd02be54ec085880910420522989c03f262555063188474aa7f10ac065842ca5e71e149798582aa7b037406d90c2aa7701fc05d553981d2037c7994fc1806600dc01a8fc0918723b4461553781e20c5c3fb808eaa6b1fd4476866aaa674ec42d854358ed650d2a98c121005954be15083049ca712ac729552d842e08c2a95c2d5049554a618b80f106a1549e1b4945387e6514c1f7551f855a547ca72552582fa050aa91c2ad07e1548669f8d13197235449278c48aa3f1d341f9551d86e20fcaa8dc0f5016154660b98156aa2f03bc069481f902a207aa8ac08b0335544e07680b0aa23072479a550f90d60dfaa86c77f07f20da43e786a507e5542e43595098ee20f141af9507825e0dfaa74c41529d154161af9494aa070fd41b88158aa03108c15992e929ff) (ReplayFast.packedGroup 6 0x387c21c8e109aef185c30e95469abf05c4087813c9a67085c7144ca7902a5582650c033006e362264fc0f1062e0d6264ec01900b602b2649cdb702792d9604180d0965f208c0a44555992615541fe87490db61f3495785fb1e86587c30b861b08e618642ee85cf0f4e123c6c986a70d5e142c30b8df51c9239ac7288e651cae18942758ca08aab327c1fe8c930ea21d2436d92af2c4e1ea46f085551b2525ee39093fc8aab155472e47ff81c201ec3ff455582ca185c30d84732c3e0aec597897b1bda357c2ab936f01c223640d593552abe15524bdc97b165f185c30d847302ca329caa98e490aae4dbc46c88152b1637224bdc6170c3611ccb1c961f2c4e185c30d84731f8232745b2897b165e2d2c11686c71c9213140b284a126de155446e810702124a742f480e101d24aaa653c6a700de58c4b19962e993f1b6c3a4965507fa49e4649817f042a594cb0f87510d4e185c30d92af08e6589c3eb8e5d194e34cc64f8e551c8a363472685570b1634da699c6190c36502c2474ca78eba1d24af24c9f8c2e186c23986a70ea21f5c357875d0a1616b464f8ca71ca213ac68cc58b1a2d329e30b861b08e63f046c88e4f1be605a40238ca70b2236b40f48d7709da3472653c4a519f6329c6998d17045a146c2e14c9f9a32327c68fce470aae364264fc4eb0b16327a68ccd8b0aae390a64fc617193e33d45ad96351a3d32866508d19025e2d72b2ac5fd0f99594e2ff87ccaca305cc0f58214a4f3018c93c564f82f2050ab26c3d7035a20c4442564b82c6163c9b3c14926ce16fa649cc931c4d592608881409927324c873c7510e921eaa64ec1ab1ac9014e0b880528fff028c3ff820e992759241fe87490db61f3487392af2c761d4435386af0c2e186430d87490f5a17ec2e78f43091e142c7248df51ca2395c6c98e6506f213ac6498ca108c23272b24c7512819587e30b861d2c3d591e8c688689b6f00840564d7d9b7a36dc1bc8d7cac8b140c246564382be0522b20c7510eba16c2b1fc0c30a2158f61ed86990bd158ee30b861d051a09329edc6c708c24f6ab1cc5571c9158de72485571cb958d609784611b1158ce1a78728ac63018c03680f901fe24fab17c6170c324ff49cc961291db23b43fa537f86ca10346e582a1120a21fc1ea49678f16104c6e5825726fd25964b2896700ed58b64af896100ed58ae259846eac530d341498724ac4f05ec0a156258c2e1864030805f0d0d588e71284391c2d502e3a887492815587e145824cac3b1dbc312837cac27378471384391c3555761a38724a9330a4c1e8543b8c2e18649f1c07300e21a1a93cc06d01f603d449f4f438ae254926d7c8eb265e0f5a6bdc18b29f535e66d78440953f1e0ca4c4005808600147914a25a8761482329c69d0d4a0ca22d5c8a311b900166bd8d79008e01147bc8f4b0b56193c32980050f521eac2d295a2913b1b6491a45ab808a3d2c0238f791af635e42d58265004e089400285a924f20552002c77700091e160bb955c8b57011c7bc807500e216ac7c085a5091e194601481548b5701147a58285050e4f8a029c10f027501463c285a907164e02002c5ab008e3de400292171ee1001654f8f0d008e3de432885a51f02161c2d580451e96155c0028a25113a187c1d38f430c4a0de47c487a31eb100162ab8587000a01440298375026a53ce40d88df0b7d2a7e2d58779248128a62258470913b001c02880530b7e119c44e88dc8ca316ac0228f4b008e3de49458f8914523e0454f807300ea0554013810f0ca2099254fca291f02011c7bc80451e964a2c7c48a9f2c3e055254fc5ab008e3de40148027021e123c328cf0d008e3de40228f4b0ca21d143bc92170eea584c7b88f430aae189454f4a29808e3de40228f4b25163e242d5817702aa043c3bc92170f4a1dd47868f711eb20e9c7a183790c4a28a22d5c0451e96011c7bc8d7b1af216ac0bb85a5095e0554014959f0ca6123a2d5c5ab1e7e01147a580471ef258640228f4b008e3de46bd8d7929e600a4013811904ca16a403a848ea9e705cc0228f4b008e3de46bd8d7902aa05442d481eb044a3d9c1328283050a3d542198f588b5701147a580471ef235ec6bc96230b525874329959f29e61d8a2d4c5a90b561d8ab11c0451e96588c0238f79044a5864132562385060a147aa84391eb1588641d8815026158760228f4b008e58747bc527980e601c493c561da5165874b0fc1750f6158760aa928b004e1ec41428264ac37043c0b88154ac33193c32987a8ac2f0874124561581ee4992b09c24d074e0a3432b561186de0adc1f6560f82f204eab06c63d051a48d2b05c17d24fd5826077940e8e3f1c7c38c86b8ac0f012c02482008bb3176459556058a7e17aa2ecc5d9164e580e3c7930eac031184aec55ff804e093296dc8e126e257e414192daabfb1fa448455fb8ee65392afcc6ed0ce21c8a9d0c6d10eea19e49d055f78c321e64a6b55f58da657ce1fc94caa9af1514a6b547b884a4bea396c22f28f51cae396869d0e5524d63088934abe305cc0a955dda54a17a29f0c7c5254a4d92978c6fb25e12c7691492cd22152c6e1af878d0ff917663898b290e5e176459095dd27a22c6a2eccb2b0f2e1cbcaf7842515da26e4a1f85d9163a2c7c2fa8713131a2ca43f686bf27c157be3cb87da846709e411955ed82ea)) (q (ReplayFast.packedGroup 6 0x92c038828b027a0e82b92c6d50e515c8e1de83032e43218c43c571f88362faab8ec40d19b156d637c83252b6a195ab8dc65d0e215c661599294ae2f030c2864153821e054ab8ac6eb06620a643f757118cba08a4b885713865e1caab88c6c50ece18a2b14c6e52c515c3e11d82268fdf131c3f7948aae1b5c04ac9570b99ae062c5b4570986620a649ce57078542242499492b4ae0b0aa436a86b8ae0712c4245531986724c62b80c023004e066ab7fc3330532240416356e78db60ab499156e38f62180439553638a664d8a912d4a126524892b67c65f1b9551ae1b0946aab730d84adc55a98d0656a2727c1651c9d04fe0bd813e9bdb017c6f64001808e0002ae5c5652b95568e30c95a2a8071de4a0148d58bea23529d9c7b927654ed602793b4a55b131495656cb89365b8aa2cc76928b15a4e35f96ceac531afcb65535b82164d6aab0c07f2ac1570e0af96928fff069c3ff400981be0022acac7792b85052e032814aa937043ca4d54118eda504249fc69f127d243e025890eaadf037cab7558b81be562a38dc4bb0e35554636a96288a27126c289542382c65652655c5511955185625b95508c271e44a11421b8c2a086a224c613089155ae14696e6a5e712ecab545018962140209bc13725e55a36143968cac7312d4b1c552d84da54b293cc69f24f156260bd9588926b1b9c49a551f87f6547aa95c2892a5554f606f953caa7303aca9c492982ba24a2188c2830621244601d891091f30a3c47c4b198bb22c62a30c1792aad00160208004945312ac5144b6581da2d92a16c78328c14eae255942c8d4312b49d542378d4208da94fc21d253d192e255864aa50f00f494356fd8dfe032c19656f986725be2b6dc339126255c21b6c36d2db55bee44287ed0bd1492e0b4924aadf3103cade92aaa98f0d1ca6354cb87fa532ab7bc679153d346644383da8b8313cc68c419f851e067a2dec92f10ea0ef21ccc17b02860e641cb40558b7a01542e0457b81f202c22b6c56d0af61d8ab7ac04302c61d6aa54c2492952092ab79c07500de0d44379835aade31bc41ac56ef8de21c9cb76c6a30a215bae2e785aeadd31bfc2875541896e5502b73c63104995b9636a8726adc7162c2e24007806e226c3ad800708c547d607b91f4a43f487c29056e181f2554ab6fc01f08d90b8e34e86ad05c5393607980d081270a4472640918126024435c56dd81fe0a4439083548c93024c26845018c92140424656db86d600b2b6cc02b0495558e10e956295131b2c26284da921f05cc54443c186ca0f0448783d4a8ab1ee4a2a56d78dfa109c3ef56d586d60db497642cb85965b4e078808eada3130c26d56cf867648a4b66d2cd0e295b2e19c8710ad9352841af9488ad8f1d2c3a987ac926716bc3c989330b595b16256848cad875b0c5f885f117c55b0e2f985f51a455b060bc821486571b4c957432386561ab419156bf8dca0c12b5ec6fb0dfa1bd463856bb8ee61f42b5cc6a50fa93dfe2fb80b71e423dfc2c88f76ad6f186c30b8470ab5b1af4ad656b581de4faa8fac08524c947a67bf91f509da47a2b59c49f088e13acb33556582ba5592b58d6830a1923b62369683089a142a334c8ed0cd15abe2459617091d047608f811cad5b01e406c80a4ad57111cb3e56a989d659f2b53c07100da0852b52c037093e4a72b51c4af00ed55be03f956ead4312b4281848aad3f4a7446e85c4ad3b1e4432a569b836608520a4c149104a237c2e25699a53a5a5e41f820ead270694b495695835201ec0728e592d015a4e0da820e85d712f4b4742e185c21a9417552f38042006c009802725e55a463ce8762ad1f0604291568d8c9e0992b10d621041d5a2e25b8470ad1312c4247568784922274126568581ea02b2b41c44b095611b2b40c0e509ae0292b3fc07b014959f624c847ca6b7057c0da935b029159ee1498076acf30a141e856778d461452aa7c0d909ae13c4aa7567583c65382b39c07901b202eab38c6790da21c92b37c4af091559b608b8154acd7127c26b81ab0e9e17c45a6566983de4dbab33c59708f9599629088bf1176226c4028463001602ea4e6c9cd139601dab31c6fb0fb959860888fc0acbf004c00d8076acbb004400c8076acab595409e4397a52e04f21c4c39707121d8a653d355194d596e035806d070e0f42b2cc44d08dd595e09d9655a5264a5ab1cc56f08d958d63c98791091d58ce90782a929e904fe09f838b07321d8ab18c1c12c85585e37b8656abcb021c04486b8ab1713c40e280baaacf12dcab342818502585aab7c4ed017555860e482f5017136460198d90aabf00cc0b484a51b2155360f9940eaa8f1b54b1954f38bda502e3be87d0a6df05dca704523807203d403b40a7893e037c26b8079014e148a27fc4ff0a0a1ae2955c40f24494a6e1fe956e8a13113c239431b8da2241a187c5070a121ae2165c30f06361ae2161c2c30d1e0b2a925d4f302653f060be954c9e8709b410b82349ccb0a4c14586369cab15142e587770b050006451929d000211f238dc71b0a6d393e107929b0265393607f924a9c8f00dc250929c9c8b01fc05c4e438efe1dec12645558db61d242aa87ce9c230b8c1748df381ee02b2410c0db104137b6024805b065a0d626f0c5711abd36b626b80e50151364694e88190265363601e803905d1362e03d80a29b13) (q (ReplayFast.packedGroup 6 0x622e0429684ac8f0d8414e822f07b6591c1c15713814211843648d67115e215c93584e52f22197428b9712b11323942f153318aba4cc42f15887a31a23dac42c5170e55620e37584c3122560062639800b103032c0ff587f8d5a0b9ac3ec51709f161ee3689234b0f31b54172587796ca07f2c3ac8e30fd2495e92b9742b0e7252ca4654c1a31a5302c38c6d30f9908fec1f823e871b0e343b1586f8966142aa4bc2990662525a97cc03d00760e920b8d2f928dd054e0b88152922b18443748257122961b60658322afa71044be9586b9ffa480c2ab91d8b0a721fcc2958698fd21f02c33c0c7012961967af81c521b14c163799304b0c746ac8cc85571fcd5c163799704b0c312c42d7585f8b6216bc2a5848cb0bb0a0c1a8585b8f6e1bf4982557580de55d2c2cc207031241c2c2bd0ef1ffa06ac77e5855a3663d7c0eb9042b05360a41fa5853b04a24ba393c66d0e4d5e2629d97fe87b310441ec548baf12522a229c4530915436e7b19045037a436ac28c4c7031a10442fa8584b09f12cc23a584d831a5dcac25c0912f5d612642d88ea8cab1bd432a54c38db61554a61575f86725d7ac23c4b508e9246e48d96d0b08b1e5cb6b58438ef61b5c31e5799853a1044bcc584186726102bd2c53d2f4961063728714b07f00fc01e863c847f08fc31b583d8f2e16b2c1dc1cd077d504629e9410ac430694b1057ad8d9a48a419882992f5a2522c1cc6110dce131c47d487190e22532a37c41328dd60de3798430b06b0a641989790b067579405757a392824bf4bb9853d128e23244a488af2f4653c2c18d2a5121160be0c38207035d5ffe20683652ffd60b68c69824b0470d943b49822b05712a4b4f5829855a1022a52c7690d961f144a092fd294a5dcabcad79507b5609e0c585e8b04b1a5c39f83d4b04714ecbff58218b1a4d62c0fc5f113190fc61fa83f106d21022c0ec413163155562ef9554b0371dd4b975819840e0772c0bc3c518316056253875ab0271184b685811825e28dac07c4a12d3d6036159842107e1602e1b4972ab0131084b985807808a01041835329a65248a2c02c4c311f5600e0e48f82b0031bac47d57dfaa7605acbef57ff8f1a491abfec3c506fd5fee0c5970eaff3463497e853d03165ed2929d18d25fa494abfbc04d009e196abfac6b705c95fce19c86e5122e54bc0db8440afe317d44c657ef97320cc45d557ed88ee191ab87c53d2e1d5fae26284e0afd31e0ca2a57e78b16191a48cc25712315f96103818903595e4e19c9792ab7748a497c95baac43041c0b29620afc700cc01b8560912f17e444b88baafc30cec8a957df894e521abeec1b1070621ac41657db83165f0abecc6e30e2156f630895bcafaf10d40d657d5a52e0502be9c18d2ee6221ca7d57d1919a21babe7c5192da15f369eb862caf970d949ba878d22495f26230876d0c1e13143608d67115e23ec935870509b55f1e0c58916af8b0a74bc880a1246210dc0d757c3881a520aaead5d529e15ef620782a12f795f062ac88cd10855efe30886e711f55ef60c590d12f77221c1ec57b9a5fa5dcabdbc8e310fe5ed62f4869907b15ea637197a8a1a3062cbb94fdfa1a206ac7ef563da5fa4634b1e57b3804204f2bd8c1e704295ebe08e81a0af5b215c16357abaee653b40d857a98a321c3a68ccd192ee521664188858af4f4bf42f457a587ba5dcabd1c1a90ac156f63c4935890970a8419c95bd07a91f9e42587e685570dac15557a18dea1e5432b43dd91ca23ac9ac932f0d2e0f72bcfc4b508d9235623d88d512695e760b4969eae1f131c2f442ab85565c3a158c2b104be089a170c03d00720b82bccc53d031a1314b7d92148c6f2134bcc8636af2f0094bcb444f889e5e62bcdd42d153e5e6625b846caf2f00a40d157958e7e23eabc9c417040e1102bc8c0a10d9e0b1abc7c41308815e36038806b06a1077e10380b70bea077abc5cfe31dc606ac86a578991c6217abc3c6cf11f55e161478350af0711342684bad97fe0ce45d657819e7640840eb90ecaeff5dfc82081c51e2d5dfe0e081bd1eb942d61d990b4aefb05ecaab577b855a0da41fb83f2a89f0fdca2753098dc64c22bbcc5f5129d5dde7ea907f03523b4abbac6110b7b1e2c12b85bcaecf1db423097672ee714f4bb657718f2616c2bb7c189040e3e629dfcd67115e4efabb6c4c50bd15daeaf280acaed3384404282e8aecf576c31657658aa217babb1c0f701615d8625a8470ad735ae41f9575f8dca1c42baec66f2eb71e4432b423f847e00b283cd07921795ce6b97973908d94b7e01292deaeb31134236571988425c6283ccec9034e41e2babc057118a1482baac7750cde4b9cb41863aaea701bcba3c07304295cf6ba3973d189119a62538668aea30a14131573385125ccaaefc65f1aad23d635e865f2bbe23d4a684921919e2482ba7c32506461bfc9f5574da41e5d2e07d8214ae930a441ad574786760cc46455745823a066aba1c53d0bd15d06025804903fd5cfe07f835aa9a7534c65c573d86723052b9dc36f2e020fd2b9cd72f00ea12dc1248636ae6f1b0c1635735804a153ab99c0f106b55cc606581fcae5f18f4b068248ae5b4cac32353038dfe4c0ab95c2b308420fd234dc4c50d3623ec99788e712715ca6773908f2e4f0214057554586d25c9c08892372a8a0e82b93c3692b62) (ReplayFast.packedGroup 6 0x183c36292e31211139639e87310e6e1cfc92344dd89ca1a3426e57eb8d965faaa35c41128d551463639450a48b10649c68257248a0c0aca8c7792ac60984142839eb29f0a3412542b786de0adc1fa594d81423a72ca5c4c5328d5126a24922a889b1b44b08930527ea11343a6972eb2930a641988914b28f179ca769210b28b0b046ae52bd8dce4af2ca1c771025e0e0aa8ec1412c925472ca0c415040e55cac9fc6cb294148ee20a923aadb7104cb6d593d8ef200f401d83a2874b1de41cf8399074964ee19d8b8a9a6701146995715882e5c52c9cc53f031a17aa0f0c5eb11d620dc0f05913816e5fc42fa9912b0bb12c424654c78daa531a951c69d0a151996372866500824a8a04ec7e1013a1f92b5ad1630c4a43f2189c0f1062661727efc1e52d690816102809d035d3b7e7ef8edeb26f05cc2d8593588c24baca189458b2671bc428559318592038c1624337866e4a72b89d4fd2e262522c97c5f527c164b60ce9553055a0b9a15fc699057d64ae07b9552b253118436297a30f89649e230891ab24b0a84c0059238a7a11842b055d588c25754a5b48d391a6167ac8cc6bd08c2646497553e18a7a4f82951c2a1067224249518304b243197c49a48d58f1223525a0cb4127a9647eaba991d81fe14dac8dc5f3278d646696a97ceaa5f197c49296288ccb0ce437286bd0c1e103c1508909129225044a6886311e623ec8c68893258254bcc20975f122e10f4220827301be13a4332953b02d6521a0b8c1712451645ebb992a525d5645638e86b8a917522cbf8591391ce22dca5941df882e077ac88c4250fb5643e4a488f32c5164362eb990b8eee1eb2c84c07300e21a1c3d854438eea510ab3dc6790e550afe15f84e2a8871bbc3c78ccca667253caed94b699d712bc2474ce986724c22666c6d10cf259c49cf86350e464ccc3d54bc381f60d6a5a0d2cd3081068e04581a2915722ac5e18ceb168206740c48ccd2159336e25d967a999b17cc2fa8cdb27923332673c1892159330e7c381bd20b5317636780a1255922ae6758ce919ce55fc62e88ab19b6497c666833919864c2449188e30be24f1a8afc0cb260648f4294848e915722ac6754ce9ac0633aa671c35f0ee224ba455cb17115533562e7860a983f120c28648abb08a339c6618cd519d21b04c228c5d06721e5c4dc8ccd0a32130c984892311561fa426d8459183d33563cb87d70d3a4abc66a8cc319ce26e4666851918ba0ce43db85cf0ee61f3c3d687a92886338c9fe95d308c212ecaba915e991f0f14b6d4c1fa66e2424ab88c1f19c650b4647590792924cda185c28304460c2c1305905916e13ea699c26d1a655bc603c80b8ada703c4b6996f101a5640e0ab81510f26567ac80c7730f9963fe8b78fd90aae458ac7ec17924fd63ee21b9180a8c705a40839462b0cf0accc3358f9804a008cb9c58f7a4d61184aea523f81421b3c91f42b9815e5c9c15c83f2b1eb0084035813ab1e7003c4148192b14348ac11798a1128d516e159945aaf6714fc2f89364ac2b5eccb0a58f1830a5caac77c6f305520d1cc7742d78de60aa41a382d705cd63bec4d8326b1db17c49e858eb8afe151c2375329a6524dd2c74c4c511f5639e29f97fe8caf4b241408656b1cb22bc54442e3869a0b8a982c7b926095cee15b973aaac30374ab04009893200220a5c05d02951c9e3688726afd3185cbf454b78eda52da935c76d24d5534636494d0adcf0fecb7354bb8eee52eab64d27500ee012428654438eea510a9bcc76b2d91484e36494d1045e4de2876c6db242536460b28d909feb3fd4876589d86ca62749c647fba92a1feac71c41b175d486629e94a70f8a1a2c346935911ca4862c70c87f271956de15095b68cab1e5432a58df91ca23ac9ac932f0d2e0f6ac6ec79731b71f5c93e87dab1a301ccc6858d9a84a138ac6bc6d7307d63560508ee6b1a7032c91e491b8986246ac68c06b0a6d633e43f98cd85420f52984c6c1261150a6a1487c0b1972c54a658b34adcb0d1cb7258c9889611baa67c87f11c6533ac02c7811139557636a86f32ab91c9e3768726abc31b2c3628b4ea9571974af053678de252aa7a1c16326cd147e28f84f48fcf00d43f38f42a99f533c2f547d18d9660123bfc77f0fa1530e3da94c2ae530614b9458c78a5a1822c62c04b029a4d8aa65c6db299562de37f98b6b1870aa437983470649630605086cf09c11e662d887990c9562fe3798326b17b192c2c158bb8d6e0c9aa31d463026962ce2a298b2b173062ca4158b781960c9ac5ac6d3270562ce2e495e8b163062cbb658af85520c9aa23d44711090b5e0068326859b0b3416b86b8af83183c23097c0b15b1ad419458ab855a0d42c54c1892ee508fe3688783047d629e3a987d6a9871bfca6158a588b25b42c51c11902b1363e6c783d4b14321ac1be589f8d7e1f12ad8c369074a0444ad854898c1e52244845551809601240fb550faa1e251a32cd2352d061962171c28b05c65542c4ec257110221dc1de5893825e1ff4c4954a7928e25049ac92fd294d5cb6acf815891a75cb4469589b801a0b92700c9171c02372ac4cc17502a9625e1509882b12b0fe494a86a52be5624e434837eaf0f0a74916c4c32f0d449634c8695224a48b21eec41b06ca06341ee589181220682bcac29d0d865e52c47c6bd06665344c46d3512739))))) (q (q (q (ReplayFast.packedGroup 6 0x388a56dc6190c3a0bb41348e0a8bc317849234a9b9b460ecc6fe497b9156095c631450f8c2e18646438c8b0cbe320a19ac3350a1e25ec2eb93a880eb01cc03a83d092f7588c9d448f982f647b22a9c5912d3d143e47c83350d3e143c353872532ee1c8c07f828f0ea2561c30b93a90306154c9a148f991f20cd49d448f98a1e0cd4353869f11f212e439148f9830623e428783350d4e1a7c30c861d0c361d2439187250f9e0a3c07f82652cbe59743ec802d2d462b6c70586411ca1251619b972a923f2b6c12b8a168a1f143cb0f83911c6923e619a8e6a8eaf0a3cb9f46af8726589a2a9ce6b1c9218946fa450f8a1e186430e828f04ca0cd43a8875f0eae185c3a493a90bba173c9da8e6b1c9237d47058e510c8218946a7450f866a1d4435386b10c2e1a7c30c861b1cd639246fa8e1b0c4a2b346a88d4f0e1a0cec19c93a91cae310464181832b0e25149408e0b064e1904b228e50866f06540cb92d6866b38d4149833528760f4430b861927fa12ecb12998126261e9c3ae83930f660cdc47c8d64866f0cd4b129981052650ec98983d107260e441ba86170c324ff425d84950f4e18741328df5066e395c70d8ca101d639747058d9302d20cec6994337866a5894cc0829328764c4c3d3875d0f6658dc69f43358f4e0cd44bd83370ea21a9c357875d0c32012c024804f15b6143c2d98a9b264a2afa19bc6190c3a0a4c1328e0b066e247c30b861d066a347c1a3861905260994cc986830f4e186c2a9968b2c6e19745568c351a72294c9bd83cf195936063e785ee9a3f247c34187a70c2e186c2a9968b3321247e19a897b0d061e9c14987510e9200ec9b9860a866f0cd44bd87a7066e171e07d860a8aa71d7430b861b0b8d0cde30c868305261d7430b861b251a0cdc2a985c788de1eca2a9c2571a790cde3d386170c361544b459636866b1a0c3d386190c3a0a4c13286a70eba185c34f861b0e524e0c29a846f30ba154c48f928d0f660cd419b82570c2e186c34186a708de1d74149869f0e5214d430c861d04ca1e9c9c1985d0aa6247c94687b32c6e34f219bc6170c361a0c353846f0eba0a4c34f87290a6a186430e82650f4e4e0cc2e8553123e4a343d99990866b32847048df91c0638146c084a1008e05a42ab8c7b0b8e0cd419b88dc923f18640258adb142e590412b8abf1c1236742c88e048aa7185c30d86830d4e11bc3ae82930d3e1ca429a86b1274a4a343d987a70cba186448f936307a256a49a18ad926d627cc55695f50f16154c52d491f8c2e186c34186a708de1d74149869f0e5214d435893a5251a1ecc30c861d04ca0c94193938330ba1e9c3a8875f0e9201941e792e5123e58eccca8d1f1cb610b40f980c72a61396e358875f08424fac1f94d1f8d621a9c19283ff08425b0cca38d1f1cb5665634f98eeb3271a9c358869f06960c9c079872892f7185c30c84bb12f56646b1b8c7ab10f5344c4395b89b9b27cc4fb8a529acb395c6b28e491b9a58deb1b8d9290831b244204dcd89ae34026aecd5d1ba20b046e64db39b7636f421c8db2b31f1d9cbd65945887265146e6598d850e098a1a8c06700c60d42cc5c1eb2e9537ae7078de50582358a6c3cdeb1c420de46c3582d898e60b2cc4c6a70d3e1c922b9c5732c45577e0b98214926324c44844dababbe354a6d4c7890c891ef63de86269ab7356c6d584d71b51661e0b485c2b30b544c19359839bea386c1608d64b303185c30c997f80de01b4343585d8c32186cc2e56b785060d6ab11c4b52d6d3776b118ddcb2fb1c3470d597b9a6e17c468e5979821e4eba6c4cd891ba965de30b861d05a665d6144824ab2e70d843b7829d045e4e744de837ca7331eb425e9398b2e312f4343596f9c42384c21c8dd69db31bcc76c5811b0222672a69d4d31a7d623e14c988ea7f71df49fd594796da2fac6808c351a3a06242fa84c7040e651aa5ac5cf29cd4be63bc92f9296965b607d9784b2d7214c42f5969a3f6482c8ba911323b23bf47c2920909e21c3416080a6b05360a41f756ed8d3a5bb2cb2c6d90cde556a420c769108159de198833b1415543ea8787c4a3f3172c3d451ed87260f42529c6830d0a01da520c69d2ced28fe8fc8f8309da47b24feca5f13fa294c51f805b00c2659492f8a410a6e1464027804932cf3df427991e6b2cb27f45298a3f00b6013c024806132ca290428685fb2411659627385190a6e47f24fec9fd14bd291e8fe91f109da3e1a4fec049009e4e44520804d32be4bec58b88ab148e11ec8f8913d0bee095c4d7842713f9658e33788aab2c33bdc85181a91fed657e37a87952fed16d698185b4b0fb19c4b4e4ed98daa0d1c99e8729016661f2245c4af0f0a1694014848a9d8b3b1476c828504c165763f487c2b2b7163c2ae5959aeba1b6433795632ab5655e2c5859120b5638605680b10daa579221bc43723254a4625692910a6e13f435c55f7871657dab51c04f2d455c8612b995331c22412a23c0a1288e48c2184d31d2e420c226fbcdf732a546568ca8fe30aae469abf2c12f2fc90c1e26285e686030c1c3498300b0a30a84c2852458dd24912c49c53d0ee2624acaac7712a0d4f2e26397b3279613ea76ec1ab1db93d960db8f64b2a71e2495e589d8f166272a1ec53d287951760c5945cb05b17d42f3579d81ca5e72971c7bf12922504c169924a48f) (ReplayFast.packedGroup 6 0x1eac3d682910d06177c1cd8c8333264d0a1cdc7510e920cd43d5865d321a0e6c6468c6b11b631ea1cdc3350ea21d243d685df0f560a4432e869f0fb264341889993068e39b46e68ae9156221045404341866a1d4430b86190e924e643d543118c321874141826485ef251402686a70d6210849a4894483470cd435386b10682356c31181a3085a0ea468f832683470bdc1a08d5b0c460f8c0d183350d621a9c9d2875f127e25141888b35177206246e443118d621a9c9d28945066a185c30e83f707420e6c7128311329e25ea1cdc3350ebe185c30e8749123e3774188994f07360e8ca4d8a16923f0cd43a88749123e1eb4188839b0302173c0ab8a1687430cd43a88749162a2e740c48dc5074236ca1cdc4390d621a9c18883272a260cd43af87490c2e1874ca783a3274a0cecca2839b01de05e45298c00942f285c6fc49458ebe25126adc65d123d24fec9e8a3687370e6ca4d893f2a263574650c0ef2d8124fe35386b10c321874193826500da01c410a8db31b3607246b543a98622247a0d1c6190c3a1ac4353834119420c9c132807100da0bdc2b98375127e0ea40d1835f1ab608543c583c50d621a9c1a0832704a615cc19a86171ada374c1de81b710ea300cafe8bf699430bdc2b9834106ea24fc1d4840919420dd419a96130cba0cd43a8874924f208542ef87ae9ab718645c1818917f932861ba857305ee10241ba8335078a1ac434f8e252c76626a49fc1a3030a0dd42b982f70d621d7c1fa840283470dd435886a706824e942b982f7066a18640d183a9064a0ca46e09261127e361a1d4c4210805068e1ba86b10d4e0d049d283350c3218740d1805307520c9c132807124fe0f146de43a9927e370418f83a8927f00ec30e861b0116044401641a386ea0d042b982f70c2e187449f81a300e209346ad493f86ea0cd435386b10c320ca419392611941068e35886a706824e942b982f7066a068c6b1893e834718640a881a3007a498496b808b0751068e6c38d7d07c6068a49fd54b06ea1a9c35886170c3218740098021019e01b4132824d127e0c946be83e3080d358e1ba83410ae60bdc35386b10c3203146ad9261064a0cd4201821507c636ca6adc3750ae60bdc19a8d87194335f456dc3e308052a6e35f86c51aa120360c6818b1601188e35386b1064a0c4471d450f853a363a1a0c1710c2e1a9c34f861d0682188cca787252e7a143c70b462382e20d0431186190c3a09a419a875f0e920e8c54d8adb101a384c6fc843103d6285e1d98d9e901b305456d8a13142e5cf4406998295b70cd4b094a9b982a284c50b83351c1e37acb9e9613101b05e407a8a533311188e60a861719060cd430e824f194231421a0ca9b02e215cc646861719061b143b386190c3a09a417b833505760fdc5958c5106be0f147108e0f1bf610c41f1826f1b7a188c6d08adb2ae6374c0f68d6d01ba5584406834095b70694a87462383d6014c6e981a51b0515ce17b85550ae60fe456d862308565cf41a98e128c472b6c17b857307f20cd43a886231ab60c449d64d5b866a1a9c3588325064e10b468fc1ed2c25188e2aa862295b70bdc2b983f90aaa0cd43a8875f0c2e1a7c30e87490f9a1eaca0687ad0d0a653c18883a302fa3f04b2f9993153710ac71f45738ae628ee19a8e2692f766146f546238c46247e19a90e68c476604ba445739c7e15cc2f0c69f0e921f322b9c1710ae60f1419a87510e9228ec6288a37166a1084a0693ad0f5a2ee418882070bfa1d443a487ad2c2658bc6e7834b14a60ecc0bb8d9a8ae70bdc2aa83fe8623186430e828704c90bde3a4869f02e238ac3e783351c3e0c441e2833505ee1d443a48c5108422ee459a82071c5a37541d0c5fd0f590bde3af86b107e6387c2b986190e9264f41cf83a1066e498417b43118bc2188c6d183351c3e15cc30b86190c3a10b40d981f103d607d46df8d891baa35bc03f831101b637f405c88091092247c65a8cbb192235dc3b38de7265254b248fc75f0c2e18743a4993d073e0e84a9599788c47178419a8e1f0d621d7c30b869f0c3218743a483b31bfa0994930828721c60e7c6f38e31183232d465d8c910c464ca22f0c335078a387a2b9c04b009a2a6a1d4cdb91b2e0ecc6de42f7a9362a6a0b8c6190c3a0bb41348171085637fc12b83351c4225ec1d498cd1106215c17b8d570aaa31145c198351a210bde30c861d05da09a40b8842b1bfe185c12b8d4f2e0e25ea0b8c3350d621d7c30b861905ee17841f98adb04ae353c5c181710aaa0b64bbd8d57196e1d9c362835f078a36f46b181a92a1d05c62f082f70ebe1ac41f9997715b6095c30c86171a9e0bb448f83350e925e341a98c45194232dc1fc83a302e20ecc30c8ad9066a1d4434f87490f561eb4ad496dd0ae603dc07893af1a22043c6ad41718c32185c12b8d4f1aae1d9c0b88c4499430f141178de48bc3186430e82ed04d217846ff83e31bf9178617b82ed066a186448f825715b20cdc2188bfd1706388410383b31bae36940b9974a85ef0bb419a861915b6247c12b8ad905ee0cdc218996f1c26582417a8d7085ef186430b82571a9e0bb419a86b10ebe0fcc1fa843105ee383c6dd83b3078a367c65b81eb07ee0fe46e88c451aae2e0c0d3998e85ef186430b82571a9e0cd417b82ef066231142aa977b1aae32dc1e28dbd0bc2)) (q (ReplayFast.packedGroup 6 0xfc3328e17159919963b08a1309a22b94ab8894911e658a419c8639807a00fcb5a402f8ec227e431c8a37121a104c033801504c21bec0d984d5145e0ce42688a33005e1e3c9788a1b0cca246c513975d14552436510801100c61d8406884d5145e27e419c806706b228dc00b80691eaa50fc8bb84f3091a45a231cc4d5145e1d844fc833900c6019c1ac8011019a26b431c8a21016e3d5231cca3713721e3c51b44d58c7213444868a330ec227e401f84010ce2289c3ec8a2b0ece1b5438e86e9143e275414c83312f5a491c26a91628c73134448686390ec227e43ec86d506a2275419891788c7324343b089f909a200f401f865d0c72289c3ec86d506a2275419896b4955b14fc2f44639807a00fc31c490d89a21d8401f8401121a283c564876f0fb21b544f79709045e388c42a490d921a580c5568a7d00ce01940318069007e10049a184d11c0638b44f9490d807e00ec72a877708021d840328063002a005c033806904c20f44470848f15762b0448693429583019c268878f0fb244d436a865d00ce1d8400a82610e062b049b489671c412b060338761002a09844b38de49577019c3b0801504c2238401f840109a200f45038a0921ea1f6436a89ce953b1034c4e49e78ec2273c48d89e6952f1d84b3b8339139d2a1e0d581a51d3d2a0e13097a08fd31d840318039007a019c35686ef0fd129963e686db07fd246e150924490fb00ec01c90608e3f1dbca5f44d18f6a1d84008801710fa2a1c3078a650da62a740b88a1314fa39143638a83120e2a5c26886eb1576145c48d829705321c7c7244abbabf22aea541ca87153a29f43638a65133a2a0c3b6806500c61974c7b926b014223fc6e688cd29966044c914abb8ec2018c0088017007e01a40688a97091a2a8a553c25732a52a8e6b68f6b1ede13ac7b44a9dac062992541ca6510fa580c5564a65950e21f46d08063002e019c0348abb155a2994553878f137250fc54185371546123434385190cbe52d48f2847b15392aee543876100c6019c5608a1314fa2b844ce8abb13e60d541998dbe95772b0455d95fb30223742560c87d1b42004c00b806700d21e3ca1f8687296a153c3c793ad0ee61ed43eb869d0d4e1f3c3b1838724b52a1e6d0876100ca018c00a806700d24d0c5038a6f0f1e26e45438e4b158a14dc28c943f04c20d6456082570672446a725cda100ce019403180692c064d0a6dfc039007e36fa724c7251c961bbc4f94e4594fa11845564db98d9236e271fcfcf1d9606ac85f4e3b8352420a71ac03d007e60fc31d86bb2e3538c64f78e2d8daa1f62715c6d31179389e33887912bf217ec3d44abb8ec2018c03383fd06b20b823f4c35905c908fe3f4989e80b301640098011002e2aec11f4e258dda61f2711c86b2a85388601f840111c22b0270fc35f1395386e3b486cb279e253a701c4611c05385e3ba863a9c271da4c4f4e0f8d8a1da423097a29c171b6cc804e098da66402702d16309ae3b5a6e2c03d007e3712701d22b1b62488a6ffc6cf262d37f63b393d090fb17b443e4dfb8f2219c43d44df9ad8e1eca6fac7910ce237ae3bb94b89bcb27ac47089e68c731b4431c4ad9807200fc78091dd09ae47fa55dc03d007e1e04368863c9397183c9b0476195b24fa401f803b1caa2aec29f89cb10fa1ecc2f68761133a29f45728de51bcf1fb44a594e29bcb4fa4c58976d31e2296a4e5cad927d200fc01d8e551576272c4ce8a7d031217ccc8d88eb106e1054c0c4ddd9f6e3ae40d4906a9baf07440e490229bab3cf40e68f109ba71054ab94dcfa0ca544480c4ad9a7d22b626e0c7692f1136be6d785e49b1b16744724ad9955a2b646e098111b9e27cc6c683fb1ba3296c4ce803b002600440c581a11f51373e556899d1b422b3451b924f14f937260c596469b8337044ce4dc58eea517a6e0cad9155a2b9451b94cd2a16251a6dfc46101423b3256ccaad15b22b944ce94cb13e636845668039007e29f405084611de52b66556876915b22b344ce992914f936f67408fb1034e3e726ddc47b2561143e366850e900f01e406c88072de12b6601e803f1b421004baa877515ca2b8456c983f0c761b8436c865d163a27ca6dcc60f122621449ce4db38eda4f6a6d2d88d29a1368e23092229b431decc6b4d8d85521b6c6c64d9fa4a62504a664d9d809a012435b8d9b8d560cb26c4c0f31b11365e14384b10c9e1a1a6c9c4ab3191363e0ca83712e55362625685030a6d361e0e78e449b0726e4a1f84909afb1ed43dc84028aeb159c2ba87629ae31b1cb004d6fa61e2d0a6b6cd6d23a213b48e54d6d89e613c48e34d6b85b25d8a6b2d55303f1358e223847c9abb126494e4d5b893a4a722b9c0f10ae5347e0d3967e988f129429093530b7d2ac607e8214927f15dca3045618a76158230dce49127e186c9d4493f927e392251dc0f52d81285e735997d1cad25ee0b185910b85251625a846e927f175cb1147bd8ece1b143de491f82e659d230dc6170c365722403c807014505260b18148908312942e2475f8096013c2d946b1a6aa362a311c07b01c6028a30ec6c72bb115ce18b954c875305fcbd843a181de49da1cdc0e9041d0d060828c46866b0124026832c862310542068bc882e305c451d83ad0866382c1888e1a834707b410a41718ae6068c1a0831102e20cd43a886170e92) (q (ReplayFast.packedGroup 6 0xea031c05905320cc40178761002a019c031806512122b14130891b1c41019600b8941129a463444983d5087a0d741e1993c80c70a6401786cd002e018cadd87bf07862504c9e918d06ba0f52031c02f0d9a1cd4c66932f129a1f0a02cc063081e0162031c03d007e005c3bc884d0da20cc401786cd002229443728e3532ba248a02cc02f00b24ca401e803f002e1de431d865d109a1b4439a98cd110619bc9958dcb15a1016601e803f002e1de431d865d06620194017403b802200bc00b87790ec200f401f8a1314b6103c03189f3066200ec56680590c762b8432e80658dca38d458e89230e6a633a031c01700ca018c01f806700d250b49a1803b805e004452d87612e0e284a008c01114fa005c3bc803b007a48dc008899d005e0fdc4f98761142660d442b894929c500e64a487c28023005c3bc803b007a48dc1fb83510022109497d80138ec259dc54b89ea80230d4400b8779007600f491b83f70ec20194031806700d20044b16833112b5004600b8779007600f491b83f706a21344032801302a2018c10a80110ec2033401c820709aa273cb3b92fb07c63a4c7e38a010392653226ac351002e1de401d803d246e0fdc268820700c6019410a80670ec20054130803906720cc46f289eb04ae4bec7578fab07c606a482f44d18ec226a419889a486a30b8492f801700c601943bc803b007a48dc10a876107ee0d44009801109aa134400b87610ef200ec01e923707ee0d4401c82071352104c31c8e7f1d960f8c54346398356069c7e783e31f351356032801302a2005c0318779007600f491b821500221d8406683f706a2019c034962d12aa25cc20980b71e9a3ccc78a83e3036a3c9a268c19b10f90b863c79910805f005c3bc84d10ec200ec01c803d15ca283c53c82e1005e48dc1fb89ef132e1b3c14c8331014260d46b0885131062a4426a84f78f1e4bc226ac4d114f2005c0178779007600f491b83f713de265c0508761141e0cc4170806500c600e44e38215040e3ac21bdce9d1d2206f4737402f86f6134452b80670ec200541308a0f15ca246c56a97a10cde23840178ade86f713443b08a0f06720cc47188ade85c3005c1bd84d1007e50b40178adf0daa0b821bdc76106a10b8626887d8805f13443b08a0f06721c0c3b0806300ce0d642688ae515921c0c0338069005e1a1c37a84d1276e2b92017c4d100ce1d8400a8261141e2b94bd08ad50cbe095c8904017805e197400b803d007e0b8470b8a6e85c3005c26a8a750ec2280419c802f00c6019c1ac8638805f135400b8a7505c2005c01784d114f20bbec87957085c31d8400b8a0084c7293432f8a4a802f13543b08063007200fc03382e1002e0d6470240178df6005c26a8a8d05c21d84501806300d214dc332806706661c344ef8ad9287e098a170c6fb002e1354546876114060ce403184d50ec2019c1ac86fb09aa018c034853722d9005e170876109aa282c371802f09a2283c3b58519002e5a4c4e742639b8a1a1a00bc665002e1d8426a82e11416146437184d1141e1b2c017801500ce64fc4a488f30e1e197454140178ec213541708a0b0a321b8c2688a0f0d9600bc3b5806300d21bec29b801101a2005400b803f00ce098c2468a0915460bbc27b84f306f644fa27bc76109aa0b8450585190dc6134450786cb005e1dac03180690df614dc00880d11e8e0dee3e286412bd50bbe2688761141e1b2c3b5803d221a1f144a488f31b8a1c3c3128a0685c30bbc36782990986199401784d509a20b8428c8adf24562524bdf943f15a10b8603184d50ec2019c170835500d21bec29b801101a200bc01c837b0666195416084f71cf10dee367829900c613543b0806705c20d5437584c300d21bec29b802f09a200ec01e8fd321f238541bd921d245a248c4a487150f7e2b7a177c2e109aa13444f582ef13dd13de3b0803b0072005401e8e871d7e3b441bc82f51d890bf63eb869d0fd10b8617e82e1081613dc031806909aa1bec29b866500221d840688039002e00fc99a848d1546135c73d84eb1ced13de20586650df61d8400a801700ce01a427884ed05fe4cd4131848d22750b8627b84d505fa134456f86cb0cca00bc01c803f244a294417080b709e227042128eed09ae46da170c01100c61d8437d80d109aa019c486835909aa199421289c10022018c3b086fb01a2019401d803905c2264c1f18215040e3f1a486c039007e3d8426b8e7485fb135427b802f00c601a437d853700221d8406880650076019c32a82fd1e120de41e88f5685fb13dc26a84d115be1b2c017876b00c601a437d8537016e270448682f905fa26b4c41894127a926b626a876100c6019c1ac8e14921b13542688adf0d96018c03486fb0a6e1994017922514a210948dd465589aa134456f86cb005e1dac375806300d21bec29b866500221d84068803d1be23d0405b89c127aa25244a087d1312e0bf45288425220d13de031806909aa1bec29b851909aa1d84031806706b20ce48b642ef8d8200bc3b587bf0a321b0437584c300c601a426a86fb0a6e1994008876101a200540338949128222dc47987150e1e197448684f71aea11dcc41865505de098c7a3490d8a321b043b0801500ce0bc417a988304c2381a37dd25f0ccb135457084d115ca1d84509802f2ae2252447996290cba018c0338359007a) (ReplayFast.packedGroup 6 0x380e01a803700663f0c3188fec863719e418d4ad387861ec2550c031006e53c2538c037006616dc2e7855f0a762ada4f2c36113c9262e01a80370cbe18aa346c68d1315279629e87712fc65f441c149bb806a00dc3b7862c8d1b00c401989bb0d1e1a344f288ab031606c441592fd231a49524f2c9bb154227943678a70954326ec35d8e0315a600c401983fb2a3e1f3c0c287650efa06c45508ad7905a14f446497e295671cd439980310066062c0d8963d105526ee0188037006626ec0d88e21105d2a2e29e97e2937706240c589bb11562acc54584f715ad2ace56b818b115606244dd84251c465eccaf78ab29c4700c401b88e71c4322bca788a709c2f1f0c95297b29c2b1dacaa14e058db20ab41fb977b048e5da26d8c6c5121236c47024e03806200dc53886cb1c0500e645780389c0f1da429e97e3119622bc01880370d9653c2702c035006e1d9c3164e03898a1f0c96a84e2916b521c05d426382ea07ac131462381c609bc72c862285ef1e2423d86e70be2131c29f88b509e9004600882f6866f004419b4a538022294a6f8c011288533360088ccc9bdb0044b644de580224d9a6e8c011318937360089362921f00444874dc980225b521b6c01106d9067e008819e812700440494dc5802251326dfc0112a65369600893b09b4300449d94d9580224eba6bac0111cd935b600893729ac700449a649278022249a49dc0111275357600892ec9a6700449404d1f802249d2016c011005901de008807687d7079c1f596c102f25d2c03680ef01fa1cac58e86710e521a94b808265064e580c2184cdb9da645ac26b9160960f2c641988b0695d72c2458788d515d51c9e6338331184d0fae0f3946719b603d407d80fd01de079c58e8d1f086210b4a6383eb21ee0c9c943872724c1347e00881e7163a336c07d80fd00b6510c3959547033a5c04ca790f699b7580c0f38cdb085a0ea45154cdb8ef2079c93b83e3042a177c9be87ac96831d543d64a9185822a42157c2e7055e0ab40cc4b2f9dce0b048824b1d8dde60da572c26728f20a1c3d84ae18b9e180a56fc60f0ede0d7c497475d8eba1d4c3ac874b2e592b66108906695ab390c3e74ad1a78207540e19024959b1db4c944ac98d962d02504c6e51411276602389d8932f265cab14ac58ede3722560c17d2aed2aee1b492f8952f17c49e54a91806a34ca546c6c730252a0e3b4992e857f1a3c15f4a7d8ed6628253cc76927c11f9e02287e694eb1b54c7742d78daa0b5a537c7672911281e35e8a068acf1d642b3463b8a3218ea52dc7b928b5295e0cb986694a31db4c9148d58dce2352526c6c731ed292e36395d493f71dc44fd4a378ed261d24f7c6c72ecd14264f78508800f057400340cf81e6033a519c4971ac50f561b483d48193133c064402f895e00ba517c0d92de128ae3bc9468944f1de4a2a439f8ef20e7a510c04320b5287e0f29608943705ec0be87b094270594b35441d883a5fca507c76d2f81282e3bc954494131b0cb7f47e7842e1f9a503c6e12631147e371851e94071dbc9094a018ef256c24fdc3612a0d27e63b796468f071b0c93941df8312077a31bc7830c6d27ce0268dec93df1d2cae549eb8d825f3a4f4c011097a0a449a649e7ab164d74486401583c6526a003c1050261000e26b800710020294001800b0029277e16a91f493b303a46ae466589ae19924eac1d702ba04142cb895b165d273e4e790df21e2076c79f49cf939e470c0e18f86939f071c0e28f66938f436421a917e93831e4ca6b46978d321a5c29e943d311126b682c81c91f0926a60db8f1e934b06d482c45b38a8a16ca37dc5450b961bea2d9c04f0096172c3c985b2933b253caed926a932f004437992610f2219c4aae8281250e1de466643a38ef20e8a2bcc7790af2490245cc8b9125519ce3398eb29327020cb4249738022336a4afc59726b515d60be85752aed256e40588a30176002c23e495585160e54aff9588921b071410740cf8a06033a43ec44508d91fa656e86db13d11d1e2a287931b29190e321874709e91f6600887530f525b1c149944a8f0b00440498721241d1d8606586ff0842504a37dc7770b0119960708d1e8cab127c25391cc8acf05f42b395768c77130c37184f48c730be417a913685e73d4c7a482f31ec5158e3c9877723f10b16361829906660b122adc3d31a7208bc2ad8869231a5c74adc455b9a721dbcaa144d58ede0a746d292130866621a268cfe703563b9a228c025005206821eac77907ee0e7a1a8c35121be10cc8664351887263ea17ed52d268a558215ac17504c724743bc9902819b07c4a0440c9856a032404a40698ee6197432f87a90f2222aa033c5630e66156a032c885265e1fb44a693070bd1018e0088077033e0a443d540598da219e4aad403fb172221cbb6403d88a25a2201dc01100964942017c5a50f0a00a424740178ed24f3cba14015806e135c24f941680271a7435682e88023004400b87790ec200f401f801513f600bc503884d0c7650b43688013139e282c9ba866f1106282447986e11c6900be0088761002a27ec1b2803b005e1b143b3942b0316257a01dc0110ec2005420689fa802b019400a803b0f1e004417e943f13b2004c4f34015882601643b0802f0076004400a806700c6292c3b3826100ca29443728b1d0cba5e841314065ac06)))) (q (q (ReplayFast.packedGroup 6 0x4ff2538ca71219d2b767728fe50356435a47ec71f11fa488a2e0cff723aa479c8fb91fd1efa155c2e04ad78f264c02565c58f02912b265c6818916092b1e84190a30e1a42ba562c47b152d156e6568c350ab63362561c1d920212ade3c998610f510cd6352869d06692ace3c8866f0cad15be2b7984695535974b2f81a0954b1bbc394469b853a1b3c34d4aa18c4a128ca9a4a8f86be324218ec31d274e1ae2545c12f158929de3bc836907f25ae2539cffd2a4a480a538cedd1fb929b697b9048949317b49214861988250fc61e960327d2528c92f8c3f181e102c616833914aa30741708b97016e1e2c12b830110c24b0c95e8a49186d298e3b4925694c314b43054a4faa162392524cc41149250fc6078c3d149e307458b8c3f14ab0ce448d4a4fa87e30f49e48c2d181e2c5c61f879732222e5c1a985f504ae0ce488f85cf15c929269ef8c40948701ac1e8492f882a0d7c29f8147125e21d4a6f44d586c2135251ec371032a0fba516c261050a0a1c3d54a2388c24f64a5b43c18782165c32340c5818a0d14c574a1d86c2272a50cc46d08de1e042c049ff82c6126c4fdc5910b8927c66038c25016e2e3a4f6c33b066231a24f2c6170eea1d8a4f1c70326ad2786caa812f2fad277636c955a93b71094a3b49d783f654fc0fc49c58f2219bc3ba87aa934719bc964498b831648c24c2c74107ad25e63c88e250ce211dc3d485b70b3519363c8867126e2193489a496d918e21a43b8812f13f656fc2ae4969af765c3a4b1ca05255d256620792e292a71314aee93d492a3062c46748f18da61dcc7138e08919f245c9978065129a4ada298c5312c7d193614882831bd113a63269260883b139415086bf0dca0ce43e189491282253443188f311f6463444996bf06066104baf8917083a110421e80df09d209ccbef48b38d9e215c45780a1244d019e05780b1004232ca01cc03900cd1a363c985cf273d00e634688b3007236c453648b380722544539468d8d7e1a343f4c9410f851a3634687e9007222cca5d8a7a9167233c01c865d14f6372c4598a6727be27fa459d25f126a298242dc7770bae212e3c787ac8fd300e45318769151650c4c4f4725879a4a32315c0f90a6d186e25985368abf0a2c1e844df8a322b221c0c40f109500e636580391541019e3468067070113760188037098a1b04c6c8a8a80cf019c26f8031006a137436d86d713b6292c4f144dd806200cc26e89db12b25eac0d8818913ae268c17089f089bb1dcc3e794cb2bf600d401984dd12d227944b144dd806200d401b81b1147a286452587711492390c54586c11196293c45780590cf213741699884836300c4019818b15662b5c0d844df80ce00c401a803309be2784a6595fb1446290c1b0897903162accbee44df8bda0cac95794150db61fa44f189db131623fc45884df13ba497c4f8406792a6216c45986cf00ce1dcc392855f154a2b0c2f694f30c5623fc458861a8c5700d401b92230c5628b432e87a90f620e4cac0472590b61b5c9578724916700c401a8a6314e617b419d82c3282a215453688f11315216e4a9885b14e60cec0188035006e0b0c42a88f1119238c453686d7151625b43b88ab3143a57cc51e485b806200d401b86cf149653c445688b31192216c5458771130a0b0c164833b053a293c1fc8a2c930b00c401a924d1c6a2b0a4a9c32b0e4a00d401b89530a7a2544536876d0d9218b49eb97e292a325446f88a7a92a71b3c0188035006e53c452588b310b60b0c19783312c062b2c50886f32ce1019e2eb80670e4b1c94552960315551c96531855f8d9e00c401a803706760b0c97094f080cf16dc01a80370066019c3b686c90c5a23fc466853d0abd019e39285b7006a00dc0198a6d00ce2614460c8c9247d1c962db8031006a00dc01994150bf6019c46588af10ae0b0c197967b0676186e018803714e61b3ca78438192a60e0430d8add0e4a27b452a85d7155200d401b876d0d9218b49eb8a708e4b254c36a89c5146235d41a688c10e4928c629a834f0e5527164a985df0d0a294c49d954711831bbc57147658daa4e5c52989068c37175c2e785dd0bbe16dc4e289ed0c3629dc547461b8d1a173c55b87890bae2aa42ee85df0b6e139c23d84910c3629c446388c10be24ac230dcaa9006e186c01a87650eda1dc45638a31153e091c3cd8e031bde0e5a4e2c70315522adc29d868d0f1200dc30d803305760cec53b8a8f092211ec7228855119223442af92b10eca271457183530f6e1e3c1cb8fd09c8b0cec018803505850e0653b838093171af44c54e43806200dca789425151538d619d82c29c631db4ad64a77a4be2b8a506c7b12f0a1caa1c0ca0d1c6a2b1c7218aa914ee21b41c08a3115c61de47184a77806a359ca5b8a769c8752ec5714e358eea2b8c718c78f0f51388e47197b2938b17dc571957f13890e0601a8033078a0d7c3b8838089bf00c401b84c30d82146426f4a55958e37c45714a0d8d1a2a3c32e8a55138a388c5718b1727be2b7449b8a0c94ab2954563865d151e1a3471888f7119e24d455b8dcb141a61145714e318cba00d401b862b0d8e29da716c211042601da52ac65d0cf22b743ba8a8f0d1a38b44e28ae30f1e0b84abf87ad14aa28341e1836508324cb2716c937141a2b8c9ef8e2391aa2ada49bc415067224da710d8bb2dd1) (ReplayFast.packedGroup 6 0x3f2e35f95eb2ae13d16023804500823d126bbcd7705120b4c11087629f5f1b5cb974e85806600dc0188e849efb3df47e54f3da3ca125c8e94f07808e3cf20b0cf071f1a05847d74f7d81ce3df27e5cf7d01d6038c75b4fc781161442762c3af076e449a6e7cec51b9d03b613d826f216d0346074804302be5a94b4b408381da020c068954a9e27010c7894f2b9e5606f48044fc3867264ea7d5c5111ea31434266848e8cab03a4107883d107e1d6c4ec86549e4b010c7d54eb981ce3d426e7cdcf1d723c940ea90029e733ce47a84fb3836a06fc0e090989ed705947b54f3981d63ce27d8d68700560874b574fab808e01148144f13808a01047894f9da05e135c8184f99a1923d540de90349e1f43240da90349e0b0e1c3b14ad195a23d9c86f81bd20913c0e7818f049e0f059c0b2815d202936c60248db08ccb420c76b866522c53c0e78381b7036a3c0a783cf8d03923c1a762ceb91d8a070c0df8f0e9f273e4c8ff849d23cd3e4e253849923e53e2e144828f07393b3e3bc83cd0f5d39ae74a8ed51d9e165c7354f7d9efa03840748ed09efb3ac407290c29ee3357491e4e739ce63ccc06c8eb09edf3df40de90529ed705ac0af8f8e9ed3012407680769ea354f4a9c8f509ec30a2414783a29ce7038406d8e72891b12dc2258d930cde12327abc33b067230227a6c339180d3d2685190eb036a414a36ed183087243aa317c62f0db93c9e0b28f269e0b3c147cc81bd1f153ce606e8f388957013c25580769e8f042c0e6964a9e830894930926e9e7b010478e4e7181ba038c73840d1adae03424bdc04312f53cb682e81bd1f113c9e0b4815d203d3c860af816d1f25274e19d833913a5356e0238d5a9e330c7cab14f158db23c463ba9234903f24a440f95649e13127cb4a4575871e15d277ac4ed2ade56745194eed83d649c41314edd9dba3bb413e826f22513bb676e911704e6453276ec27104fe09ec8904ecd83d657c2765c27f30293b1e14182609d4352440164dbd9d4236f2762d00720ca06f47944eb99d72073c0dc81cb1e213ae66e781b7036a3c6273bc1a7034a3a3a71dc1b503763c824eac4f313a9375e1fc927c9bab38ec6eb8dd49c773c9480181d720dd35be0f69516966f126427589d495233b1c7e581a920ed27ee38e86db06b5113e3b18569089d17062798e768b571e3c3b987b524be2cdcb6b87d7261e084c108869d0d4e1bd43ed89630f9a1f3cb2995a503da07ac2fe87ad0f522b94ac289030526526468f837529960e1c2d7951b0ec6113c2e08b050c7a1a1c24a89fb0b56473c7b88ef31fe2413473b91da93f73be47c08ff920aa47ac73b92048b5716ac81a8f97204e3a6c81580eb02d22a422d5c1631ade16444fd85ab146535be8b48ef5221e44f40758a90966f1e3c3b987b5140a17b42fe930f276e50fc3d687a90d3a1a9c0bf92770f9e01bcb2d997f0ec65104481863c940b1e3c3b98a050f992c3e8fd8efd09ae4762586cf5509da45a2582ca4709e213ac7bc4b03adae2c3459b8b0f160a5c845814b7984ee09ec87e4003893e000a597cb2f22ad2d9e71d8ed6967f2de45a8926b16cd2cde4dc8b088fe30a749ba87f10f05283e1b48b4706d21d544dc8b391ade2d1459b8eb9168614647628b3f141e2ceca79838710b5283e1ae853d141e1e2ca1f88aa9d8b0da46b78b450eaa1d3492683870f5a27142db85cf11560bdc59e4eb98eaa4c3a6b7c369168e0da46b7925f167135be75c83690eaa35bc58c842731b53afe1e1990c9adf0da43aa8d6f06d20daca1f88ab04ae1e2c17682690dd6139c57887030d7e0ce48a3912306a63afc89e84eb09e6610496583009d7f22ac23b864b0c8e50b4961952f167d0c2612b85f708f60c2275cc7550fb52bc6206981d06d2103457887552dae2d1a759c44b251d3abe3aa874d0f5619fc34080769d4705540fb4af1881a0da420a8af09d3f14fc9fc97b29d3b063497e918d28e24852666c7751999302e19d8c0a9d231dc4a774e818c0e180c73dc17f01fa25ca2f2c53f0be6179273cc2a90c2e1b6435c438d8ef20e32184c0b70dd64c7418488790d3264124fdc16313f539de06c89d49ceb1264b334e6f843e0922736c10b094a052218ac0ff0e4212ec29b42cd843a0c5425b8631250e59641664e6b820a58c272ed59f2be1396e37c975c9baf06dc6eb491990c62462575caeb1619396628c8c5c9caf350c9278d0a9ca308bc9ce9351296d30b6a928c2c9c9714ec3c6949c9c933e7c83281ab1d4539163b9866f15664b9c91a86f72755283e3b6860f141e1ff42db88f700d249aa638c02318e1089611282649c87051472f81b5037a3cb271ac18b178938c64068bc89c4f344c6358c2b1936623c6874583ad8e160a701d091212a135c7514def8ee617b42eb95ce9bd35c5c6f64dcb8352069c7d94db181e201da612c11d184932ce77d90a903523fea34fc7730f6a1a7c3e596570b0131c6010837298d30284361829d098a43440c5870991ce23ac4578857265e1384bc887092f290a1e026828700ed25b61b0853d031658f44b64c418f221eb261fcd9330de11d261ec175320530de0c48b98971b2e349c34c2dafaa589c0a1879132113096a1781a0983b1b9437186e118e1303e297852900ed1456351869d0092013c28a4b978eda1dc465a4b8d8f2616bc55b87a90912)) (q (ReplayFast.packedGroup 6 0x5eba054c0d30f4e02a404a94a315b643fa090d0c721823ccc7d689d52025034e04a93b70d5a1a74a51878f01a61dcc3e793ad07c6060cabd83fe81a702a4a518095276e1ab434e840b27d22b6c17381210bf63f3479e80d3191e10a2069c2e101a50486a51809515b602a492f87030bba177c304853700da0f4487f40a98bae02a42fe878f012a4edc35387b70f42047492f85ab294640c434e93e90cba3f7c30081e715b60abc96f979f30aa3f0c66d8bd317620bbc5d140a9a4be180404a8fdf0b560604a5181e70bae4edc356869d27d21e3c3db821515b617f403682e704423c441288654812b175c92f870301521dcc04a81210bba647422bc5ef0c11089e2f786390c120bdc9e689a88243048492f85d701521dcc04a8775287e4fa42f786390c12407c9e68fd28243175c0548773276e0254356869d0f1e50fc17085ef080618e47d04095a76e1aaca1f925f1fba02a43a585d70eea611c22b87a10e9a1ab4a5193e90e0606046b7809501e203ec1ac805f05120a0c113802d33160482143c4f31ef503c630085fd1c7502a62eb93b70d3a3a840548d8081a74fa43c7943f13c502a675085fd0bbe4fa492f878f287e16dc38180d301523ed407880d52902375417b40eda022070485640a9a1864fa406987131d4217f4a1f925f0b6e02a4a40906905ed02a675085fd0bf63df486193e901a61c4ca1f80390bbe175c9db86a70d5a1a7492f8fdd0f1e1edc0d982e12b420ffc15d82e512064a7c3d595411d163c940b080ed041e20e441d88a1103a4d5414387ff014636b4054800b213a402484f85191ce90a1e19c8e6a81a7430c75085fd0bbe4fa4a51878f0e06034c1a98fb52a3e03c421480d5a76e1a9c3c787b72b4207e2069cea10bf617f4861943f0072177c2ee85d7276e1a9c356869d24be4fa4a5182ff0f4e034c1ff82e52a824edc353943f24be3f743c787b72b423ada069c2ff0f1e1edc38183df084a547cad0844f01aa034c1438dd51f863a4a06ac10132fe0354011981aa1873a8483bc5d70bdd41a619c8e5e9eb7177c48582d31f6a1eac31e997e9d6f3094356869d05fe0b943d3929f1e4a05849c480ed81da3ef2750c5dd276e1ab434e943f24be3f749f487031d6e3a84304853701fe03cc1738f5b235a46748a984f31ead3a8692f93e9294635bca1f85b720d2520475050699d6e4edc34e86ad27d21e3ca1f870305c2084c7438fa11f6b177c2ee90769f430b9cbf08b029d6f4edc34e99010bbe1774353925f29461e3ca1f85b70e063adc31c86090a6e03cc20187b7084a56844d482f69d6f4edc34e99010bbe1a9ca1f925f27d2528c3c787b70b6e35bc20184252b423a8674389ad05ed3a1e8558ffd03523bf2612cc251f423a848344c25984a3a840d38e86984b3adc7da43e987d21edc6124ed19da2430a866ce052b660f527ccd77f21b115d60be85749e7b3c040d58af29e5b3f347968f990e1a3cf285fc7a12e8942f64f29760a177036c0708e7c8e931d24a1d87aa9edf06ac76b4309883e0c2279ecf6f21d527c68758ef703563fda32acb0f165e27c47af42f18caa5a641788f3ca16f433481283b32175428e5638fcd2c422bca830d0a31ff93c3e0d2908e950f2a1c83042ff9f9a2b1c17f81a51e1d42d63b49218a15f432421a914e81db439475e90c920e203b47844e7181ce39c2851d0ef034a42aa82ec1a91dcd3ab60d58eaca06f417481a870d20a53ce638691c49d733ae479c49e393c62c0a815d04920560eb481b50958ee6536283bc06300be0d62835cf532066072483f49ad935a42aa7f4c3171fd13a9675290d49e933f3456381b51e92397c386905ca0033cac83890250396437a780ced71e021c3477b4f2b9e563cde84d81bf20213cae0dc941e95e73f64800870d1fed0bde57a8af315ee0bdc57d4f1b8ef20e4c3d54e3ba3f645d4386920a836f3cdc79581b7036a3c6a6eacdd51c763cc40de90109fa752044d44a1786725afa30cc7030c32185ccb88a169c7706dc71d49a5934a43ba749ca87152242d47494f0f9fb21c348004e8b8dba45b272fcf0f210526964d290aa9c8743ac7fb81a5214526a67e98e431352397a31cce8b21dd0bfe5638fcd034a3fda179c63905e60bfc8ad505f87e2101282acfd9034a420a7e6d0f3219139ae7358e7e9f8f5c04706819b1aba3f1a79dd02103aa3cea764d0bd1f9a06ac764503183e24dba816d0312065088625a98472f3e5104aad89e52f2e5fa411050278056153a771c36905713a9677181a721152a1e8138a87034e39fa647c40925fe1764a408c8f0672455485e81c120592bce57a851915e53a860d281ab1d4928f6b088a3d1d4141363db95a085ff0bfc88e5031a2960ecc88e502f8dfa0d647f6500d82fa555a783c0431e0d0bc632a82f12d313f4e721900c9f4b12d4a204ed19da206ac7e942cf85b60b3a745d3151f4a069c74550298d7e385a813ca871f35407e80f8aec9f2b0a446d84e999d3206ac7ca4c8f95fe323c577501f95fe2bec5778af90cbe0bba31cc63905e508961418224a02b49fcc1484028aeb15d4b2b4fed8d3a61fa7b5c42503fd05867b581609fcb1edc0bb95a09fbb12bc24842df85a20b7a75bc1a91d6d3f46b3681fe900f183c3088d4e8b831a8cbfa449d893a1702178c4a3093a471a15ec2bd05e2201a7e7c1772cd9) (q (ReplayFast.packedGroup 6 0x1b9c3214a478ed6543a509c4133291283e50781bb038e370a507ce390372371a4f1c1c1038a3c7a4e8cf3923751b7636e819c935310445a3491983fe5d0408b802c90a7452c1bc90fa8fff1ab428847dd896a23b2343cfff0d0e46221a8c351215e457236ec7b929611a1e1bc91148cab47f49069176873f0e7c2e092a28c335054c2344f3a3864624219917689a359646c9923c88af2ddc2f88b62873f170417286ad0a150e7619c833b18190d161a2834300ed0dae7f190d5034a422a17fd56304d20dac1cf42438486277217ec6bd0d862182076c0ed20e240940e690f085e303cca0740ed81da06d40dd905a855f43bc77e81a721550a1e6db9590812b0a1c8f04083a76e020c353878f0f6e175c5604083a4be020ca408095010605dc0aa80211be6020c1ce809516ca50fc7ee817708ae0bf40aa802704d23d140d9878f276e1a9c7f287a50f6e569c15780292c7240c42fd8af31d723f3417f8edd0066059417844578bfa0aba1ced57f29010bf69ee94811f9e61da157c095055e03dc04181771b6e0552157c08302ee02543db870324be4edc0aa86a72b4e17743158e3a81070abc0418703012a03dcaa982fc860b07140e08f2285fb4fa407b835305b20c12041d25f012a1e3c04193b70d4e0e7415787b705fa17ec22b84f31e5a1342279c085217d134604a82af0f1e528c9db86a705fa497c2fd8457010a020ca1f8fdd1e0e102c9f4803909e613445f08ba5083a0ce45de83e322ad13ce3c787b70ee65d12268c09524be0bf42fd943f1fba1e3c041833288af497c04a878f01060e746ea943f1fba4fa4157845715f62bdc57a8aed08f60ce47a7916709e2459222bd25f012a1e3c041839d287e3f749f482af1baa115c5d2833908df41548644457960a390a17ec095073a182438185dd24be0bf429b439d812a03d40c082af04290cce5829967148d0c163c793e9276e3ed4356874d07e6636a11ec23d0c790bde06f80eb1ea90abe04a800d05ee0abc2eb80950f6e3dac0fc80852aa65b8403680f70f1e18642f787732f5d0bde04a800d012a0abc17e8d64855f17f49db94a303ce1a9c212809505ee03d42eb957f287e1edc64e80ad2a36009401180211aea0aec134854f060a0a44aac828d18e20dd41579174860b50fc04a80f50bae327417b8d7524be18047ee85b71c7635ac7c58a7323f63e1482c920923de3e4c06f89d485fb03e430442f7aafe07b4b318b64855f45148558f8520b20bf48894295a04a43c40eb8f3e84cf0c74047424187c643fa113c0e301ca45b20b0c4d121b104869c28e771d5a3ea2080c0d30efa100a078c02908dd034e532840281531094c8887dd0eaa537204ac78f012a1de49db86a70f6e02a406980f131b61ab41b483f3023a43dc51383cd0f4e1a742eb81610242409ca5440f1a9461094054878f287e4fa409080f1020217ecbc589e282031edc3c793b70d3a1a9c2eb809501a6058407887a71e221c0c9f4812106a606cca51925f01520f341ba8f7d1f9a3c045798f3d02ca588456382af020235d4107801d1076092c5978ca681e3034c38193e902420d4c3d380f082c31e9c25a9441308e0e24aad4121a76e02543bc925f01524fa406983cd0d3a1f3c2eb86ad0e060b9c8179575323a03ec22b40d381524edc04a8779073a1c0c3c787ab287e12f41468687294628ac9f48429048e1a9c7f2929f01a61c0c1a990fe81a71c0c1a982130bfa35d44e9902c815302543bc85d724be4fa4a51878f0e0602a41a994cb07ee10a47da82130bde034a06ac6bf0d822d52054c0950ef2175c9db86a70d5a1a74a51840b27d2497c3c7943f0f6e1c0c11385dd0bbe090420285ab320217ec82680a928ce11440c282af023a06ccbcf81010a9e06843b1838d00460064b2e83871d5e09a414a865d01aa1c4c5818a0f2462220c6b38919167d0356a1f925f1fba4fa406a86dd160a3d5a06acf7d1da203548b18ed71fb2284c8bb40d5a1c20482054c78f276e1a9c04a87790bbe41341138703287e1a7435685dd048210142d599010bf63df41ba80a909e60352054c5dd012a1de42eb93b70d4e1e3c3db94411e0a02a206ac5ab287e00e49f4816104ce1c4c3bc925f287e4fa460e94a308161e3c21480d501662c0c14c8333060a217c43f88530f0608a41d1835d319a283a133cc25150e0ce419d9389067a27447de90711d7a3c2487240a98f1e02543bc87ab0e06497c9db869d044e50fc35685dd04821014c8085ab0bbe175c35393e9183a528c20587b71bae611c054844f01aa1a041ae826701660bdc5078713160656dcc66833324b90bde9c490b684831de417283910482091c34387aa844f02542eb943f24be4fa4a5185b707c60fe421283f729020bdc11344f38f4e3d2485142f7a9461094a40943f24be4fa42db86011ade17f471d8e870cba176417b8aeb066641aa1f4c4c71a510dce35f96cd313d0abe0f993f2844339c473940a98f1e1edc0bb81550052046c08c90bc812b088404a80a90bae50fca51870327d253d44858353276e1a9c34e878f0f6e17bc3b987cf275a3d6c1f4844e8443528c04a80a927d2497c381822101a60604ba5422183ce034eaba991d0c1102a6a5180950bae4edc35386ad0d3a50fc3c787b70e06034c25e87a1023a02a43e783e307fe0b941468687047a0dcc08e89e52e6a) (ReplayFast.packedGroup 6 0x339420093ab1c4a22ac308847b126a654ca5984f504e60bec05a87d10cd5139666d8c811a460a8437597c7081e220c27287d11a15336e8348c770a7e062c48b8cd1910a1fb4c588cf899971bcc36a83472aba1ca432e861d8a2e1872060c8e104ba184c6fd85df1aea24ec1a480c115e5330e46d8d42920b24146804c859106330a4a8c8db1a49241620c9822817341ac4a880b919be3344482957f18c12416a1f870b11550fa67118904817302e4696908b1a9102e6abf81b3287e528c01c840b19960fa452a80b918e90fa669483e9190a14fc0c585f129b5332e6a28a5518fd25468358cdb12a2337466586e30d7e020cabf943f0f8631644558ae512920ce412b878b265630748a384eb0c8d2546abf909d12a231f266dd06b19b655fca1f88ab1a76333c6fbcc5f0e171c2cbd94d3ba87e22ac9db86df01061afc5728e170f1231543e182571292451c8a0932b2fcd1c2e12b8df68b371dd43d4451f80ca5f6a28ecc792e4234ea27dc51913d61c3c22c865d0cbe60146a140b988f61b9c3c486110a7e17c42638fbd11ce239445b932b11a213ec27a851f126a166c2cf870b0a3a198cb7a99253072202415380b8a13f180c109861aa077467c8cd858f207541ae8358ce11a9a352c84ed037231a5f6a835d06b213334c4678908b9f7a4206475932f2fb541be8c6840f304a625a835ccdb19a640a46775069831641362f892592fb5336e29f8cdaa08b091ccb24fbd8be23ef281bc9412b5d3ec63c8877525ce19bcbaa89c50c264eac1458fb0a0630cec60e502f868e4cf4c619705001a49842e04925a5862494baf502d930a5ed280ec53f0be240749b25027878a5b6a811c3c5148d1076207841ca0431bdcbad501f8f1a4de280ec7ed30e5405e3b587c526f2250434a97a6a0273f5c2008679005611b4804c0750f61400e3b589529fcb131c95c97b29fc718449bc4fd78cf2016479287b09fa7037c90f953a9fa346ac821858f236507de3bb87ad0f520a4c47c949925ca05fc0fb800d02413f36c1a996b292d3ede2068fb68c8711ec3214fbd83164a9a7ddc53f31613e9e2068fa69f73034cb5d4fb786ca1dc4a84924910d13ed612999529f5b1e443ba95c49f4f14fc01f4fa5856662aa7d0c53f12a53e7621592c69f274cbc48b48c3878a0d7c20997748cd7129c33588c30a4d3e3e37983472e493c3e7f38f0f21b13e2ea6595249efb5434a924f7ba71e43227b7c3fb2a453a0e0658e829ecb1bdcbae49e186c22784a7d4eb5a54a4cda741c6ff068a5312724c7ed129656ba6e5ce491b963ad40d28e82923b24740fc4f63881e48927adc7a727293d5e58190c89e9f43647878fe71e9315c48d74f459fa207f276ad0811daa06a47eb40bfa54202fa355c6a30d561c8a79ec7550f553cee8249181076644e2579c653262127464e8915c941f2bcc5078f009da3418c0e690169d2b3a5476890dc9e73163c2c5901c9dbb3b7483281d920053cdeb0193e92b093cd65768f271f6d3cce85d80d91e7d3cbe8658fb906f242ca796d8eb25e93c9614582488cfb5cfc3ab82910f5d10d621a90d28cf719f433d80769e4312ccbac4f1fa10e10e48414eb99e3e3ae4b774f1f8de21444b7786711ea13a567688e949e2315fc25994749e13058c0b4816f1f1d033e06780252d413c1e78381b91ec93c1e84c81c31e5d3b467688f369e0b1e8cb48413182d204c276ec1cd03a640620e7d0711e7e073c86f4437886e455a768c1b9036a411a21ad18f086a45f275dd1c3037e416a75cc4b10a193ade0828f429d5f4d74a9d41bd837a3cec86d4ead8cea1e442429436847b1b6411e4ea1828e40da74cd20320b216448f74e95a0de072c811495b8b22256a737c2811cde5bf2749c7530af93a3637f8e789d17638c6314ca98ed21d9c3b58ca89cef1a941934e75882e2c02739c36130a51586a128560994f0f3c6534e718e961d4c3d44e6b94a61ea2392c72527ed2a8613c8aa0874b08ec1d24de5832a5da411d8de48bd71fb42f54e438daa4bba71cc6a30d561ca2044d513015e15ec04485109be73ffc77f81ab21e1376e74c90209bb342b477f81a91ffd375e6eb8fbb1d7606a48374dd79bae3e9c0d38e8c9baf06ac0d28eaa9b6f415cc0190a8837b36dc0df81bd1ec536de82281c31e3d36d6024804f0a1925a629e9330869f47bcad591448697062c4b4434986920d2c03b434d869a0d3c03b4d81884a57ba48dc3311235359622c840083ff07fc1f181f899b7062c03297c29987103cc664ca7879a01da647d4fd12122182638d51b1df9309610b934686331afc96795ae861b0c3418c86b893c75e044f19057037a3e0a60ec6bf2d9a56ba5e9c6e117f92e8e0e88f3496cf07640ed8f2296cb2d9c7ec4b3f967e2d940e581cf1e452d9679881d520212cfe7b390490392426a582c07f13cd2c0e7b78fd8958f3e7474a4a0f83522b1a4adc92912b6208a333cef303563fc2232c66708c90c165078ddb1b6a074c6ec4295852a0c146614af5a38241640ea8f84921b036c486400381ca000a4f3c0e913cd0bfea3c82fe8e931d443a445658aca3e924fdc29113f52a3e1b28a8e8a631bc42984997809a265a143c0f5050d2bb60b28f2095d712cc23645678ea6159a30bc7932969090e3408242889b185c2264a738eda5c4a532c03328c51fbe37587ee8c87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac37b8088858b06c461185ed255e332434e80a101123bf211ac12f1d1d06c667086db32024abca65852b0362530c26785851992336411a840b0a7e324409787710f1a5424434886f25fa21cc46693c532b6537a11ad8810e6e5cc20d8ccd9085614fca658c9118c62a3c09787710f1a0f142099775312622ac2aa8d84821b00fc92f803f01721a6c05c810d1a9606c461d8d0b042f0cec09341b183161b6ca6592af196234dc29e89e13162342a093c29d2f22214497e918d1271043605c803f0a1e22cc4b6853f0316139c0d98c2b0e12344c53f8375021a31ac09390810bd1049e0658d130aa2130434a923d2d061fc4be582290eda343c36b884c821b0cec14e81b10a7e062c372840f122e5fe4bdb8881110a2144463885f0fda0b14b9b96bf25822ab410b80792ce609b434a84c9101221243f1823506ce049c086876d26b2164c2ae496da9961c24459d08121a11c2629f8c9b0ee625b43c38fb68a1f02e401f898d0e1234fc6898c490bda292428780a12a360d4cb9e8ed28e132634459850f186a1c24680450f8ee617b495785d714921a8c33a850e9167062c1a9973d1166340463585ed081e10ac8ad498d8db64abca658cad031634047dd88eb265e5c74a7d4903b09260d2459cfbb0e1223ac7c98c148e131b0c14e818b1f76131405087088d371b4c295c52b316904de26281370d3514c69688c188a57241c148852d1b6a14ac2988ad9069918f656c8a528a63241c29682b10a564b6c56c8a531bd200f429845e18cde4fb22c2c0cb0bfa17fc33a8f510a1a12c4804403f817200fc2c2957f287e22ac31e9603199e37dc66e4585807e02e42f0858519a633bc6708cd90a76131c2f8898d11ce239446488af1c5633244818ce50802016422c82291d2222cc64894cb1845240e2308dff1d22308c1fe8c908b0b178401f80b919a633246708cd90a3217c44c688e7115e22dc4f58a8d0c761164672847b32c64fb228ec50914b100fe05c85852afe2a5c31e803f0a3a5fec475932f0316528c205948292032404c1a451da87e580c28e8d34807f18f4abf803f2c0631ccbde8cf6807f31b468b84190a7e062c01f8cf28c7b1c0c041943f0f6a1dcc3c785ab276e212c3d486070c161a7435395870a6e22f49fe806b2cb6240c227863c952f1e3c4b14a598afa427c30345858172178452c94cb152e3344cbd8d37186a062c263853f053a5c742c24a979a3a33e4618818b053a0d9468c4a5db2f634dc61a8d010a7e39624f0c8eb265e20cc472886b13c129663b98a591a4634dc658853d14b929663b9853f152e2964668d0812ff515862308561151929763b8836103162974bfd4a59994a33e40c5896d06c21dc452c8fba952f14fc656997b06c2062cb8e8dae94bb25b452cc78731bd15563b994d90aaa1ed47c586af1f5a30b250bc7731f71178605c8a1729e617b42f093d306561df43da85d7280614242c0838f072615b43d8879132fe186c3014a17817217b4506c77d01a653ca335cc31306a33e2268c60f324d04de398866a817302e492f813719e202e492f84d0886b062c21a47dda1b23b9c0d3908e89a304dc26846758dfe1e44bfb86748e7b1de466846758dfe3ab412e8e2c8b07143401781f8890b1bdc24286752d39096e3c8867704b6585a287d8d32672457a268c18b1a9a3e9c68a4435881a00fa12ec25d0cee5d6a09bc0b924be04da1d5c2030c150d16150840f142d04de05c81370a5a36d41a283ab19b20c6c56c876519ca323c7078cc8875702e409c8136868b02e409b813907560ac41a243ab8a5a36d469b8365081a1da42878c3b15b21d921a2c42b0a5a36d437885ef0e7a2b643b28603080a02243ee918b08322a5a09cc139056314b406596ed1b6a2b6475c852b069104e62968db515b2175c3b2940514a6283209bc1371a9633bc206818b0a7e00fc689413781724274670813719b21da429d94cd1292251c4a688af10d6224ca848c910272032c66485ef1c1e46bc6728a5d080908eec9a93e511b504e6670878d18c610ac20983391c7a464c8ae8441087a4d6420282d91dde0eacb0d9048826f427467080b909ce56bc4a48941129a14fc47992fd112610d435f8ce10f1a14fcad78cc914b21bfc4a4932b115e04dc61184050112635209bc5d7280a1de466480cb19c214fc52f82a914ba3394537835d04760ac429484d1194e04dc2c187b11ee204e46cb8345316d0ac606593030a1a35746c98136847708ec15582b104a64b644554a5da08a50b422c8e53120a2a2252ccc91080638cc9bc44358aa2297452c86bf18c610ac2099629067261042538441087a03a4101820b07860f249a597572eda175c0d39159086a35ac7744cd1994e1eb254bcdc118f5241628b850c8fa305d4ad0473d920a31aa39bc117034113960658e83055214a4b7e850d04a65fb205cc0b92c0602e4272873721323532196c47b0c2214fc9b28a971fca239c059829726563ed419647378de61cdc6708cd32f66239c3f688af1296242467286d10cf2100439184591992145c544473783161cdc69184c72f86221499787ed129a17a4685873327a91cde29f818b209a3344bed44e589ca33c42728c8d1a9a34c47de818b1f2623aa335c73d0e6e1cfcc6f85e889cb02e438184e518c6338466986eb0be2131cbd988e70fda22dc995894b1212) (ReplayFast.packedGroup 6 0x99415b81852eda239c472932b1c3e36a46a9865d13b9015637b87912fee0152060c0c1007205c400881b10f72103c0fb82b3084221943b086ff065e27cc129828324364fd4b958409059e061426083671972352c689876b1f4107de00880c1081e07dc65c8d4b1aaa1daca46853f053d07de01c84e7036609540fb440f8a5a04e46da8ad90eca10242f791ae818300440d886f70f225fdc02a80c08757121c01640c1802203041b9c52d2bf2238433886d52dda0c4c39540c18f22004437b837332b22a6c0608c9b196a1f0c6288cb90826383c19c8cad1d7e24c2060c6f732b252344a380c11a96354429f80b4818352344a386f732b207dc813853f01810dce20483532e7a455a1b3c4e7036656bc4a4894712822534995886b25fa224c55685e90bce32c46a387330e7217e41e295430dc21394322864706e623bc221827902b6276214fc94706be56f212fc25708260d7c1e2972284ab56bc4a6889312824bf44a488f310c614fc35f878d04aa321c7f18c5084ab1b9419c98412ebe104cc03843d088203a425383c907960f147659757196e2024bb682572a760c0202acd8f0842032c3b0867504be01540fe41f79962409c64040c1990602d63c68e1e80ab065c48c84871ee100460d882e10362015405a84210022513c62581f71a2a1bcc6a68d310ef22ba436784fb0182355a0fbcd4d0a7e34c42f8944f1896356472c8d148023108400881f71ab20acc3dc8d1506ce312c20483f101425ca20fbccbb1a9a34c40d98d150dc617c4263853f05da4f1428c86c111ce239495688af116e21ac4f5863b09f2125c23c8a2f1012226c3c68e1f2a12119a05ac055016a3534698853f0be207dc12a93c51a29095669885f10a7e239446888e72656323469887790f1a2a9c4bc8d56816b01546a68c8d03ee34c4bd988e510d632ec14f8d310aa25ecc47288d111ce4cac45b85f10a7e2b9c57187770bae37ec6ab878908f624d4ca98e9f2966167c2548255016a058c9a541f79a6232346a697b311ce23cc0fb8d14853f54246a041f799d235620d6c3530812455a02ac1b100aa004421081f706d2513cb958197035a348c61d840f1a960eac484829f1a850eae1b4972b1a461084a278c3b030a131c36680171a6e25244a588af1062175c68580a12fd6484428b83aa881f1b8c19d8c1d0a32342a0d6c3692e56065c0c28421289e1de400881ad2f661fb44a58909081e1bcc2108011053e218456786cd018213ec6a7440f8842513c162d5af266e31220d6ca95153230c404d8d2f035a1fb44a589091a4a0a7e3688585080106b629f85bc81371b3429f833b266e25244a0894b129a215c47992fd1062224c556976d0d321a443c182c722161c5413c809b094e5d5c10581ad02ce110a0fbc1b100aa10846c782b303ee0fc42048185032e4fd4b08835d053e32c46918abf187600b491583c5129229f44578d43089a342c9698d4a853f4fd41ae853f058a5ecc3f6894b053e1e3434542c58a7e329461886cd0f1a405a0fbc1b100aa07dc6918cb1084200443dc82c51a960d9ec61955d068e4cf4b828679001a0e9c2e042c58ed655c44a48947115e23cc4359509081e34da0fbc42103ee5ecc3f6894b11ce22dc2f884c7058a3b64aae86890dce19c4a508cb6858b5ecc3f6894b0e6e64fca5086bf1a2507de65287091a5e1afc652876b08420b140c2972b301a1d5429585d703ed0a7e99b8c1880ab06c41b38055053e30ecc8384c919010a7e33597b30fda252c14f933718290a7e33597b30fda252c473932b0be205c43bc8555121221845538c450c261e449738453144d01560d8866b098e05c41fb8e052ef6061434a8abd157232046a1860f0d8a242400b89491282600497e82a3053e17a429c85410a86289c00788dd1a6e32042eb879100aa2b946a38257225d1a562f891b28cd7348c34a8c31266e348c34a894918ee215c335485f88261ba4a4b46958a7e3814bbd8d25030a24244a092fd0b7b5db467c43b5a2660ed48214555898e1b3491486950e66239c9b2436786ce15546588c810ed616f4c9f8d0a8b7b251c43588772a1234dc2eb87771bf6351c308885f08260d7c1e285bc90bf1ce4209938a8aab217c6288ca52f66239c3f6932b1296242465a8ca508024eac712855490bf4074384c709327e33e2384c9470ed614fc29585d70eee0d7c6fd95bd1a550d9e3848cb11a4632041b38d4a8e131c246528737a05232e2384d01d18ee409c697468b92961daca50868b10851a5691487311ccd164ea27835322b91616bc193048adf10249fa4555954e32da295cca51a3a33e409786cb0a1f0d7c81144fb8be21b9c19644df92064f12264c857306a342a207d5431a1608a435f86e30a3213ec4f58fcb1a8e1894cb28d4286cf1dac26f8d0a861b02bc0589513004201ac75142c58a7e385c4a98cf8836300fc92f8068821b181c2be81ed1b26290205cc4c505322452034c10d007e02e416281b118463324050869b199213141b386ff011233640349415320233943518461187e3bc2034c773199213141b386ff0112032c6118cef0676336452f81711dce3b5c1ff87cb241e01a418684cd0c6e09141c88c0f06b627140378f50861b1bfc06587b50a220c34b298f4480d333246728461149a3bcc2b7806886cf308c677833b18c60d4c50486111ac2)) (q (ReplayFast.packedGroup 6 0x7b61058d25194a33e4618924f1a39030600887c90f9617b40d880c32bf607b432680390e0608cc11a82a30a7a0a7c26386cf03fa32c465b85f10dce030412d8c5083fb493c10681fd1a850a8e263997b1a0234dc69e86cf0dce030463d825b88421bcc1964235898e306461d89f5186a30ac6228771025e5ecc2f8847b0dce239c4728969116e4cac46485b90b7613d449a995314a2146c1399534846705c46528cf918623474695924f098a03046928c77080219e49828f210d5507f6200805908b208a44608e9083db1f243e585ed2bf61ee40f681fd046608d429e829f04b632e41068d4a853f342c1068c9a84b74b4c72c88ad0be221aca848cb0846b297469f4233983230ec61a820d949e5eca105d52114ba14f4105820d2f6617c44728e5910d6542464d420d9cae32c2105cb97183230ec6158861025e14642b041fd82e21ee46528cf918623474097924f01425eac6928185046a546c186983308423ec438041ed82860504b1387490052009cb9c8c2c835b02bcc7a80b0832b431483f81a71da5030e00881b101120fe41b495f52e32030c15c8353312a5434a7981e7140243fc488816081871de4a724089802206c4061869b2bf653cc10580892e7a0d4c0d681ed03ca06540f387d32c2217fc6da96ed1aba1ffc99141eda9e602240f681ada1fe589c76440c383620044afd8089018504e64f68c28821b0cc461c408981121bdc09c40c383620044afd820b0186084c0d6973d06a6043435283e7255e07b6b278b64818706c400895fb041608341f383e103fa07ec0618053035a5cf41a98a86835b14b436986f1316a0d5c391410dabf6082c1a9973d04221ee40d9877304b604341f183e503ca078c93f81ad148207b47298dee835b1dcc12d80390422084c0b884e703666404b2985fd0a1a2b947298f13053e1eb43d887870cba12c46f6803d0466583435c84c5100e1b7c0d68c1518a24dec641429f86a605c4273807529320f447328f51276a201c35c87870dbe08cc26281ad182a322c0508f00835b0a8c60c8c49035a31120f6c0390ee6139c36b87cb2dda29042948601276a123c572878700563c4c127823303da456c81993fd1d8908ce6358d111a2606b464d41ed9da63f54819911d1ea60bcc87d917301420364a69815d046504363b9821103da17b495793d31bde175c284869f021a53fa0f6d5fb04160d4cb9e964f2eee1dcc10887cb0bfe17f40f683f50eaa1eb4a4c87a883db082c12d8ae506a65cf4108821304061ee420583df03d607b42868e53053e2a443d8865d096237b4b068e27158e605c05083b31d810a8e367829912010a7e1e1807529320f44732843b276a283c403888d0f0e34fc65c948519c5096e37b84850f225fdc716867704b628b4810420d83620044afd829f0417082c106429f80221a6c0d880112bf65cf41a9829f149259247ab429f82e22a1c02981ff00a607ec3dc877314923df461693930dae13fa12ad6492f15089631c83e31dd507de2f690ec8273546ca89857b2e4e160c30540118136497c00840c18d9e184414c86e91201026e0d8801100aa026c2968db50de20da43bc813903ed026e0d8801100aa026c060820d18260d4c6ac8c8d1896104c37282251aae3f3468a42258022026c37b8d591896345404480a11ac202842628a088183513c70280c1084235646a98d57191a36ac35e89252d9d082e29680cb0ec24c0c9c8928b0d5507de2f798c70c06084c2ee8d750c7a329c39586ab0f563d8428596350052564204dc055002206c404d852d056204e418d83731b6a09541058949115e07dc63d8c6b1906305453986991bfd082e64789091a7107de42b886303ee30ac61a8acd10c107dec1a885f1a21026e0d882250362082c1a9973d0ef2139c8ba82c5129a07dc4498c8b1902284450a8c150136061414f90c90882110c2fe840b075a0f0c3d687b1056e448c3c8998c853f06141019055034e586c76b951303f107de1a9973d22ae25244a68857112607dc3668299058e104ca37859308820f0c1f181a71e3d07de4a68893129223cc995886306a65cf48ab8c3b1892104c37296290f1a164c220865d03ee0f8c82a8c450f223c6a105c1b1289e0fdc702977b0182102c0c28195032e07c40f982ff00720aac789913304163204641878d0a7e0ed4537420b9536082c12b8d5484ab5dec19b8254841b10840658865041a1d82060d44f0842030212ac7b9055a0fdcbbd86d51bc9089621080cb10ca1d84a27820da41e0a0c5e18f4484171b9440384e72b5e25244a0894d11e64bf44498339308258a421e84410a2e129c0b5827f041a36d4bab87e5005a5db4c7484450a864ee2060c6f70f225fdca27977b032a065c0f980c10cb60aac1d540c187ee0ab437b87912fee0da4ab1995107aa384412d83cf181e5bb202ac0c1002201540d841f78672095c18083030c8e02cc3478477120a1c5202ac055081e356202accbb15ce2b8c6a684e703661e3402a8d570dc206b4646842110ca1d8411281f71a2906b637083c506be0ce4209896704ae198c330933f2e4621e443b82a310c6223c180843b041a082c45a4055997635343c6870300aa323419c853f035a323420986f7078a0d7ccac8d151aa6183c3b78adf13961ff444688e510d210ecbb681a506fd07de2b7926104a6355c29f878d0686) (ReplayFast.packedGroup 6 0xda41b9490586d2514cb868a0a9207494c66c4901901a41c245ac5f3031222d2477cd4d1806234e0c488c1840e1794a3e81dc916b52f42f28d36915706245dc489fa94e1f1233ac67516fd225e35f86cb16a5223e44b852490f31c2458040b996ae2c5405c8b8290df1a94356872290cf21dca744137831604da42fc6f32dc91d06bcd847282830504aca84732ba600a450d813c828305040a180290e8121660ce9858901717cc6a5474180e611b2326c7410c991ffe58087090ded1fa65ab8b7d1bfa2dda0efd82d28fa077a3ecc5f31a991a7e5f88c030a7e1a7a3e9c71b1ca91e0e1038189329506de7818557036d19d633a88aa8ea3062c81645e783121794c1685e7098a33d23a4d2530fd11ce63b598ec8d4f0624718450f86ca062c21a840d0e6650a206ac0d50e6e2ddc5c48b570dee14fc26284570d4e0614091961b13ae60242ec87390a1e2cd239cc171144e5dec3c88b1514262e0a39bc7770f6e1e3ca5d885b0e3705c40bd941b1e091a9e5c48b57098a254c35385e88e1317cc5bb4701a5d2176237bcb8916ae2ddc9e893c70d4f1dac3b387ed166a2df44a5942d266e2c520eec41503b91a7e5ea900317711a6e47388f32f5102fe058976300da02fa34acdd51fd24002348cf0f1ad60482345ced10376070480244b19d2a3b747d981c709611a260b8879d073119de96697a8817f003405780b10646008c05f41b9837219dc3448ba320c91a260dd81c51e5119de78390dc8ceb263c20e8b248cd72f543358bea8ce7107459c466b97ee236c601430b99362f546898d1532822d5a110c221270109a67638268829f0c2c0a745d3812e3cca2e1c5d30b85097637c825c87831e341e04667889a2e32311c0310c4519863c6892e8cb700d4550464d8f12234a323c74b0fb118f624d897a8c7717c474f46138bee392a2e1c44d156d17063b68a22897303fc25c819e8b7b07a4a4d45bb81f232744b945b987220b920b8c7510d4e1f5c0b845b1808208522cfc6ff1c410b5616a95d08b27006c02e813c853f3be414f8ff88b13526c0904513a846227c28945859f865fba2b7c7173229146e81583af0a3515b636893412c561caa0e7c6251849070e2b68396829f1a940a741b9839e070c0dc8f308ac33a6c808854b83523e5a258d0191d2e069c803430386b60d42163c0410339092696493ed049200ac236414f844609a202ac77d282a5072020c055060601040bf814f2932185a0a7c0550f260c0c020817f0962173c10983d50096053c0f581e303d252646ca88470e9a60a416344b180aa0c0c2b7814b0f2601040bf80f50b9e0f540f581e312165264af788470e961d343ba85ad305228a420184b1232a5c748c844b18bfe1cac8ab91a5236a423cc31870d2e150f563c985af089a16c40278ab70fb10dce6d083f484432b5c2b18747096200ea020c0410b9e0152020c30300aa010414783e1089a16bc027860b01fe590425680770b0a1ed43c987a913f61c84b19929080830c0c02a860b0082012407985850c2e0a4c25d897307c2406c281893d0a6e1c6c9b840418c0e182c02a83030ade052c3c985610b0e16143b98617052612ec1f0891d2bc616bc2d896410a96140402081ff05fe49343e78e2b171a1c6a020ce8507aa1ed4110984b0da61f2c36b8ec91b2e0dcc02084671dbe09bcc0745858c0e015418185ef0adf2b5c2b785628b07395424687468ac30c0c2b082ff2aa5158618180550c0e003448e82930ac115be0a694988ac3185c2b185ee84e709cc6ad42c7880638dc16782c68aab07fc9264543882631ea2a0c6f30692219a295c66721c90c0e181851d00a900de01980371fe114763c985cf2991146e1db912a89ef0acc99d430380aa0c0c27b804b029a173c49987b10522024c2588e2d19a913ee3a68b4089ef132402a430380aa13dc3c985cf09921eb40f181eb0e9a60a4201830289ef01542e793810bde181a27ac6851ba11396b708160811317e404488ee875b194c1d643b5876a3772264c5cf270d125e8b48f5522c63bd4841426984d20982247c6a52589121e37896ed0e5112167c881a5201509a6339826888f303e4bb5447789ae311a233cec31f9206ac85c43d595da0f52229c5af009e36fa1f7c3ef1d6628f2226c7450e9616c2207c0df07cf13c4a9d43ad85520eb4172414b80a61e4c0a543e1829a0f4204ac09509d613c47ba43d59e4e3cd40b18f8c876b0ed474481a71f450ed60d581a51d4d0eb6a62929f0645052e980814a875713c47b9437386e6434a1bfc37f22f5010602180411e2d0dfe81c83b322590dce7f081ab1dc10d9e2a298bd30790d5e25285c28297050c0a0952502950b1672a864b0e8d01561628054868746a42c89040866f1d14c88432d815206c2186cfdb210e06a476d42c7858e423a181d19322fe10cc8ab430182f24fc217fc06d14850b3e0bc9656858f41747f342c585c206c215cc58930410226405967280ab022402a41ed86725e3a060c41318c5022606094f300d20224afd924d1c5607b212fc78b0dd2097a158c85924210aae21591c285471e246dd429f8352429a12dd2a91bfd08d61af94951a4d08ce27b81b0841b06b4830420bac9e3a1a0fec58b0b2e40f2061c67f08d63c52060c011018603040fe832b0efa50546f785d70a3907f600880c10362030ca0a95fb1c12))) (q (q (ReplayFast.packedGroup 6 0x674353824f29960d4429e977311d620ccbf2843519210d461038cd9082253da127c207049e14f4bb988eb1066484421a8c22849f081c66c8c350822511a0bac05102ea0c542f684b116ae2db458a8b35170e1b04262860b0a2e093c5be84612bae488a127c05102ea0c542f684b116022e1c5ab8b6d162a093c3e4860b06761b043da83512ee6253c0c288790f26185c28e867d0d020ad472f43518c16145c02883150bda12c45ab8b6d049e1f243e584c51602239c47288af10ee136c1a8845916ee5cbc9f6851d004e5c043c294071cbd0d46a748b34849f2cd458a8b012e1a49345be824f045e42c44f781bb266505d602881750bda0d4218ac3fb062912c61fc970d05f90d466808bd506a20fe464d97e52a1620b21a8cd131a025c3492683151a1e30ac17e833b1936093c7df96492a3a019c0a1963320f10c56b8686db055a547cbb48ad500da0a24c9642fda49a0c520bac0510bda182c0ba8517098a1dccafd83510a7a0bf46008b9d0d82028427088ad115221ac97e85e9030a5434a848bb885fb57ec26281892ee6239c47588af10660bf41fc98c1090b5f9460c42fd83125dcc475883311ce22bcafd84c5249a2414a9082fd2fca14c21a8cbeb1a7e07f461a85f3040e0cec0508d371d621e4c33e4315941654320fecbeb0f0630d20f9c1891c6905d6b70951f0af503562728f0e80a30354b0184b10c16035402881fd02ea497cc6881f30bde1e3c3db87772976216c516897301e607e20f9d4a3287e55fc572925f03e207cc7898185287e00e424285ef08a252ecb62865d05e20d4418a8b73083a2cf21a8cb811c022d1218ac675062a0ce48b7995722d10c565af972116850bc65948b2116321cbcc7341fd8c1603540288175036201043bc95ef0f2e50fc92f87b70bde15141b38939260260f41c781f1095a18ac3ee4175aafe10946c080a92cc64bec0cb8e4d1ed63d140ba94f506a10146028856901a906e6850900f0b224292028c0d52c06182c06a80510372145ca1f8d7f07a62c640fe80ed0f6e1e3c258831483fb2bfc57d8afd0dc215ba0dcc19d00a2182c06a943f1afe0bc492f81b90a662c5c97d92f709220f8c14a81fd15ed119e96f86488373182c06a80511afe5b84a5193b7090a0f8c7f681b915fa3f0c8ab41b98c16035492f98d103710d0e1da84671bad07f681d81fd068515a63c798da890b03fc79b405181aa528c9db805124f9119e2c7858b090a3ce218ac75d2bda055cc5187b113ca4f8a028c60b01aa4fa4a1f8ae50dee4f349db869d2c061e3c3db85ef31a252ec42d805102ae12eca4c83150b764ff41b4897b1c0a15a42b5884d07223b247cc8fc308ce2eac12b8bf88def497c06a46138b1201022c1c207120114a609086af0fb90c869e6832106390c2e5bb8b6d16c62c043098b82837306e495f8294837303cc9f540d583722e240dc860b0a2e035429a852d0bde088422b830a81ab0354258c60b00a217ba110c56327020a4c110405189622b5c2b1858300a2014a258c52f0eee1e4c56b856327024b944b940d58bde06e430585170616115c294852f0616115c2588b770a7e2e1c5ab88970dee1d845a397ff0f861dac4a48b35115e1cf4544875308b203543d947618ec2602459a818520051bde5c38b2b0dca15be19c8c1c86172ddc29f8b57098a0c2c37b44b196ee14fc5ab84c510f21ffc185c5e308b2639447341b98c1617bc258830b037206742b78cf118061044a7c456f8312062c5e3417182e215ba23cc17108f1070e0b881c2859f05c4167430182e20c023e8c1710fa1290e0b893f0948305c481743a582e20e9251ec1711c8515d60b885748dbb05c436e426782e2099a516c1712b410b7e0b882de945305c4c25438d82e20e32227c171089d289e0b88eec863b05c418e4a2382e2397250ac17118590b360b882cc942305c4c48426382e2098a15ac1710569283e0b88a5a8acf05c42b34a0982e22b024fdc17131c10b2e0b882ca93eb05c494849f382e2640a4ecc1712da527060b89304812305c4048498f82e2616a4c6c1712e090e660b8839892f705c4513497982e2579227fc17109fd25b60b89656823b05c408e439782e20e5a187c171061d0e260b88388827f05c409f495382e259522d4c1710b5124e60b894d6926305c4acf492f82e25692492c1712b4d24760b89558923305c4a9b408f82e2023a2b4c1710ad123be0b8929690cb05c494146b982e21ae23b1c1710ec51d86210876110ca513cb5b430b82e21ee42f788ef00820c2c04d48ef837217bc601869f0fb223ba2c4c7930e79143e0c4982c8373182c2f781b90963010404d805182e21d1c9c08ad70ac60f341e78c0f0b0601441c98e3686170da44e041b98616067421681b917aa143c5e441b9837200342c484b086170c2c2f789152d86246487886cb040e2fc470b8be28617182c18585ee9233342c5ea85f3040e43c2185c30b0d3f05c43dc8777270230f456b430b8a5a145c48c830b0d9613143e189491282253445792fd11265fac34f8189034e2fc45dc8ddf0a7e407a34fc69f155a081c91d8cb0923314bc29685290a2e329c3d8990d0f2243343c2891d0312246248ecb9d18022f4c818491986a243fc10394ac922f1b343658c2a922b2b5c2b1949b0b052446b6285ae8c27184c95d893483bf06240ef43738ef2) (ReplayFast.packedGroup 6 0x10440c685ab085107b668584550f764fa40f644559a1619a45e78a6b0cda341c377878f24be35fc6f88cf518ce340c30786c52e2a309c36a886508aa325c5418cfb0eee175ca5d865d12ce37ec6824455aef625ec324854708a919b65a6866d1a1619a45e7989f129a224cbc98d7f18cd19b66858669179e29ac3b4876719f6340c3c7925f297637c49748cf50cba19bc6838c67126e3412334c7bb0cce026c5a6460580a218121a2c1e72ef507b66848cc118ce0a845348a6b14ce0d9495a8883231a218c479888b0cda340c6858df11a0e0ce437286bf070229540f683452c521c541e4816b01b619a2336cc672e0e3302333c2e103622d3232bc7930eee15143b142f18dda19b432b42c585e20b1459042f18b0e1c4c17842c59656571c58b8b270d7e2c641b2872f2b8e1efc4a38713058a161c17842c596420b1458f853d16561cbc98586f5292a2c92162c54516561cdc92f943f0589196619183e188260f82329c80b180118ee0c590aa80d3010453b80688c572ebc19c8c008c3b20343538b46864f123c19346139eb61caa288c6f10a2117862f08bed0be22f7a2f0c5f319ba31f4690948530a116ee2f98e1a883f470c86f81c1209110667458419083e2f222cec40d168d160e3788faa8af751044f2411d823a066a2b7cb6317062ddc2aac47b0c7514a6a7586dc89eb01442eb84ad8f7617ba060c0c117ae17c45f2444f86be42d21f0c40d18c50f067c7898d274e4cf20fec6110ff506463ba866f0db219620a6c5f114f1050695984ad2d8a4c6cc2f40c18be617d468b4017831a1da41b087c5002e250434c94c081731e4c6d2897a80a3014405c96030c1650fc3da87730f1e497c42593b70f52561cc68869d27fa526445e8391089e610a05cc0510282030405c814d0bda2d1c5ab8b6d14c22d8c47884f517062ddc22b86110dce5ecc0fe88e72f0e632a0a6c051018202e40a087730bda2db45ab8b47170e1ed42aa87cb03222ddc66a851d0f26185c14995872bc60f04a6582ff293205341f0901b30860b444fa43c1968e0ffc58a8391053a4dd4c2188832f922df20c8cb4716ae17b45b687730aaa1f2c20683650a7a1314360878d03220aecc6587711ce65e943058875030a145ca6f8529028a5ecc4eb8b6283232d1c2068b6d16ae0ffc58a83750fe20a749ba82291a32220c442818f03224cacbe487ed16fa253c31b9755088a2e0c3f386e10781155692694d916fa2c5414e83cfa6ea5f2444140b980a202e406083ce89eb23c466a86170a6614b427a87f8879f57d42f68b5716da2cd429e87710ee657ec4788239029a2c544038b7d0f0e1cb20bac6c10d9e2c4205cc0c1028202e4028414d898a1ea432e8b6d172e2df4230861d0c1502e65ab85ed02ea57ec5c38b6d166a0f3c30585170172147430b807505fe526429b814d2036199c6c4855481730d7c3b883c5162a0cec29e84c516ee1e342949773129e061422b98090e261b9414c84132e4636e405c82531eca2df2294c35f11ce239445789cb2a0a136c5be8b8308b217820bad5fb07a60fe4a8682fd249a5c640c28a01005611cc1a9822902ea2d2c58390ff2efa63fa0bacb6d13de2df2060c14100a217b43da80410ef20304a65860b287e15ec0ba81b1162e1e5caf793c931a20e5c090845103e224420bac3f913b503060a0804100a2532c0a0817500d2010430580c10a6a14cc2c440c180a217b40a080c102ea01a43058c2b1a260cec2bd87b50a3a1e4c3ab83991ead04e64f68f4d027103060a0817500d2030430585350a66184a060c14100a20304a658040879f1b043678c4881830f3c0a0817500d201043bc80510bda1ed466a87930c2e14742bd867d09761a2465395e301e614a403480410ef21e4c66a867d0a7a10acb9e8e3f086a0302294c56f0b0614a22b7c7cb0ca6102c2b745838ef21ed43e78a2907221be4c21997e8a9b0ce460543cf828205d403480410ef201442f687b519aa1e4c30b851d299615ec3c284bb05260f3c3448ca72bc63734079971d0ade1f2c1c383910ec6610c2a693fd02425c7450886f91f3915be0348cd50c2e12ec28e80410ef222f49268dbd14e21a7435293fd03e210acb759619064d05d60a0804100a20fe4b8c95f50bda57eca86924d06a63b8c50090ff12aa05820a0c14102ea15a2214c42920c9113e3c787a910960e1c2274429a7d210a2272c78f0b3905d602881412c060c542f684b10ee61e3c92f884b0f520bfc03a94990a6e419a0a0c051028205d42f684e489c32c045a38b5716da1216bcc8b1482eb17b442c8bc90d4e2fac5ea977309c22fac3538bd52ee623ac997883311ce215c5e497c517390506028814102e908e633c80591fae1ec411c807504910506afa85ed02822d5c5808b6d166a12140fe4531a5be5c04b9c41fd91e207f45c144858bea182c2968b6283fb1dc429e894f2a0a23920a0c3152bea07f45f58bd517722e74097924f17ee23c418d868d08022ff45f18bf12d865a0c0a0847b1fe507f60fe824f19365f9441592fd2fe2182c2968cf8849f0624103977311d620cc908848483fb34040fe85f50c1614b468e417580a205d42f6824f09cb2d1c5ab8b0116da5f4cbcc98ca849f17b40ce824f1992160c5ea424f849e2fac6008bc90d4e31a48688b9d09c32784a658bb886a30d84097964c849f)) (q (ReplayFast.packedGroup 6 0x2c12091751dae020403c8f7a810301240058241219203a428b815f038a45d4107883b26aa0204b4091630aee5a0c8b491770c16257cb309082810309048ba807b210601e6b3080508017090486480e922ea057c0e28e191fb204140408ed71606083c7278839107620fc402881d26aa205444c88a52c86001c29d878d06be338c3b887fd1022248c46380791eaa012402885b70ab2127c26b80d12d0236b43a7852700161b0c23297d880f35ab4517967300f2134c26c8e67014502067ec81050482432407481c51c320f9c8b791770102570cb1081a510724d6c4af8e4f100a16542cc916906be1dc425787fd118e1564068826b078e453c0c18f6906ad0206006824122ee420c23185990b2a041486480e902be071470c8f550a0e083c72789e71076020440a800706be1dc442187ed1559141e120917522ee118c2cb9169009e161c86481c5028a455c28381ff09ea5c9c16e83f725ba2edc09785d717d1141e0d8819c88c709048bb90c9038a24a44128889001a3d5427885f887cf3f6412090c901d207148ba85b7094a00340288f55009e45a4586895a86af0f9c7aa4241a2ea17f48b782412106042c8bb858f101645b425281cd029109068ba82411eaa1fe42319163101645b42fe893f22ee45bc7ec81d70b1e129475b4241a2ea202c8b6824122d212640f280ef2d823f6408287f90bfa06748bb916f0b2e3d0c0ec915707c64572120c1e5143e03bcb608fd902ba202c70e800d1dae089c7ef86ff04821fe4231916322da010c225850722ee201c6c993d31cf245d42fe819d22de283c2c783570ada18bc319917904f243f2403c4632d06458a3fcc55122ea51847ec846322c6202c8b685fd22ee45bc25287f91eaa0bdc4ea968322d11fe607781e5143e3f7c37f974711d9118e22c880d08c663fc2fe917488c720347ec815d101645b4403883508c6003476b822722ea17f48bb87f922dd118e405916d106a201c24f8f5505ee148445f88bb11362014231800b0176075c8bb483589ce3f7c7aa84f122ed20368bb94610aa2202c8b68807093e1f9c7aa82f703ae13c4b32480789ae201a405c5ff22e9201ec458ed68fcf04440f29514838b071481a81c122ed090601887e6838b06cc8bb81c50376071c7aa908322ba045ca03808b040609040cc47ffa936003458147fb81ea49dc3a080410726455a3a0c17f01ea3f64c459083020e45d48bb85ff0bfa08548b6916f036601040b484a506ea1d0409a8f47102640d440281e91eaa0bdc1f347418aa263fc05680250e8202c23fcc58f188d1fbe1498d1e8fcf003476b47df95124aa49e347d3805201523c1c6d313811a9e3668a7886931bcc6e683490e5116ee29a954683db1a9c0f681412c06326c65885bb17711a9e0f680412c062cd20f6c55103da1a9c200878300c25b7a3c1c55103da1a9c9d0878708025a0c712831b2c0601040a08783202616dc2b747838d4e19e41218a311aea1ec403a8e2d0db91a9eb01804116ae580c02087690282386c9758949128e359c5be88c90a7a183c23094b714a215641bb82b916ed07b6b0181ec889f1e3422741ed8aa2050435381ed17aa1d7c3c184010cf20c6cb418cf91c4a29e4688891708f65574c898c6a8f0707b42a88d0f1212250497e88b516ad1a9e0a086a71c364bacb618949128e250418d8d6711924bf43c194b706ee29423c1cd4332362fda353ce070282386c97596c3128e0c6c3c185f3157a1a9c6a1478391921da45fb8bf10c1e118415c94588ebf07b42f98bd485e7240c5f54141828205462e78151108e1d7c3d8817f0ef201042269679121607ac0f4872b064617fc17982c48283173c0a887b10ebe05fc3c185cf02a21ec43af817f0f2614cc29685351a6623840a04783ae961caa3afc5cf0f260544423874b0ebe1b72346c5cf2ee105463c186830e5e1a1433885cf046e1a34704851d00a2249c0a847958d9632a43e2468d8d1a17bc2e787950d061a143388ae10c0e243c3fc47958a5a180a0a8d8b502a11e0e39786830d0a19c42e78e2d14c2182c49e8dcc8d1b1a343c98237321a1d846c987468ec315143bb87930fa51cbe2e786c48e5b10c427941518ff20ad40b9815127fe24ca393cdd728ce2b7238fcf7720a20724850471595463c2c2ab91e885ab03dc16a47138dfa1f7a196c0410bfa16bc0d8832d2a1a026a034c32d00d11bde7a583b31e451bd669a93c91a351bbe49892988dcb173c04146dd80a2181a367c49909ae289451946c580964e6a353c947119225244578d670a7a1b2c3b48461296e49ac5288a8929e2156413c84a72f3919f649881588ceb5c244de871e8cdb46340c68411130a3a72150c2a112b21cc439a9801190919a61fc80408ccf1b04bd4464986720cec6038c2b0dfa55f419d864918560ce49ef8c068c930cec5c784150672301c61582f1028e192460d842314da5402324c5f30a7e1e340a3841506ca0634a67883510ea077421c83be80d301a404d4455a9960d4a140ce6f05020a24c364429abf657cc1fc86d729e65c6448242f19a1610a4178925f19e910a62148d7f19810bc60f68d09098e199c2148cc1062a309c633872708aa1bac14c95f5192e097c6dc8d051a061e5417844559a0e319c19c8667179e1054613835305321b0c70c87ee885307b46848b4d0cce2f3c10383d3033a) (q (ReplayFast.packedGroup 6 0x12c0fc804d009e012c1964571809a15c4afa80408ae357d4706859100ba006c026813b00b6085400c8f6f0ae1164602e801b009a04ec02d8215003238acafd83e30ae34994090456da40a655c8f8449d85520d1c37993a488e346e4823859123790cd6211833487fb016c0308e093202145429b42f78d8e0bda1d5c04f00963a6219acd9d066a263a193c3ab23bd092e37983268177013c024804b209e13c478e404d80b601344cc80610176092c19592af0bae145429b8602849701344cc805b017650544c4804f0032007c024804b00c225f42c984710eda092c28b80ad12de13142308d7123ae412c7f78ef11eda12748e4424b8176013c024850d012a25da05dc0bb009a2664027801f0092012c03085ff0bda17f4286897d0b2616bc2368977130617c438a40bb809a266405d9095017601344cc805b0032007402f895d24ca49341258e2b06b62cba05dc56d0b2a25ac026899900ba016c02f80610ae225741fe8965078a268405d995f084e264454e82c48ae315b42ca896b0ae202ea2cac0bb084a26822b6c0bb00360064934895701a3012c0248dd4817702ec4d0804d0b56266205dc0bb2e82255a05dc049009606cc06880bb1b9d013602689a08a4f0d4c1c0800881a3017402d8214817706cc706404d809a580c4ca404d8f1e0174026801b00320124025925f01a225ac293895d0176258437e98af2dae5d2c0cc869512ad02ee381805b00be0bb419c80ba81a3497c4bb878f00921c041708957016e0342293c3d30f76016c027804d00be0aec20289a132be2644293856d132a0d6c19d911922a2190418c456d9342017402d856d042a15c497d456d87a6017402d805f00c215b44ab8571155255422b8c9a132be2644213891b058915b63dd83d305761014024804b1f31149e4d0995f13221b9c92f89768a0f5604a36857f0b5a1e046c944d98f1e5322269c78f29cd025604a8a3e86b302dc1ac449786a65cf4004446f886a3174602446586622c42086c10d18f905d65bf82c5162205d4509438186720b1211fc381087a1cd411f888c88c71de41b6876287cf5b3c4908a0686b333a445c86e30986146427c43579fba560c3d442f78a7a1314a1342739bce646a120c4c7031a19b420889412442627c44287330bd5089e2d7844d0a8a1e64a10421d882233220ffd20f2e961a420f7c79712c503264bc80c8838b1e4433786d7274506a61a98008834b41040da90d683071bbc2d3948082bf172c041407f821e01fc0aa413f8e8a3a4a068cc9d1cfa04fc7ac805d00be4d3c09f8f590036034478693f707263d7a068c13f1eb2013c7bc804b1e46016c0ae815f000e204c40c881b103a237c0c19277036603444944183806204fc7ac804f1ef201347a5804b1e46174c1398f890f4e27fc7c0415f809e3de40258f2303563e1479f8f870bfe14342fe8597066616bc542413f809a012c37b40d18b2e3e1a05dc359001102c658085f516c502262c78e6c810b0874b4640818f261eb490b893280ff169c2d0813e8017036c757890c801345d40049035001645bc2fe85fb1bc243248b68fd9010211bc0428f550b9e01fa042c1ef0ffd0206042800b22de17f48648009206a37847ec81650bf645b407481c522ee083c41c88a1010217242e685a522d213acb5596a910fa458a042c5870103002c8b785fd0bf645b400490351bc23f6403f8f55001a002481a800b22de17f42fd916d1bc23f6403f8f552cd211bc86480e9038a420c0838e4f0aa20594107883b26aa05dc33284b50ca211b203fd0c922ee002481a817700fe59b4841407f82ca0694582400b801240d402585b700a217fc8bb800b0b0e162c8b4961b001240d448f908322da12948bb81730b6e3f640198169020e01fc76b80f5001a00147aa82f709e20744a9d8809102e1d6c058826b010a12acc7f813280ff00cc0049035123e420c8bb916d02e6089c0d4807f0366084c0f480051eaa13c4a9d954f1012458c3ad826b095501fe00495192069002e0049035009616dc02881730016078c95f400b801240d402585b700a217fc00590831dae45b48bb8009206a05cc03f8f5501de07a410a407f89e20744044400ba106002481a804b0b6e01442ff916d22ee00347aa82f709e201fc0e880bb10124d7c0058fd902d22102005c009206a012c2db80510bfe45b470e800d1eaa420c8bb81d12d0a008400581730af2526c0298d5f03d615dc8ae849715e216a40aa400b801240d402585b700a217fc8b684a522ee002c07a800d000a3d5417b84f10102420c03f81d101762024b4280b126be008404295910aa21fec2df816f229d02167ec8741006605a48a7915705ba2de43ad4081822e02140f1819a8017002481a804b0b6e01440b9800b03d2526c95f8b648017002481a804b0b6e014476b8f5500162d9403cc11703c65192005c009206a012c2db805122ee17fc8b684f1094a526c6af8015036615dc841916309ae3f4a004c145048243248ba81c5001245b42fd917722de163c005805100921b144db81b103fe455a005c24122ea00248b685fb22de45dc2c780510d8a260a004c08122de129403c8f550016090486481c522ea0144027859322d215442c880091e85020603c8f550016090486491751c3a59842b89177210613c4410859722d23f0450484af005258d203cc00d0092) (ReplayFast.packedGroup 6 0x2db402080a117d60b0c1038189056118be302858088ab1c0c22a45818e06497c2d586e500a2136426980750b011816c4a8425096117e62f5964f00a10c1e0c48306837317cc0dc458185fe526429b817f0c1914262c085090afd056624e807306d9054e0a9948102b2055c3ae85810afe00a403994728b8706242f241a98e060cec0d4446f98c611bc92f8c5488df580c27387b718be1b942378c572976216c2e185450ec260f4a1f864a8b87314c62c85f118be11bc62b8a9718c21afca5d865d0d364f1a237cc5f0dca11bc4a092fd09ce1e3cc0f97f118b22e84af7943f0a8207ac2e1985e88df14f462f85f9189a11bc7098c6088df171ca658c5318b20b1428c85f108dd17e662f86e5098e1dc4ab88c610b56134c62980510cba1464a0a8d7118b517ae2eb95248ba704bc7d440c58dfe03122e5c5d727f516cebe488cb14a116b63b697cd0ab107f61af87710a7a131436086110dc21e2ca4a81fd0e86239434b887b30765dca2a6c6b111b10af636092ad26120af4c74403b852600ea22ac54d03510f66103818707b210446bc41918f220642133cd01048316cc1338083048233fc26c83c30f1e33ec2e58cbf08aa5b5c3898bcd08161e340a38365077e16b443a44558b661c0c63283392df2002422a8c948b971c0c6bf95fb0c9206a2120c78f0b66099c041870324be090465f92e918ca0ce4004991f2b0a03ec2e942418b962f341338cfb24be33cc2fb82410b65172e3dd826700222d2a2e3c7970fae1a742e785ab00a26402133c5cb09ce16cc38185cf27be319419c8009323e171c79b40f381e6099a2e9c4f50c19172e92f8cf28b6733f4b018d008b5b21fc47187511695091634082452ab5006e00d85988b430ce40d4408f8d5a1a94079808e8b330f9c580459587f249322c9c7930b12158a2c8c339001116262a2877727021c6c37d43e787ce580c57e43e78e06118c57f943f15f615a46bf82c5204e0ce41f38aef00122be4702835288c716ac3728540803300642314571803218121a4c0190691150600c86dc8173006405c452380321502028c01900a113d600c84f48973006425c4515803216221b9c01906e5127600c873c87fb006473d43ef80320fba1dac0191c590eae00c867a86f70064392436d803239aa1aac019194d0d3600c834c86870064666433580323a02193c0190ec90bf600c864685d70064b4741f9803227a2031c01900c506de00c8784833f00645294195803237320a8c0191b91034600c836c817700640cf40938032148a03bc01905d5018600c809280bf006455d405d8032371202dc0191b49013e00c8d74809b00646b6404b8032358a024c019124d00fe00c893a805b0064946401f803200b200ec01900ed006e0c586bf0f86250497e918d20590066024804f00321434068801b13660134020801f2996012402780190a1a1cbc00e803f07f253cc17e401f8e5e0344026805d00b6017c030801f0136273200fc04d0e5e0344025801f002226da025c04d0e5e0344024804f0032143400889b2803f007c397808332be034400c804f009626fc23d80bb23c614644d840bb8032013c02480bb0b1e0c9a025c04b0099007e00f804d01a2270c025c72f0021006e00c804f00920cca00cc019036e0ff42fd86c48033017402d8151042a012c0a881b700ba006c00c819b03f2065409d41f982a20064026801b0336012c64e8638809703440a889b7036e0134027801b0032012c2ff95490bf617b40cd8593068505460db8151009a0104c4a81b0836f07e4068805d00be016c03089cd02a257bccaf80d103f20544b3193dd036d07e60fc8151003e013402e805b009e012c02f806100825d04b0386010b5e2aa404d944f066a0d544e9800883f3007c06889c302a2013c02597410c0217fc2d783ab156905460fc8e0d076a07e400f805d00b6017c0308aa902a20f8c29b804d00821de4027804b0a2a12742fd87cf06f5127600c804d00b602b428a80410ef2017400d87d52f16026c2d9813c876b07e402e805b2f6107e6026805d00b6013c02581f90c0217fc2d78069042907e6068801f00ba016c02f80610a6e497c0fc89cc832b034400f89c3009a016c00c805f253649941ad89a706760652196c6392f160f8c0de40d1865a006400d81b303360342196c05d00b65a6a00fc05b065a013402e9603003e1eec0a0809b04290dee2d7809a865b580c00f87bb009a0cb47069603009a017402d80190092012c02f806103f227346e780ad15020ed44fb80a103120dea1dad603093a10c20fcc04b009207e20dbc9bf136e26cc38589aa8333109401f415180ba016c00d80190092012c02f806103363dac554401f876a06dc00f801b003201240258151033237544e44151836e01340a881b0876b06dc00f804d00ba016c0278049042a06c49c88b17076a2a4a0dbc01f00ba016c0278049036e08549c88a9328f60ed602d804d00ba085402780490096026c2d78601066506de0db8e0d003e0134024804b1ed60cb60a8809a836f007c024804b01a207e44e4401f809a017402d801b0032007c024804b00c215c4196821503320cac2c980ad08da16444d789fd148a06dc1da4591809a016c02e821501a226d44d8818b0a7a5db4bde88e711d626ac42b8833265e1274be289a6865b3824024805b00ba017c2b880611552))))) (q (q (q (ReplayFast.packedGroup 6 0x4bf46808b5728ba1a64094409981321a6404f92fd024a34045ab81298a7a609a092c09f01321a64347821906c2005c15d876f024a0292084c109020e17a2092d2fd0c1e14f423089ef296e292c99990d10ffa16b447f858d1162233426d82f701ca153442040a5a31a4bf45b680412e3e1d4204fc099054a0a9c347821906c2003c3b788f7105621a404f862d137652dc22f845b16da2abc020818b17d60e0c1be812b024a09fc3f082050fc9026610c83610ede187c04c853d0a7e099c69b80a510d225043ca8d4106fa0f0c28e40a5813214f410c918d28ba2db204cc21906c21dbc30780a501321ff2052c21911ee027ca5b8b6d3162221ca2e409f90d20d84680994316ad026610c918d28ba2d5c10c918d28ba4bf4007860f098a1b1c4898b6d08c252dc5259333309a170447f84a90b1a22c426d80e50e0a13bc4474017801e08643b7861f0c1e005c2ad853d013229fc53d8c2b19921b241178361053a2a2c0948193273a64c4164827d02ea027c052812d10020e0c4fc886d10d2063c6b3918d0ffa18b4adc845d0fc60ee410d419386c208bc29e876f032505d614e8361045e1b2429e876f0eb620040ba82c903272154428886b143a46341be83b12b7105d6545809f014904a629e84a9094616b204fc07b099605d204cc61f002e156c00782190132493c094899f013d04a613e827f32e62d1a04fcda311fe233452881290ede0bdc36384c508c222c426d853d045e17042548a4b013e27bc03d803111ee4ccc927860f2b1a015c41388c504be1494386982b1ca217cc14e81928133005c10c861f0ab6026458a424f88c21b1c262876f0f8a645c4a489471ace22bc46494b709c62a2417b822d00f6129c072936c802f08643b7801716da2d5c58a822f26ee368a00bc041001e197410c8017013230d42ca8beb014235040c4820728910266020924f049e2e7200bc76f1a0230ac5ea853d025e08bcbf2882d119221ac2ae83850b6e2b4a007c219013234045ab804117aa003c61594d1053623fa007c09916ae01045ea8d01001e1af410c861f002e0c5468a94a112960a6e41897e4802f2d5c0208bd5031234040978cc9033a005c68a87b50e061dcc50a8fa8845717ccc9c4099801e08643b7860f098a026429e84dd08c229344ce926b1b6623dc47f92fd119a5dcc5288e9100f604a411585f30b16163422487fd06c20d8c4cf98f28457026410c800f0a7a29346d9876f098a35c407284a524d623dc97e977311fe233417b84611d2201ec26e860f0b8a23649aa80a32b9a1cec50183c7133e5a7a04cc00f04322db40208beb045635042ca8098845765045b6409d8b9e57a2007c2190ede003c69f82670d8e02746a087c512824bf45b6804117d6137c183409d801e099c10c859516da01045f5809999b2062c1b086c715562abc3b78903040e104447b882b2c9a189c31481af0256049422f845b045608b404c809c801f08640078d1316ae01045ea81ed1a2a5f94417882b24a6359c66494d1062a30aa007c21924d623fc4668a510252293447b92fd2ee601ec230853d1d2246344ce8db3098a1dbc6b884a50d8e183c4cf94d3001e20a414d819309aa4aac58a8ccb05890a6e0a0870884bf4bf4bb984c5057d003e0728031114a200c29280a309de13ac48984490536003a10ccc9b195a086493588f725fa097a15fd77909de064c14e89128433326c656821911ce097ebb98b35008222aa10cc65d0c3e32b45cb86c708c2131451a8a391ace22bca5b84db29e209e407284a704be01f415f821924c621243f9880105ee028c463804125fa62a45dc425f995a118436388af29e2131426d80e50a2e097c30f8b97146a28e430798e92f921b7c2778cb90d6608c465d943305ef14f42308a5102d2156212fc6c7195a11842628a351472183c4a7899d28224ccc47388e50fda197413c84a9115e23244a584db29e2294428b80e502d21fcc931821931d25f2436f8cb90462242465d42318da61c8a10cc219057e08c20fbc6070c1216dc28b82f682eb14f414e83612df60f6a05fc0bf0cf901762a8805d2ea629dc3be85d70f6a05d4180817902761d4c3e941758aa20174063d7530bae505479640bfa902526cac0405d8b2a0cac2ca805d2a1a010202ec0bf301a01740638425170e2d5c36084c503ee2e1c2ec83392b260d4c58a8a13170605d43c8897a82eb2c5459a835f078a19d48a48b7d1e4a268a063c0bf0bda48ca05fc3fb07f2010405f8b87084a497c5af84c71afe4cd40ba8b52817f0fe402083fb017e109421083df2e7a2cd458a85d906be0f1433a829916fa097c5c186d70f6a195c72240bf856e18bc319972b1afe0fe40208b3506ba363c15983fb0efa19045c188f516fa1b5c7d7846911d202fc00f80c71b36295a320c3f900822cd41e283fb0df22acc5be88fd08b237ba319c3f900820fec293462f87f201041fd85811629165612095f504820ac469f93bd2be5090615882411a7e09045b6804117d6081c0c495fb186a137cca58d0089bf17cc0a08d3684830ac46bf95fb24be171c17082410182580c5b48c3318f2521426f42c3af1a5d2a158d5fb056235fc22a42b1986a0ac4656833b1a022db40208beb040e06249088831078a1054448843a8563165469c862f186a0ac41fc8d01186a2db477198d485630cec656822f04ce) (ReplayFast.packedGroup 6 0xa6c8d291a109d604c416681e903d60fbc2869193081a2ce2098d519123e0b348d981e903d6586c8d785ff211e3f9c08391ab02d23d7c0d991a5094a037c278953b1fa620244078817118a14940988041026606a42a896b130c504c61ba9493036204c2166c5fd235d0b262e79480857f122c8d042bd8aa25a0cc3142b980f2423a13bca2700da49da138d17f04ee09c488242a784ee45fa152cf4f1abe3c3a150c5fb00a10a6e2ff91ae84ff00347af4271a2fe38dc138827b04fe44cc8ab82cd23690a0e27384ed1fbe3d7a131c49b094246842259198843f087c168994e808b0114160862284bf0a3431896d92acd0966ab68aea849f4d7c2e2422388961404979968d0c9e088c35086b8845b0a0c02542279ec20d6a0afc15d0066010c24d85528153003c69c40a382be028c0fb80a903521b8c3608b8916da1da4c8c92eb045a5a4c5be89490cba2c5445798a51e29028e0af80a90146089c058824e844f175c02882130442115c12740a383ee057c2eb87770352130c37180a9044e06cc05194210afa2ddc22b8539278e398412c40a3971211640518b7708ae1f7a051c5d70f261bec3a380a30c9612346c98ecf1f5a23e471795f6844f1c0c2eb822684b3239c45b88f3057a13e2127c09f23f9086e109822082bf086c0af81a90eee1e3c3db885b29760cd4028829327d250fca518d6f0bfe098c1998ad706ad08be18481470bee11ec326421b83ee17bc10d422d8d8219dc97542278c06181cc688ab0843707dc10d878f16d61edc0d480a90dca1b8c360870323f663444a9986b08b2613cb68877511621ea449595e6843706a437180a90d82086c9758949115e23cc4f5870f08b219743db878f0dca1ec41cc986a843706a4360821b0b3217d41ac81b484370b84abf8b3b05420b120fbc21b03ee640210dc1a90152086404f91fd08ae02c42e786170a3a335459182930426347c1ea81e9066508662d581aa83ef1a749db81f7035202a436d85ed162a1b5c37186c116fa2db400784d1053a0a645a384290589027e2fd809e83ef1b5c3b981a9098602a43818219277a07dc30080fd0a6e12ec423845704362df20fbd3bd0dae181c2eb8b7d16da1db40fb421b908e1ea45bb87870f222e0c32f864284331b6c36b86092a36180c2eb9847161d08265be941116d908169de87cc83571b9402841a983562d845b18703040a0bb419c8009323e06a2102cb63036b1e3c16286fd0fad06ae5b181ab0e061b94a1f81b5095a1ddc2a2873706cd06d6301860701fa0f54110861b1abe61ac5ac41ab8f1e02a43818b5b010650fc9db94a30d3a06ac301860701fa186c29b84bb0c6a52ec5ae93ef16b106ae27a85ff23fa47dc2c7858b20a6479c7668029092502a605481ab0d821f0a054c519036a2d6c5b1894125fa06ac4ba8971098a646c5568599030a55fc0548673058906d628c8b6303561eec28b85cf0ae21e5c30187db0bde4c040f589148357146428b8b6116c606a62d586e50ae1064ea2285cf0912133caf485af0a1a016cacd8cd4831f0aec0d4400181d213ac000410b82162b2a096c00f16f904260848b732c062dda084c12d167a2dd40849036825b2ddc3c7812d261e2dca0bad4e5066e0c52096c08309b2134c2d58051066904ae02880ff0c190426206836516ea2ddc439918d271a5f0c95a9375058a0a5c34982a50dfa04acad7894d0212224c5b8843d087e1e2c19783bd077e094c0da8325084e0f9a095c08307860f145988779109504264a488f31ace1e3c5ba86bf010625fc4c0810907860f141e483cb1f5a2cc45b787790ece1ebc32e87110e1e1ef4314833f093e38a2084c63f129a224c4a488f305da1e3c5ba86bf12fe260421e843f067a0cfc084825304b25e8472d95b5109e19745b784270e1e1ef42cc849f04121fd2084d35b077502963c987b50b12185a051c545044e014c283409f8bfe014203ec347055261e200bcb4700821872007c09904ce01f466c8017001e08641af85951a821b1c2628aaf0ede0f1452394511292251c4a0894d115e21ac97e889306fa58740848229045a138c26d84a701ca027c69f870d088606ac6c8409f812e0ab4c3c832f068e150c5b681ab0875026604c84610a7a01f410c809f168e0104748861d2f72231a04fc09908c2131400b8219055a027c47388e50fda23244a580a328a202945c4409f802e0264262853d0576003c10c894f2ee6027c0958041133e266c12795fb171104ae15684610d8e166474894351196300c052c3fb0db64efa04fc65d03660624058870929aa2e0c32f8141170d026629e807d002e003c32e821919921ee41568b5700822f540c4809f2fe217a42f28cf90982342c51e94d50131027e47588332fc90266688865f1a2501f600782190132189404f88c700fa34045ab80a38a7a3a4203ec09f1282231c454800f0132189410c822d0c4200d41b0801705761dbc30f84c50f2a029429e94f11d220bdc2ac84db01ca12a44cf87f326aa362c051807d1a31029632e8b6d1a8201045f5946b110a1fb47dd86171a6d027e0528219001e0d8404c80350c4208b4312809f25fa253c868812b0a7a13143b7860f133e2e249758949128e22bc46484db29e20bdc2ac84a701ca0ae4b4f412b8432027c97e83610ede183c29e87fd21a21e340078b77024b197430b409fa31a)) (q (ReplayFast.packedGroup 6 0xbe07f802e8017168c00540c984660662048c0910191023e35a808e81c30a440cf835a81bf25ecc6d40db801e2fda06cc1813211035677a91ee81a311ac1d5987a819b146c79d406183f20184301405b8b5e21e423881088033034400c8939074a016a00ac00d002a0aba05ec505063a023c27f4015802a3a1c07781790345005600a91c08177062c56440159d0e0abc00a80bb0726461c2de83af20b102ee0bc80ef0b6102263c9926c810b173c1ea40818ea615141cb407f81de07a4aef404783d609da003c2ff04290006000800701b64362017c71913f5001e00080071ebe037c0174007801a000477380e5005d00060008047000e3f42023c085008e020400391ab0002410c00a8fe7020a0524000808900fe3e62044c001208646ccc2a81cd03b203bc84783a9232502160238081000e46ac0009043002a3f9c0ae803300865a7c8bf80072356000482180151fce0574138919930c616fc46c8815078e508a040c0072356005425284a10952126c8d29199236a468406a83fd22fe00048218e370766088c8994047800e46ac0009043002a3f9c0ae80850176468424d824f000e46ac05d91a1002a3f9c04280012086057441e88bf008e43649ad820f211e3e640df91930ae60024044815e808f46bc0238081017a423a040c007235602ec8d0849b0002020482140bd8a2e001c8d580bb2342126c04280010506148429280a3236616bc2868109143e07946bf88788177001c00a8085057a001c8d58001208600547f381051c6e492c40f84a5094212a424d8263036646948cc91b523424bcc280822322660edc1d9919322fe03cc1fe8f98810b001c0008fd0800f000482180151fce04140ae8e33059a436406d80cd017a0214727820f107220ec40e88151252001c29d877106be0f1c58d917f10d21e9c1be82792369021605d8085234102ee1668015236603548d2816121b2036c00090431fce2cdc13f4085802a0b347878161017a12bc04289df01ee02ec1539104810b02f4004826f04fa09d489991b5010a441205ec0cd059a436406d8001208600547f3815d0066010c06c8f5f01ce03540b08f0f234a03848d9875b09e2202435980bd067264ac8ab40e7819a0b3486c80db0002410c00a8fe702ba00cc02180e72d31036606c80e781c204c48d240e18932127c8d09199089658e48d740d9819a0b3486c80db0002410c00a8fe702ba00cc021807f2d31033616690d90002410c0e091b2811309bc13a91331e32441203fc01500ad00be14d91a4802b46bc01791a50bfe0052017c02f23561294000904300fe423c040d1b3039a042a03fd1af0002410c00a81112b2e46ac0b194610aee46642a887e723663f447af988b1dce03642788476808f17fc8d2402f859a005200ec1cd011100562a0817d0002410c86c91b3038238dc00a85870b9204f450480290206168cb2191a1104646bc45185fb2c7246948cc84eb2d5500568d9854121b2036c00a8f490a8100560be8001208643640e08e37027a403450480290042040c847800b2342257c2cb87dd2c8646bcaa488232c72469445196b32331002e3c88cea80030204000801d01c2005486c91b302ee033408794812c363f3c0aa8fe7211e040c0b2800b1c9e3d7c07480e703ea46948ab91930972271a000c0012356005486c80db008e043c0bb801d002a436471b961b1f9e0554245802f1fce423c01480210232046c4928791204258844f295a300320e9c4c34047802a436406d80012356043c06681770aa2007407091b32342011c09991a50932586c7e7815500fe3f9c8478029041e1d3c019800b107220fcb4c8f5f11422294bcf826b0a4a466422384d708fe3b9c3318f69097a46d2099c001026246aa087c01d002a43648d981b303764dbc84740cd803a00547e782a48003005486c816d0b6e154400e80e12366586cc3180cd2342126c2c596cb11ae237445088a5090211f42228aeb234a03a429280010cc611b425b91b4819b4eac72992170c2a58648104057801a058200ec58701c2005486c810f234a182c07485a50b924684023849902663f9c0198165003a015c453816a803b005486c81331fce0594087860b0b4a46842e685c902ee46942c391b304d600740d481f102de61940e381bb1b62464c8478009019a09ec8bf41f1802a043c3059579054906a600a90d902663f9c0b2810f0c1616948d085c9234a161c0d9816f054a05840f880f7086d05be070801521b20e6c41c88a102d75aacb3e9199088a5e7a099c10f002a182c2e485a71c6e2822087c015021d04c62fd91ae80ff05dc00a90d91c6e05ac0b2917f00fe3f9a070c01501c2043e15091ae81c3005427391b3234a182c27582be81b7038406d827f1dcd02062a08015a3660a6c8d28081002a13c42de8f5e802b0204a4d8e3701020054847810f059a46ac14d91a5094a04c42c381b303d23d7c06f953b101222549af91af2b2215e4b0785770aa246642df96ab02de46848bf838b0b51020616691ab053646948d98fe702d202040998f5f01be13c40d481b303c6010484791af06ea041c82e953b1012546c40b94cb2eca04d2099c0811fce003409941a981023f9c0b9821501ea04ce82e82b881030b34098858723560a6c8d284a523663f9c03c908f020e492cc3185512d0604cc2cc81d3232609dc0404133a366) (q (ReplayFast.packedGroup 6 0x1664016973b1352016a016c9190b060c2a009c09917ed000e2a08141000614b400980fb01de3ae2009c6f10a5a05fc0cf82150d564c0c0d440038a8205fc0168215008a580c5b185410026580c0a0817f005a08540228b7716ae17fc0cf872b0092000c059845700da0cac0688b891bfa2df2036c14116ee17bc478823117061b7c56240038a82004cb01817f005a085402285ff033e1cac024828f1ce2000c03684ab08021ecc5be85ef001e08c4a6596f280db150400985ff066501160a0801102ee38aa016c541002603ec10980ef005a05042a085ff2c061cac33895832d861e8c11b879d0cfa0ccc0a0856d17b100b6022854101f603bc00985ff005a092c39581412c0601b432e88d516ee23540ef8c8080db0114308854101f603bc00985ff005a092c395865d2cf6084cb018203028231dc5b18d2319f2349437487890d8e105cb6185e703121314473810111f64cac17d8644808b150407d80ef002617fc016824b0e561e8c1098141046e1e7433e86712b06580c0228d2b190e3dfc6a3402d8a82004c2ff80fb0e561e8c1098141046e1e7433e86712b0659ec24780ef01ea01b4037960302fe000ca4c926115ca3d04c3c8af306920fac3e5802c808b0ccc5ee402f808a035c01785f70e2a34f206bcd1d12a233e2022c2f1198634da017c47b0bee1c7a016d6c3005a00bc5c487e9005f3b540c481b91d5641cc1608c3a805b5b0c6ec85988027004c29a8602802738242a0817f046e050410a80112c06004c4fd80ad0de61bb401182c52ea2115c00682370c06450c7c1802f05ea45c2009c0130a8205fc10a96031c120504008819f0006180c299819508ae0124699828b1ff648048b892071df642a48a1911102d212a402240138a8205fc10a96031c12050400881e70c06247c29984571a66415c8df83b72285000e11b817b000615c429a8533032a0a2c028805906aa03c4b13400382f608dc0a08003050e589c3449293027a1abc1e69595072a37ec0148195002611cc39586ab009265b4ba584bf22be124a009c16f05c6004c0ca81a88007000c6fa80390eee15440bd8237028200b46f5836d11de0c0438d868301ae084caf8839507260e2c2b593b52202454c8ce91a7207e09d431e402d846e1e7439585350a66027c01640039bea1ddc195855102f6050414780fb009206540cf836d29761aac437875511f2242cb0d8375072a5d4c00886030aee12fc0df81ad1326058c2da84570626000a0b1c6d505d1000e8989103232e46a48208ee5234609b40b18002835b144422b8493004a00ac0568265035906fe94a83a907e506b60d98451040210ac17691312206465c8d88f5d1dca09b40e7402d81e21ddc368939f1cca00b4ac040f186aa1ddc284817b12da0dec078813e83531cac39186d532d9068ebcf846d0966180a0d0c0e70bbe05040d0960303465d2c0d4860883470684b018141034606a629696c28347580c07385df02821cac304819f01de3ae4b6141a181ce48220b7c6f32aba16ec0cf40e78282580c83b8e2b02de0664073416fa0ee05bcc5a4199ad86115c0bbc669036105be83b88f10da617ec2ee85df02820662073d6030bf617f42eb85b701ce184c0b781768333160c7ca890682ef08245ab416fa0ee177c2ee834d2ec6175c36985230bfa580c0b795251be505beaf983e10555039e2ef85dd20ee1b4c29188f11c561dccb0185fb0bfa175c2db82370282100433c80592cf60c6c236944105120b54073834d004a00a412487871f8257cc2b781a11bad05b62eb860a82d703ac0718ef682cb2e742f98c3a82c32cd40afd6031666497c0518b2c82b32d540518b8482ab1e3c2cd4101a8fe5812063c267017f382c05280bf0406031c05f820330ae02fc1018101055d05263be80a50f6a290c02a84b3027d040605296490efa1f34369927f00d601c493d80bf04060404020946706050406052940b020209547524101814a5c9c0d6836a818f5c9c10640bf817e025c87780c7014a082c02ec0a52816017408040c7a1de02fc0a480a50082028406394152ea611d443093ef0481052605282c6818f0294c7e8041018d042eba985d71e5902fe63890ee80ab029409d81430052152402a40a58ef21dfc94d83f90f9a1b4c05280bf0292308466280a102162f1410381f3033a3aa4a8d906c829302943bf83f90216067431d40bf817e042c052877f07f24a6c0ce80bb215502fe08580a50ef21f34369877f07f24a6c19d80be82670a741ec410b814a1dfc1fc87790362173c30b8335011102fe0ce8009241e35acba582ae814b029494d87790f9a1b4c087877f07f21ed45a1810b170e55fc9ef83e7033a02fcae0810882171de43e686d3282a2dec5a98b6908c24764c23984f0c0502963bf813316ae07dc1ba98cb07f22d1c14e941516fa02942cc810b079e2db2085c7790f9a1a8c3bf83f9282a1ed42eb8a490a12500c108838f0726364c0e187b131a61e4432e810b058902962628b47053a5e649938b6d110a02943f6822b021104ce3bc8204821f0d4c087800882630d4c09c8008821f0b141c08464821b344c6778435170d042e5a3937f170504163a68f3c820737542cc40d982fe036207fc77902b102662a8809881ef0e7408640f3867208fa072c0e50d9d03a6112978a81cf0e346bb40d18f020342040c74b0101) (ReplayFast.packedGroup 6 0x1dec92693d30dae04841fd815b008203140e38bc917d62ee430e813a838f01041338bbb1762062c2e9415b824216645ab81330e06505404f877b249a4f4c0fb815b03e65a0c286800d038e563c1cf84b729ea3e520e3c133282a4f4c926877b013e07dc0ad81c7058907ce099941527a649343bd809f03ee056c162945f038f0b4c2c8415b8552032c2869683113a517c11e82d32d1a62da090c133282a027c92693d307fe004c2cc803908422d5c0fb828101965ac4c2140398e06149a009d4150dae4f4c3bd98f9015e49341ff8203013e031400981210bfa02cc013815b02e600e20d0c04103e62f9c5e88bc502762ed20b5ccd50c2e19fc1da4133a49a50549e981990342071c0b583fb03fe04cc62441ffa82a4f4c0738238838f061c69f41a1830e32e20cccb87030f19e407380f082d71deca0a8203249a4f4c36b8041018a04bc30e816b0342344c67797d3180105ae21784191f3d04ce6898b8729a6028402097ab03123002072cbd5199201be19d813280db081c0c34039801265842b08dd9061a0a7c0b5804304f6163c25287ad2d3e1e4401c401387f201041fd80132d4e5d4c07d80b32e9a0b0c02596c10da61e0c957975900da1f242ff8d7f0b2a5064037814111e213ec0cc892d1ea101be02096a72ea6012cba6802702e602cc96f946708ce01bc18980cc80df01bc9c8406db0d6031a009c01307f65d8c1fc80e52ec6080c03640e5847e615a009c3fb2ec60fe402087b506a6483c15982410f9607fc04f82030bda01446bf8df3024227c42ca984728ce14ac9638013139e071c2fa85f326420c3c75e80e521d1004e02080128483615c93f82ae83ff1b5ca0a93d3249a1decaf98203018a0fec02081fe847f039c0284233813e039c2b8872b0d0a1a0c1da8141000617bc43c86d30e522c7427942318b6e2d7c5bf8b730f121552112c3f70001088e18a84b0841f083c10fcebb21e1083e0ec81c72049083603c95790a81082e3e087c30e661cd4347806507b508261b2841b0a7e4494115853f07b906ee865908503764612102c5eb0406180c30381790292593a101c5ed0bf10806356869d0b720b9a0fac779070e1d8a0f8d701329d07965e48b9d18d22faa0e7c6a93159024637f80908387339469c8cb50822061e0c38350838306240c58bc0837f339469c8d0f03165ef429e98b11906239c4758f8f10ae20cc99797c510c1058e0ae816283731e7c3b1416f82de2bc420581950b3a513c1598415162a0fd42cc81e503720cbc19d84f7170d06e620a8599042605bc205859d289e0f340278003178600220d6c405000106a62018000834361c4369809f0f9e3e3c1ff416f832a05bc2ce419588260b120b7c17f000e102cb3c890b05fe5264c368323056607a40f2930d07ea1d343aa87a9010a180422b8655170d058e02180330681050e9f187910bb500bec35857f005d04ee4f09772822b000c42d40b382fe02ca078c0030f6100760b98e9b03023be477f8efd0bfe007477b40d18fee54a464f83170daa2762062c04128ce0674b73853080b707440e68f2280ab2f9c2f985f50de9014e5da85f30bea32bc9e48ca2804f010410a97532d4e024c059802710b616ac0a180530bfa0654a51405390961ec43ba9603287e65fa013c041042a03f407797532d4e024c059974b00b60314c7e80530276050c0898115252600a401380d11afa0b3c32b87912c6a099402a840308124054156843101e2167c17296c30f6255ac8ed8eff23fa0ccc2b680e523e101562f6805481a3009c0209453085a034413092a104ca0ca43c886b50ec5034632c837e818b0004020974b01665d4cb538215012603bc07e805b018a03440b18041081203bc0d0816f075906862188009230e10cc8e041638166016c020974b2ea65a9c10a809301de03f406280d102c61ddc2f74163880610243d682ad02c659ec7c79879049a10c4b9d41638f221ec4cbf86d905ca18c46fc85ee81a35b1c2e587730f5a1e443d880410c061f2c068834932fe3764a3383ad0a610346020872c818b35f402d8041042a03f4077975301665d2c0b187b1018a1dcc28e85ed0f9606644f987ad2d62378c28687912c6a65fc7a8802b25be606c74695fb01a10316059805b00821ec410a80fd01de10240d081572d86143494580c5086203320d0d3810bdd058e02d8041042a03f4301405b8082085407e97532d4e024c059974b0bfa175c0a1805b02c606568d7816f95b63a1a0b1c5fd235e016c02085cf0bae17f46be8403034213cc74383e529d6194c48e8e3a80b7175c2fe8619142e57ec02d41018af611d2078c69d1ced035e7cd907d0aae41ea068c42f00122cfc31540b38082001a053c17f0abd02663ec8c0280df58d43d6405b817e099c052964f30d6060402d406d814a0abcc2b964924fe1df4038806b0f9a1b4c1ad405baa362c3c052941500825a9cba5821504a20024077805b025e3ffc7fb8ff11d1e3f1478682c109e21924053405b982e0cc43248c4f19321b4c988403d801e343a017cb0f04cd00b60a080030f621a0c34283b52a320dd433c95d30ce2197427d823701f65d2c38b871d02f227ec1d192850452087c169817132ea00f4016805b07d610b448c83f90b0619ac0178d411aa6312c3f58d1480b75c04b9d861d0622424c7019091200e3e7c2899096805b)))) (q (q (ReplayFast.packedGroup 6 0x4fe0098b128277004c5aa413980262e1209bc013180504d60098b888267004c5fd413180262ffa097c01318e904a60098d48824f004c696412580263222090c0131ab1045e0098cec821b004c203410b8026331a073c013173503860098bf481b7004c2f740d981c64db2055c013080502261b8801e810f021c02e8d5e810f48240f48f850b0e06cc04391fb0c06103c2e485a5101247bc44a96a91dea11140d191d8810f004c8e081850c02021c0b780890b3a13ecc144087800218040f482132ca20614108802700d20dd43bc946d24063e147fe8e87020e05a40438259001261ac06e82f9026a55a46c34087802602ac16c808720bd035e06b85cf287e4f243cb975301b2617c035940128c90366ba9965130bd035e2e781eb04260f52065d0ab241207447c240c78a7e1bac2f88fe50e621cfc44f40c5a79a545c30640bf8a8a1e4c01385d1326d02f62e68483183e07a42d740b9802606b2057c013035102a605e832080575c040cd811708a5008ebbd8197017100660158023003102961c384fa81130654c05859c80bb398c2c940559282082a029c23711c2389433895f9029e09a494487b109fa00ac2e7966e807b004c204401787860222009c017002600f4a1f85ab24be171c02e96030462014201eca050025005e00b96030025005e00b84630025005e00b80130f6a1dcc2d5878f24be171ca47803d0bda01443eb9485287e528c2db8a090d3a178c06494810e4e22f44728529001a23446ea8bf917ce2fb41518bde807b004c2e39415014a02fc686804119322f44178860f0ede198200bc017014a017402a803d00264fa492f85c70362178200bc055002e00f40098041040a067405481a100a604bc00985ab2edd02a602a805d142d015601e801302ea18142c0801302ea015401e877b0c0a1b5cc7c80af249a031410280411afe0d4c00b80530ee204bc05480c7027102a67cd8e7f031230dc0508bd080ab00f400981751afe18141a9801700aa02a46558009018f00f400981750c0a01040298d7f0a7a50fc2c281890be617d4bb980f711ca4f2411a40a98b02004a02ac0131afe04c200bc03d0b2a005a01ec0130bda53cc9e981ef02ee042a00bc0170bda02945064017802e004c1338cd7007a30cca65804100a900f600981370dbe4c2ca428434802f005c02e80a4802f010401e8017018e017610c8012807b004c10c9414802f17b4085400f801e04b40208bf7040e070a009c01700261dcc01e85ed0bae0cac284805d0c1a05240bd8143143501762f698fd00b901bec8587b1295604fa036c1b70eae4f9a01ec03d002e004c096403d802e004c020806d1c12039c078865d007a036c00b8013031202a4bb988e711d6359c419926b2fca32d2036c017002600f400b80130ee602fc262809f00de01b42b885b70082003c05480db196a350c0978b970be625a2037c0270bfa0362036c13b19a900b604f8cd50361005e00b80a5013e17b4a65801300da2df458a8b5716da1db4230853d005a043c5c380e50676032c98180092dda0544af98b47053a5f242d988cb0246156411385b7280900b600b80a501ce00b2036c017008a01bc0368017014a17b4a65801301ae06c46118cd919ca02840928a4c81af005c05285ed299662541fc950d1dc610840f3805106a65cf48068ec880df01b466483f9000101b600b80a5013e17b4a65877900261ed41e9818b03622c8c036826700de344c3248cd50f26173c30b8213125e021491780e103c6035a037c045002d01b600b8045014a17b4a65801300de131410b8d3f1aa2096c8684017814a17b4a658223002e1874270810d00da2e745ea8217180104366118cef19b2056c664406da99602942f6822309c2081c30e841100da511c037c8b3186901b605294cb0bda088c2708017185601bc6894017814a17b411194cb09c2532c05285ed04461b4c04f8013037e005c61a8c2b173a308cbde9253182a23dc379923924d5005e05285ed04461874369809f0f6a005c664826717aa0a74208898b0696221467c87ed316a1bc409484c10596144200bc06d002e3362085c0a5040a175c085854080c318243018e390d56060403040e581462d5a06cc17f18820362016c0a500a2027c2f68045005a08ca009d415030e004a00bc53d2eda01b44758bc9106650e2009c121002e004c36b95f329964f4c093810d02661874072815b83ca0284103815b035d043609080130dae57cc29e810c8267505404f8013002e1b5caf9824502d606c2093c121002e004c36b95f3299614f461184351855048600994cb27a630d436b93d3002657cc66c941527a6005c1338187024e0cec69f406d824e04dc19786df0e51005e9e98b6d282a004c00b85990dae57cca65809f27a62d1c58a8b5700da00e40fb9303099a18dc11487f080db0664a0a401780261b5caf994cb168e12145ab40138ef649349e986d7026604840d9801707fe14c4158801302c200e45ab81f7141e1334b9c82b708160f140fe81c51705004e0098017824249349e983fb00da2d1c6648c91002e3364bf2815ba9da5dca036c12127a601b40b08b572fa62db2036d24d07f604849e9815b04ce08740368c9a82b70484a0a81b3249a0fec0ce820327a610444598cad05e635ec4158885305e1fb404b8fbb1a6e10b46e5813b81661472090d4150406) (ReplayFast.packedGroup 6 0x2fe34f810d0156003c103819d017602fc83140ad815a0542061c415015502b64bd803c8147017405c80a324be528c0558d7f02a600041f189ad2a2e2692051d25f09ea17f4a1f9753092202e4a1f878f1afe4c3c06280a280bb528c2e4805c815702b45c980ab172a2e74011925f173240a45c840ad973a02ac5ca960317321afc0a6925f172102ae5ce80ab17324f7c2d08b8a81572c5c5ce40a3814630246068b8b12863042051c5a1173230bc62193bb187102761f180008047175c08a401980461e4c00c4073813600fa033c067000901ae039806b0baa1452030c2091b1a08aa01fc00f026a497c01f8158801f02bc05c80a300c2003c5c396f7046e2d5ca718b7d12925c1c6b380ab0589003e030800f09ce0392030c001015e1de400784e70f6e1e3c02c810900c2216ca5d85d70fa207d42a397030be215b2030c03f00b2528c205878f015e1de405180610dca1eb41e180f30369018608480a31b822da2007c0610f0e1e343c58109001e01645b1400f8b9e02e492f8b833166064c0c8800f0a5e05da030c0a300c202745af897112ea2d8c20e80df2d7a4eda04ec0ad01460d9403080b924be266c5c380df2b5e2e0c4a0918d2f86030c5be876714de14e404e98e70211037e03080a3015a037c5af897516c610740da40df814602e492f899f170e1074ad786e1058a25244a082a926564634be180c316fa197c96c831904a60cbcc5b861c8187061492f861d0db2090c92f80af0c6a2a7c1da84f513ae150473189252aa902b605c80a30f261e3c08480ad0bae2d5cc7382730ece16645be824301860ed42a040618172028c01f8b63063601845be9707058901862968f8e80b3528c2e7805c807f1e3c085803f00b20504084806101be2d745a780770e72058203bc779022601da06fc061007e0504084890912924cac07f81610ef2044c03b87ab16921974338960301bd044e00187a7079a1774300804b0e5503fe051890912824bf403080592bc205040848f63058a5ecc07f4077b21a016491787ad0f5617f4300868500ee2c3a030d25f00b2028c5be89091282463403093751629018692f803f02820424051832702fe176c056403f807e14b42b885df064e02e201fc0590282042401f8b4f027601845a4403f807e042eb01813480b31dd402c403f807e580c5b140ff846e1bcc1a18b5d121225246b380b9015701f4b88955c807f1b2c11b80a3000202e43e180ab128241bc16286f31f1e01f4aae85bb051a00fc07f4059846e100402c8679273e12d46f587ab274251041c440a3968e580c0858b4301460252085d25f168d03f63c7870081f31de40c140638b322d7c5bf8b7300c60b12062c0c52a2e014207ac03d000101f637986d51f1e11e403e40df926a2e0a06ec4c51c922ab200cc7b907ee0062065c13516ae1b2c06e82d701960fdc4358161128e528206ec0dd044a058206ec6d5026a2d5c36583470de60ab43dc876b01ba1efc4a3886b2a8608a4c3c84790ce2217a06ec1350ed6094c3dc8b8314821e2c205933f30d221d206ac3f702c1032e16b8a7507ee08a470a8160815b04d46e08b6c812b0134664406384ae1ba41174061b0625eca026c04d2c063312026d25f197a1b9408586bf009a099c0a682f12bde017606b8540809b1b9492f878f0eee642ca5d829327d21c0c23783390012647caba804d0ae100de07d958480670d7cbfe4025868a513a005c5d70015004e39585991d422d4a005c00b01de03d407e9461042617f42b3964f004a004c3c79527062210b48c84013ac9e037c0094025804a004a005c5d7050e002a009d2092d865ac458780128053020c3c793e924be360ca8b8095006d002e2eb85dd0bfa180401985b702f24a4cac8964f00520d5402e8061033e580c3d587870f22002cc99856e80bb175c2fe9591005218042ee81792526044c0d18567006601740fc822d00c61e44005834f161e2d4202ec05d1c76398c48e4069a15a416c0e48f8680bb2c3c5a940138ebe004a01bcbdf1a4217cc6db403380225b02012c7b70f1e15d2002ce87006e3a1c83080f5015a008401291af2a360b746b58009001a01742a790ab1ffa032c7c2911301ba09d4034920301aa001424a84a114324762002cffd240605a4019800d1f0a00143f28a65100a61aca9d82592d06025206ac37506f202cc8c340699d0e46bc6b5800920c2546c16e80f5015a01748898275001a3e1406e8ffd0066032c85592090042009400286012f3e47ec8ec849f081e20243ad815d02ce4164c4c918680bb3a1c83080f5015a0094a8d885d00ba12d44a2824305d50176743906101ea217405680250c063c4425982fc806f017437d858700ba418407a80ad004a46bca8d82dd1ad600240068005034600dc8ec8ffd01963e1488980dd04ea01a482c80d5240661ac250998681ab42ac2c390610c02169406a91fa80d324a40ae88232d4a391c8fd86012405017602e82870c0e18240be80f91925017602e80690bae28ec3034187a022075c798408d856602320bdc7ad07fa1ea2043d0590c0e078c0f595ef010d05de3bc849d2b0e1eb2043c08721550216109808481331a2c0d2908c8027004c04c415980260562008c0130021026e009809a82eb004cc14416b80260fc20adc013175905460098404829f004c5f74149802631fa0a1c01317c1)) (q (ReplayFast.packedGroup 6 0x226b71800e8103580c0074073abf2003a035d371001d018e987800e80c31b54007405d8e06483a02cc347001d0156296800e809b1cac007404986de022201bcd7f24be00dc162800f00920b8402a8e490099015602a88712b5d015635f80ab1c2e063c0008ba9014a0fdc02e8b9f2a122e9a026c037058a143c2e1805918dd012601b812f058a0b8405085f5040e143c0c488eb106e077402c8148806f0bb400786e50672002401b812b2b09011e300817a80871d64040400f8086011c00780490312010c031804700c2015402186cb00990186024804300c6011c03087490f86250497e85c300ba3372031c0b7008f01240d9804700c634fc0538b8712824bf42e1869f1a95018e035925f00ba018c02485f30bea3482031c04903660004a51946700d601746bf925f287e339c031406b8092011c5b4925f1afe346c0ef8c7880c3011c69f80490366010c66b818d08226374a418d35110217ccc73814709c90126035804900e601041b4806101361ee402386571a7d01ce0308b8680d701ac0398067009101ce02380611a7d01ae0308073009101860358049809202ac92f8c008093010c030804717ce300402e8bed2f66239c3f6932b12962424a5d8bf30cba19bc024406180c201aea5182e1017601841708047008601ac66b970b119d01860238d3f00c2019e10d80668177017405d40b799de010c0538941231a5f6c00740a78086538c689406b808e2f9c63c957f1a7d012649a8bf8808f0124021806b008e367c05380b719ba35fc92f8c7d03be348205bc1890be62302053c0a700d6011c0d98551008600fc5b9815f0f1e497c2f9897b16be53ac353977b0145029e03580470086029c5b985f3089d029e0c497e5105620cc97e894d14c501ae02c8049808e344ca528042808f011c0248059180101266008bed0086370492f80ab009250fc5fc4049978a35fc5d5870b17d9011e023804900c3026c5c34049a94610940614047808e00fc1708b86808f01043bc85cf0f26011c2a087a900b201ac3d68d2f042602140bd87ef00fe0cca023c5cf0f261de401a821302f602f424e4043808601640904043808e010c09882e10241011e090925f024e045c094908b007d010e0d9812124be1e3c0938129026217dca51840b028e14fc26380430846049409c80b703120782021c1470f1a018408b40358b9e1502014d41904be1a1a009d1c31f0e075482d400b81ae528a003c001001600a41fb80b30bba001c00983b50486175c0964007801600a41fb8181000d00a62e787a5002617f4069803f079a00a40618311238100a61da85cd0135004e00080432946004c014803f084a5a9a014c00b030200fc1fb83d08027528c06b87b70016060401380c90ef20e1c93381b90402629a005c00b014e0e44000400b8b9e18043d385dd00921cac3cf8035001617f40c08047018600a40738b7701ea043c1e6897b0842024c2b28b0f0025039e024872b004e00441e690f701260f8c71d8653196500a606180470c021e9c2ee80490e56002c2fe818105c25a9c1e890f707c600a2061c03f036215a42164035806a010e07d828f009d00d607382ed0016180407f80c322123fac0048275006a46ec0758e4107861e943cf87a70fa227448e29049094e010c0ae81632a6a196c422837711f903fe07394a30bfa18040c0809b004e5d4cb5383a10172024c0e783690f3e1e9c2eb810132d1039ea51818101ce009c089849681cf17f48e080c3a94605ba050c0c3026d01be05180e680cf17242a04055a4a60152011c0a100ce008c0a080ff00de580c5f840ffac062faa037c1ed00de5bdcb018bf68143580c5ea406fb26a08ec2db800280cf008c0a080ad0b324cdc4a092fd01fa02840334023804601ba033c0db1dfa5c9c03340fd85e25ecc5ea80f7a4be02aa037c1410bae000c5f88bd501e25b1c36594e30cba19e44a48bf71ace1d9c31398e701ee01bc22c8bc90a5a13d43d980f31942121a07bce17015503ce39080f30d0a1a0c33c82370bae05b4b6380fb1f4a5b040b896590f6503ce3d3800281cb54242cc40ab81562ef4206814301ca006c5ef40ab81ca2f7c0a180f317662f8c6bf8225031e02aa079c0e517be050c8138ba51afe2f8a072c0e517ae008c5f140e582822f645e581430ed24bac29d89471192039407885b7326a15646b28bda81cb050c32e867911b62f6a070c03f3016055c08140df841e107a062c0ef07a9030eb0193e902b6580c09886e50a82497c0a18059029e50fc099847b0be2030c07081550eea19fcac1884b0092459a061c3e93241029605180a52946109405c40a5815a028c58a80410136173c00080b9092e1504052972b0183078c04240ad815a028a05dc0c9007d02b6b0180451629028e05180ad1629028e05180ad017602aa05fd0592412073485540bba946102c01f8b0b0f1e03f44dc8b090bea02dc54186eb27861a3c35d86bf0a2e522c588832f154902b606180ab015a062405187b7040e02eca51800101720f8c01e94af0f1e35fc85587792ea6035c51189b908aa17f49878d831a6a03042b640bb8312081ca668a371282223497e84410bca528c00080b9295e1e3c6bf80d7261e03da056c0ab031202b461a9917185502b605580ad02ca234c61d40ad817e151405180ab082a1e4c4bd80ad085a003c0ce80bb2111) (q (ReplayFast.packedGroup 6 0xdca2781612ae225045bb89470ed6002429f8029030a05d41ae95bd016a2c6c5c18b7d0cde39a2014c017005200fa015c009007e0b1401c82ef289e0582004c03f008600241628039289e013a004c017007e0064004972b030a010c014c03716ee008606e8b56801300fc01b83690e9a1d5432e913500e2041448580090e0e0a1402180f504860ab40b086bf2ae20ce45be8949058a197c47995b51705006601f8037026a005c01f800100420f8c00c83f70072012c014833b0012017418b80e080330064015801a8043005c01f8001003600841b498a307ca05847958dd28043006400d802100570584ab88867128d008600b803f006e006c384944f0072012c01482b306760fd4004805d29c2087a00cc017007e00dc5bb4017807e006400b87930b9e011c37f80350076002c01585ff00423f1a023c04300321a7c00d80370d7e2db45418b628077173c3c980350c065a9cba98047121e113200cc793003215149c0856312f601d417f803b0d19006606d85cf010e05140428606802f005c01f82c5008600e400c804fa04e058200bc03f058a00dc00b804f07ee00e200bc69f00b225344498037025a39d43ba8339002e10f202cc7b9006e1e4c02186bf2ae21f1c0b08b6d06d224e2027c7930862017a021c06f026900ce1f1801280630274009c01316ce3d9c0eb9048801f0184154807d00b2039c07580a90176003a014c065014900760ce800a802b010c346400b802a006c01481cd0066002c027800d00fe32840778215003a152c2fe808f018a00c2027c01b002a00a40e681d100c63c8a005c0332d4e5d4c00d80150052002c027805b121e2b82027c00b009e00a400a80332d4e5d4c00d81cd03a200c40418603121e3c8a005c00b0051013e00a8029010203fc018c01b03121c22014c033005205cca4d97532d4e024c6ec803300da00a40b9974b011e0024018804f01fe5462027c33b2a32519408c811b00965dec3c9865713ca04b2025c0a3027d00c601f80330052526cba981732d4e024c6ec40298052006c00a905b0396470a014c02900d2006a014c033001a32846ec80332d4e034401480bf003500a600a8033001a03bc10a801d00f6012c1d08ca11e1228842db809f00121ec47ff905b020e462413d80e3006216dc8fe8fff094a557c06c81630aa20aec014404b80665a9cba9806d003648143008007009e173c02580ef01121e6c3d08a2300d1022632a8088802b42b400a801b030e018e01996a72ea601b44879519056a173c9c080db0c050056019807f0742005400d9011011a421c1d98431063e41d200ac0630ad1002e0198ca1001a002c00a8e87011d002e01980ef042a06043018ca100fe003400585af0a063a1c058401580360054384408f80c600fa046cac3213501b693887b90f6e01b430e8dc680db00cc00d806d03a607440e68da700fe35ca036c0330036370c0ec81db1b3201fc6b44033803600cc3dc87b7085a0c12019c541003600cc1648dd4806700cca4d806c806700cc2e7808d013e181a046ccd5006700cc036c0ed003500ce01994810ae100ce04780af001a006c04f80cf274e18e40b0808d00da02a434e809107e60254af6803d05be0b6c0198f2f087206ea04ac09f134a006a048c0af019e0234036801b31460f7c04c406daa0601b2047c08f0c0e023c00d94811349023e00d80ed01f20142046c6ad0d6e0234159808f0a1501be01b803e80db40040fd801a80c71e3c01b8062804f0604013403390a63f52011c0230202006c21080b8804700dc05c401b8226028400d8023006e2ee4ab8894710d600cc0728bea80670284011803700362ee48138baf056655c44a3886b0ed600cc0919543045225244798d670f7201b40378bf7012a02445fe4095804600dc3dc801b17720284ab88947129223cc8138baf0ed621acaa182290066048c159806d00de2fdc307877712821e4412e91350cba1ef422c8e5517e22c6c29c87b2812302843b5949f2b5a14e422c87b280df028435f89dd32ca1b6432e8bd317aa199c388870f01560cbc28b809105ca5a140b6406d803603d2011c0af0037006c01185691791008e00080a100460fdc037809500ca01bc19d800900da05b204ac599012a00041fb806f06760194004805d012e0abcb0a9060812f47d4aab9856812b025400d80971792029c00581aa812b006c0508097177e2f2404a86cb1c2e03da04bc0a109ea00041fb806f0046019619d81030011006e00d859906ca1034050818b2851006e1e987330e6a006c18880a10b32062c03283d6803702843b3873307a6006c2cc81c10a3d006e2cc801b021e01bca168459048e1b641e980a1019256bc4a092fd31ba025c07e401b81421dac2068bb90036020204bc941231a4ad4347894d112625048c68949115e103495a97c3052e1a642718097034e4c7c172411380460282087c2bb07a602e2007d8bf001d00de3818036815b02b4007410da8f6003a079c0f3001d008e011800e821708fc007407d80fa003a065c0cb001d01de03b800e80a7014c007406d8e0601b2022c045001d000e001800e81e303c400741099bea003a081c7032e990406381849681ff050400740eb8782003a073cf8f001d035e0b8800e81a7123c00740c9adee003a061c7032e6502f6b3d800e8177265c00740b7b18e003a053cb17001d) (ReplayFast.packedGroup 5 0x12000400180810019000e00a800b013a000c07d8007001e002c00a87b900020114ba596a72ea6622c0c08fa501e2035c079975901b600ba001c003000e003c00a800b0002013400280bd00220da4a2781f10745004600580013116001c05e80052d4e034c0018015004e13ec1f6803d00c20b94b9d824c800f002c03c8001013e01547ef8001008a2bd400d4003800e0004001400f801604440bc813d002a63f41b487b90cae0044005817900f2006cacc8012801b0034000810a801b0004022800b001a0444a8a800d2936278c00d400d8016000400a87b9008a03fc00d92f7001a0cb40de9727001e10c2006c00b0002011407f92f70036003400b4015801600140ce400b80160016022800180020014a4d8d5f00ce586a000c0050042000400a801d0022006c00592df2e020f8c0888019003d00760a583930991005600e81b115b2005200cc08b0025001600c801d0362008c10980050442036a011c005003200b400e40198032008c00d800b041a00941f1805705290096011800b041a006c00c80de8047001400c802b00a1006601b801903660104012809b004600a43c98372805300dc00c80c10135006600592df0062287c0458049003202749fa4019801600840188a1f1fbe1bfc7e3811f005202cc96f80792d4e00142fe94670f62036c3d995c900320332018c00b00f2006c0009467002500a60058079003600c41b48779001600142fe87b9143e03bc1d0808b056628ac1d1811d28ce0fdc061974f09d21ec2002c0210c1200a403c8004805300843048603005200ac00d4029830206cc00e800b2b3200ca010c0290042006c00e800b00f2027c8d7920920b20f8c0ec91c0806700cc8d740218a8200a404f801d001600dc10680350042582a01ac01b006a005e00b80e8806b002c00d800d15a2515c7cc4021805200743dc800b013a0082014c0290a8200ae2e78010805301043bc860102f61e4c00840218036150407c80de80332714b9d8264802f3fd40ec8dda801300240478134801300240408b570032131407f8b770a7e00fc00b8225015a0084162980b030a3ad42f440218012020407f8b770f1a2d5c262803f002e089405686cd0532031c5098b830f22042403b8b6301b602da00cc01b0012020407f8b7704e62d5a00bc0090102005c00d81610ed600645bb870927a22d5a00cc00901fd005e00480f501fe05843b5803f0012043406582c516ee01840b08017170601ac03980530972000a00bc53f1185002601f80190012108416280390086000481380d4801300fc01b8135002e00fc01b802b056600245bb816b030a0082004c017007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34471 : (runProg 6 (evenMask 217) (s34471,get4 s34471 0) p34471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h46 h63 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s34471 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R (R Z7172 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z757 u111 111),(R Z4206 u102 102),(R (R Z7843 u46 46) u111 111),(R Z757 u111 111)⟩,⟨(R Z1548 u96 96),(R Z5053 u63 63),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2498 112),Z6416,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z188 1),Z3593,(R Z7340 u111 111),(R u1 Z188 1)⟩,⟨(R u68 Z999 68),(R (R Z4512 u63 63) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z5284 u63 63),Z1790,Z1790⟩,⟨(R u124 Z2707 124),(R Z6738 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z384,Z3783,(R (R Z7527 u30 30) u46 46),Z384⟩,⟨Z1150,(R (R Z4750 u63 63) u78 78),Z1150,Z1150⟩,⟨Z2009,(R (R Z5671 u63 63) u102 102),Z2009,Z2009⟩,⟨Z2857,(R (R Z6883 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z590 68),(R Z4015 u78 78),(R (R Z7704 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1312,(R Z4896 u78 78),Z1312,Z1312⟩,⟨Z2185,Z6118,Z2185,Z2185⟩,⟨(R u121 Z2980 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,(R Z7198 u46 46),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1593,Z5111,Z1593,Z1593⟩,⟨Z2573,Z6498,Z2573,Z2573⟩⟩,⟨⟨Z248,Z3642,(R Z7380 u111 111),Z248⟩,⟨(R u53 Z1038 53),Z4569,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z5367,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R Z6769 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z3826,Z7576,Z436⟩,⟨Z1175,(R Z4775 u78 78),Z1175,Z1175⟩,⟨(R Z2052 u48 48),Z5721,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2904,(R Z6914 u111 111),Z2904,Z2904⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4048 u63 63) u78 78),(R (R (R Z7753 u30 30) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1337,Z4923,Z1337,Z1337⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨(R u124 Z3092 124),Z7062,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3475,(R (R Z7254 u30 30) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z901,Z4380,Z901,Z901⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5182 u63 63),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2623,(R (R Z6600 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z315,Z3692,Z7427,Z315⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨Z1871,(R Z5523 u102 102),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6806,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3873,(R (R Z7626 u64 64) u128 128),(R Z491 u78 78)⟩,⟨Z1205,(R Z4821 u78 78),Z1205,Z1205⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5788 u63 63),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2928 57),Z6953,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z712,Z4106,(R (R (R Z7793 u46 46) u64 64) u128 128),Z712⟩,⟨(R u27 Z1367 27),Z4973,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2265 u48 48) u60 60),Z6258,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),Z7087,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3539,Z7295,(R u68 Z163 68)⟩,⟨(R Z964 u91 91),(R Z4469 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1729,Z5233,Z1729,Z1729⟩,⟨Z2672,(R (R Z6689 u46 46) u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z345 4),Z3733,Z7461,(R u4 Z345 4)⟩,⟨Z1123,(R Z4718 u63 63),Z1123,Z1123⟩,⟨(R Z1948 u46 46),(R Z5558 u63 63),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),(R Z6843 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3984 u78 78),(R Z7663 u46 46),(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R Z4857 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z5981,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),Z7001,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z731,Z4149,(R Z7819 u46 46),Z731⟩,⟨Z1475,Z5010,Z1475,Z1475⟩,⟨(R u45 Z2310 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z7132 u30 30),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7180,(R u1 Z12 1)⟩,⟨(R u32 Z764 32),Z4234,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R u32 Z764 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5062,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6430,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3613,(R Z7353 u30 30),(R u65 Z208 65)⟩,⟨(R u68 Z1008 68),Z4532,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,Z5308,Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z6743,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3789,(R (R Z7538 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1155,(R Z4757 u78 78),Z1155,Z1155⟩,⟨Z2022,(R Z5678 u102 102),Z2022,Z2022⟩,⟨Z2869,Z6895,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z603 45),(R Z4028 u78 78),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u45 Z603 45)⟩,⟨Z1316,(R (R Z4903 u63 63) u78 78),Z1316,Z1316⟩,⟨Z2190,Z6138,Z2190,Z2190⟩,⟨(R u57 Z3013 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,Z7220,(R u65 Z32 65)⟩,⟨Z864,Z4291,Z864,Z864⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5134 u102 102),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2582,(R (R Z6532 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨Z254,Z3671,(R (R Z7392 u46 46) u111 111),Z254⟩,⟨(R u117 Z1053 117),Z4581,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z5376,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z6775 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z450,Z3830,Z7586,Z450⟩,⟨Z1179,(R Z4782 u78 78),Z1179,Z1179⟩,⟨(R u112 Z2061 112),Z5745,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2909 u128 128),Z6923,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z657,Z4054,(R (R Z7760 u30 30) u111 111),Z657⟩,⟨(R u27 Z1343 27),Z4928,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2230,Z6202,Z2230,Z2230⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7067 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3491,(R (R Z7264 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z911,Z4397,Z911,Z911⟩,⟨Z1680,(R Z5189 u63 63),Z1680,Z1680⟩,⟨Z2645,(R (R Z6626 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z323,Z3710,(R (R Z7433 u64 64) u128 128),Z323⟩,⟨(R Z1101 u30 30),Z4686,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5531 u63 63) u102 102),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2760 53),(R Z6819 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z515,Z3877,(R Z7633 u30 30),Z515⟩,⟨Z1215,(R (R Z4838 u78 78) u102 102),Z1215,Z1215⟩,⟨(R u121 Z2119 121),Z5812,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2932 121),(R Z6967 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z716,Z4116,(R Z7799 u46 46),Z716⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z4978 u63 63),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 Z2269 112),(R (R Z6290 u64 64) u128 128),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3203,(R Z7097 u30 30),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3563,Z7301,(R u68 Z167 68)⟩,⟨(R Z969 u91 91),(R Z4479 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1746,(R Z5254 u102 102),Z1746,Z1746⟩,⟨(R Z2690 u60 60),(R (R Z6709 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3739,(R (R Z7473 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1127,(R Z4732 u63 63),Z1127,Z1127⟩,⟨Z1981,Z5579,Z1981,Z1981⟩,⟨(R u53 Z2819 53),Z6851,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3993 u78 78),(R (R Z7672 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u121 Z1268 121),(R Z4864 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨(R u57 Z2952 57),Z7009,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z736,Z4173,(R Z7824 u111 111),Z736⟩,⟨Z1485,Z5019,Z1485,Z1485⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6364 u30 30),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3331,(R Z7141 u46 46),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3405,(R (R Z7187 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u112 Z791 112),(R Z4249 u63 63),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u32 Z1556 32),Z5068,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3618,Z7362,(R u65 Z218 65)⟩,⟨(R u68 Z1015 68),Z4546,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,(R Z5339 u63 63),Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z6748,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3799,(R (R Z7561 u46 46) u111 111),(R u65 Z418 65)⟩,⟨Z1160,(R Z4764 u78 78),Z1160,Z1160⟩,⟨(R Z2027 u111 111),(R (R Z5701 u63 63) u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2881 u64 64),Z6902,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4032 u78 78),(R (R Z7737 u30 30) u46 46),(R u45 Z619 45)⟩,⟨Z1325,Z4910,Z1325,Z1325⟩,⟨Z2198,(R Z6158 u111 111),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7046,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3456,Z7232,(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z4305,Z885,Z885⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5147 u63 63),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2602,(R Z6562 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3677,(R Z7401 u30 30),(R (R Z280 u78 78) u102 102)⟩,⟨(R u117 Z1062 117),(R Z4588 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R Z5389 u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6781,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z461,Z3837,(R (R Z7594 u30 30) u111 111),Z461⟩,⟨(R u32 Z1184 32),(R Z4790 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2066,(R Z5752 u63 63),Z2066,Z2066⟩,⟨(R u57 Z2916 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4076 u102 102),(R (R Z7766 u30 30) u111 111),(R (R Z677 u30 30) u46 46)⟩,⟨(R u27 Z1348 27),(R Z4940 u102 102),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R Z2238 u111 111),(R (R Z6232 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7072 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3527,(R Z7275 u111 111),(R u4 Z145 4)⟩,⟨Z916,Z4406,Z916,Z916⟩,⟨(R u65 Z1698 65),(R Z5207 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R (R Z6650 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z330,Z3719,(R Z7445 u30 30),Z330⟩,⟨Z1107,Z4694,Z1107,Z1107⟩,⟨(R (R Z1919 u102 102) u109 109),Z5540,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2780 117),Z6823,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3926 u102 102),(R Z7645 u30 30),(R Z540 u91 91)⟩,⟨(R Z1229 u96 96),(R (R Z4844 u78 78) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2136,(R Z5859 u63 63),Z2136,Z2136⟩,⟨(R u121 Z2936 121),Z6976,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z720,Z4123,(R Z7805 u111 111),Z720⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4998 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2275 112),Z6302,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3207 u128 128),Z7111,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3570,(R (R Z7306 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R Z4493 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1762,Z5263,Z1762,Z1762⟩,⟨(R u124 Z2697 124),Z6716,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3756,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z366 68)⟩,⟨Z1132,(R Z4737 u78 78),Z1132,Z1132⟩,⟨Z1986,(R Z5586 u63 63),Z1986,Z1986⟩,⟨(R u117 Z2835 117),(R Z6859 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4005 u78 78),(R (R Z7682 u46 46) u111 111),(R u68 Z574 68)⟩,⟨(R u121 Z1280 121),(R Z4871 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,Z6066,Z2175,Z2175⟩,⟨(R u57 Z2956 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z743,(R Z4185 u63 63),(R (R (R Z7831 u64 64) u111 111) u128 128),Z743⟩,⟨Z1497,(R Z5028 u63 63),Z1497,Z1497⟩,⟨(R u45 Z2412 45),Z6377,(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3341,(R (R Z7151 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7193,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),Z4257,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u27 Z1564 27),(R Z5087 u63 63),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6489 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z237,Z3633,(R Z7367 u111 111),Z237⟩,⟨(R u53 Z1027 53),(R Z4551 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z5359 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R Z6760 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R Z7568 u30 30),(R u65 Z427 65)⟩,⟨Z1164,(R Z4770 u78 78),Z1164,Z1164⟩,⟨Z2033,Z5711,Z2033,Z2033⟩,⟨Z2895,Z6908,Z2895,Z2895⟩⟩,⟨⟨(R Z646 u78 78),(R Z4044 u78 78),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z646 u78 78)⟩,⟨Z1330,Z4917,Z1330,Z1330⟩,⟨Z2208,Z6172,Z2208,Z2208⟩,⟨(R u121 Z3039 121),Z7053,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3469,(R Z7248 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z894,(R Z4311 u63 63),Z894,Z894⟩,⟨(R u32 Z1623 32),Z5161,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2609,(R Z6592 u111 111),Z2609,Z2609⟩⟩,⟨⟨Z302,Z3686,(R Z7413 u30 30),Z302⟩,⟨(R u117 Z1069 117),(R Z4617 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5414 u63 63),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),Z6788,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z482,Z3854,(R (R Z7604 u64 64) u128 128),Z482⟩,⟨(R u32 Z1191 32),(R Z4815 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R Z5778 u63 63),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6940,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z708,Z4098,(R Z7779 u111 111),Z708⟩,⟨(R u27 Z1359 27),(R Z4951 u63 63),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2244,Z6242,Z2244,Z2244⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3533,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z940,(R Z4417 u63 63),Z940,Z940⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨Z2663,(R (R Z6672 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3726,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1116,(R Z4706 u63 63),Z1116,Z1116⟩,⟨Z1940,(R Z5550 u63 63),Z1940,Z1940⟩,⟨(R u117 Z2786 117),Z6833,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z3977 u78 78),Z7655,(R Z545 u91 91)⟩,⟨(R Z1233 u96 96),(R Z4849 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2157 u46 46),(R Z5871 u63 63),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4134,(R (R (R Z7814 u46 46) u64 64) u128 128),Z724⟩,⟨(R (R Z1471 u30 30) u61 61),Z5003,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u124 Z2282 124),Z6316,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3259 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3577,(R Z7333 u30 30),(R u1 Z176 1)⟩,⟨(R u4 Z986 4),(R Z4506 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1776,Z5273,Z1776,Z1776⟩,⟨(R u124 Z2703 124),Z6725,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3776,Z7506,(R u68 Z373 68)⟩,⟨Z1137,(R Z4745 u78 78),Z1137,Z1137⟩,⟨Z2001,(R (R Z5662 u63 63) u102 102),Z2001,Z2001⟩,⟨(R u117 Z2845 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4009 u78 78),(R (R Z7687 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1302,(R Z4889 u78 78),Z1302,Z1302⟩,⟨Z2181,(R (R Z6098 u64 64) u128 128),Z2181,Z2181⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7021 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z753 u111 111),Z4190,(R (R Z7837 u46 46) u111 111),(R Z753 u111 111)⟩,⟨Z1533,Z5047,Z1533,Z1533⟩,⟨(R (R Z2426 u48 48) u63 63),Z6402,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3355,(R (R Z7166 u64 64) u128 128),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,Z7173,(R u1 Z8 1)⟩,⟨Z758,Z4210,(R (R (R Z7845 u46 46) u64 64) u128 128),Z758⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5056 u63 63),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z6418,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R (R Z7342 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u68 Z1002 68),Z4514,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R Z5302 u63 63),Z1796,Z1796⟩,⟨(R u124 Z2709 124),Z6739,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z387,Z3784,(R (R Z7528 u30 30) u111 111),Z387⟩,⟨Z1151,(R Z4751 u78 78),Z1151,Z1151⟩,⟨Z2010,(R Z5674 u102 102),Z2010,Z2010⟩,⟨Z2859,Z6884,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z592 68),(R Z4016 u78 78),(R (R Z7722 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1313 u30 30),(R (R Z4897 u63 63) u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2186,Z6126,Z2186,Z2186⟩,⟨(R u121 Z2981 121),(R (R Z7031 u46 46) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R Z7199 u111 111),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4273,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,(R Z5114 u63 63),Z1594,Z1594⟩,⟨Z2575,(R Z6522 u111 111),Z2575,Z2575⟩⟩,⟨⟨Z249,Z3645,(R (R Z7387 u64 64) u128 128),Z249⟩,⟨(R u53 Z1039 53),Z4570,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1834 4),Z5369,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6770,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3827,(R (R Z7577 u64 64) u128 128),Z440⟩,⟨Z1176,(R Z4778 u78 78),Z1176,Z1176⟩,⟨Z2053,(R Z5724 u63 63),Z2053,Z2053⟩,⟨(R Z2906 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z651 u109 109),Z4049,(R (R Z7756 u30 30) u111 111),(R Z651 u109 109)⟩,⟨Z1338,(R Z4925 u102 102),Z1338,Z1338⟩,⟨Z2223,(R Z6194 u30 30),Z2223,Z2223⟩,⟨(R u124 Z3093 124),Z7063,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3477,(R (R (R Z7256 u30 30) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,Z4381,Z903,Z903⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5183,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2634,Z6602,Z2634,Z2634⟩⟩,⟨⟨Z316,Z3694,Z7428,Z316⟩,⟨(R Z1097 u30 30),Z4677,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1874 53),(R Z5527 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6808 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3874,(R (R Z7627 u46 46) u111 111),(R Z492 u78 78)⟩,⟨Z1209,(R Z4822 u78 78),Z1209,Z1209⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5806 u63 63),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6958 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z713,Z4108,(R (R (R Z7795 u64 64) u111 111) u128 128),Z713⟩,⟨Z1394,Z4974,Z1394,Z1394⟩,⟨(R Z2266 u60 60),Z6260,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),Z7088,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z7297 u30 30),(R u68 Z164 68)⟩,⟨Z966,(R Z4473 u102 102),Z966,Z966⟩,⟨Z1734,(R Z5234 u63 63),Z1734,Z1734⟩,⟨Z2673,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z346 4),Z3735,Z7462,(R u4 Z346 4)⟩,⟨Z1124,(R Z4729 u63 63),Z1124,Z1124⟩,⟨(R Z1949 u46 46),Z5572,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3985 u78 78),(R (R Z7666 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u57 Z1244 57),(R (R Z4858 u63 63) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2162 u46 46),Z5986,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2945 121),(R Z7005 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z732,Z4165,(R Z7820 u111 111),Z732⟩,⟨Z1476,(R Z5011 u63 63),Z1476,Z1476⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R Z6348 u64 64) u128 128),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,⟨Z3321,(R (R Z7133 u30 30) u46 46),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,Z7181,(R u1 Z14 1)⟩,⟨(R u32 Z770 32),Z4238,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u32 Z770 32)⟩,⟨Z1553,Z5063,Z1553,Z1553⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R Z6446 u64 64) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3614,(R (R Z7358 u30 30) u46 46),(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),Z4533,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,(R Z5309 u63 63),Z1813,Z1813⟩,⟨(R u53 Z2722 53),(R Z6744 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3791,(R Z7542 u46 46),(R u1 Z398 1)⟩,⟨Z1156,(R Z4758 u78 78),Z1156,Z1156⟩,⟨(R Z2024 u111 111),(R (R Z5679 u63 63) u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2871,(R Z6898 u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u45 Z609 45),(R Z4029 u78 78),(R Z7733 u30 30),(R u45 Z609 45)⟩,⟨Z1317,Z4904,Z1317,Z1317⟩,⟨Z2194,Z6142,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7037,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3451,(R (R Z7226 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z873,Z4294,Z873,Z873⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5137 u63 63) u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2583,(R Z6534 u30 30),Z2583,Z2583⟩⟩,⟨⟨(R Z275 u78 78),Z3672,(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z275 u78 78)⟩,⟨(R u117 Z1056 117),(R Z4585 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5378,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z6776 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z452,Z3831,(R (R Z7587 u64 64) u128 128),Z452⟩,⟨Z1180,(R (R Z4783 u63 63) u78 78),Z1180,Z1180⟩,⟨Z2062,(R Z5746 u63 63),Z2062,Z2062⟩,⟨(R Z2910 u128 128),Z6924,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z663,Z4056,(R (R (R Z7762 u30 30) u64 64) u128 128),Z663⟩,⟨(R u27 Z1344 27),Z4933,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨(R (R u124 Z3100 124) u128 128),Z7069,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,(R Z7268 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,Z4398,Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z5192 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R (R Z6628 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z327,Z3712,(R Z7440 u46 46),Z327⟩,⟨(R Z1102 u30 30),(R Z4689 u63 63),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5533,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2761 53),Z6820,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z523,Z3878,(R Z7639 u46 46),Z523⟩,⟨Z1218,(R (R Z4839 u78 78) u102 102),Z1218,Z1218⟩,⟨(R u121 Z2123 121),(R Z5813 u63 63),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z717,(R Z4118 u63 63),(R Z7800 u111 111),Z717⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z4991 u102 102),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u124 Z2271 124),(R (R Z6292 u64 64) u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3204,Z7107,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3566,Z7302,(R u68 Z168 68)⟩,⟨Z970,(R Z4480 u102 102),Z970,Z970⟩,⟨Z1752,(R (R Z5257 u63 63) u102 102),Z1752,Z1752⟩,⟨(R Z2692 u60 60),(R (R Z6710 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3741,(R (R Z7478 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1128,(R Z4733 u78 78),Z1128,Z1128⟩,⟨Z1982,(R Z5580 u63 63),Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R Z6852 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3996 u78 78),(R Z7674 u46 46),(R u4 Z563 4)⟩,⟨(R u121 Z1270 121),(R Z4866 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2169,Z6042,Z2169,Z2169⟩,⟨(R u57 Z2953 57),Z7010,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,Z4174,(R (R Z7826 u64 64) u128 128),Z737⟩,⟨Z1487,(R Z5020 u63 63),Z1487,Z1487⟩,⟨(R (R u45 Z2321 45) u61 61),Z6366,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3333,(R (R Z7144 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7190,(R u65 Z21 65)⟩,⟨(R u112 Z793 112),(R Z4250 u63 63),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5071,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6458,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3619,Z7363,(R u65 Z219 65)⟩,⟨(R u68 Z1016 68),Z4548,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R Z5352 u102 102),Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6749,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1161,(R Z4766 u78 78),Z1161,Z1161⟩,⟨(R Z2028 u111 111),(R (R Z5704 u63 63) u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2882,Z6904,Z2882,Z2882⟩⟩,⟨⟨Z620,(R Z4034 u78 78),(R (R (R Z7740 u30 30) u64 64) u128 128),Z620⟩,⟨Z1326,Z4911,Z1326,Z1326⟩,⟨Z2199,(R (R Z6166 u64 64) u128 128),Z2199,Z2199⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7048,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3458,(R Z7234 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,Z4306,Z887,Z887⟩,⟨(R u32 Z1611 32),Z5153,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2605,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2605,Z2605⟩⟩,⟨⟨Z281,Z3679,(R Z7407 u46 46),Z281⟩,⟨(R u117 Z1064 117),Z4601,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),Z5404,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z6783 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z462,Z3839,(R (R (R Z7596 u30 30) u64 64) u128 128),Z462⟩,⟨Z1186,(R Z4795 u78 78),Z1186,Z1186⟩,⟨(R u112 Z2073 112),Z5755,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z705,Z4080,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z705⟩,⟨(R u27 Z1349 27),Z4941,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2239,Z6234,Z2239,Z2239⟩,⟨(R (R u124 Z3104 124) u128 128),Z7073,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3528,(R (R Z7282 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z917,Z4408,Z917,Z917⟩,⟨(R u65 Z1700 65),(R Z5223 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R (R Z6652 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z332,Z3721,(R Z7448 u30 30),Z332⟩,⟨Z1113,Z4701,Z1113,Z1113⟩,⟨Z1928,(R Z5541 u63 63),Z1928,Z1928⟩,⟨(R u117 Z2781 117),(R Z6825 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z541,Z3966,(R (R Z7648 u30 30) u46 46),Z541⟩,⟨(R Z1230 u96 96),(R (R Z4845 u78 78) u102 102),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2138,(R Z5862 u63 63),Z2138,Z2138⟩,⟨(R u121 Z2937 121),(R Z6978 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z721,Z4124,Z7806,Z721⟩,⟨Z1447,(R Z5000 u102 102),Z1447,Z1447⟩,⟨(R u124 Z2276 124),Z6306,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3208 u128 128),Z7112,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3572,(R Z7317 u111 111),(R u68 Z172 68)⟩,⟨(R u4 Z980 4),(R Z4497 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u102 102),Z5264,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2699,Z6719,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z367 68),Z3757,(R (R Z7488 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1134,(R (R Z4739 u78 78) u102 102),Z1134,Z1134⟩,⟨Z1995,(R Z5653 u102 102),Z1995,Z1995⟩,⟨(R u117 Z2836 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4006 u78 78),(R Z7683 u46 46),(R u68 Z577 68)⟩,⟨(R Z1282 u91 91),(R Z4872 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2177,Z6068,Z2177,Z2177⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7017,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z745,(R Z4186 u63 63),(R (R Z7832 u64 64) u128 128),Z745⟩,⟨Z1498,Z5043,Z1498,Z1498⟩,⟨(R u45 Z2414 45),(R Z6390 u111 111),(R u45 Z2414 45),(R u45 Z2414 45)⟩,⟨Z3351,(R Z7155 u111 111),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,Z7194,(R u65 Z25 65)⟩,⟨Z833,Z4258,Z833,Z833⟩,⟨(R u27 Z1565 27),(R Z5103 u102 102),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z242,Z3635,(R (R Z7369 u64 64) u128 128),Z242⟩,⟨(R u53 Z1030 53),(R Z4552 u63 63),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1827 4),(R (R Z5362 u63 63) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6763 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z3808,Z7572,(R u65 Z428 65)⟩,⟨Z1165,(R (R Z4772 u78 78) u102 102),Z1165,Z1165⟩,⟨Z2034,Z5713,Z2034,Z2034⟩,⟨Z2897,Z6909,Z2897,Z2897⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4045 u63 63) u78 78),(R Z7749 u30 30),(R (R Z647 u78 78) u109 109)⟩,⟨Z1331,Z4919,Z1331,Z1331⟩,⟨Z2210,Z6174,Z2210,Z2210⟩,⟨(R u124 Z3086 124),Z7056,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,(R Z7250 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,(R Z4312 u63 63),Z895,Z895⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5164 u63 63),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2610,Z6594,Z2610,Z2610⟩⟩,⟨⟨Z303,Z3689,(R (R Z7422 u64 64) u128 128),Z303⟩,⟨Z1076,(R Z4618 u63 63),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R Z5417 u63 63),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R Z6790 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z487 u78 78),Z3861,(R Z7615 u111 111),(R Z487 u78 78)⟩,⟨(R u32 Z1197 32),(R Z4816 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2086 57),Z5779,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),(R Z6942 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z709,Z4101,(R (R Z7786 u64 64) u128 128),Z709⟩,⟨(R u27 Z1362 27),(R Z4967 u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2246,Z6246,Z2246,Z2246⟩,⟨Z3158,(R Z7079 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 Z160 68)⟩,⟨Z947,(R Z4418 u63 63),Z947,Z947⟩,⟨Z1718,Z5229,Z1718,Z1718⟩,⟨Z2665,(R Z6678 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3727,(R Z7457 u46 46),(R u4 Z339 4)⟩,⟨Z1117,(R Z4708 u63 63),Z1117,Z1117⟩,⟨(R Z1945 u46 46),Z5554,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z546,(R Z3978 u78 78),(R Z7656 u46 46),Z546⟩,⟨(R Z1234 u96 96),(R Z4850 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2158 u46 46),Z5962,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z725,(R Z4141 u102 102),(R (R (R Z7816 u64 64) u111 111) u128 128),Z725⟩,⟨(R (R Z1472 u30 30) u61 61),Z5006,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u124 Z2284 124),(R Z6340 u111 111),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7127 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3579,Z7335,(R u1 Z180 1)⟩,⟨(R u4 Z987 4),(R (R Z4509 u63 63) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z5276 u63 63),Z1782,Z1782⟩,⟨Z2704,(R Z6728 u111 111),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z377 68),Z3778,(R Z7508 u46 46),(R u68 Z377 68)⟩,⟨Z1141,(R Z4746 u78 78),Z1141,Z1141⟩,⟨Z2003,(R Z5663 u102 102),Z2003,Z2003⟩,⟨(R u117 Z2846 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4011 u78 78),(R Z7688 u30 30),(R u68 Z586 68)⟩,⟨Z1308,(R Z4890 u78 78),Z1308,Z1308⟩,⟨Z2182,(R (R Z6100 u64 64) u128 128),Z2182,Z2182⟩,⟨(R u121 Z2977 121),(R Z7023 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z754 u111 111),Z4198,(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z754 u111 111)⟩,⟨Z1535,Z5049,Z1535,Z1535⟩,⟨(R u112 Z2491 112),Z6406,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3357,(R (R Z7167 u46 46) u111 111),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R Z7178 u30 30),(R u1 Z9 1)⟩,⟨Z760,Z4220,(R (R (R Z7847 u64 64) u111 111) u128 128),Z760⟩,⟨(R (R Z1550 u78 78) u96 96),Z5059,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6422,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3595,(R Z7349 u46 46),(R u65 Z206 65)⟩,⟨(R u68 Z1004 68),Z4520,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1797,Z5305,Z1797,Z1797⟩,⟨(R u124 Z2710 124),Z6740,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3786,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1153,(R Z4754 u78 78),Z1153,Z1153⟩,⟨Z2013,(R Z5675 u102 102),Z2013,Z2013⟩,⟨Z2865,Z6885,Z2865,Z2865⟩⟩,⟨⟨Z599,(R Z4025 u78 78),(R (R Z7727 u46 46) u111 111),Z599⟩,⟨(R Z1314 u30 30),(R Z4899 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2188,Z6133,Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R (R Z7201 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1595,(R Z5127 u102 102),Z1595,Z1595⟩,⟨Z2576,Z6526,Z2576,Z2576⟩⟩,⟨⟨Z250,Z3647,(R Z7389 u111 111),Z250⟩,⟨(R u53 Z1041 53),Z4573,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R Z5372 u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6773,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z446,Z3828,Z7580,Z446⟩,⟨Z1177,(R Z4779 u78 78),Z1177,Z1177⟩,⟨(R Z2055 u48 48),(R Z5742 u63 63),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2907 u128 128),Z6917,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z653,Z4050,(R (R (R Z7758 u30 30) u64 64) u128 128),Z653⟩,⟨Z1339,Z4926,Z1339,Z1339⟩,⟨Z2224,Z6198,Z2224,Z2224⟩,⟨(R u124 Z3094 124),(R Z7064 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3488,(R Z7261 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z905,Z4384,Z905,Z905⟩,⟨Z1659,(R Z5186 u63 63),Z1659,Z1659⟩,⟨Z2635,Z6606,Z2635,Z2635⟩⟩,⟨⟨Z317,Z3696,(R Z7430 u46 46),Z317⟩,⟨(R Z1098 u30 30),Z4678,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5528 u102 102),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2758 53),Z6812,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z493,Z3875,(R (R (R Z7629 u46 46) u64 64) u128 128),Z493⟩,⟨Z1211,(R Z4824 u78 78),Z1211,Z1211⟩,⟨(R u121 Z2112 121),Z5809,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2930 121),Z6964,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z714,Z4113,(R (R Z7796 u64 64) u128 128),Z714⟩,⟨(R u32 (R u27 Z1395 27) 32),Z4975,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6278 u46 46),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R Z7094 u64 64) u128 128),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3543,Z7298,(R u68 Z165 68)⟩,⟨(R Z967 u91 91),(R Z4474 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1735,(R Z5248 u102 102),Z1735,Z1735⟩,⟨Z2678,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z347 4),Z3737,(R (R Z7467 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1125,(R Z4730 u63 63),Z1125,Z1125⟩,⟨(R Z1950 u46 46),(R Z5576 u63 63),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3986 u78 78),Z7667,(R u4 Z557 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4862 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2164,(R (R Z6026 u64 64) u128 128),Z2164,Z2164⟩,⟨Z2946,(R Z7006 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z733,Z4169,Z7821,Z733⟩,⟨Z1479,Z5012,Z1479,Z1479⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z6358,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,⟨Z3323,(R (R Z7134 u30 30) u111 111),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R Z7184 u46 46),(R u1 Z16 1)⟩,⟨(R u32 Z772 32),Z4245,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u32 Z772 32)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5064,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R u112 Z2506 112) u128 128),(R (R Z6448 u64 64) u128 128),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3615,(R (R Z7359 u30 30) u111 111),(R u65 Z213 65)⟩,⟨(R u68 Z1012 68),Z4538,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,(R Z5312 u63 63),Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R Z6745 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z410,Z3792,Z7546,Z410⟩,⟨Z1157,(R Z4759 u78 78),Z1157,Z1157⟩,⟨(R Z2025 u111 111),(R Z5694 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2878,(R (R Z6900 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z615 45),(R Z4030 u78 78),(R Z7735 u30 30),(R u45 Z615 45)⟩,⟨Z1319,Z4907,Z1319,Z1319⟩,⟨Z2195,Z6146,Z2195,Z2195⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7038,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R Z7228 u30 30),(R u65 Z34 65)⟩,⟨Z879,Z4297,Z879,Z879⟩,⟨(R (R Z1602 u91 91) u96 96),Z5142,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2585,(R (R Z6554 u30 30) u46 46),Z2585,Z2585⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3674,(R (R (R Z7396 u64 64) u111 111) u128 128),(R (R Z276 u78 78) u102 102)⟩,⟨(R u117 Z1058 117),(R Z4586 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R Z5381 u63 63),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z456,Z3833,(R Z7588 u30 30),Z456⟩,⟨Z1181,(R (R Z4787 u78 78) u102 102),Z1181,Z1181⟩,⟨(R u112 Z2064 112),Z5748,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2911 u128 128),(R Z6928 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4058,(R (R (R Z7763 u30 30) u46 46) u111 111),(R (R Z675 u30 30) u46 46)⟩,⟨(R u27 Z1346 27),Z4935,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2236 u111 111),(R Z6222 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7070,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,(R (R Z7271 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z914,Z4402,Z914,Z914⟩,⟨(R u65 Z1692 65),Z5194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6630,Z2648,Z2648⟩⟩,⟨⟨Z328,Z3713,(R (R Z7443 u64 64) u128 128),Z328⟩,⟨Z1103,(R Z4690 u63 63),Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z5537,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z6821,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z526,Z3879,Z7641,Z526⟩,⟨Z1221,(R (R Z4840 u78 78) u102 102),Z1221,Z1221⟩,⟨(R u121 Z2125 121),(R Z5816 u63 63),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z6973,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z718,(R Z4120 u63 63),Z7801,Z718⟩,⟨(R u124 Z1435 124),(R Z4992 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2273 112),Z6294,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3205 u128 128),(R Z7108 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3568,(R Z7303 u46 46),(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R Z4489 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u102 102),Z5258,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2693,(R (R Z6712 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z361 68),Z3750,(R (R Z7483 u46 46) u111 111),(R u68 Z361 68)⟩,⟨Z1129,(R Z4734 u78 78),Z1129,Z1129⟩,⟨Z1984,Z5582,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R Z6853 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4001 u78 78) u102 102),(R (R Z7677 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u121 Z1271 121),(R (R Z4867 u63 63) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨(R u57 Z2954 57),(R Z7012 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z4181,(R (R Z7827 u46 46) u111 111),Z739⟩,⟨Z1495,Z5025,Z1495,Z1495⟩,⟨(R u112 Z2386 112),Z6370,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7191,(R u65 Z22 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4251 u63 63),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z5072 u63 63),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6469,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3620,Z7364,Z225⟩,⟨Z1018,(R Z4549 u63 63),Z1018,Z1018⟩,⟨Z1818,(R Z5353 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2731 53),Z6752,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u65 Z422 65)⟩,⟨Z1162,(R (R Z4767 u63 63) u78 78),Z1162,Z1162⟩,⟨(R Z2029 u111 111),(R (R Z5707 u63 63) u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2883 u64 64),Z6905,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z637,(R Z4036 u78 78),(R (R Z7744 u30 30) u46 46),Z637⟩,⟨Z1328,Z4912,Z1328,Z1328⟩,⟨Z2202,(R (R Z6168 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u121 Z3036 121),(R Z7049 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3462,(R (R Z7237 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,(R Z4309 u63 63),Z888,Z888⟩,⟨(R u32 Z1612 32),(R Z5156 u63 63),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2607,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨Z291,Z3683,Z7411,Z291⟩,⟨(R u117 Z1065 117),Z4608,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R Z5407 u63 63),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z6784,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,Z3840,Z7597,Z464⟩,⟨(R u32 Z1187 32),(R (R Z4798 u63 63) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2076 112),Z5757,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2918 57),Z6937,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z706,Z4084,(R (R (R Z7768 u30 30) u64 64) u128 128),Z706⟩,⟨(R u27 Z1355 27),Z4948,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2240 u111 111),Z6236,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7076,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3530,(R (R Z7286 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z924,Z4413,Z924,Z924⟩,⟨(R u65 Z1703 65),Z5224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z6662 u111 111),Z2660,Z2660⟩⟩,⟨⟨Z333,Z3722,(R (R Z7449 u30 30) u46 46),Z333⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,⟨(R u117 Z2783 117),(R Z6826 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z3974 u78 78),(R (R Z7649 u30 30) u111 111),(R Z543 u91 91)⟩,⟨Z1231,(R (R Z4847 u78 78) u102 102),Z1231,Z1231⟩,⟨Z2145,(R Z5865 u63 63),Z2145,Z2145⟩,⟨(R u121 Z2938 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z722,Z4126,(R (R Z7807 u64 64) u128 128),Z722⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5001 u63 63) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u124 Z2278 124),(R Z6310 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3209,(R Z7114 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3574,(R (R Z7331 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u4 Z982 4),(R Z4498 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u102 102),Z5266,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u124 Z2700 124),Z6722,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3763,Z7490,(R u68 Z371 68)⟩,⟨Z1135,(R Z4740 u78 78),Z1135,Z1135⟩,⟨Z1998,(R Z5654 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4007 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨Z2178,Z6077,Z2178,Z2178⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7018 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z748,(R Z4187 u63 63),(R Z7834 u111 111),Z748⟩,⟨Z1499,Z5045,Z1499,Z1499⟩,⟨(R u45 Z2416 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2416 45),(R u45 Z2416 45)⟩,⟨Z3352,(R Z7160 u111 111),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,Z7195,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4265 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1567,Z5109,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z243,Z3637,Z7370,Z243⟩,⟨(R u53 Z1032 53),Z4554,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z5363,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6764,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,(R Z7574 u46 46),(R u65 Z430 65)⟩,⟨Z1169,(R Z4773 u78 78),Z1169,Z1169⟩,⟨Z2036,(R Z5716 u63 63),Z2036,Z2036⟩,⟨Z2898,Z6910,Z2898,Z2898⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4046 u63 63) u78 78),(R (R Z7750 u30 30) u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨Z1335,(R Z4920 u63 63),Z1335,Z1335⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨(R u124 Z3087 124),(R Z7058 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,(R Z7252 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z897,(R Z4373 u102 102),Z897,Z897⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5178,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2611,(R (R Z6597 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨Z306,Z3690,(R Z7424 u30 30),Z306⟩,⟨Z1079,(R Z4619 u63 63),Z1079,Z1079⟩,⟨(R u68 Z1864 68),(R Z5521 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3866,(R (R Z7617 u64 64) u128 128),(R Z488 u78 78)⟩,⟨(R u32 Z1200 32),(R Z4817 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z5782 u63 63),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z2926 57),(R Z6943 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z710,Z4102,(R Z7788 u111 111),Z710⟩,⟨(R u27 Z1363 27),Z4968,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6250,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7081 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,(R (R Z7292 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z950,(R Z4419 u63 63),Z950,Z950⟩,⟨Z1720,Z5230,Z1720,Z1720⟩,⟨Z2666,(R (R Z6686 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3729,(R Z7458 u111 111),(R u4 Z340 4)⟩,⟨Z1119,Z4713,Z1119,Z1119⟩,⟨(R Z1946 u46 46),Z5555,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2805 u102 102),(R Z6839 u30 30),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3980 u78 78),(R (R Z7659 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1235,(R Z4853 u78 78),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5970,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z6998 u30 30) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z4145,(R (R Z7817 u64 64) u128 128),Z728⟩,⟨(R Z1473 u61 61),Z5007,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6342,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7128 u30 30),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3589,Z7338,(R u1 Z181 1)⟩,⟨(R u4 Z989 4),(R (R Z4510 u63 63) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z5281,Z1787,Z1787⟩,⟨Z2705,(R (R Z6730 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z378 68),Z3780,(R (R Z7511 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1143,(R Z4747 u78 78),Z1143,Z1143⟩,⟨Z2004,(R Z5668 u102 102),Z2004,Z2004⟩,⟨(R u117 Z2847 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4012 u78 78),(R Z7692 u30 30),(R u68 Z587 68)⟩,⟨(R Z1310 u30 30),(R (R Z4893 u63 63) u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨(R u121 Z2978 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z755 u111 111),Z4200,(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z755 u111 111)⟩,⟨Z1544,(R Z5050 u63 63),Z1544,Z1544⟩,⟨(R u112 Z2493 112),(R Z6410 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3359,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3384,Z7179,(R u1 Z11 1)⟩,⟨(R u32 Z761 32),Z4230,(R (R Z7849 u46 46) u111 111),(R u32 Z761 32)⟩,⟨(R Z1551 u78 78),(R Z5061 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6425,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3596,(R (R Z7352 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z1006 68),Z4530,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R Z5306 u63 63),Z1803,Z1803⟩,⟨Z2715,Z6742,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z392 1),Z3787,Z7533,(R u1 Z392 1)⟩,⟨Z1154,(R (R Z4756 u78 78) u102 102),Z1154,Z1154⟩,⟨Z2016,(R Z5676 u102 102),Z2016,Z2016⟩,⟨Z2866,Z6886,Z2866,Z2866⟩⟩,⟨⟨Z602,(R Z4026 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),Z602⟩,⟨Z1315,(R (R Z4900 u63 63) u78 78),Z1315,Z1315⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨Z2999,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R (R Z7214 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z859,Z4290,Z859,Z859⟩,⟨Z1599,(R Z5129 u102 102),Z1599,Z1599⟩,⟨Z2581,(R (R Z6530 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z251,Z3651,(R (R Z7391 u64 64) u128 128),Z251⟩,⟨(R u53 Z1043 53),Z4574,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z5373,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z6774,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z447,Z3829,(R Z7584 u46 46),Z447⟩,⟨Z1178,(R Z4780 u78 78),Z1178,Z1178⟩,⟨(R Z2056 u48 48),Z5743,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2908,Z6920,Z2908,Z2908⟩⟩,⟨⟨Z654,Z4052,(R (R Z7759 u30 30) u46 46),Z654⟩,⟨Z1340,Z4927,Z1340,Z1340⟩,⟨Z2225,Z6200,Z2225,Z2225⟩,⟨(R u124 Z3098 124),(R Z7065 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,(R Z7262 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z908,Z4388,Z908,Z908⟩,⟨(R u1 Z1663 1),Z5188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z6618 u111 111),Z2639,Z2639⟩⟩,⟨⟨Z321,Z3707,(R Z7431 u111 111),Z321⟩,⟨(R Z1100 u30 30),Z4685,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5530 u102 102),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2759 53),Z6818,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u27 Z512 27),Z3876,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u27 Z512 27)⟩,⟨Z1212,(R (R Z4825 u63 63) u78 78),Z1212,Z1212⟩,⟨(R u121 Z2117 121),(R Z5810 u63 63),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2931 121),Z6965,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z715,Z4114,Z7797,Z715⟩,⟨(R u27 Z1396 27),Z4977,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6284 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7095,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3550,Z7299,(R u68 Z166 68)⟩,⟨(R Z968 u91 91),(R Z4477 u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1736,(R Z5249 u102 102),Z1736,Z1736⟩,⟨Z2679,(R (R (R Z6708 u64 64) u111 111) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z351 4),Z3738,Z7468,(R u4 Z351 4)⟩,⟨Z1126,(R Z4731 u63 63),Z1126,Z1126⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3988 u78 78),(R Z7670 u111 111),(R u4 Z560 4)⟩,⟨(R u57 Z1254 57),(R Z4863 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,(R (R Z6028 u64 64) u128 128),Z2166,Z2166⟩,⟨(R u57 Z2951 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z734,Z4170,(R (R Z7822 u64 64) u128 128),Z734⟩,⟨Z1481,Z5017,Z1481,Z1481⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),(R Z6362 u30 30),(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,⟨Z3325,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,(R Z7185 u111 111),(R u1 Z18 1)⟩,⟨(R Z780 u48 48),Z4246,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u32 Z1555 32),Z5067,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3616,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u68 Z1013 68),Z4545,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z5335,Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3794,(R (R Z7551 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1158,(R Z4763 u78 78),Z1158,Z1158⟩,⟨Z2026,(R (R Z5697 u63 63) u102 102),Z2026,Z2026⟩,⟨(R Z2880 u64 64),Z6901,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u45 Z618 45),(R Z4031 u78 78),(R Z7736 u30 30),(R u45 Z618 45)⟩,⟨Z1320,(R Z4909 u102 102),Z1320,Z1320⟩,⟨Z2196,Z6150,Z2196,Z2196⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7042,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z7230,Z35⟩,⟨Z882,Z4298,Z882,Z882⟩,⟨(R Z1603 u96 96),Z5144,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2598,(R (R Z6556 u30 30) u46 46),Z2598,Z2598⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3675,(R (R Z7397 u64 64) u128 128),(R (R Z279 u78 78) u102 102)⟩,⟨(R u117 Z1059 117),(R Z4587 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z5386,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6780,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z459,Z3835,(R Z7592 u30 30),Z459⟩,⟨Z1182,(R Z4789 u78 78),Z1182,Z1182⟩,⟨(R u112 Z2065 112),(R Z5749 u63 63),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2914 57),(R Z6929 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4068,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R (R Z676 u30 30) u46 46)⟩,⟨(R u27 Z1347 27),(R Z4936 u63 63),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2237 u111 111),(R Z6224 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3102 124),Z7071,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,Z7272,(R u68 (R u65 Z118 65) 68)⟩,⟨Z915,Z4405,Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5196 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z6642 u111 111),Z2649,Z2649⟩⟩,⟨⟨Z329,Z3716,(R Z7444 u30 30),Z329⟩,⟨Z1104,(R Z4692 u63 63),Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z5538,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z6822,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z532,Z3881,(R (R Z7642 u64 64) u128 128),Z532⟩,⟨Z1224,(R (R Z4843 u78 78) u102 102),Z1224,Z1224⟩,⟨(R Z2131 u109 109),(R Z5856 u63 63),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2935 121),Z6975,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z719,Z4122,(R (R Z7802 u64 64) u128 128),Z719⟩,⟨(R u124 Z1436 124),(R Z4993 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6298,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R Z3206 u128 128),Z7109,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3569,(R Z7304 u111 111),(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R Z4490 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1761 u102 102),Z5259,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2694 124),Z6715,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3754,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1130,(R Z4735 u78 78),Z1130,Z1130⟩,⟨Z1985,(R Z5583 u63 63),Z1985,Z1985⟩,⟨(R u117 Z2834 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4004 u78 78) u102 102),(R (R Z7681 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u121 Z1279 121),(R Z4870 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,(R Z6062 u30 30),Z2173,Z2173⟩,⟨(R u57 Z2955 57),(R Z7013 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,Z4182,(R (R (R Z7829 u46 46) u64 64) u128 128),Z742⟩,⟨Z1496,Z5027,Z1496,Z1496⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),Z6376,(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3339,(R Z7148 u46 46),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z7192 u30 30),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4252 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1561 32),(R Z5076 u102 102),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6486,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3629,Z7365,Z228⟩,⟨Z1023,(R Z4550 u63 63),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z5354 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z6755,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3805,Z7567,(R u65 Z424 65)⟩,⟨Z1163,(R Z4768 u78 78),Z1163,Z1163⟩,⟨Z2030,Z5708,Z2030,Z2030⟩,⟨Z2892,(R Z6907 u30 30),Z2892,Z2892⟩⟩,⟨⟨Z639,(R Z4042 u78 78),(R (R Z7745 u30 30) u111 111),Z639⟩,⟨Z1329,Z4915,Z1329,Z1329⟩,⟨Z2207,Z6170,Z2207,Z2207⟩,⟨(R u121 Z3037 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3467,(R (R Z7247 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z890,(R Z4310 u63 63),Z890,Z890⟩,⟨(R u32 Z1614 32),Z5159,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2608,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z301,Z3684,Z7412,Z301⟩,⟨(R u117 Z1067 117),Z4613,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R Z5411 u63 63),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6787,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z476,Z3841,(R Z7601 u46 46),Z476⟩,⟨(R u32 Z1190 32),(R (R Z4814 u78 78) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2079 u102 102),(R Z5760 u63 63),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2920 57),Z6938,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z707,Z4088,(R Z7773 u111 111),Z707⟩,⟨(R u27 Z1358 27),Z4950,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7077,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,(R (R Z7287 u46 46) u111 111),(R u4 Z158 4)⟩,⟨(R u27 Z935 27),Z4414,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1706,Z5225,Z1706,Z1706⟩,⟨Z2661,(R (R Z6670 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z334,Z3725,(R (R Z7450 u30 30) u111 111),Z334⟩,⟨Z1115,(R Z4705 u63 63),Z1115,Z1115⟩,⟨Z1937,Z5547,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z3976 u78 78),(R (R (R Z7651 u30 30) u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R Z1232 u96 96),(R (R (R Z4848 u63 63) u78 78) u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,(R Z5868 u63 63),Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6986,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z723,Z4133,(R (R Z7812 u46 46) u111 111),Z723⟩,⟨(R (R Z1470 u30 30) u61 61),Z5002,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6314,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7115 u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3575,Z7332,(R u68 Z174 68)⟩,⟨(R u4 Z984 4),(R Z4505 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R Z5267 u63 63),Z1765,Z1765⟩,⟨(R u124 Z2701 124),Z6724,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3775,Z7492,(R u68 Z372 68)⟩,⟨Z1136,(R Z4742 u78 78),Z1136,Z1136⟩,⟨Z2000,(R Z5659 u102 102),Z2000,Z2000⟩,⟨(R u117 Z2844 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4008 u78 78),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 Z581 68)⟩,⟨Z1296,(R (R Z4875 u63 63) u78 78),Z1296,Z1296⟩,⟨Z2180,(R Z6090 u111 111),Z2180,Z2180⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7019 u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z752,(R Z4188 u63 63),(R (R Z7836 u64 64) u128 128),Z752⟩,⟨Z1531,(R Z5046 u63 63),Z1531,Z1531⟩,⟨Z2419,(R (R Z6400 u64 64) u128 128),Z2419,Z2419⟩,⟨Z3353,(R (R Z7162 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3424,Z7197,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4266 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u27 Z1570 27),Z5110,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2560,(R Z6494 u30 30),Z2560,Z2560⟩⟩,⟨⟨Z244,Z3641,(R Z7374 u111 111),Z244⟩,⟨(R u53 Z1036 53),Z4567,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),Z5364,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6767,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R Z7575 u111 111),(R u65 Z431 65)⟩,⟨Z1172,(R Z4774 u78 78),Z1172,Z1172⟩,⟨Z2040,Z5719,Z2040,Z2040⟩,⟨Z2901,(R Z6913 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4047 u63 63) u78 78),(R (R Z7751 u30 30) u111 111),(R (R Z649 u78 78) u109 109)⟩,⟨Z1336,Z4921,Z1336,Z1336⟩,⟨Z2215,Z6186,Z2215,Z2215⟩,⟨(R u124 Z3088 124),Z7059,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,(R (R Z7253 u30 30) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z899,(R Z4376 u102 102),Z899,Z899⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5179,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2613,(R (R Z6598 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨Z310,Z3691,Z7425,Z310⟩,⟨Z1082,(R Z4620 u63 63),Z1082,Z1082⟩,⟨Z1865,(R Z5522 u102 102),Z1865,Z1865⟩,⟨(R u53 Z2755 53),Z6800,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z490,Z3868,(R Z7620 u111 111),Z490⟩,⟨(R u32 Z1202 32),(R Z4820 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5785 u63 63),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2927 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z711,Z4104,(R (R Z7791 u46 46) u111 111),Z711⟩,⟨(R u27 Z1364 27),Z4970,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2264 u48 48),(R Z6254 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7085 u30 30),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,Z7294,(R u68 Z162 68)⟩,⟨Z956,(R Z4420 u63 63),Z956,Z956⟩,⟨Z1724,Z5231,Z1724,Z1724⟩,⟨Z2667,(R (R Z6688 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3732,(R (R Z7460 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1120,Z4714,Z1120,Z1120⟩,⟨Z1947,Z5557,Z1947,Z1947⟩,⟨Z2806,(R Z6840 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z551 4),(R Z3982 u78 78),Z7661,(R u4 Z551 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4855 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2160,Z5974,Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z729,Z4146,Z7818,Z729⟩,⟨Z1474,Z5008,Z1474,Z1474⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R Z6345 u64 64) u128 128),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3263 u111 111),(R Z7129 u30 30),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3591,(R Z7339 u46 46),(R u1 Z186 1)⟩,⟨(R u4 Z990 4),(R (R Z4511 u63 63) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,Z5283,Z1788,Z1788⟩,⟨(R u124 Z2706 124),Z6736,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3782,Z7515,(R u68 Z379 68)⟩,⟨Z1146,(R Z4749 u78 78),Z1146,Z1146⟩,⟨Z2007,(R Z5670 u102 102),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4013 u78 78),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1311 u30 30),(R Z4894 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2184,Z6110,Z2184,Z2184⟩,⟨(R u121 Z2979 121),(R Z7028 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4205 u102 102),(R (R Z7842 u64 64) u128 128),(R Z756 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5052,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2495 112),Z6414,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3373,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34471 ok34471)
