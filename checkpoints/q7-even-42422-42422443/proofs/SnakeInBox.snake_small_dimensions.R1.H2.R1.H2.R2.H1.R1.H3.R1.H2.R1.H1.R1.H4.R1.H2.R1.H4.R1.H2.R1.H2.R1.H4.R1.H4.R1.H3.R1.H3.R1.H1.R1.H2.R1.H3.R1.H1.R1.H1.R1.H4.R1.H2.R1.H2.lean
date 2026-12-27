import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s27460 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666572345390) (lf 7674638259462424887334) (lf 90117)) (node (lf 12416524455) (lf 8456699948) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412361) (lf 1130500273425743892) (lf 53331750412361) (lf 53331750412361)) (node (lf 66527500640313) (lf 990873291411587086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1646725) (lf 126452763508814) (lf 990910677626060856) (lf 1646725)) (node (lf 12148170899) (lf 98964368638004) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1022435873675477028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227941) (lf 6936696429023057936404) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 8321859612) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 963872580610670650) (lf 68723570860061) (lf 68723570860061)) (node (lf 135805189808295) (lf 1022431477373730878) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 7231871356900223533078) (lf 3408225) (lf 3408225))) (node (node (lf 14966595727) (lf 119855223881756) (lf 14966595727) (lf 14966595727)) (node (lf 1035945575462789254) (lf 119855089909850) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911023) (lf 999881590043754508) (lf 16040911023) (lf 16040911023)) (node (lf 125353386082332) (lf 7674674284960909033504) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 1138823) (lf 98964502642695) (lf 999903582021468198) (lf 1138823)) (node (lf 12550791339) (lf 7527109347266800336942) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 1022407285433204758) (lf 1761491) (lf 1761491)) (node (lf 14020088513050675347516) (lf 7674566188674247294990) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13624270987) (lf 1035947769988956250) (lf 990910677894496316) (lf 13624270987)) (node (lf 103915996995733) (lf 1026919679140855860) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 124809469280294) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 7010510426915794632724) (lf 3408183) (lf 3408183))) (node (node (lf 10256777027746147745798) (lf 1035926877187244060) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564847) (lf 102263037886522) (lf 1564847) (lf 1564847)) (node (lf 15638257865) (lf 124809335324742) (lf 15638257865) (lf 15638257865)) (node (lf 3457387) (lf 7010609507207108591638) (lf 3457387) (lf 3457387))) (node (node (lf 1319065) (lf 95663954444332) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 1022395190134030348) (lf 15638012103) (lf 15638012103)) (node (lf 958563) (lf 6494001588452941152268) (lf 958563) (lf 958563)) (node (lf 98965106622508) (lf 990896382364074016) (lf 98965106622508) (lf 98965106622508)))) (node (node (node (lf 1155205) (lf 8456159239) (lf 7231979457584931782704) (lf 1155205)) (node (lf 34637904994319) (lf 95665967972398) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564237461) (lf 138003608682518) (lf 14564237461) (lf 14564237461)) (node (lf 3293449) (lf 990893082621181966) (lf 3293449) (lf 3293449))) (node (node (lf 9961448974183116652550) (lf 125353252077668) (lf 1044957172092174398) (lf 9961448974183116652550)) (node (lf 34638307581975) (lf 6443089974) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769360) (lf 124809469362224) (lf 193520556769360) (lf 193520556769360)) (node (lf 3350935) (lf 990895282047123476) (lf 3350935) (lf 3350935))) (node (node (lf 5973155865) (lf 102259816349724) (lf 5973155865) (lf 5973155865)) (node (lf 855787295642878112) (lf 112158642733132) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 2056429) (lf 127558584352872) (lf 2056429) (lf 2056429)) (node (lf 3391869) (lf 999913476552523798) (lf 3391869) (lf 3391869))) (node (node (lf 125906229436579) (lf 8053506092) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 124809334849548) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 999900281741705228) (lf 2023635) (lf 2023635)) (node (lf 126450682658823) (lf 8560226086891635212320) (lf 126450682658823) (lf 126450682658823)))) (node (node (node (lf 335879) (lf 102263507894330) (lf 1044956071641022512) (lf 335879)) (node (lf 1450033) (lf 95665968349230) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713690646) (lf 1022431475360464928) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3326229) (lf 999917874062229518) (lf 3326229) (lf 3326229))) (node (node (lf 5436088337) (lf 8926511224) (lf 122060556255302) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 8322285622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108474179749) (lf 124809469427768) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 999917874464882708) (lf 3244369) (lf 3244369))) (node (node (lf 14698373267) (lf 125351037091868) (lf 14698373267) (lf 14698373267)) (node (lf 15369543875) (lf 8456699982) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613)) (node (lf 126452897726469) (lf 7010510433512864399392) (lf 126452897726469) (lf 126452897726469))) (node (node (lf 1035920284480454790) (lf 8322138156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 1022421578547707918) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547829) (lf 7674737324360576057356) (lf 16443547829) (lf 16443547829)) (node (lf 837765197128482862) (lf 999900283352317988) (lf 837765197128482862) (lf 837765197128482862))))) (node (node (node (node (lf 155655) (lf 98961281417221) (lf 6936804525309719674918) (lf 155655)) (node (lf 15637749925) (lf 810743596881182766) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 1022421578950361108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543862660726840) (lf 6936651389728249266190) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1384601) (lf 8926494798) (lf 1044957171689521208) (lf 1384601)) (node (lf 1482805) (lf 963869284357554228) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1022413883576811558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 7674566191972782178324) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 95663954444316) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 102262903521338) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870067985174806694) (lf 138003609010238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 990883187553255446) (lf 3514795) (lf 3514795))) (node (node (lf 1564815) (lf 8322285596) (lf 1564815) (lf 1564815)) (node (lf 5436416071) (lf 126452159529056) (lf 5436416071) (lf 5436416071)) (node (lf 1941737) (lf 6936696424625011425292) (lf 1941737) (lf 1941737)) (node (lf 9060679708) (lf 8560118000500578123808) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 1204363) (lf 8926117942) (lf 122060555993126) (lf 1204363)) (node (lf 837765199679471754) (lf 837765194645454894) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 1130500273559961622) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884832075838) (lf 8560009904213916385294) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 24740957888523) (lf 119855693938778) (lf 1044957171957956668) (lf 24740957888523)) (node (lf 134702591025317) (lf 98964503199796) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547387064394) (lf 1022420481317765168) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227961) (lf 7674638249566820237332) (lf 3227961) (lf 3227961))) (node (node (lf 14429642899) (lf 102258474139676) (lf 14429642899) (lf 14429642899)) (node (lf 12819308705) (lf 1035930177198932026) (lf 12819308705) (lf 12819308705)) (node (lf 1049465172316979368) (lf 1022435876628267088) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359091) (lf 999902481436082198) (lf 3359091) (lf 3359091))) (node (node (lf 11476967587) (lf 98959670804524) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 974931) (lf 999890386136907788) (lf 974931) (lf 974931)) (node (lf 102263507337260) (lf 7674728328156437577760) (lf 102263507337260) (lf 102263507337260)))) (node (node (node (lf 1105927) (lf 102263507501114) (lf 7969876242132420296752) (lf 1105927)) (node (lf 105015240155303) (lf 981880382721572910) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482261) (lf 1022408385615937568) (lf 16443482261) (lf 16443482261)) (node (lf 3244301) (lf 7969840194643703595022) (lf 3244301) (lf 3244301))) (node (node (lf 11745239183) (lf 126452159528965) (lf 999907982081310788) (lf 11745239183)) (node (lf 31339772813353) (lf 8322138166) (lf 31339772813353) (lf 31339772813353)) (node (lf 827491) (lf 1130506872911527992) (lf 827491) (lf 827491)) (node (lf 3342661) (lf 990896381558767636) (lf 3342661) (lf 3342661))) (node (node (lf 14563877015) (lf 1026922976333217820) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 1035945568885194830) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 6051171644292049518604) (lf 2056431) (lf 2056431)) (node (lf 3506557) (lf 1044957169407819798) (lf 3506557) (lf 3506557))) (node (node (lf 8412526037914533249156) (lf 102259816349740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531386380) (lf 1044959917515800588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056371) (lf 7969840193544191967244) (lf 2056371) (lf 2056371)) (node (lf 8926494764) (lf 1044957170078908448) (lf 8926494764) (lf 8926494764)))) (node (node (node (lf 335889) (lf 112159246516300) (lf 7969840217733447778360) (lf 335889)) (node (lf 1369121227708629008) (lf 98964502659124) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110881991) (lf 138003474546720) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))) (node (node (lf 14026940559) (lf 9060728956) (lf 1044956073788506192) (lf 14026940559)) (node (lf 11585104751532957909034) (lf 125352647884854) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003056068993060733092) (lf 1130507972691607612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178841) (lf 6493974572352735019030) (lf 3178841) (lf 3178841))) (node (node (lf 33537319477269) (lf 8456355868) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412634141899923931268) (lf 981902374833176662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733)) (node (lf 98964972404764) (lf 6789194540624220913696) (lf 98964972404764) (lf 98964972404764))) (node (node (lf 2751782949) (lf 119853210615852) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 1022431474152505358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 990906276626694156) (lf 8121147495) (lf 8121147495)) (node (lf 963865986829303854) (lf 7674692301558441803812) (lf 963865986829303854) (lf 963865986829303854))))) (node (node (node (node (lf 286731) (lf 98964972765236) (lf 8560118003799113007142) (lf 286731)) (node (lf 8560118009301034123428) (lf 95662746550318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432137) (lf 1022431474555158548) (lf 14027432137) (lf 14027432137)) (node (lf 1007707) (lf 6051252710184853962766) (lf 1007707) (lf 1007707))) (node (node (lf 1138699) (lf 981902375437156438) (lf 999903583497863228) (lf 1138699)) (node (lf 33538661720085) (lf 981883682867068980) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 1022421580158320678) (lf 66526963769369) (lf 66526963769369)) (node (lf 3457327) (lf 8560009907512451268628) (lf 3457327) (lf 3457327))) (node (node (lf 10182836929063844724740) (lf 98959670804508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576148527) (lf 963872583160873018) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273498665) (lf 1022431477776384068) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359079) (lf 7674638250666331865110) (lf 3359079) (lf 3359079))) (node (node (lf 999903581619536014) (lf 125352782102556) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 5973286981) (lf 8456732768) (lf 5973286981) (lf 5973286981)) (node (lf 1941681) (lf 999887087601975308) (lf 1941681) (lf 1941681)) (node (lf 9060712476) (lf 7674692299359418548256) (lf 9060712476) (lf 9060712476)))) (node (node (node (lf 1597587) (lf 125353251864630) (lf 990893084902883376) (lf 1597587)) (node (lf 33538124849165) (lf 837765196658720814) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832836819) (lf 1022421579084578838) (lf 14832836819) (lf 14832836819)) (node (lf 3260675) (lf 7969741115451901263886) (lf 3260675) (lf 3260675))) (node (node (lf 81000833945388945089052676) (lf 8926511200) (lf 7969885257028256448574) (lf 81000833945388945089052676)) (node (lf 9002857885867424759956) (lf 102262634922038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 1130511270421233712) (lf 14967070931) (lf 14967070931)) (node (lf 3391803) (lf 7674674278363839266836) (lf 3391803) (lf 3391803))) (node (node (lf 2214797335) (lf 119852807667740) (lf 2214797335) (lf 2214797335)) (node (lf 12685090993) (lf 102263038115898) (lf 12685090993) (lf 12685090993)) (node (lf 909387) (lf 1044959922079203408) (lf 909387) (lf 909387)) (node (lf 3408249) (lf 999903580947726358) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 98962489376812) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 1022418279878557708) (lf 5302231115) (lf 5302231115)) (node (lf 111830139851395718072385586) (lf 7969786150348663422988) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 8926117932) (lf 8560172043696106668064) (lf 8926117932) (lf 8926117932)))) (node (node (node (lf 581639) (lf 102261024309253) (lf 7969885249331675054128) (lf 581639)) (node (lf 105015105872015) (lf 95665565466670) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854691476) (lf 1022418281220735008) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3162383) (lf 999903580410855438) (lf 3162383) (lf 3162383))) (node (node (lf 1140973581) (lf 126452763705446) (lf 8560262135479863541828) (lf 1140973581)) (node (lf 11511025036863824265240) (lf 117656066375734) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892579) (lf 1130511270958104632) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 7969876226739257507860) (lf 3260743) (lf 3260743))) (node (node (lf 14563942553) (lf 112156629106716) (lf 14563942553) (lf 14563942553)) (node (lf 55530505150531) (lf 119854821228622) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859755) (lf 6936615359831718608908) (lf 1859755) (lf 1859755)) (node (lf 3408255) (lf 6936714450018637217824) (lf 3408255) (lf 3408255))) (node (node (lf 56628540203047) (lf 1035930175722176556) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 1130491476929937422) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 7674701295563557027852) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 8456077319) (lf 7010555471708161441828) (lf 8456077319) (lf 8456077319)))) (node (node (node (lf 79791760605869320014184452) (lf 112159112527948) (lf 990896383974686776) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 8412553066105004310580) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1130531060557086752) (lf 119311441649815) (lf 119311441649815)) (node (lf 3440925) (lf 7969669061156398088212) (lf 3440925) (lf 3440925))) (node (node (lf 14027071633) (lf 102258474057756) (lf 1044957173837004888) (lf 14027071633)) (node (lf 12819325099) (lf 8322482230) (lf 12819325099) (lf 12819325099)) (node (lf 108203214782563847118798918) (lf 1022435875286089788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 7231844335302459260950) (lf 3359067) (lf 3359067))) (node (node (lf 1279055281669775372) (lf 117655797940252) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 98531217785703672605851654) (lf 1026938371241181270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 999880490532110348) (lf 8523735143) (lf 8523735143)) (node (lf 9060139036) (lf 7674638256163890004000) (lf 9060139036) (lf 9060139036))) (node (node (lf 3288670245) (lf 8322285612) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 124809469083662) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800663) (lf 1044956069225103372) (lf 8523800663) (lf 8523800663)) (node (lf 1026916381612605486) (lf 999903581887250468) (lf 1026916381612605486) (lf 1026916381612605486))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972994612) (lf 990895283255083046) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1035923578652377134) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 138003608666132) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 6936696425724523053070) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11476770955) (lf 117656670666838) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 103916265447603) (lf 1035926877187604532) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691900407449987383320) (lf 1022431475763118118) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260721) (lf 7674584206371291693076) (lf 3260721) (lf 3260721))) (node (node (lf 12147957909) (lf 963869282075574300) (lf 12147957909) (lf 12147957909)) (node (lf 1432179320012849198) (lf 981886981804605498) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 66527500738601) (lf 138003609059396) (lf 66527500738601) (lf 66527500738601)) (node (lf 3228009) (lf 7674674279463350894614) (lf 3228009) (lf 3228009))) (node (node (lf 1297054836503805968) (lf 8456699932) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047159881) (lf 125352782299236) (lf 7047159881) (lf 7047159881)) (node (lf 15638077617) (lf 7231862344203410636812) (lf 15638077617) (lf 15638077617)) (node (lf 9060728860) (lf 8560136014899087638560) (lf 9060728860) (lf 9060728860)))) (node (node (node (lf 106501) (lf 8926494774) (lf 7674692308155511570480) (lf 106501)) (node (lf 90673421238059478307602444) (lf 95663954706478) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832836805) (lf 1022431474689376278) (lf 14832836805) (lf 14832836805)) (node (lf 3178761) (lf 7674638246268285353998) (lf 3178761) (lf 3178761))) (node (node (lf 918813498284261508) (lf 125353252028516) (lf 990910678028714046) (lf 918813498284261508)) (node (lf 34638441930803) (lf 1035940071326974006) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832845004) (lf 1130517867491098672) (lf 14832845004) (lf 14832845004)) (node (lf 3162431) (lf 7010609506107596963860) (lf 3162431) (lf 3162431))) (node (node (lf 3825410069) (lf 8053506076) (lf 3825410069) (lf 3825410069)) (node (lf 12416589985) (lf 963882478899740748) (lf 12416589985) (lf 12416589985)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443)) (node (lf 3506553) (lf 7969885235038023893014) (lf 3506553) (lf 3506553))) (node (node (lf 88253503491431971867082756) (lf 5234933804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 1022424876948422668) (lf 14698520779) (lf 14698520779)) (node (lf 2007251) (lf 7231952416195958210572) (lf 2007251) (lf 2007251)) (node (lf 125353251864620) (lf 8560181050895361425440) (lf 125353251864620) (lf 125353251864620)))) (node (node (node (lf 1630343) (lf 1026922978682372154) (lf 8560226095687728234544) (lf 1630343)) (node (lf 8781442908838841073806) (lf 1026916381008625710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 1022421579755667488) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 990906276760911886) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 8926494840) (lf 999913479773749318) (lf 2214731789)) (node (lf 12416622761) (lf 119855223881782) (lf 12416622761) (lf 12416622761)) (node (lf 57731139018789) (lf 1130517868027969592) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 999907978860085268) (lf 3490125) (lf 3490125))) (node (node (lf 1794195) (lf 112158642372636) (lf 1794195) (lf 1794195)) (node (lf 11953940561512800755716) (lf 8456503374) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9224444023323630321834) (lf 990869992742436876) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539327) (lf 990882088712699936) (lf 3539327) (lf 3539327))) (node (node (lf 96218610196643) (lf 112156629106732) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724033677) (lf 1130500273023090702) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566565) (lf 7969876222341210996748) (lf 8389566565) (lf 8389566565)) (node (lf 95661135872005) (lf 6936804524210208047140) (lf 95661135872005) (lf 95661135872005)))) (node (node (node (lf 1646727) (lf 117656804573262) (lf 990899682509619256) (lf 1646727)) (node (lf 3557187603) (lf 918833288083767348) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068487) (lf 1022420480512458788) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 6051252713483388846100) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 119852807585820) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504349) (lf 918836585008037946) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805324288199) (lf 138003608993852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 999887088273063958) (lf 3490139) (lf 3490139))) (node (node (lf 1564833) (lf 1026940568519524380) (lf 1564833) (lf 1564833)) (node (lf 127008023044291) (lf 1035947767908532314) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735087) (lf 6936651388628737638412) (lf 8523735087) (lf 8523735087)) (node (lf 117656804573212) (lf 8560081971703559094304) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 7046832169) (lf 125352782102572) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 1022405086275698708) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 6789068429939049660430) (lf 7986667575) (lf 7986667575)) (node (lf 95666572329006) (lf 122060555976740) (lf 95666572329006) (lf 95666572329006)))))) (node (node (node (node (node (lf 155653) (lf 98964972421172) (lf 990888686185218086) (lf 155653)) (node (lf 15637749927) (lf 8456732716) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412305) (lf 1022418280415428628) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466164312) (lf 999880490666328078) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253521) (lf 8926462030) (lf 999917876880801848) (lf 1253521)) (node (lf 12550824099) (lf 98964502855732) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 124809335046180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309861) (lf 7010483405318030360596) (lf 3309861) (lf 3309861))) (node (node (lf 1237139) (lf 8456077340) (lf 1237139) (lf 1237139)) (node (lf 33538661785629) (lf 102261024473146) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266394310) (lf 1130522266477199422) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 7305658333195195957270) (lf 3440993) (lf 3440993))) (node (node (lf 1237135) (lf 125351037239324) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 119855224127578) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958121) (lf 8559964867118130970636) (lf 1958121) (lf 1958121)) (node (lf 126450682527749) (lf 7969822190140798730272) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 1204359) (lf 102263507337270) (lf 999906880556400678) (lf 1204359)) (node (lf 11745452171) (lf 837765193437495342) (lf 11745452171) (lf 11745452171)) (node (lf 1794259) (lf 1022408384944848918) (lf 1794259) (lf 1794259)) (node (lf 1720444884832141422) (lf 7969714093854136991758) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1400971) (lf 119855693889626) (lf 999917877149237308) (lf 1400971)) (node (lf 99517816152213) (lf 1026919679543509044) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547387064394) (lf 1044959919260631078) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3424567) (lf 6789194534027151147028) (lf 3424567) (lf 3424567))) (node (node (lf 84023517546404981246148614) (lf 98964099989532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325103) (lf 1026922977944174650) (lf 12819325103) (lf 12819325103)) (node (lf 15638257833) (lf 124809469542470) (lf 15638257833) (lf 15638257833)) (node (lf 3506539) (lf 7674692293861860409366) (lf 3506539) (lf 3506539))) (node (node (lf 1319057) (lf 95665565057068) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 1022398488668962828) (lf 14027399365) (lf 14027399365)) (node (lf 958547) (lf 7010510422517748121612) (lf 958547) (lf 958547)) (node (lf 3624239109) (lf 999903581618815008) (lf 3624239109) (lf 3624239109)))) (node (node (node (lf 1220741) (lf 9060728886) (lf 990896383437815856) (lf 1220741)) (node (lf 34637770711055) (lf 963865984212058158) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449493) (lf 1044959918186889238) (lf 16443449493) (lf 16443449493)) (node (lf 3326217) (lf 999900281875922958) (lf 3326217) (lf 3326217))) (node (node (lf 9961593089371192508422) (lf 125352782102535) (lf 7674737355146901635140) (lf 9961593089371192508422)) (node (lf 93696104730989123407855654) (lf 125351037091894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520556769312) (lf 138003608895536) (lf 193520556769312) (lf 193520556769312)) (node (lf 3547567) (lf 999902481301864468) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 963872580610506780) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 112158642765900) (lf 1597507) (lf 1597507)) (node (lf 1941707) (lf 138004280361064) (lf 1941707) (lf 1941707)) (node (lf 3416479) (lf 990910675344359446) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 8321941548) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 138003474382860) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 7010609501709550452748) (lf 2023603) (lf 2023603)) (node (lf 126452897726508) (lf 999917875270189088) (lf 126452897726508) (lf 126452897726508)))) (node (node (node (lf 598023) (lf 102263037575175) (lf 1044957171152650288) (lf 598023)) (node (lf 11215841098488869093392) (lf 837768490630168628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 1022435873407041568) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162391) (lf 122060555796494) (lf 3162391) (lf 3162391))) (node (node (lf 5436219409) (lf 8456699911) (lf 999917878491414608) (lf 5436219409)) (node (lf 11585104751533025091634) (lf 8456503350) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9003074085041039229124) (lf 138003608961080) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260753) (lf 122060555845652) (lf 3260753) (lf 3260753))) (node (node (lf 14698373259) (lf 126450682937372) (lf 14698373259) (lf 14698373259)) (node (lf 13758963909) (lf 8456732750) (lf 13758963909) (lf 13758963909)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005)) (node (lf 8926511111) (lf 7969741125347505913888) (lf 8926511111) (lf 8926511111))) (node (node (lf 1035923583082487942) (lf 117654187327532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629901) (lf 1130507969604599822) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007221) (lf 7969885229540465754124) (lf 2007221) (lf 2007221)) (node (lf 837765192095219719) (lf 8560118002699601379364) (lf 837765192095219719) (lf 837765192095219719))))) (node (node (node (node (lf 286727) (lf 98964972617780) (lf 7674674288259443916838) (lf 286727)) (node (lf 12416589993) (lf 810743598760230958) (lf 12416589993) (lf 12416589993)) (node (lf 12396576851988690042896) (lf 1130507970007253012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496542763149099064) (lf 7305586271203111387150) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1646745) (lf 8322138119) (lf 7231979464182001549372) (lf 1646745)) (node (lf 33538930286629) (lf 963869284625989684) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022418281623388198) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711))) (node (node (lf 29139004497941) (lf 95665565057052) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 102263037739066) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 1044959920871243838) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 999890386807996438) (lf 3539297) (lf 3539297))) (node (node (lf 1826959) (lf 8456503324) (lf 1826959) (lf 1826959)) (node (lf 5973286983) (lf 126452293746784) (lf 5973286983) (lf 5973286983)) (node (lf 15906709713) (lf 7010483400919983849484) (lf 15906709713) (lf 15906709713)) (node (lf 8321728517) (lf 7010609512704666730528) (lf 8321728517) (lf 8321728517)))) (node (node (node (lf 1335435) (lf 5234933767) (lf 1044957170481561638) (lf 1335435)) (node (lf 33538393350181) (lf 8412553062806469427246) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 1022418280549646358) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 6936714440123032567822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 42334217674763) (lf 125351037239301) (lf 7969876249829001691198) (lf 42334217674763)) (node (lf 103915996881045) (lf 98964503232564) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087323) (lf 1022421580829409328) (lf 14967087323) (lf 14967087323)) (node (lf 3277113) (lf 990888684977258516) (lf 3277113) (lf 3277113))) (node (node (lf 963853893275631750) (lf 112155286749212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564857) (lf 1035930177333149754) (lf 1564857) (lf 1564857)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421)) (node (lf 3424627) (lf 7674701301061115166742) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 837768490630152236) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 6936768482219049484300) (lf 974899) (lf 974899)) (node (lf 102263641554988) (lf 7969876233336327274528) (lf 102263641554988) (lf 102263641554988)))) (node (node (node (lf 122887) (lf 102259816349703) (lf 990899681972748336) (lf 122887)) (node (lf 97318524477583) (lf 981880384332185646) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443285653) (lf 1130494776672829472) (lf 16443285653) (lf 16443285653)) (node (lf 3260685) (lf 990895281644470286) (lf 3260685) (lf 3260685))) (node (node (lf 11745222795) (lf 126452763689062) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 66524279136309) (lf 8456355894) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875)) (node (lf 3162439) (lf 999903580813508628) (lf 3162439) (lf 3162439))) (node (node (lf 10805780629) (lf 102262634922012) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 117655797940302) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 6124958620587021942796) (lf 1958091) (lf 1958091)) (node (lf 3539325) (lf 6125057710773940551712) (lf 3539325) (lf 3539325))) (node (node (lf 1026919682161262724) (lf 963872580610506796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 1022398488803180558) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 990895281510252556) (lf 1859795) (lf 1859795)) (node (lf 8321859591) (lf 8560036937906308562980) (lf 8321859591) (lf 8321859591)))) (node (node (node (lf 598033) (lf 1026932874152804428) (lf 990895284463042616) (lf 598033)) (node (lf 1450159) (lf 837768491972378676) (lf 1450159) (lf 1450159)) (node (lf 135804653084887) (lf 124809469231136) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293463) (lf 6789077440436839301140) (lf 3293463) (lf 3293463))) (node (node (lf 10805715085) (lf 95660598984732) (lf 1044957173300133968) (lf 10805715085)) (node (lf 12819341499) (lf 125352782102582) (lf 12819341499) (lf 12819341499)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227993) (lf 6789122477532624715798) (lf 3227993) (lf 3227993))) (node (node (lf 33537319477261) (lf 981902372551442460) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 981902374967394390) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 7674512144379207122956) (lf 1941709) (lf 1941709)) (node (lf 98959536390151) (lf 6936768493214165762080) (lf 98959536390151) (lf 98959536390151))) (node (node (lf 3288670247) (lf 1026940568519524396) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1022435872199081998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 999913475881435148) (lf 8121147479) (lf 8121147479)) (node (lf 95666437881902) (lf 990895283120865316) (lf 95666437881902) (lf 95666437881902))))) (node (node (node (node (lf 548875) (lf 1026919680013271092) (lf 7010609516003201613862) (lf 548875)) (node (lf 1400875) (lf 963865983540707374) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 1022435872601735188) (lf 14027432081) (lf 14027432081)) (node (lf 1007675) (lf 6125039686479826386958) (lf 1007675) (lf 1007675))) (node (node (lf 1006739467) (lf 1026938371845161046) (lf 8560145037491505184828) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 981883683135504436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 1130507971215212582) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178801) (lf 6493992585651732906004) (lf 3178801) (lf 3178801))) (node (node (lf 10182836931263069331460) (lf 837768490630152220) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 69823216705591) (lf 963872583295090746) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755017) (lf 1022435875822960708) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408231) (lf 990888685111476246) (lf 3408231) (lf 3408231))) (node (node (lf 1318945) (lf 126452159528988) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1035953267077333092) (lf 7047028805) (lf 7047028805)) (node (lf 15906513073) (lf 8560009903114404757516) (lf 15906513073) (lf 15906513073)) (node (lf 8455946245) (lf 7969840204539308245024) (lf 8455946245) (lf 8455946245)))) (node (node (node (lf 1597603) (lf 8053506055) (lf 999900284157624368) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 918829987938271278) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564352197) (lf 1130507970141470742) (lf 14564352197) (lf 14564352197)) (node (lf 3416479) (lf 990883187016384526) (lf 3416479) (lf 3416479))) (node (node (lf 81000834017446539126980612) (lf 8456503303) (lf 990900782423916606) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 102262903357494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070923) (lf 1022425978875985968) (lf 14967070923) (lf 14967070923)) (node (lf 3473723) (lf 7969822183543728963604) (lf 3473723) (lf 3473723))) (node (node (lf 3825410071) (lf 6442893340) (lf 3825410071) (lf 3825410071)) (node (lf 1548473) (lf 963882476215320652) (lf 1548473) (lf 1548473)) (node (lf 909355) (lf 124809335472216) (lf 909355) (lf 909355)) (node (lf 3424633) (lf 7969876227838769135638) (lf 3424633) (lf 3424633))) (node (node (lf 8338730055520019054755) (lf 98964368425004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 1022420478901846028) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 990888684440387596) (lf 2023669) (lf 2023669)) (node (lf 119855693643820) (lf 7674737335355692335136) (lf 119855693643820) (lf 119855693643820)))) (node (node (node (lf 1171591) (lf 102261024309255) (lf 990900781484392496) (lf 1171591)) (node (lf 131403384938639) (lf 95665833902126) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070428668052) (lf 1130504672277626912) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3211535) (lf 7674728318260832927758) (lf 3211535) (lf 3211535))) (node (node (lf 2214731791) (lf 126452293746695) (lf 122060556238916) (lf 2214731791)) (node (lf 94300641405253634983526424) (lf 117656200593462) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1859779) (lf 1022425979412856888) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 990899680093700116) (lf 3293511) (lf 3293511))) (node (node (lf 14564139161) (lf 1026932871938015260) (lf 14564139161) (lf 14564139161)) (node (lf 55530505183301) (lf 119855089664078) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 7010402336126691033100) (lf 2056395) (lf 2056395)) (node (lf 3441023) (lf 7010501426313609642016) (lf 3441023) (lf 3441023))) (node (node (lf 88858040197222780681601030) (lf 102262634922028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1022407284896333838) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389599349) (lf 990896381021896716) (lf 8389599349) (lf 8389599349)) (node (lf 9060728876) (lf 990888686051000356) (lf 9060728876) (lf 9060728876)))) (node (node (node (lf 1187975) (lf 112159112544332) (lf 999903583229427768) (lf 1187975)) (node (lf 3691421747) (lf 837768495059386420) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1022408385884373028) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490077) (lf 990874391325884436) (lf 3490077) (lf 3490077))) (node (node (lf 14027202705) (lf 112155286667292) (lf 127558248792168) (lf 14027202705)) (node (lf 9224227824150620029098) (lf 8456699958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798886) (lf 124809335242812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 7674566193072293806102) (lf 3391835) (lf 3391835))) (node (node (lf 1279055281468375052) (lf 117656066375708) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 98531217821732469624815622) (lf 117656066654294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 8559955859918876213260) (lf 7449927759) (lf 7449927759)) (node (lf 102263507337244) (lf 7969786161343779700768) (lf 102263507337244) (lf 102263507337244))) (node (node (lf 3825541157) (lf 8456503340) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551622) (lf 138003608616974) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800631) (lf 6051198666989325418510) (lf 8523800631) (lf 8523800631)) (node (lf 1035923580867362862) (lf 990899681167441956) (lf 1035923580867362862) (lf 1035923580867362862))))) (node (node (node (node (lf 1138821) (lf 98965107212340) (lf 999902482509824038) (lf 1138821)) (node (lf 3959775267) (lf 95665565122606) (lf 3959775267) (lf 3959775267)) (node (lf 5839151171) (lf 1044959918052671508) (lf 5839151171) (lf 5839151171)) (node (lf 14020088513050675347516) (lf 7010483402019495477262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13624254603) (lf 117656804884566) (lf 990900782289698876) (lf 13624254603)) (node (lf 101716973740197) (lf 98964100350004) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 1130517866820010022) (lf 14564384969) (lf 14564384969)) (node (lf 3309873) (lf 990882087907393556) (lf 3309873) (lf 3309873))) (node (node (lf 810731505810817156) (lf 981883680853491740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1432213954964668462) (lf 1026922976333529146) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 13282128667113555558440) (lf 1044959921273897028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309929) (lf 7969822184643240591382) (lf 3309929) (lf 3309929))) (node (node (lf 10625756950164750401552) (lf 8456732700) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490512069) (lf 126452293894246) (lf 13490512069) (lf 13490512069)) (node (lf 1712305) (lf 7674584201973245181964) (lf 1712305) (lf 1712305)) (node (lf 95666437472300) (lf 7231979448788838760480) (lf 95666437472300) (lf 95666437472300)))) (node (node (node (lf 172037) (lf 9060712502) (lf 7969840213335401267248) (lf 172037)) (node (lf 1433647) (lf 1035923578652573742) (lf 1433647) (lf 1433647)) (node (lf 16443482329) (lf 1022435872735952918) (lf 16443482329) (lf 16443482329)) (node (lf 3211529) (lf 7969786151448175050766) (lf 3211529) (lf 3211529))) (node (node (lf 112159649513604) (lf 125352379449351) (lf 999917877283455038) (lf 112159649513604)) (node (lf 34638441930791) (lf 112158508154934) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070935) (lf 1022435874480783408) (lf 14967070935) (lf 14967070935)) (node (lf 3211583) (lf 7231970434992514236436) (lf 3211583) (lf 3211583))) (node (node (lf 5972893717) (lf 8321941532) (lf 5972893717) (lf 5972893717)) (node (lf 1515697) (lf 112158508318796) (lf 1515697) (lf 1515697)) (node (lf 109412288176133264657432618) (lf 15235530972) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3187075) (lf 999907978994302998) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 119852807667756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1022425976460066828) (lf 13758980235) (lf 13758980235)) (node (lf 2007219) (lf 7674674273965792755724) (lf 2007219) (lf 2007219)) (node (lf 125351036813319) (lf 7969930276531855818784) (lf 125351036813319) (lf 125351036813319)))) (node (node (node (lf 57349) (lf 102263642062906) (lf 990910677089189936) (lf 57349)) (node (lf 8781505959783715651726) (lf 1035923580263383086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 1130507970812559392) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 999913476015652878) (lf 3227925) (lf 3227925))) (node (node (lf 3288473613) (lf 8322482183) (lf 990910678565584966) (lf 3288473613)) (node (lf 12416622745) (lf 125351037239350) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280644) (lf 1022435875017654328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408207) (lf 999913476418306068) (lf 3408207) (lf 3408207))) (node (node (lf 1532043) (lf 117653516173340) (lf 1532043) (lf 1532043)) (node (lf 13490495683) (lf 125352379449422) (lf 13490495683) (lf 13490495683)) (node (lf 1941613) (lf 999877191997177868) (lf 1941613) (lf 1941613)) (node (lf 95666437472263) (lf 6494001599448057430048) (lf 95666437472263) (lf 95666437472263))) (node (node (lf 127005338427555) (lf 112158239719468) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301325) (lf 1022418280012775438) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389566517) (lf 990899679556829196) (lf 8389566517) (lf 8389566517)) (node (lf 95666437537838) (lf 7010591500505180471332) (lf 95666437537838) (lf 95666437537838)))) (node (node (node (lf 1187973) (lf 119855693643854) (lf 8560172056890246201400) (lf 1187973)) (node (lf 3959873587) (lf 918833288486420532) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1022421580024102948) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244321) (lf 6125039689778361270292) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 6442811420) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 918836586618650682) (lf 68723570860085) (lf 68723570860085)) (node (lf 135805324288167) (lf 1044959920737026108) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 999889287296352278) (lf 3539291) (lf 3539291))) (node (node (lf 1826977) (lf 1035947767908483100) (lf 1826977) (lf 1826977)) (node (lf 963880284776317062) (lf 119854821277786) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449731119) (lf 7674521151578461880332) (lf 7449731119) (lf 7449731119)) (node (lf 119855827861532) (lf 6936804522011184791584) (lf 119855827861532) (lf 119855827861532))) (node (node (lf 7046897705) (lf 126452159529004) (lf 7046897705) (lf 7046897705)) (node (lf 44535523156041) (lf 1022407285298987028) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781975) (lf 7010429358823966933006) (lf 16577781975) (lf 16577781975)) (node (lf 95665967710213) (lf 1044956070835716132) (lf 95665967710213) (lf 95665967710213)))))) (node (node (node (node (node (lf 548869) (lf 98965106638900) (lf 999895885439959078) (lf 548869)) (node (lf 11879653541) (lf 810743594062610478) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395977) (lf 1022420479438716948) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164280) (lf 5903633721598635327502) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1384593) (lf 9060679758) (lf 122060556140600) (lf 1384593)) (node (lf 12550824083) (lf 8043744285419708792884) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 124809469263908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326245) (lf 7231844334202947633172) (lf 3326245) (lf 3326245))) (node (node (lf 1466515) (lf 95661135872028) (lf 1466515) (lf 1466515)) (node (lf 68723570810925) (lf 1035930175722340410) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 124809335259198) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473761) (lf 7674593214670058078230) (lf 3473761) (lf 3473761))) (node (node (lf 1564823) (lf 126450683084828) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 119855224160346) (lf 1646665) (lf 1646665)) (node (lf 1958097) (lf 6493974566855176880140) (lf 1958097) (lf 1958097)) (node (lf 126452897726492) (lf 990893083829141536) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 1335431) (lf 102258474139655) (lf 990906278371524646) (lf 1335431)) (node (lf 12550758563) (lf 7896044228741662457902) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 1130494776001740822) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 990879888481452046) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1663115) (lf 119855693922394) (lf 122060556173372) (lf 1663115)) (node (lf 103916265447573) (lf 1035926878798266420) (lf 103916265447573) (lf 103916265447573)) (node (lf 190223699632210) (lf 1022418282294476848) (lf 190223699632210) (lf 190223699632210)) (node (lf 3178809) (lf 6936768486617095995412) (lf 3178809) (lf 3178809))) (node (node (lf 10256777044238889312262) (lf 98964368424988) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564861) (lf 1026922978078392378) (lf 1564861) (lf 1564861)) (node (lf 15638241481) (lf 138003609075782) (lf 15638241481) (lf 15638241481)) (node (lf 3285391) (lf 7969840199041750106134) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 95665833492524) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 958515) (lf 7969741114352389636108) (lf 958515) (lf 958515)) (node (lf 8925921324) (lf 8560145022098342395936) (lf 8925921324) (lf 8925921324)))) (node (node (node (lf 1351813) (lf 918836587491065914) (lf 999903582692556848) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 963865985822670894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482309) (lf 1130531059885998102) (lf 16443482309) (lf 16443482309)) (node (lf 3178765) (lf 7010609502809062080526) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723237347941498886) (lf 125353386295396) (lf 7969885260326791331908) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 126450682937398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193520556703776) (lf 1044959919931719728) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178821) (lf 8560136008302017871892) (lf 3178821) (lf 3178821))) (node (node (lf 10805780631) (lf 981886979388424220) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 117654187327566) (lf 4765294659) (lf 4765294659)) (node (lf 1941675) (lf 5460875833932270125068) (lf 1941675) (lf 1941675)) (node (lf 3441021) (lf 999917874599100438) (lf 3441021) (lf 3441021))) (node (node (lf 810740302977712260) (lf 8456159276) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 124809469067276) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 7231970430594467725324) (lf 2056419) (lf 2056419)) (node (lf 8926461996) (lf 122060555943968) (lf 8926461996) (lf 8926461996)))) (node (node (node (lf 335877) (lf 102263642112058) (lf 7010609525898806263864) (lf 335877)) (node (lf 11215841098488869093392) (lf 98962489393204) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 1130522264463933472) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 1044956069359321102) (lf 3211543) (lf 3211543))) (node (node (lf 9731956877) (lf 9060728952) (lf 8560262142076933308496) (lf 9731956877)) (node (lf 11585104751533025091626) (lf 1035953265466703926) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9003074085041039229092) (lf 1044959920468590648) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342673) (lf 6051252714582900473878) (lf 3342673) (lf 3342673))) (node (node (lf 119859250872458) (lf 8053702684) (lf 119859250872458) (lf 119859250872458)) (node (lf 15369576645) (lf 981902372954128470) (lf 15369576645) (lf 15369576645)) (node (lf 8389500973) (lf 6789068428839538032652) (lf 8389500973) (lf 8389500973)) (node (lf 8925839388) (lf 990883188224344096) (lf 8925839388) (lf 8925839388))) (node (node (lf 1035923583015338118) (lf 117655797940268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 1022424877082640398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 990900779068473356) (lf 2023543) (lf 2023543)) (node (lf 918829990555516974) (lf 7010609514903689986084) (lf 918829990555516974) (lf 918829990555516974))))) (node (node (node (node (lf 548871) (lf 98961281417223) (lf 7969822193439333613606) (lf 548871)) (node (lf 15637815465) (lf 810743598894448686) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632502259728) (lf 1022424877485293588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1024123) (lf 990874390923231246) (lf 1024123) (lf 1024123))) (node (node (lf 1646761) (lf 8926511182) (lf 7674701321951836094524) (lf 1646761)) (node (lf 33538930286613) (lf 963869284760207412) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 1022420480646676518) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 990879888884105236) (lf 3309863) (lf 3309863))) (node (node (lf 83417800140907063963435012) (lf 95665833492508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685099188) (lf 8043744288718243676218) (lf 12685099188) (lf 12685099188)) (node (lf 66527500755045) (lf 1130531062570352702) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 8560036930209727168534) (lf 3424613) (lf 3424613))) (node (node (lf 1827007) (lf 125352379449372) (lf 1827007) (lf 1827007)) (node (lf 7047028807) (lf 8322482272) (lf 7047028807) (lf 7047028807)) (node (lf 15906709681) (lf 7674566187574735667212) (lf 15906709681) (lf 15906709681)) (node (lf 8926494748) (lf 7231970441589584003104) (lf 8926494748) (lf 8926494748)))) (node (node (node (lf 1597579) (lf 119855693643830) (lf 6936804530807277813808) (lf 1597579)) (node (lf 26941055082509) (lf 837765196256067630) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1022420479572934678) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 6936723447322287325198) (lf 3195139) (lf 3195139))) (node (node (lf 42334217805837) (lf 8926494816) (lf 990899682912272446) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 102259816349750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853203) (lf 1130507971886301232) (lf 14832853203) (lf 14832853203)) (node (lf 3309881) (lf 999895884231999508) (lf 3309881) (lf 3309881))) (node (node (lf 1253401) (lf 5234933788) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 102262903865402) (lf 1564849) (lf 1564849)) (node (lf 893003) (lf 124809469624400) (lf 893003) (lf 893003)) (node (lf 3252619) (lf 7969849206241004863510) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 918833285130780716) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 1022413881831981068) (lf 15638143177) (lf 15638143177)) (node (lf 811091) (lf 7010555458514021908492) (lf 811091) (lf 811091)) (node (lf 112159112134700) (lf 990899680899006496) (lf 112159112134700) (lf 112159112134700)))) (node (node (node (lf 188423) (lf 102263641718842) (lf 999906881227489328) (lf 188423)) (node (lf 96218744414351) (lf 981880384600621102) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691524) (lf 1022413883174158368) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3293453) (lf 999902480899211278) (lf 3293453) (lf 3293453))) (node (node (lf 783705509597364358) (lf 126452897906790) (lf 7969930296323065118788) (lf 783705509597364358)) (node (lf 66524279119913) (lf 117654187327542) (lf 66524279119913) (lf 66524279119913)) (node (lf 811075) (lf 1130507972423172152) (lf 811075) (lf 811075)) (node (lf 3211591) (lf 8560145015501272629268) (lf 3211591) (lf 3211591))) (node (node (lf 12416393365) (lf 102262903357468) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 117656066375758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 6493893502061884063756) (lf 1958059) (lf 1958059)) (node (lf 3359103) (lf 6493992592248802672672) (lf 3359103) (lf 3359103))) (node (node (lf 1026919682362613892) (lf 102261024309292) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 121510062301387) (lf 1130485979371716622) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 999902480764993548) (lf 1859763) (lf 1859763)) (node (lf 9060712492) (lf 6789194542823244169252) (lf 9060712492) (lf 9060712492)))) (node (node (node (lf 598041) (lf 1026932871938015239) (lf 999902483717783608) (lf 598041)) (node (lf 1450153) (lf 7896044232040197341236) (lf 1450153) (lf 1450153)) (node (lf 122610110881943) (lf 138003608764448) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326231) (lf 6936651393026784149524) (lf 3326231) (lf 3326231))) (node (node (lf 11879456909) (lf 98959536521244) (lf 122060556402776) (lf 11879456909)) (node (lf 12685107379) (lf 126451891093558) (lf 12685107379) (lf 12685107379)) (node (lf 1892455) (lf 1022425979681292348) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 6936696430122569564182) (lf 3277145) (lf 3277145))) (node (node (lf 33537050976269) (lf 117654187327516) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 117656066457686) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 7969660049559096819724) (lf 15906676941) (lf 15906676941)) (node (lf 98965106622492) (lf 7010555469509138186272) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 3825541159) (lf 119855089664044) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 124809334865934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 999917873928011788) (lf 8121147447) (lf 8121147447)) (node (lf 95666572099630) (lf 999902482375606308) (lf 95666572099630) (lf 95666572099630))))) (node (node (node (node (lf 286739) (lf 1026919680147488820) (lf 7674692302657953431590) (lf 286739)) (node (lf 3154485291) (lf 95663954509870) (lf 3154485291) (lf 3154485291)) (node (lf 114912656949392) (lf 124809334915092) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056411) (lf 6493974567954688507918) (lf 2056411) (lf 2056411))) (node (node (lf 9597722763) (lf 1035945571099918422) (lf 990899682778054716) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 981883683269722164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601495359512) (lf 1022424878693253158) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211569) (lf 7010501419716539875348) (lf 3211569) (lf 3211569))) (node (node (lf 99516071190675) (lf 918833285130780700) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216705583) (lf 981886979791339578) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500754985) (lf 124809335308356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424615) (lf 999895884366217238) (lf 3424615) (lf 3424615))) (node (node (lf 53328528777241) (lf 126452293746716) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973352521) (lf 125352648048740) (lf 5973352521) (lf 5973352521)) (node (lf 1908945) (lf 6789140486433576091660) (lf 1908945) (lf 1908945)) (node (lf 8926511132) (lf 990895282852429856) (lf 8926511132) (lf 8926511132)))) (node (node (node (lf 7158066364012550996100) (lf 9060679734) (lf 8560118009296671146032) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 918829989951537198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564352149) (lf 1022424877619511318) (lf 14564352149) (lf 14564352149)) (node (lf 3514795) (lf 999890386271125518) (lf 3514795) (lf 3514795))) (node (node (lf 81000834017453136398098436) (lf 9060728928) (lf 990906279982137406) (lf 81000834017453136398098436)) (node (lf 9002857884217955877012) (lf 102263037575222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 1130512369932877872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 990893083023835156) (lf 3506491) (lf 3506491))) (node (node (lf 5972893719) (lf 125351036895260) (lf 5972893719) (lf 5972893719)) (node (lf 1548465) (lf 112158508171340) (lf 1548465) (lf 1548465)) (node (lf 811083) (lf 124809469689944) (lf 811083) (lf 811083)) (node (lf 3449251) (lf 990899680227917846) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 98964502642732) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1130506869958737932) (lf 6107553867) (lf 6107553867)) (node (lf 2056437) (lf 999895883695128588) (lf 2056437) (lf 2056437)) (node (lf 119855827861548) (lf 7969885240535582031904) (lf 119855827861548) (lf 119855827861548)))) (node (node (node (lf 1237127) (lf 102263641866298) (lf 990906279042613296) (lf 1237127)) (node (lf 7010555477762724118670) (lf 95665968119854) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269451923604) (lf 1022420480244023328) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3244303) (lf 999906878945787918) (lf 3244303) (lf 3244303))) (node (node (lf 3288473615) (lf 126452897923174) (lf 7969930297422576746566) (lf 3288473615)) (node (lf 11511308765289750265880) (lf 119853210615862) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859747) (lf 1130512370469748792) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 999906879348441108) (lf 3342663) (lf 3342663))) (node (node (lf 7969822190145161576596) (lf 112158239719452) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11953832472922519257092) (lf 8053850190) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056363) (lf 7674485122781442850828) (lf 2056363) (lf 2056363)) (node (lf 3473791) (lf 7674584212968361459744) (lf 3473791) (lf 3473791))) (node (node (lf 88859811084653856798556166) (lf 102262903357484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1022408384407977998) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121131109) (lf 999903580276637708) (lf 8121131109) (lf 8121131109)) (node (lf 810743599364210734) (lf 999895885305741348) (lf 810743599364210734) (lf 810743599364210734)))) (node (node (node (lf 1253511) (lf 112159246762060) (lf 7674728341350577111096) (lf 1253511)) (node (lf 3959857203) (lf 837768495193604148) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 1022413883442593828) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522845) (lf 999881590580625428) (lf 3522845) (lf 3522845))) (node (node (lf 7674638256168252850316) (lf 5234851868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 8456732726) (lf 1548349) (lf 1548349)) (node (lf 108203214755541699262988326) (lf 138003474776124) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440987) (lf 7969714098252183502870) (lf 3440987) (lf 3440987))) (node (node (lf 1319063) (lf 117656200593436) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848774) (lf 117656200872022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 5903633720499123699724) (lf 7449927727) (lf 7449927727)) (node (lf 102263641554972) (lf 990888685782564896) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 7046766629) (lf 125352379449388) (lf 7046766629) (lf 7046766629)) (node (lf 12322785372643846045710) (lf 1044959917650018318) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986798679) (lf 6124985643284297842702) (lf 7986798679) (lf 7986798679)) (node (lf 95666572296238) (lf 999913477492047908) (lf 95666572296238) (lf 95666572296238))))) (node (node (node (node (lf 1204357) (lf 98964502642693) (lf 7674701309857208188966) (lf 1204357)) (node (lf 3959775243) (lf 95665833558062) (lf 3959775243) (lf 3959775243)) (node (lf 5839151123) (lf 1022405086409916438) (lf 5839151123) (lf 5839151123)) (node (lf 1711436586065756220) (lf 7231844330904412749838) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1171595) (lf 119855693693018) (lf 990906279847919676) (lf 1171595)) (node (lf 101716973740181) (lf 98964368785460) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 1022435873809694758) (lf 14564384921) (lf 14564384921)) (node (lf 3424565) (lf 6494001592850987663380) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 98962489376796) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 102262635233338) (lf 12819325103) (lf 12819325103)) (node (lf 13282196222757233557544) (lf 1022431477910601798) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3359083) (lf 990893083158052886) (lf 3359083) (lf 3359083))) (node (node (lf 1297089471455625232) (lf 95661135872044) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 126452293927014) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469257216176) (lf 990882087370522636) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 95666571690028) (lf 7305766425083811184672) (lf 95666571690028) (lf 95666571690028)))) (node (node (node (lf 303109) (lf 8456159237) (lf 990895283926171696) (lf 303109)) (node (lf 34637904994343) (lf 95665565319214) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836757) (lf 124809334931478) (lf 14832836757) (lf 14832836757)) (node (lf 3227913) (lf 990888684574605326) (lf 3227913) (lf 3227913))) (node (node (lf 112159850864772) (lf 125353252061284) (lf 122060556189758) (lf 112159850864772)) (node (lf 34638441930775) (lf 112158642372662) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967062742) (lf 124809335144496) (lf 14967062742) (lf 14967062742)) (node (lf 3244351) (lf 7674692292762348781588) (lf 3244351) (lf 3244351))) (node (node (lf 3825475609) (lf 8456159260) (lf 3825475609) (lf 3825475609)) (node (lf 1515681) (lf 112158642536524) (lf 1515681) (lf 1515681)) (node (lf 1958125) (lf 16846143708) (lf 1958125) (lf 1958125)) (node (lf 3219847) (lf 7969930271034297679894) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 6442893356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 1022431474018287628) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 7969822179145682452492) (lf 2056439) (lf 2056439)) (node (lf 126450682658821) (lf 990906277968871456) (lf 126450682658821) (lf 126450682658821)))) (node (node (node (lf 139271) (lf 102263507877946) (lf 999917876343930928) (lf 139271)) (node (lf 8781505959783715618958) (lf 95665834098734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713788998) (lf 1022424878290599968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277077) (lf 8560226076996030562318) (lf 3277077) (lf 3277077))) (node (node (lf 5435957261) (lf 9060712568) (lf 999917877820325958) (lf 5435957261)) (node (lf 101716906541208) (lf 126450683084854) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 124809335210040) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457359) (lf 8560226080294565445652) (lf 3457359) (lf 3457359))) (node (node (lf 1794187) (lf 119852807864348) (lf 1794187) (lf 1794187)) (node (lf 13758931139) (lf 126451891093582) (lf 13758931139) (lf 13758931139)) (node (lf 8389501029) (lf 5534689831825006821388) (lf 8389501029) (lf 8389501029)) (node (lf 8926117895) (lf 6789149504627947126816) (lf 8926117895) (lf 8926117895))) (node (node (lf 783718705347707014) (lf 112158508154924) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 1130504671069667342) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 999906878811570188) (lf 7852564533) (lf 7852564533)) (node (lf 95661135872007) (lf 7674674287159932289060) (lf 95661135872007) (lf 95661135872007)))) (node (node (node (lf 1253509) (lf 8926265422) (lf 990906279579484216) (lf 1253509)) (node (lf 12550840499) (lf 963869282075787316) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1022424878559035428) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 6493974571253223391252) (lf 3277089) (lf 3277089))) (node (node (lf 1220755) (lf 126450682658844) (lf 1220755) (lf 1220755)) (node (lf 33539064438813) (lf 918836586887086138) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108608413863) (lf 1022424880303865918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 6789149499130388987926) (lf 3318163) (lf 3318163))) (node (node (lf 10805764239) (lf 119854821228572) (lf 10805764239) (lf 10805764239)) (node (lf 1035937878814244998) (lf 119855089713242) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958119) (lf 7969669056758351577100) (lf 1958119) (lf 1958119)) (node (lf 125351036682245) (lf 7010591498306157215776) (lf 125351036682245) (lf 125351036682245))) (node (node (lf 11342766245) (lf 126452293746732) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 1022408384810631188) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577773782) (lf 7674512145478718750734) (lf 16577773782) (lf 16577773782)) (node (lf 95666438127662) (lf 6789194543922755797030) (lf 95666438127662) (lf 95666438127662)))))) (node (node (node (node (node (lf 90119) (lf 918833288956182580) (lf 8560081975002093977638) (lf 90119)) (node (lf 12416524453) (lf 6862999539014284247086) (lf 12416524453) (lf 12416524453)) (node (lf 53331750395921) (lf 1130506870495608852) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466033208) (lf 6124994650483552600078) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1646737) (lf 8322138117) (lf 1044956072177893432) (lf 1646737)) (node (lf 837768498751226002) (lf 963869282746941492) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061472918) (lf 1044959919126413348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162407) (lf 7305631310497920057364) (lf 3162407) (lf 3162407))) (node (node (lf 1728659) (lf 95662746484764) (lf 1728659) (lf 1728659)) (node (lf 68723570810909) (lf 102262635085882) (lf 68723570810909) (lf 68723570810909)) (node (lf 8781695141208057757862) (lf 138003474792510) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 7969741119849947774998) (lf 3490145) (lf 3490145))) (node (node (lf 1826967) (lf 8053850140) (lf 1826967) (lf 1826967)) (node (lf 4899528773) (lf 125352782102624) (lf 4899528773) (lf 4899528773)) (node (lf 1958065) (lf 6789122472035066576908) (lf 1958065) (lf 1958065)) (node (lf 8926461980) (lf 999900283083882528) (lf 8926461980) (lf 8926461980)))) (node (node (node (lf 1597575) (lf 112159112134710) (lf 990910676418101286) (lf 1597575)) (node (lf 12550758539) (lf 8043618181331607306286) (lf 12550758539) (lf 12550758539)) (node (lf 1728659) (lf 1022413882503069718) (lf 1728659) (lf 1728659)) (node (lf 1720444884832141374) (lf 999887087736193038) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1155085) (lf 119855828140122) (lf 1044956072446328892) (lf 1155085)) (node (lf 101716973625493) (lf 98964368982068) (lf 101716973625493) (lf 101716973625493)) (node (lf 190223699632202) (lf 1130504673351368752) (lf 190223699632202) (lf 190223699632202)) (node (lf 3211577) (lf 7010555462912068419604) (lf 3211577) (lf 3211577))) (node (node (lf 14429659287) (lf 98964502642716) (lf 14429659287) (lf 14429659287)) (node (lf 12819308721) (lf 1035930176930496570) (lf 12819308721) (lf 12819308721)) (node (lf 15638241449) (lf 1044959921408114758) (lf 15638241449) (lf 15638241449)) (node (lf 3482023) (lf 990895282181341206) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 95665967710252) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 990883186882166796) (lf 974947) (lf 974947)) (node (lf 9060139052) (lf 7305793446681575456800) (lf 9060139052) (lf 9060139052)))) (node (node (node (lf 1613957) (lf 918836587625283642) (lf 7674728336952530599984) (lf 1613957)) (node (lf 97318524510351) (lf 963865986225324078) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832672917) (lf 1022407286104293408) (lf 14832672917) (lf 14832672917)) (node (lf 3195149) (lf 7674692289463813898254) (lf 3195149) (lf 3195149))) (node (node (lf 9961593105863934074886) (lf 126451891093509) (lf 990900782826569796) (lf 9961593105863934074886)) (node (lf 1515577) (lf 8053702710) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 1022420481854636088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 7674701299961603538964) (lf 3195205) (lf 3195205))) (node (node (lf 12416393367) (lf 102261024309276) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 1026938369496236110) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115)) (node (lf 3473789) (lf 122060555862038) (lf 3473789) (lf 3473789))) (node (node (lf 1026913085091496068) (lf 918836583665713196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386436) (lf 138003608600588) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056403) (lf 7674692288364302270476) (lf 2056403) (lf 2056403)) (node (lf 9060679724) (lf 1044956070567280672) (lf 9060679724) (lf 9060679724)))) (node (node (node (lf 204817) (lf 112159112151116) (lf 7674692312553558081592) (lf 204817)) (node (lf 1369121227842846736) (lf 98964368441396) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441748119) (lf 124809335013408) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 1044957168870948878) (lf 3227927) (lf 3227927))) (node (node (lf 11879456911) (lf 8926511228) (lf 122060556337232) (lf 11879456911)) (node (lf 11585104750433446281258) (lf 125352379449398) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8707908163813707907236) (lf 1022421581634715708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424599) (lf 6125039690877872898070) (lf 3424599) (lf 3424599))) (node (node (lf 18143888187405) (lf 8322138140) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 981902374564741206) (lf 15369609413) (lf 15369609413)) (node (lf 7315497005) (lf 7010429357724455305228) (lf 7315497005) (lf 7315497005)) (node (lf 95666437472284) (lf 8560036935707285307424) (lf 95666437472284) (lf 95666437472284))) (node (node (lf 1384489) (lf 117656200593452) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 1022425976594284558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 7969930265536739541004) (lf 8523817079) (lf 8523817079)) (node (lf 95666571952174) (lf 7305757420083579682852) (lf 95666571952174) (lf 95666571952174))))) (node (node (node (node (lf 155659) (lf 981883683739484212) (lf 990893084231794726) (lf 155659)) (node (lf 15637881001) (lf 918829986595913774) (lf 15637881001) (lf 15637881001)) (node (lf 12396644407632368042000) (lf 1022425976996937748) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1040507) (lf 999881590177972238) (lf 1040507) (lf 1040507))) (node (node (lf 7379454317793767374980) (lf 8456355847) (lf 990896384243122236) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 8412697181293080428596) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 1130506871703568422) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457325) (lf 999887088138846228) (lf 3457325) (lf 3457325))) (node (node (lf 10182728842672787832836) (lf 95665967710236) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 963872582892437562) (lf 1564735) (lf 1564735)) (node (lf 57731273498697) (lf 1022425980218163268) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 6936768487716607623190) (lf 3457381) (lf 3457381))) (node (node (lf 14966513807) (lf 125352647884828) (lf 14966513807) (lf 14966513807)) (node (lf 5436416069) (lf 8456700000) (lf 5436416069) (lf 5436416069)) (node (lf 1941713) (lf 990879888347234316) (lf 1941713) (lf 1941713)) (node (lf 8321728519) (lf 7305757417884556427296) (lf 8321728519) (lf 8321728519)))) (node (node (node (lf 1335443) (lf 9060483126) (lf 7674674293757002055728) (lf 1335443)) (node (lf 33538393350157) (lf 837765196524503086) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569923) (lf 1130506870629826582) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7305658328797149446158) (lf 3227907) (lf 3227907))) (node (node (lf 80999653353768227677749252) (lf 9060712544) (lf 999906882167013438) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 102261024309302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853195) (lf 1022424879364341808) (lf 14832853195) (lf 14832853195)) (node (lf 3359035) (lf 6936804515414115024916) (lf 3359035) (lf 3359035))) (node (node (lf 1677910037) (lf 117653515976732) (lf 1677910037) (lf 1677910037)) (node (lf 1564833) (lf 102263038083130) (lf 1564833) (lf 1564833)) (node (lf 892971) (lf 138003609157712) (lf 892971) (lf 892971)) (node (lf 3375481) (lf 990896381692985366) (lf 3375481) (lf 3375481))) (node (node (lf 12013854883) (lf 981883680853491756) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7674638245168773726220) (lf 679987) (lf 679987)) (node (lf 112155286667271) (lf 999906880153747488) (lf 112155286667271) (lf 112155286667271)))) (node (node (node (lf 319495) (lf 981886982274367546) (lf 7674737344151785357360) (lf 319495)) (node (lf 105015105904783) (lf 981880384734838830) (lf 105015105904783) (lf 105015105904783)) (node (lf 990910679371776148) (lf 1130500274231050272) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3326221) (lf 990896381156114446) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 126452293746693) (lf 8560226106682844512324) (lf 1187857)) (node (lf 66524279119897) (lf 117655797940278) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876195) (lf 1022424879901212728) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 7674728321559367811092) (lf 3227975) (lf 3227975))) (node (node (lf 14563877013) (lf 102263037575196) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 117656200593486) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 6789041407241773760524) (lf 1859787) (lf 1859787)) (node (lf 3383707) (lf 6789140497428692369440) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1026922976333217836) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1022405085873045518) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 8560136003903971360780) (lf 1728691) (lf 1728691)) (node (lf 8926511148) (lf 6936768495413189017636) (lf 8926511148) (lf 8926511148)))) (node (node (node (lf 598057) (lf 112159112495180) (lf 7674701319752812838968) (lf 598057)) (node (lf 1450129) (lf 837768493180338228) (lf 1450129) (lf 1450129)) (node (lf 135804250415303) (lf 1044959918857977888) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 7674521155976508391444) (lf 3375389) (lf 3375389))) (node (node (lf 14026940557) (lf 3624239132) (lf 1044956074325377112) (lf 14026940557)) (node (lf 12685107371) (lf 126452293746742) (lf 12685107371) (lf 12685107371)) (node (lf 57731273252903) (lf 1022431477239513148) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 7010483406417541988374) (lf 3342681) (lf 3342681))) (node (node (lf 1279055281669775380) (lf 1035945568885194780) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 98530627489893313900199942) (lf 117656200675414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 990873291277369356) (lf 1957999) (lf 1957999)) (node (lf 3624108037) (lf 7231916398394055458848) (lf 3624108037) (lf 3624108037))) (node (node (lf 7046766631) (lf 8053850156) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 138003474399246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 122060555780108) (lf 8523800679) (lf 8523800679)) (node (lf 1026916381478387758) (lf 990896382632509476) (lf 1026916381478387758) (lf 1026916381478387758))))) (node (node (node (node (lf 548883) (lf 98964972961844) (lf 7969840207837843128358) (lf 548883)) (node (lf 3959791659) (lf 1026916379263418414) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 124809469132820) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 6789122473134578204686) (lf 2056379) (lf 2056379))) (node (node (lf 1155211) (lf 117656804851798) (lf 999906882032795708) (lf 1155211)) (node (lf 93091568025198314593222676) (lf 1026919677798645812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103972048137830297584074776) (lf 1022425978204897318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244337) (lf 7231862348601457147924) (lf 3244337) (lf 3244337))) (node (node (lf 12147925139) (lf 98961281417244) (lf 12147925139) (lf 12147925139)) (node (lf 69823216672815) (lf 981886981670387770) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738633) (lf 124809469526084) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 6936804516513626652694) (lf 3457383) (lf 3457383))) (node (node (lf 53328528777233) (lf 8322482204) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047094345) (lf 125352782266468) (lf 7047094345) (lf 7047094345)) (node (lf 1908913) (lf 7010501415318493364236) (lf 1908913) (lf 1908913)) (node (lf 8455946247) (lf 999902482107170848) (lf 8455946247) (lf 8455946247)))) (node (node (node (lf 1089541) (lf 8321941509) (lf 7010609521500759752752) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 963865983540903982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14161584277) (lf 1022425977131155478) (lf 14161584277) (lf 14161584277)) (node (lf 3383707) (lf 6936768483318561112078) (lf 3383707) (lf 3383707))) (node (node (lf 79174300680324) (lf 1035953267681312868) (lf 999913479236878398) (lf 79174300680324)) (node (lf 9002857885867424645268) (lf 112156629106742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 1022431476434206768) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 999900282278576148) (lf 3522875) (lf 3522875))) (node (node (lf 2214797333) (lf 126450682740764) (lf 2214797333) (lf 2214797333)) (node (lf 1548449) (lf 963882476886474828) (lf 1548449) (lf 1548449)) (node (lf 811051) (lf 138003609223256) (lf 811051) (lf 811051)) (node (lf 3473785) (lf 999906879482658838) (lf 3473785) (lf 3473785))) (node (node (lf 55528894341157) (lf 102258474139692) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1022421578413490188) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 6936804511016068513804) (lf 2007267) (lf 2007267)) (node (lf 8926265388) (lf 999907979665391648) (lf 8926265388) (lf 8926265388)))) (node (node (node (lf 1368199) (lf 1026922978548154426) (lf 999913478297354288) (lf 1368199)) (node (lf 8781505959783715651750) (lf 1026916380605972526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269854576788) (lf 1130506871300915232) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3178773) (lf 990900779202691086) (lf 3178773) (lf 3178773))) (node (node (lf 5435957263) (lf 8322482181) (lf 990906280519008326) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 119855089664054) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876069) (lf 1022431476971077688) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 7969885233938512265236) (lf 3457357) (lf 3457357))) (node (node (lf 1532051) (lf 112158508154908) (lf 1532051) (lf 1532051)) (node (lf 97926681079912863791333380) (lf 8322285646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1663147) (lf 7969633027961332547596) (lf 1663147) (lf 1663147)) (node (lf 3506559) (lf 7969732118148251156512) (lf 3506559) (lf 3506559))) (node (node (lf 88859811120682653817520134) (lf 102263037575212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 1022413881966198798) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121131061) (lf 8560145011103226118156) (lf 8121131061) (lf 8121131061)) (node (lf 810743599498428462) (lf 8560081973902582349860) (lf 810743599498428462) (lf 810743599498428462)))) (node (node (node (lf 1384583) (lf 117656670355534) (lf 7969876246530466807864) (lf 1384583)) (node (lf 3557187619) (lf 918833285265195060) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1022418281489170468) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 8559964871516177481748) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 117653515894812) (lf 1204243) (lf 1204243)) (node (lf 33539064504365) (lf 918836583800078394) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 124809469460540) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473755) (lf 990879889018322966) (lf 3473755) (lf 3473755))) (node (node (lf 1319055) (lf 119853210615836) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 117656200904790) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735119) (lf 6493929530858903093260) (lf 8523735119) (lf 8523735119)) (node (lf 9060335644) (lf 999895885037305888) (lf 9060335644) (lf 9060335644))) (node (node (lf 3825606697) (lf 125352647884844) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 1022399588717477908) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986798647) (lf 6493920524759159963662) (lf 7986798647) (lf 7986798647)) (node (lf 95666438111278) (lf 990910676283883556) (lf 95666438111278) (lf 95666438111278))))) (node (node (node (node (lf 1335429) (lf 98964973010996) (lf 990896382766727206) (lf 1335429)) (node (lf 11745452195) (lf 95665967775790) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 1130491477466808342) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065690684) (lf 7305631307199385174030) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11476787339) (lf 1026940570734198874) (lf 999913479102660668) (lf 11476787339)) (node (lf 103915996995749) (lf 98964503003188) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311374549144) (lf 124809335062566) (lf 119311374549144) (lf 119311374549144)) (node (lf 3473717) (lf 6789149498030877360148) (lf 3473717) (lf 3473717))) (node (node (lf 10256632912558071889926) (lf 1026919677798285340) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564859) (lf 102262903668794) (lf 1564859) (lf 1564859)) (node (lf 15638257893) (lf 1022435875957178438) (lf 15638257893) (lf 15638257893)) (node (lf 3391851) (lf 999900282412793878) (lf 3391851) (lf 3391851))) (node (node (lf 10625756950164750401552) (lf 837765192095219756) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 8456732792) (lf 14564270279) (lf 14564270279)) (node (lf 974965) (lf 999889286625263628) (lf 974965) (lf 974965)) (node (lf 98964972404780) (lf 7674701306558673305632) (lf 98964972404780) (lf 98964972404780)))) (node (node (node (lf 565253) (lf 8926511158) (lf 999902483180912688) (lf 565253)) (node (lf 26941189316623) (lf 95665833754670) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449541) (lf 124809469149206) (lf 16443449541) (lf 16443449541)) (node (lf 3260681) (lf 999895883829346318) (lf 3260681) (lf 3260681))) (node (node (lf 1171471) (lf 125352782102533) (lf 1044956072580546622) (lf 1171471)) (node (lf 31339772698647) (lf 117653516173366) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287299617) (lf 138003474677808) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 7969840197942238478356) (lf 3309887) (lf 3309887))) (node (node (lf 5972959257) (lf 918836583665713180) (lf 5972959257) (lf 5972959257)) (node (lf 1450145) (lf 112158508515404) (lf 1450145) (lf 1450145)) (node (lf 1941731) (lf 127558584336488) (lf 1941731) (lf 1941731)) (node (lf 3375485) (lf 990906277297782806) (lf 3375485) (lf 3375485))) (node (node (lf 99517145063587) (lf 125351036895276) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698504331) (lf 1022435872064864268) (lf 14698504331) (lf 14698504331)) (node (lf 2023651) (lf 990893082486964236) (lf 2023651) (lf 2023651)) (node (lf 126452763508780) (lf 999913477223612448) (lf 126452763508780) (lf 126452763508780)))) (node (node (node (lf 204807) (lf 102263642095674) (lf 122060556075056) (lf 204807)) (node (lf 8781505959233624260750) (lf 95665968316462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788950) (lf 1022425977802244128) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293461) (lf 990910674807488526) (lf 3293461) (lf 3293461))) (node (node (lf 3288604689) (lf 8456699909) (lf 8560262136579375169606) (lf 3288604689)) (node (lf 1531963) (lf 8053850166) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 138003474743352) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211601) (lf 990910675210141716) (lf 3211601) (lf 3211601))) (node (node (lf 1794235) (lf 6443089948) (lf 1794235) (lf 1794235)) (node (lf 125907840311491) (lf 8322482254) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645)) (node (lf 125353386082309) (lf 6936723457217891975200) (lf 125353386082309) (lf 125353386082309))) (node (node (lf 8486285992611741450374) (lf 117653516173356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 1022420479036063758) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 8560172032700990390284) (lf 2007269) (lf 2007269)) (node (lf 95666571755566) (lf 990893084097576996) (lf 95666571755566) (lf 95666571755566)))) (node (node (node (lf 1384581) (lf 125353251864654) (lf 999913478834225208) (lf 1384581)) (node (lf 12148170915) (lf 98964100202548) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1022425978070679588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195173) (lf 6789122476433113088020) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 8053424156) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 918836587021303866) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407143297191) (lf 1022425979815510078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 6936723451720333836310) (lf 3375457) (lf 3375457))) (node (node (lf 14966595735) (lf 119855089664028) (lf 14966595735) (lf 14966595735)) (node (lf 8486466154191170060422) (lf 119855223930970) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958063) (lf 990874390789013516) (lf 1958063) (lf 1958063)) (node (lf 125351036682247) (lf 7231952427191074488352) (lf 125351036682247) (lf 125351036682247))) (node (node (lf 11879653543) (lf 8322482220) (lf 11879653543) (lf 11879653543)) (node (lf 44535523155985) (lf 1130494775867523092) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306077753) (lf 7969660050658608447502) (lf 66528306077753) (lf 66528306077753)) (node (lf 95665967710215) (lf 6936768496512700645414) (lf 95665967710215) (lf 95665967710215)))))))
set_option maxRecDepth 524288 in
private def p27460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2842ac434b86fe134c1a585d0885b154411382250ba210ae215842d006947c62b884f2a3df0d241be51ed80a6015c12c51eb87620ff41fb51e9a1e63fe426c90d29f5b3eb426c8f58a3cf108422951e59ba63b240b38fa09f3b0e7c1d2834c9db33b8c0b38dee9c073b6c70183f11db1386e7ce8e1b07e23e7a310c60d0c41478e18a8311107d17de26585750bee478a8cbc5d90432454618a91508e83465c3a051e383a213ca8a8c5790c4b183431250938272452a845c5d90aba186e306861a8d1f1c9c347461d8c1a1872359c043008201143594ecd88321292312c61b22a218926cbcd9721251b7639386dc9b2f136484546af9d9a375c0b38fa48c431884357446588ca1742387c61304320c4417046b39d2a3d4c0b38d968d3f0a4c38787270d3d1a4634886b2a3c306dc63c51df83d2328a8e5d1cb00e102d603891cb016947762be8504a3b7010c0238453091613028ecc7270e1d1b8e0ce86e30e4a19f231ec72d0c7a01c2206c40d235746ac03851b180e246c40dc51d78bb2157426482b3056206d417a84dd0c36475638687350e8946f623484710321125e0ce91bd092d474e37486638e76198a8e7c615239d47461f8845b10f146ee8dd86668cb31cf432c51cf897a34928e6c9b505f6275a8e5c6470c75472633d819ea38f03e409051c58d521a5a8e1c317145d46ce55991b315e91a8e39a86a2a3831774395c7350e5616c2375c72d0dd546fe33b86518e7619428dec6eb23771cb433d51b986222bd2323c73d0c8d46de15f914aa36b0c4c8d9c315143946c633f863aa35f126431fc0710c7e1bb28d5d1ab0c7946b637591ab8e5a1b828d4c05304bd1a063968680918b2304462808ea34f03a404751a582a6023a8d1c26f04da023a22fc57f04b5115e099814108bd113e22785b908ad46861a5834708990a16142828322d5467e30983130e0d1b9e39a86e6a2b31b0c35b47178e4e1c5a3a6c61306264562312c74d0d5e183c31285ab05c14676892873ea1f3184c87c519b8c26129a8ccd1670ab1465e3a18700a29f132c8a751958bde15c4311519386da13c28b4c61922d146462b380ad223d463e1d3808e89471064251518d8cfa462e31f80708d531cb435446ad8dfa1ab28c4c4fd0a511c8631b86228a771c8429d47238afe095a319c6330e8118de308874d0ea218dc319873f0de61c8a8b1c6110766158c8b15187844215628c2c6190e921be48b446f18e9e1bc28b4c611094e129429891688c53183c314517b8aee18a2383c5f30c4d1866306874d0ea218dc319873f0de6186231ac6350e0d186625384a50a5a168c30c44878aca45ec3114427884a109c01a4481890e170424051838af2183c2f983170c494606307861922b645fe30785ef0ae218928bec20d0a5113de26584f6a2f7456c30f517989a213540ef471d8c6e1c7429d51778a761cfc3a7871c8df318d437c51758ac645ce307916f0c3245c639f86370de21d3488a516f876a15dc307859f0b46188c89084a2a2db1d0c379516b87760edc01a5121a2421bca38ac7150ea545a62d48622a2cf134c26a8034a2cb17c431146d78e4e1b5a7edc1fb03ea3f6a8b1c7510c661bcc3a686370e7e18642d184a2a2c3183c312515f835e07928aec22104b5456e8a8874c8e2b1cd438a471f8e3e14ea8a7c36d09ed18ae315914f0489456613d82e0a2af086413d82e8a2ab183430c46238c1e188a8a9c6f122a31d3c39f46918e4e1a428a7c6910e4e1d528a6c05703ba1604895514b85aa01c4355863f8e4a18fa8a4c34706f90ade02281fd034e0722156c2ad0b760ada080c0d9033103fe08080ff0ba1451e13e82f2816f15fc05e80b70ad6026c11185589f77170c2e7847e9f6b118c23585d09f673ecc7da83891f753da68a38f6903f63de28a3c1f703f23e227d9c38b072a3eca8a2c4fb0bf9450e021814d011d450626884ff0ab143d60d381c69f83178c1584fa9a1ea3ec41c78fc09f4f3e9c1c483871f513e9e7d9838f1f4d44fe62f838918c144f60d68228a1eb0e5c1c98fa8870343d41c0839b073a0f927a5c1eb03e23d2a89dc0570402023a89cc0fd023544de0fb82d0a26b12cc2ac513381fa053408d44798772156223ac47908ea1742898c0590742023a897c0fd054e046a896c041016d19fe39e867ea25707f402b81a703c10926124805703fe078a365c73b0d95188631b873f0c4144a630686af0d6a18dc31a873f0df21c8e25284a70b4614b431046d98db214ec31a8722a24f05640ae8034a24b1d3c35751238c1e09ec2f982e922161892890c6330ea1447e1fe911d87620f22846d08b1b860f14846511b87fa1312358c60f0d621ad431986350ea21be43118531094d44162b39104a233183c18a8579043218a488582e4a20713242ee85612205445e13e82b489c7133c27151158c1e15dc1da86230b52128a889d0f70dfd0d7e1af8034a223133c1b384eaa21f176c2b283050c35443630786270c52167c295861aa20f183c88386370e7e18742cf85a50c4e0b8c885c75122131d0c35851078c1e1abc3a682e30b56189a882c0ad046d440e0db84dea2030ff426050ff8c1e1bc437986370c661cfc3a886190a56188a87ec60f0af20854312853b0ea21c7e3a1871ea1f7174c2b1861aa1f309ec17350f78e9e1d3287ac34907050fce1d8836d07e5) (q (ReplayFast.packedGroup 6 0x10ce219843f0ba14b96082809705da0592971c27f05b94b8632d86548d0703e408742a38546046a326c1fd03b901b6036806b00de06e4341865f0c9a4b7e086800f015d4aae036806b0022005495552dd88e204aa955c0af2556043a329c093018602c43238652a5b7020c24f52d9a2c24b5e88582e0a5ab08140e4518f808e463a969c57914914b462f1842708a54b3e2959160a59b16ac17052cb81aa034c7b852c981c2035c70a52c7872a34c235fcd1f193a13bc69c451d8c761afc28e52c59eea416c25f9054a58710ac241473387361cca960c1a503714afe60d8291190d4af6314911309894aee18492b98aca187a95bc0eb01794ad632c8664a567039405e52b18af24582957c1f523154ab62e9861ca557192c32e52a98bce189a216c42d05e54a9e2b1861ea54b14c425452a384e60b12950c5e725254a7e2f185d08c5715e4315529d836e177426e529b836e0a4a94cc27d085a451a94bc2ed0ba14a562e99293a2aa456c31352918bf61742947c5e109c514d629a84a8a51b15948aa527f863a49fa910c5db24414a2e2ed923ea5131c542fb52878bf61412942c6190c4d1cd62bd8734a50702fc12d5281876a129a93fc221246d49f6183927b8bb6187293cc3012252187487c873f0a721bc4253527781c246368c68198a4eb18f432a52738ba647fa938c27b05c549be07583e8a4db08040f1519982c605841789198a4d7021c1b45269884211428a9d153094d499e1ae844ca4cb09f41585263866a095a930c3f90989497e32c8638a4bb14b48aa525b84ea0b9a92cc21705c9495e88984c2a4ab09f42e85253842e0b9a928c39703f646ae8d5840aa49f179c2e990fea49b15dc1da8623249349243a8524b8aba17648aa5249a2da129a923c225044e109a922c0992259490e91e84c2a46f0c2c8a35211863a484287fd0ff095214b42989236a483456c311523fa1fe45a291ec7010dfe48ee31990f722aa14ac3115239a1ee12a42988622850f00ac14352378c4648d63a892338c664552918c48b0c0548be211844ca45b456c30d522b8b02140a914c34706f547ee25b8423241247ec1b383ad093e053c22a5157a3fe0ff48ab8748a44f1084226522584060772911c74922a94886183861aa43f0d543608070a43b1bf4397521b858e0aba90cc6330e61485e2ea850d0c09485612d825d043e0782909c14d0235484611082f2a417482c253520f8a7a138a8fdc56d23f5483606f869b8c761a6c133520ba2a6186a904c423096e0d9c22652078246198c31852058bbe138a901c4b72403108c25a51ff8ac645528fec56d0bbe47ee1b384e2a3e3454c30e43f387fa0fca8ebc21923ad44be2b1912f22a645528ebc3010c36471e8ce82e4a32711a424f51578c6a1302897c41922470ecc2544ecd876a12a23a7c3b3094d1d0e31d869b04d11cf621484b48e7712343014735842a14ea399c34706fd1cb62868602816b00e405a47298c1a475a315c60f0c55121e3068486816f010405b47278bea464a1c0c05907011c96189912287e715cc1f9471b899647c238cc04d238d1c463078ecc89471844251470d8622455a383c60f0e0d1c260a6912e89eb132c27a42e58c260b9226dc4c909b5043601d810c89e3132c27841bb807a06ea0dec03d037906e601e81b886af00fc1ab4355807e0d52059c039016502be01c80ae816300e40584123809a048a090c04d024104960268124823f013408f411180760442060c04b0181031602580c48187012c06140c78096031a0eac04f03a9075e02781d683a7013c0e941138076044a1acc03f06b1043e01d810e86e301441b8437380a20dca1b7c05106dd0dd602883748c4f183c31344f3899613ca2d8c74f0b611bf63a7871080331c9400c468b8e4a1a2a325c7250c951a6639286988da31c94368462f8e5a18ba367c72d0e311a2639686888ccf1cb4333465b8e5a196a361c72d0d9d19d636186748ce71c24339453b8e4e14ea377c7350e651a7639a869c8d931cd438646c18d821b22372c6c10ddd1b5636086e48d8f1b0436a46bf8dfa1c6a35cc6fd0d7d1a6e37e869a8d1b1bf434646838dfa1a0a316c73d0c591a1e39e86c68c871cec35c46418e761a1a2d8c7290b6101c632180708c77190403846398c7601c2318c63900e1006631880188c5f18bc00c462d8c5a006235bc6b70d861d648b046f38ea21d0c37984a8a2f7183c8bd42e18c260b82174c61305d10b8e30982e285cf184c173461f8c1a187a87dc60d21f5129e30884a6894b184425244a98c2212a226ec4c909b9137e26484dea3df01648f74f9d89a63e728eec4d123b9457e02b915ea29b07f48a651f981da44b28a4c059229147de2bb9164a28f185c8a350f583fa43d2899c043226544e60219138a3eb025c89641dd80ae07720efc05703bd078602b81e083cb015c0f2437f80b20dfa1c1c05907050df602c837c86f701641bd41e380ae078a0e3c045038d12d630a84b48177010405d41b389aa06ca1a6c4d30699046e021811a819b014c066450989a21422095c055025502e602080b8817b010405e44e5899e1392274c4cf09d1141e26885068a0b1344282450389a2140a0e2c0450389073602281cc839301140e441cb808a072a1b4c04706d10bce30b82f2a21f183488744e7899e139a275c4cf09d545e602b9178a3e7) (ReplayFast.packedGroup 6 0x5136111825323e5512e0fd9449828218f2a23c00d06a94aae07691f480db4aac0365445851e044aa21c0ef07b602f2a20c32104a950fe34c867ca87b03a4066543b814a028c2ac54398bbe5062a06c0ef281950de13f80348c9b069c326543581d210520b0c1610069495630b9254878f0ec41e35433873a0df296dc44f089a178c89c425d810e4b6a12ac25d0a9a0952a18c7590c5150be19b82b0a85b0bfc4a3542b8e8e476426f542984d6117aa13c33f0b3903ae07591f4a84b174c99d50dd9cc2438c1f890dca84744b41f1542182f612d2a0fc57d0b39507625d873c8d0704bc341541ba682046aa0cc56909c9505e0499416a22315b4888541781a202c2a0ac1a503a5504e01f838f231550461cf808ea81f40dc15e902ca81b0f6405c53b98c021252968c0ef277100a604182dc803b00a4011801d005e4b42336c1230cda0dcaa05c105020e1742a04c4e10a51501e0a982dca80b0f7c05c540387b21052a00c6ad0cd54ffe1cf837aa7fb040c09553fb841244c29fcc3a9093d4ba602892e885530074011808e8037006c010808e85370aa414d85d0a7ef0ea40788414a7eb01441a2921ea7e7083c29453f1820e108c0b2409b854a44ca04cc09901361562087c03b033e19e433d86590c7a002408753ef848603029f6c1fd26a14f1e01d93c6a7d7024c1e280b2a7d3039489653e7884212229f2c04101d6023a366c387068a0dbc1aa86870d994f8e2e9861aa7c3116c09053b7845a02ca11cc1ed276d08ce119852f04714f7e1d084fd23dd4f7631d93db8d5a0b420ebc68d03ad4abe01e8135009a0e6495753d983e60af416853d7805a03329eac20f040e1392368c6d1231600141b7535781be4d5a9e9c4150ad60fb29e8c09f048e0332914c39b24514f3e01f839123154d7622d8c42a36f02748b34c31a7524d725dbcd0b176e332c6488c3103f600e406c813d236d30166028c77198e0a4460153cd81a62fa29e5c12f01f2047a9dbc2bb05a14ece9d98d1b071e34c28efd3b723be321a960c29125814f2609f813718254f1e8c593c58cba043a9e1d18b0c021aac16b52d5899e135496a53c181c603545f453bf857e30d2602d3bf180a0a2c5fd53bf851a0a3c63c53bd991a0a345fe53bb99de12fc67853b987b602e29dbc1f503de31ca9dac03f007a31f29d9c397072634428d8c1a523614eb69d68638a76303640708bbca75f4e3c4c352df8c7a18e4324865925bd4eb632c8112a7474e8c5d9816718094e8e0b493a2a75706549c353a9804201cc05c42a7854e4da29d3cd31097e34e29d2c09501994e8e0b58ba2a7434e8466281eb19454e860fc81ef19111db61cf876ca73f31ac9cecd2d097e34d29cdcc13097e30429cccc0f08b62fda9cbc131026e30ec8c48c12a3a704848e98492a72b1bb424c5393a27201d49af5189828646229c8c65101814da626784d526d14e3e26784d1130a14344c1538d89b231729c5c13102414e26028804d186d4e1e06f8742a70b00a408d53838b7e172c26884d306fa12129c0c3ad0a514dfe69584bf1a654df626784d5041207229bdc41909491db626884d308d20dfa3b4c7690eda023a9bcc3d726ef0e8c1b45375857e30729afc04326bd4dce6438c1b051e33929b8c0710d820d629b7cbc102ce30529abc63d26ad4db60778414a6d705740ac9166a6d3081c0e45367826e07bc97f53658bba1364149536398a2311c1478bf8a6c3348c69a845b187d4d7e07e935d812e459a45dc3a1117518fe31f8492a6b718ec3569136a6b314f42a2825aa5bb052496e518981f6046a45dc203231111f630084d9117511de23b847d0ba14d5e33d819ca6ab08040f0535381f6050c0955351834e07127ffc2431ffd4d3e141822505e54d3628492250a054d2e0a79138a69337347f6822d207d49be078926ea63b166c1a0531b8be64582987d30f0e5d242e1dc84b491d7242c487890d263a23ac2f3875126354d1e10381cca68b17ec94c48eb8c664a3447553438a1a486a9a0c4d10bf64a7a98dd31b0c454cfe22983df08a14a7e210929ea67b17c420c90fea67748b4311472789961c9a99cc5eb091a4cde8aa9335a432180a37ec6fd0e7d4cce2458482a66310a423f51c98c7a472291ad23523ed4cbe3a9932d8dde180a995c73f224a0b9a888c5df22214ca632480aea64f191c34a44f18c0648742785325a2c214cc1705323874e0da2990cecd0df21d2430f531da63a242a98fc50b23f94c762e9890ca63715dc48353198bce188a98bc35d0699486e3aa875323b21bbc26e8605036a486a98ac5c3055d4c4e210849ea6230c0430f530fa1ee188a986c5db05f6186a985c36708a94a6630b9298a613087c983c1db0b02095a980d3010c610fbe07c811087cf14f42a583e887c70fbc2a183e687ab0f8c1ea8558a60b043416886ad0cbd4bb61c38345021e4bb41aa41d589de0752981c14704020b72980c663023d4bfe06c8039009a03e431c865925f54bf62a2855707d54bee0b3810ea5f31a1c1ac84d703994bde1d6852909d615a429452f58bc213aa336c6c70cd91f8e028804d1e751f763ff87e306261f72979c089093d4bc608f801503a5480e1dc92028b8316cc2e08450a5df14f42a583eaa5db1b0433052eb82a2127a974c38d0c790f7616c8340879f0f3c1ee8558a5cf04ec07c845b0245))) (q (q (ReplayFast.packedGroup 6 0xbdc50154e9835a0792a6fc4d10afa1674a34c09923f14d0e8b684a2a527147c273519f8106105236cc3b10db144761fe83c6a217467438750f9842e43e24fdc31114191bf692586fd28d11c3e13d870e93bb0864170470d868e0da2174d19f0e1a4a4c18985ed04f61d4488482e929bd1c3694983130bda2774a8989dd25260c4c3a891090e1927768cf92932216085c297821313ba44742ea827b0bda0c4c3a891090c2a53f4171857f29e611e42f184d10b9a4d0c4fd510b8bda442a88ec615252617b42bf89dd2a2e442a4eed293223a0c4c13d94e90a5e085c48089dd2a2a27828f5c0bf23d553a63a89109062653a2a8bc213042e11e426789f6a90f15dca435327a64e098aa5ec4bb297954563aa86d7223e0ff43ab86350ea24424262816b05c5544ea789160a95715f4a5555118ac615744a952938ba60c4c2f6910b0a5e4a4a967c7310e5e18cc87b92cea87f50fc0cc52318bbe47f41b3850b24621132a86c411011d474e09a91d2aa0f178c226845106c6541aa2dc0970069447688e945b0602543447d453b8992157c29d511da23a27c2a87c36908a944764c482fd2239543617f945a8a77184c2bc82190a7551962eb94648d6309ec174c6b105d1542e1a7848b089954267d0816b1ba552d617e891ea8b30e9422a49a5a96a53ea174c2e90a6614e4a2c470d84f60ba438682171349541e08c808ea9b70d3c22a511d842e536c35b4567815a159c88e55058bf64522a81c32104ad540624084830b6617eca7fd14908a5516e2f685d324591d66a2d91590eb2467aa7ec2f50626467c3a8910924e153ee2bb9160a9e315e4a7d522d84f60c4ca2a861b29e248b2505c2f9141500a6042802886ef17ec1bb847ea9f715dc51f54f98afa141aa7bd2290a0d53d629085fb0afa0ddc28154df93da537c4bf54f393660be448054e18bf6120aa5ec4290c2a17ec94894e108fd471e18091c729794a8e16592a2a45b515491654f18e7e14cc892874ca523134494854ef8afa17ec28f8502a9db1d44319924aa9d7515491685330c4153a613d82e88c43188417054e78d3a0a4a2f0c33b0bc15396023804107d9538e30b92110b9a52baa3ac6ef28e9538613f8379224d4a462149290a9bf0bf4a2d4725843215e4392510b862609ec8858626a9bb085c35b54db8aee2d5aa6cc25504064852a6bd2330e61051e0a3812a8a6b1d1439f872b0de214d2a43c3b1290d442e88582e8a9ab080c0f154d38af24486388912122c95346a1d8164a99f09d414a52d9862a15e410c92d88af70ed42bd54cd84d60952a65d1bb024953262b285792849531e2b484e2a98b15dc2b29424a59f4b3c8aa5471a8de51c425a54c38aee188aa60c50d0e351c76265871c89ef15c427b515185fe085c2b29150a97f0864173535b83ee4d6aa5ec3010c3952ee2db84cf21ea0abaa5cc29f0ba152de25d8429030a120a999c04500860ad208ec11d266552c62bc94b0a96b4484766521d8a1a485c90e871aa967064404e80cca96315dc51c54af8afe461aa56c2ef0ab152ae28f859ca91f50eca4754a9a8fe4d3236cc6d9078d529e0398034a94b0ee41f554a38bda2ad2a50c4cb0ae60ed429d549f813202eaa4ed4370ba1526e26c8356a9333e841758f948af715ec29d549780ae0164284549583a61a2c33441df811a077aa49c0c901e91c762b9871c85cb12a429c82e4a923025c0b24ebb9f1a059c75d548fa816059235cd46f224d19ae35c866aa91b087c0ed81b288f315ac23c548b8bf647722f0c2ad056208142f081c6a9133b046e581671f29521e2b3853a87c305b47ca435f8bc20d7a1e9c3d307c215626b9c16902d635caa42c16902d63592a41c5ed127903b607680bca90314f42a583e486bf15b4271835f09c951fe02c8379006951f607791f4a8f7029404b83eaa8f301540298190a8ef0f8c1f5804722d50d7e0e0835ea41f483c28146f3a2ca106437953158b664c52a3ac2c70c0951ce2ae85d909b951c61df8034a8df10bc1de84b4a8db0ecc8a9924aa8d7442417454698a1a17da905c3b32415519e04b80baa45b48b48b05465859617b4302410f826e043a216c6170859466630b9198a7b707cc9ed53f5870e4fd2368c0510da14c1609c9304869701641a546b78be61ada9e8c14127a1512e1cc944aa7b304c49ec54258bce509297fc13125fd4bde10792f6a3f7177c8fd545b84f6516aa22c13928894ede06d93b6a7c304d49f053eb81ae4faa960c1e925814e5e09f93969863010461852fb826e4bea329c0d10ca507560f781d4a42f17a490b544f8292513a225c2090895518e0a893f8803b045c00e5461841e501a393c5730e4d517e10281c6a597035c96552c981c64b22904c5df24111c6e2f7871a8e3304bc38c470d8c261c32384c0430e114e4606a826727221a4a9f4c09527d14e9607293a4a8bb0e748f7514d834e45328a4c39b229143d602290f48d6f0c4c35b874ca8b7085c18982e0a86f0a04a1b4eaf82ce3abaa2cc4a728af44848b054558a5614bc96c51a584164692a29c205038951462d9820109f64bdaa27c4730255502607780bc89d3177c274444b874e502221bc437089617429e8c60105a94a3e02681350c7947ce0e2928f038d06ee0f784d9034a06ea1b7c0e7019a4f448f940c587e2035c32486450d8619441b780130189) (ReplayFast.packedGroup 6 0xccc2a8832b0a8e0cecac28257067a10342688ca319f633146378d0b11aa08f450f87fd0582310c0819167012e4eec487559599da240aac9cb9b15e6074452f5591a312310aac7d58b1a395626ac48c5ea58f4b1c1cc83971a514b1e9638d38ab1b0e341c58d38a6f3133c2699378ab1734c42778c98ab1331242778c6ea85715742ec942b2495561e1c983991a25561626884d526a9560e26884d306f9235642188d503a220029ddc16b17914e369c68c6e9403055c0ad916693f727ec53a440d89a2135410781e10a8e15442e684cf0a520eacaba838507420eb4199833b067a0cac1798257081a133c2688a00881b133c26a8b7b081a33b49dd4a01940628044fc89fd134e1bf44e2440d881a56066768a0319df240c18089d699db56045988309129d10369da8c5519e233bc63c8c8d19da04fc070804f03d201c420686d507e2103c5ef93e92aed560617f82fd133555fe1d6957d841a2942aadc4cf09a2556c4fc557b989a08ac62a51cda39a0c1417f8a74aaeb133c268820f2ae955e699f8368aaef2ecc67583c519dd55d61d38528aae72e9c626822d188d529e26a84d300f6529aab8c3ad14a15596ab28cc4aadf021c0428a50aadb32f4641822d178155ae6528c77045a2ec2ab4c1f303ee31d2ab3c34f08a5302663d8ccb051e3022ab2c5b70b9a0abc6728c8719f60a2c11589b487b30f641b4556389a2134c238837eaac30c148f0555b940214344fe55498916114a9c6d38d188d4eee9dd8c54aa8b080c8bc54c189a2134ca605537899e1354a2f55339906136468a54e5801e4bea8dbc103236d5276146828f1fd50eae1d58a50a82312dc1dc856b07ca0fb420991f4a66726644c8850d13294a662f193332531469e1d491a69eb33d647ba822d1b1d4cbe30c9194a49f1e341818818a1c30c14184876892171064927485ba1ce398c1f890e090b310a44854847908e213242ac07900ea127a423c85b108e174c42f484790b6216442a848b10be455c42391fd0a1621942f3932f27f5216642f885b10b21cfc87b93fb10c91cb62f4872ca7f715dc98c4859a496216238fc5650e3d4c8602293faa4b3015402c8488a2d30164a0850938aae1514a724ec9a11e374c0b68ec88b5b0bf492c42958de245a211ac75122121d4c34e87550d1e47642b0821704ea0bdc2ee81b7253a1d3411a82932a8a0a5426f839303f2424a2bdc611264216b42bd5311a292120296bc4d503ca3282122c575048945fe2b283090c3545de0b38dc2a25f176c8974b8da2fe1c5438d46258c4a2e322fac39d06fd15ce2fa8572971f178c30a854f077e527258ec4c90aba45dc8454adf8e7e187a528c4d1099e14a24f7c74b24951896312856513dd18965288b1d2a6e18924c3d5490e7d18965c78a51163a54cc5c78a51163a18942998adf0e9a45643a5861e8c4b2e3c4c3873f21ee556c8b045a58c4a4c442d292d6a62345842cf8624930f261c528931116394c962f993248d6b0bfc2b282170d6a1d24aafc61b0b4a0b9a348c68f0e8e187a122c3110e1e07443488244a54b178c32681dd04020aba5bdc209038d29465288b7aa29f0edca944a5194a22e3a5aac1b718f529465288b550ea245b48b48b8c96ab1c1c56f4a9ba1ee1bc420c92a522c915ce2b9914e94a32d5454d927f14a22b7c18b8b8eaabb0ef41a64b5596aa2dee0af8b7a96ab2e344f7910f0e7e1bc45aa52218ac648825aac4a7076a2d52aadc5f315bd5566995861aaaaf02740c853458bc6011402182b28c5f178c13e93332689017e32d862f00be0432aaac1f104c61a5c340863d001606e2aa9c3010c415546173954f8b5e1292aa6d19d211513c62f5836d0ae613c2aa5c1b528e51cee2f5873aa69b15f49a654c187420df239ac4c90e6947560d4822889b715748ea84da9d77155c1f24ad196220ba45684dc59d76371255fc2e9157d485e3a387450e2e1bbca6082bb242d13c628684f0aa9343dc8c155478aee53b43115545846e036c11a46e38dc6103a91cc6f124712b161748ac495932c241748ac88de70ecc379554385d22aea39ac5610e69550687b94c2aa7f15dc2bc8a22aa7b0bf44e1553b85d224ea29dc3b10a7554e693f88ea8c53456c314522d85fe48b2a9bc301130d54d650d831314591c7e10a871ea59b18a431385332599365e6cb8fe4aa670c4c56f5531a3062b3aa97c5f3245954b62bf8478aa5722ec0d955298ad652baa2bc57f04d61672388d4570e21488e2e9923e96571a6c0fb81f90c092ca63a084c4964f18648b492850c521be42cf852b24452c162bb86f293a32ca45938b2b160a179c31187510c66174c8aa856513a1549e2ef84e4960b2cac2bb8b04aa4b00ac0178164a36307a48d852f18cce1a24978552381260302a90c5d1281612b40b251a5874a011c02980e72349547e0a59138aa3b12348ab54e7a21e0c140db94e70e89546e29c83c89d9b10647665473a8e647568ea924aaa3303e49e354bb8b9a52eaa57c617295d526e1c9949a87c3059c1f044798c2a11e2062c38901894f460fd93d0a95715a4a5552918be253ea2f7c615252113de2f784f6a53b158494e5301809e4c0290dc5d5243553f616c94fc8d3f158494e81b70d3d545e28f91fcaa2b52cc07381909db33b647e255138752105237dc6f50df61cac8ac853705cd53f610482aca9e7)) (q (ReplayFast.packedGroup 6 0x72c2798249081a322c63982bd18460154394918914022ff4147881e8e5327ec39481b713ad1fee19a8c8c8e532c941888a5889eb0924187818f09ea13cc20684cf09a229d44e88b252b2e20f2310c9fd141915d62a385511186498a287c5470aa2014c02b825e89eb151c2a884d122564b5412b418f89a2135431081e5081a13cc12484cf09ea15d415e82bb184654dc644818f14b61fec52c87ff14c2143c31084d109aa079412484f30aea0aec15e8c2309ea54dc0c788d31919143e0fb85cd0b6e0aac19b8bfd0e52312409c850f2419063e644824904822f540c78ca08aeb188426784d10aa20924187923709e613540f2840d1916566452c8a5b16aa56842ba4b5589aa13d42678b7a89eb134431084d503ca10345d58c8b11aa17349a285b70566092427982c1185603ec8b38091055e154418792372b32269c5aa850b09ea07a419a8ca52ad64e449f48bda9757103412484f316aa142c27a803d0b6e173415782b309a2135431081e5057607cc5d58c9d087a327a5d5c4f304920aec0a08597066e16546448c49193212fc1ca88b326ad2d562a88249061e48dc3108b55081a092427984d109aa07942ba84cf19165664ad14b558b6e10342e682af0566134426a862103ca4d1427982490a8e14fc15e82bb184631cc02a8143066a08442ce8b5517565024077950c96ab103412484f30aea3224116955a8c430924187840d0a8e15442e684d10b6e18848f6825704b644ac9dd462184920c3c20683350c4120f66729373057a5642310c5470aa217342db94bb055e54dc12b457599ca0aec65144f598ee321c15d88c318e513ce20685cd0b6e13cc4e29537066a22fc15784f5156a0bdc53444f5899e2bac20685cd0b6e0abc60444f389e61344577883d1082133c575840d09aa2bd42ec8af30a1a17a46728cc50aea073c0f2912b0476188417a8337211631bc3a38745027a037c38b86ef165613d41c586028aeb13cc6628249061e151c2a88257194608f450f44f395ea142c5aa84cf15d617642a38249061e15444618257143e134457785750a160bd419b908b0e8e1d1438b86ef0b2a2b8c57985e90c0613cc11e8cb7097e31325aacbdf0c410926267824915d62bd42ec84d115de2bcc28685e916aa16545718bdf0c420bd41928337211631646808745097e4cb2310c4cf15d610342e685b70c4130268f08a6897bf133caa58aea96ab13441248aef099e2bac2868af51a160c94aa58b548c430abc4e2956114d1092612483350c412a9626884d503fe0782551ca0100ae2a8a467c8cf18a12a8e2a38551064646a45004713822601441c6925e8c4315442a3862104923244604862104921c4c206939328d6332c6558bdf18f63f6c01e833718b204f406f8aa324fe4ef2551c4cf09a22a94551882126e951ae124862127260c749dec5510a8e18848f68249081a17342db830d2777473415953938a8e1544268912b064a095a604c5510a8e18848f6840d09a20c8412b825b225630248e6c04309aa134c04e80fd00693246192825a97bf151c2a882571186342a310cbdf04921c4c2678621141a27f41928c7a8c431c4c4d38a61099e29642ae85d904920bd43104bdf8e26269c53084cf14b215742ec824905ea13540e58621861628c413d82170c4127f652c81b7134d230e26884d504060782124c713118627f46738c91239a103466385cd099e134426a85b7009a0afc0998c8d03c2079412882492256079c1018bdf19520abc67d80d5103a2a8c9bac50f0d35473620684d109aa0a248e68c8d03c244ac0449139180947362068cc7057e32460c28c2c93fb27f43898b9697372e6c18382f916612e6e4cd82fb129d2e5e2e68b932422269c475830314192e4e8e68b3129e62aaa5aac40d1a160cb4ab249fd8e26234e46989fd134e0c2453049fd8b6e10342e682af2a6e134489588de91a71734469894f2422243a471cc23188613bc61b48df8a8e1544a8148d393360bfc48148cfa6ea3122461c4d1173a1c4c52d88c30642339a461c4d10b9a4844ace89d08e27134426a823b03ca1c4c0e88c91065a0cbc1928c49191a32244618bab045e05ac48148c3991a103464585cd099e13542db88c3119e0ac40e589b5045631ca467d35f00e647d2461c28927264ef2389c71309a2274418f84d1099e2e4c2a884d5246e2a944fe81cb16a922fe2a885cd065a0cd41794713918622fc10c827b0bee51ac38948c384f613442678b93173a230caa689dc91871344ace48bf89a2135411d81e5081a133c9dd8c8b192207ec196832f064a32246248c8d01be04f446788bf11be2e5c4718b9f0a1e554a45fc50d0a2622fc46195531731233e26784d1119e234c5c98b9b173a145caa9c2ff0e854eee10c827b0476133c26881d12b262e4c5ce85d50aba554c999440dab0a0cacacd959f081a0c449dd8c90881b10342a3833b0aa256141958257099e1344ad1ca5b14b256862868a5eab3f10342e683330aa20cac17984cf09a22c944e895978a1a2cba9ddd59b0b9a0ccc2a8832b05e6151c19d958504ae1344acb959919ce0cac268854706761544ac282570b9a0ccc17995972b3607449dd8b9d2b3b0bfc4fe559b881a133c2688aeb15de1434579559986224eeaacbc40d0a8e0cec2a895850656095c26784d114b629642869592a77727440e88a30881b) (ReplayFast.packedGroup 6 0x30c606804b02fa00e49af8bb882fb030c606863b22961ab416b88c3051232548c493be8247014c8e6410d89a2134c2fa40c39a2e05f4193810d1772317468a944305a632bc06f80c3199e06f409c8187186a03e40918110864f0b4c19382d3195e030c667832f19fa06f408485cd0b6e325446f823d057650bc502410d82fa04340b38c5d02da1032193c5470aa2134426a817902ee096c0f242d382fa04349558bb902ce1f620bec0c3199e07dc0f98caf2a6e31f2086c3270186333c09c817d186a03e40de810d0ffe048a0dec0c3199e133c26a834a824703e40268d110186333c09c803b09a2134c32b865d0cc6462c1c293b30712343c1bf845902460afc4618c9482fb0c9c68880c3199e04e4084803b0b9a13442db805509e6144c355865d0e52060c5f2804b0c7219fc41e8c7d05660a3c08680f7002a06e40de88d3177208b4657892102fa0b4c2cb87fa91a71354269804128b520f6193868d8a8e133c29f84d52a6e145e5bd859c8a270c9c3ff851283ff07fc12591788a2700ec1938d1109e6030c66781392316013c64a80c3199e133c28982b718fa0a3c3b545138212173426885b722560aca279c385072a0e243468d1286630524236849e864f030c667832718ba0cc4146840d866e33aa198c32718ba0cc45dc85170186333c09c851317ca05e467e840d09e5145e06d833f195d0c9e41e83268a27062c68b434b85120a3c0e58c7c864f030c66781390332030c667867b064e31f428982890695144e0618ccf2a6e32bc0fb81390076133c26884d509a64df40e48d1b011a4ba446a434b8186333c33c86590272044a193c6790cb25112061c0c3064e32bc19e8c5d026e145c289867b0696165468d451381be06621a5c327195e07e419e8c5d01be04dc289803b14b618f2193c3270696145e061816717720cc6a218d14864f0c9c9558bb8864f0c9c32388d30a2e2f9404980af2a6e31f411883308a2f145c19386590672317409b810d01f2060c61a48d381b20d2a28bc28926d231f414883308a27013cac28c948187030c6579585192a00ec02787ff03d60cf462e81370a26145c67e88d3047e06245f248d38a261a6a28bc1eb009e08f434d40c38696145c5f292ab1772024c1939585192a1ffc02785131a22191c01d81372a6e059c63e941703d218f433d865501860ff40cd45178a2e561464a83270cfe2b9463e8bb911a60cc61988cea95cb082c4fec4cf09aa071a469c23125811ffe688872981c6035c06e87fe8a270e144694327ab0a00ec64a804f0e5230d4097851314b618e419389fd1a210c9e3948c3501f20c9c33283a9073a344c9f08d0e93fb038c0708caf06970ce462e4327992a1ca461a812f0a2600ec027866514b618e42df85cd0b8a13442db89fd1a264e0c1a58d0f064e4b9a4fecc950e5230d409785130076013c3328a5b0c72054c4fe8459093d27f607c812f02460c9e1608cfd064e27f46574a5b89a2134c1c288d30756346c1c688d586fa343a1d5c20f0755234e26784d111a91ca64698cfd0e520c9c657472991a633f439489fd81be27f2394cc9503d6234c67e8c95009e00ec26784d114b618e41c2872927e6346a52dc13713fb0ca462e48d5a7e64eca469cc9511a608f419d8cae91a7325434a833b195e07ac4698d1101c6099a469cc95067632bc0f5804f0076165468d872911aa18e406f88d291ab04dc469c33d18b90e0e23d83828a2707ac0f78caf0b2e346a27ac04f03de18e2279cbe509ea548c970810c82fb30345528c950b9a13442db82c702fa54dc0e88c7d05660a3c490417d82fa04f43ec417d82fa30d428987d883a700e49ee417d80aa074c02180fb22ce2354469818509e605f45f280d30fb30cfc62e417d812a05f45dc80d918b913ce02a804301f6459c04881ed239a33f40e7804f0a8e15445f2825f09e61f6493a48d5857e0aec61a818519f9234e26784d1070a45f42cd93b283a754dc0e982bb065a33f23fdc50d1a351ca61c29587071a1a36ab18d0e83a7303409c81ed18fa069414781d30c821a9416845138ff60afc0f6804f05aa1ca463e93b5034a074c320868d0d26144c41ec0d301b2037c3ffcbe5177232bc28bc09523f1144e26784d10c760e143ff8d1b0a26145c57247ffaafa099c65747fb857e1a9433186410c42005408f4729857e07b426784d505a20a240e544f589ea063468b462183da0afc0e944f58a8e154427a825f154a096a27acbe519fa103404980d109e61954344801509a213540f28c9509ea30d407c82c1181a074c0f681e9199e1c2463e44f5830e345a206c4d109aa08ec121840c89e7134426a80c127de08ec206c1e51929098e06f943f04c5092606980df17ad063e26884d50c421fec124818f0e520784461807f154613d20c7c6210476063c17a8b96849318842798249061e10342a38551039e0b0415d825f030630aa3fdc621031e13cc124830f081a151c2a882df17261fec0e782bb04ae0cd466347fb831e0b7c206824909e62e4c3948aa50a8e18842a8830f04b60c341878341198e05f415e8c2c8e531884124830f0a8e15443fd82568c4313540c784cf039613cc12484d103ca1884639872905be0c444fe89fa8c4313540c784cf039613cc124840d057631dc31084d111aa13cc124959903a22344500472989a213540f2818f099e)))) (q (q (q (ReplayFast.packedGroup 6 0x146428685150ebe01c228cc049099e134445b87610a3201c2193c547258e4dfc29f859d09e61dd426784d528be0c9a169c05505a50c9e6998c83064e30f23ecc395081246b4249451381860e9c2898a5100ee4d7a3d0c0df01b22eb23bbd58d1a3e0e646934775827e04c461d472980a2013c64b46898e52348232fc13f0cb704f466d4657807a00e45d4465381c24f321c1cd3926ba349a106c92f05d2250a05fc20d02ee0e0c10680bf01862fb49bc85470a7e509a1c1c0c3017e08341c183a72afa2f5caba8bdb099e142c2a38551065e2f8412d954517aa08f415d8a1d09b6285a1c1c177041b02fc0618bcf0ca60e9cabe95750706030c05f8bcf0cae194c1d38a5118a231340fb8c6101c62fe409c803b09a6133c1d3836900a6011c2a7853f09aa080c1048c49188e4d8c027820d18c610e41f58095006a03dc088865d0cbe462c9ed913f057e558c60e420d809e31340718bf90076122c1ca8513041a46c2329c3830246194a32bc44718cd194e6378c61072e2fe43298ba701ba195c32d8139027631448d28c628cb7196c6238c6f03ea00f402381ff1892014c26a84d3013a46dc01a8c1d01ee4c0433fc2c103123162329c6532565196e1c195370cad0dfe107914286630aac9be420d899e13545bd9572817f030c1bf820d0662030c05f84d1229205ec33f450f9a620fc469342b1924624441748912834b1dd43c482e90ee102fe06181a526f20e8c07883d9017e172c2db8451065e063c19e83370a1e01dc2a885cd099e13542db82f3108e0ac40e48c050fae1e8440d881506d7158417f9196817f172c2db845102a2011c04781e7234605e40bd80bf178a3304194c093272102fe05f85470aa2134412d8cc1047e4b5a0d2c1750186133c26983a306d20f041ec81a50c92505c0eac17b17890696061844109a245241d183d9008e05ec6918bc51a6a034401c814b01e2012c05f85470aa20e2c1b5928f0ffe30ac153913b1842308c0d281d50b32083c12c8c27011e08b411f879c83ab308c3448c4303aa08fc121832886d7052c07884cf09aa079c04780570b2a071c8ef433189a245242df85cb099e134c62f83f118c231ac1d1937907b20da45d383c100720344a0b86490cb61bac198844118c60e2c0c38c1d090a116c947813512de079c24a851514a231ba198c5cb0b6e2fe4228868306623072106c37f06d60832329c3df18cd083606184d12292133c0618653074e134429480bf0a8e154410682031966325c12c823f120d194e2068d27099e13444b189610a1a259231dd1491a390dae1bf80c30fb21fec31d865306d6151c05f855109a20cbc6808657154a563c64c825f048628ea32bc5470a7e1672329c4cf09a60e8c1b483c10ca6195a194c339065232aa32bc3d900962f241c6833f175a03540fc817507b22e9432b8ba3025e546232bc3d9174a0e8c2208bbf2706116c4ad463b899e134c1d38369078202fc3298595177a0f7c31d877727ca08341018657196e08fc64c4657899e134c1d383690a8e15445de83df0eee18ec483865727c91ffe1c594488ff7133c2698c6107460f641b48ba70782194a3ecc37f07f21f641b584cf12c21fec28584db12cd1fee26889630a8e14fcac48aa50b391f66061837f06d61f6421c817b0b7e172c23f817526c2256a3ecc17b1a751ca6699845b18791ab617f861a8d17172c26784d30b6e0da41d284508caf080c12c463b808e172c26784d30116022403a808302a20da4a8385cb0b6e0d8c228814b0552046a1ecc4cf09a60e8c1ec437f86fe18ec69d80c309a24de48a486570cff34b41f88d228caf030c21c84d12292172c2df847f02ea4d8432b44db8bb2136a32bc4d11692133c5a38b4b0baa143426d8b4c8c770dfc63545f5899e134c04b83df24d65012279c0550206234a1c1d37918cd0dfe061838326f20dfa1c1c17b070510361cd95828707030c1c1843918cd0e0e6308c630706103406185bf0b96133c268914918be0fc427988d30206121460e845b168e2d242898c6f0a1a2d2a289c5cb099e134c2db83a72af113ce26880c32292317c631838317f2133c2698ba702da315463384ab09e60da41e08c6107e20e545fc813b01ae00ec02584cf09a2144c8d581e70a51144e63083f101ae012c63783950a2618041998c508a27133c2688b5d16b614448d544f386c612e21c1c383018510366308c6300aa01641a58c1d23a2317a1c1c4471a760dfe0bd8c66869716fc2e5805500b21212193d2af272905fe120939082fb053c9fc40c39a2e030c2558d148187345468b80c3181a10f425c8d13064e34440be84bf02f631720bec0c3181a345421e8d1709720c9c2a7853f07d205f426784d102fe333c9f9807926bd0b4e07d916682ff030c6068d15087a344c68b84b9064e34441ca83c102fa05042cb8caf01c6103c37086eb0926116425e417d9a2a030c606843d1a3605f468b85470a7e344c3008ccf09720c9c19d859c82fb189468b80c3181a345421e84b91a260c9c6888395097e0b4c62e8597067a0cbc6578ccf19fa05fc0a08c3502fa0af441a4327882212f40c3938285a7151c29f83f9097e1f642ce41bd8d161aaa0becd111a2e134426981f701c606f45f282d302fa01440268d0f070630d2169c0c3181a010c01c93b517724df404a811722cd06f668880e303ee) (ReplayFast.packedGroup 6 0x1964363837506d2021c1698113017a2ef2089cd1d02ce4bec97f8113002e30e414483732606563a1bac0c301364de405f84bf273a0f041ef8bbd02ce505c0c58be8821f02fc00280c301364de4223939a800b03cc061809b26f24b1c2068327021e02fc09f82c7000a0f04223840908f60dd431f84992732061c60b4499864e04fc1638375235e18fc9c781671776116c5d28187178911ee04d85f5018510260619379017e194c95993b0800b030c04d9379017e0cc404d80c326f24b1c079810f081a001419380bf027e0b1c204847b06ea01c436a9379088e103c608447b81864de422383df1822303c1f892b31795102604d80c326f24b1c079840d064e02fc09f803b00e21b5431f840f05a50dd601d803d00721d845d14327ab0a1ca2002c0bf027e030c9bc8047099e0c9c1ba82d308121b8436a86eb093214540028447181e00ec038804b271246dc5f340058d864ba400283710a1a22aa169c0c326f2347422d82d31a590dd60619379017e0cc6067865327620254a024327827e124c37486cb064e038406f86531a3a32dc1ba81ff2b150c9e24986ed0fb21b4468e410f818613448a480bf027e030c04d9379274e043c5e483271a6203849638d2700a200e48e4410f9a4e014405f80c301364de469880e1274e04fc9638447183600ec23d40f38186026c9bc92c7017e133c269865f021e03cc1988d391a622f249d380e1088e0f7c60d836900760e6c693805108f718fc27983828663030c04d810f01e602fc32f9379258e133c26984470662336c66b8bb1180612fc07083df00760da41cd8cd300a218fc22d84f318550cc608780f30136030c0cf809b01864de405f86010c4a12fc2fa8bbc833f17d45df410f899e13540f3810f03f607d40e38c76821f079c26884d519ca07b40f08ca281e703cc05f80d90186026c9bc92c7033e0c9c223810f18350c9e05f80c302ce111c60d419f813602fc061819f064e059c2238c02864f03cc9d7419f81e6030c04d819f064e111c60943278c0218920cfc0f3017e059c9d740f3817e197c061809b26f24b1c268939d274e03cc9cd819f19b607ec1938d1f0e6611ec97f8c3a864f07ec05f816701b200e426784d500a218e432c8113288a0a240e58c80833f02fc061809b26f24e9c079939b02ce4e7406c80390cbe4b1c25f8cd703f6067c68e80510c72196434182d3830e30e20cfc0bf01861344399847b25fe30e2079c0c3088e026e05f85cb0b6e0c9c22880f3178205ac679809b033e03cc05f82d3032a065c2e585b70186114426880391a6634fc66e83990c0207ec0918bed009601c48c586e50d56125416b82892292462434442d381e6172c2db8451017e0b4c01c80d902d634cc679813f0246026c5f68cdd0096067c69f83990c0207ec8d7419f817e03cc2e585b70186067c1d1845102462fb4049816b19e6026c66e80d9099e134c1b483c10b32230c1988cbd193e55a4641823f045a4c9c9db42d3864e2f02079c19f0b2a067c19384d109aa0b4c04280f303c21ffa169c0bf0c8a04fc26784d30186067c1d183690782172c2db8451064e134426a85110f4220540f081e7178232f416993830e661ddc9c481230ee90b4e05f8327033e133c26980c307460da432285b7102a2f04268912b0cae13540f081e703ca14443d0813f0782172c228804705a6024406580b10ff61afa40ac511064e1ffe5e093a1017e0c9c3d08645027e133c26980c3033e0e8c1b483c10b9616dc228804709a200e440a93830e661ddc39486390c8e02c4a0b80910ffe03f48b347ff80a62fb2288c645064e133c2688aa50ffe015402c834b0f0a1e043bc88e30706116c288881b17751ffe55280c3033e0e8c26784d306d20c9c02387ff1782206e55280bf0c8a04fc26784d30186067c1d183690782172c2db845109a200e406c881527061ccc3bb87290c72191ca0b812317d9205605f80d9007204fc061804705a6024405886471a7e327c1cc84f48d7f1afc8e547ff8b96133c26a81e723be541c0e447fb89a20144025914917cd1dd601c84cf0c7a02d4324822d282e43d45e946bf818613448a487768c8b133c26980c3033e0e8c1b483c10b9616dc2288327017e2efc3ba86450ca21afc2cc8cbb0ff62fac06c88c3193a08fca9147fb8b9616dc09184508ebf083c8c746bf8b9616dc061819f0746114426784d306d20f041938bbf017e03643ba8647081a00e469c875f0eee1afc64e87fb09e91dd6a0b87748ff72efc26893970cbe0a941538cf1190208c447e475f833e0c9c5df840d1a72347c05f84cf09a6030c1d183690782172c2db84510ebe1dd60918bea8ebf036401c84d109aa505c32481e103ce080432f92e8881b1034061419f9a6602fc69580e10186133c269853f064e153c1f5836907360e14345937f027e1d7c24986ed0dd619ec3ba819f1782348401c816b00a233cc8c5809b03f633720cfc0e1033d1dd606184cf09a614fc2a783eb06d20e9c69f475f8186133c269853f064e153c1f5836907361d7a3b0cba9054e2ec23afcd2108b6144e69d818718790c9e05f80c307b20c9c287c0e11a550c9e2e585b708a2144c06183d9017e048c279935f00b20d2c9d483c1064e2fd41c1850f10f10c9e02c84f30eea4b1c9bf83270a2a1b54372840f1a52347461c851988b6124a28ac049099e)) (q (ReplayFast.packedGroup 6 0x47020ebc22f1fa907568cd85392aa107262b1920a83773d3c1488f7a83733eb47e3419b827a3aca0c0c55d0aca1ee2089c5d32671039e41488830596202a059c83910320b2c46c405f815a365202ec05700a6155c2a5825e8027036c11681bb0d0a1a0436086492936004c059400b80be15ac02f87e30ad2039c02e8f41009e3c2c02f856921ea3bec0058d81078a1ebc436822d09b23c542c68f4880bb013c785805f0ad243d477d800b1b021f8c1ce85930b161c3478a8f491e6e08b426c87ba8017002c02593a51c1d002e0278f0b022644ac77d804b1c1e092c78a823b00be002c003805d00c201442b592b31b0208b43e082650f961ebc34b86950d02191c0dc80af24421d1c38b84f70fa1044e0278f0b0096383c1258f1500be1f8c27e8f490ad615a487a92b31df6360411687bb09b2039e79b80a187361c3202fc04b1c1e017c064804b1c1e017c07480e7010a013c78587e303c613fc27e859c80bf012c707804f1e161f8c62081130141016e02d800d00160024003805d052205b402f932881430334016802b013e02848a081df06f9044e0258e0f009e3c2c3f1804900a2310461f824d04960944129944d1e6215641d793df069216741fc839d28ba0dec28081db0226223c3b183f525861b742458705098222ca089c7e3022620ac3ae831328fe055c4254113809601441fa85770dba1d5431193fb0be620ca087c3970d3502fe21a84430ba101aea9d899680d325044a5894f0aee179c31187510bbe18cc4a4924b1299019e033806b28120f6c9f48069017d0436002834f0b9616dc22640bf997a03545f6406b80d601a619f806880d701a40bb93c117ae035c65b406980ce02540348c6101c64aac626406980ce0254a218c6680cf02fc03380db01a22f5c04a81771899019e05f80d1012a06040338aa5067230745e7867f1891019e0c080bf01a2025403381ff06722f3a033c1810226166408780c3021a0254033806b00d200140cd833918c63124ac48c5f068a116c1b9866d0da600540eb419b8302025419c8c1c8303044c2cc810f0186043404a8aa503020cfc62884d118c631bcac4860115d90606552833f119d030e2df85cb01861212089c113017d043e05f810f0227037404a8c6101b60cfc65b410f817e036c06883a9021e044c5eb80b10b7e172c97581810911044e19f810f817e036c04a859b1899030e1ce9382817f02540ea8ba6812b036406980951742062c5e24095a5560252058c4d109a650ca04dd495023d025606f80e104921e8465b809525a232f2002c0c3017e043c002819b0f41001606180050872144c061800508720b4c69f81c901362f0408980bf25fe0e3405842d38186001421c84410d16026c29f854f0b2a0faa0e4c0c3000a10e40878cbd0a7e1104345854f01360fac0798331075634fa079c1e703f207d407940b1817e030c00284410872026c9b780b10cca1a2c08983c109a20b4c0e480f90d0619749c5864b08b2505c3998bba8393030c00283a50392348cab18c3e83931db40c38c36813713cc06183d9017e044c09b803b021e001421c809b0cba34ac65e8c3d009a34ec3b68d210712462c0fc81f71a7e55d466e409b817e044c09b803b021e030c0028439099e34ac65e8c3d009a03e43418d3b0222026c3b682891a420e240e4918b0cd24f2c1998cdd051e0afc64182b7193d072626784d503ce07c40e48c828163030c0028113017e196421c84410d160f04058868306ea13cc61e43758186001421c8bc08163191c32c94e501610cc60f380c3000a0e940fb8a5119c90b4e00280c305a62f9c3b68bf085a713448a4818b1a45043e06180050872103469080bf0186001421c92ab1782036429f84410d16153c1f585991a7e044c09b803b021e0f041c682d317da505c324864725d213d40fd8c9f2b0a3372169c0c3000a10e429f84410d16153c95583eb0b3234fc5e08113017e011c02981ff236e327c9b38c3c833f0e348c5419b87b2001421c850f017d044e0618005088210e460a410f8186001421c8441017e4aac9b7409b8186001421c80bf02d233ca002c0c3000a0e9c26884cf22fa030c0029575021e02fc061809b26f2133c2698005074e0da41ef93b10782111c28584d1033634a46098bbf19b6327465d803b02ce07dc027819f02260e248a48d1e833f260c26d89888337030c04d8005074e02fc26784d306d20f7c22380470b9a16dc0cd93a314a20824159830d00ee28020cdc0c301364de4002850b017e133c0cf84db1306066c169419f8186026c9bc80bf1312067c169c4bf196d066e05f80c301364de426784d3000a0e9c1b483df27620f04268877f13061df40cd419f817e030c04d9379099e134c00283a706d20f7c9d883c109a21e3c3c58989033712fc66b8bbd03ee044c1c5863a821f230c00240f3899e13540e38c74800b00140f380f3099e13540e3958523bd0016061809b088e0014061809b033e001405f80c301364de49e48c131a520384206803b1a72347c974867b021e059c0cd410f88f600145df80c301364de4963810e8227030c04d9379017e111c9e4939b0c72059c32380b1001e4f1a087c0bf0186026c9bc939d088e4e6c97f818718750016061809b26f202fc19880bf000a12fc07980c301364de4963840d064e04fc26784d3021e00ec31c80710c8e) (ReplayFast.packedGroup 6 0x45643a5861b0ba60cc20ffc5691061039e00f80e7008a011c04087ee8303017c00f8045008e156c97a8180810315a497a407f8812007a03ece1504863d6a03dcdf71d3a090c753405f806e239a020c55707d1007e0ff801f05ea01f403f82dd04a200dc073807d00f60104022807f01021ff4470883f0f9e1e544628237059606dc02f8872846f00dc3e7821511ce15940239411115200dc473888d221e15ec3a34219806e039c3fe401f806e238401b81ff0f9e00dc473830501ce1ff403e807b003e011403f808103ba20fc16e82cb1fb240240db81d1118a0fdc46841ff806e207a085c219048902ce2ee929a8087178c88b4037806e08dc0218249103207fc01b80b302161e3419283370d660c5c41c40b3806e010c1248819046e02cc0ffc1b704a222f2059c0370086092403e804500fe0b740598fd8808700dc11b8043008a0bd446c825f1032178c88b81fe84bf00dc144924e84a709d496c4249821608dc10a8579006e102441c86b710b908de01b87c8846712bc0b2410b81ce1fdc01bc25104be094c07382370faa1e6c3f7910f036e1d1c8ec9103253a0d4c073879b0faa443c3a3868f0dae0c143ad85630086010401b80450ece02b48828d61046614e408581f907921fac203869a846f097c11b87b90f3e0924845873f21ee460c3d2423784be08dc206910f0e7e43dc8c18830846f01f403d807f0102438410a857904a6183c03e807b00fe02048458b1d0e8e476411b80ad0786440c3b44237a1161cfc87b91830e8e1a3c12982150ac608dc0db880284bf039c128840904be0dac3cd425f84a6094420485630af2097c3dc8857042a0bfc1d5425f8812097c2ec915107ea0c243b943f58bb24544845873f21ee460c411429384260b9a129c2530f5a1ec41288293030245cc3d9425f87ea1e92129c25f04a50eae18a85a484bf0944073840904be0dae3f787e10fb617641d5425f84a215942bc821504be0a4c1b591e3082f0bfc2d2436b909245cc4274293808e504212fc86b06d62112129c25301ce0114023841704be110c887827305960c143a2873f0d3a1bbc87b829328ca460c0db850b09d21fba12fc25f10dd094e221910f0e7e43dc129886f27f6219a129d10f0e7e43dc129825e88871594073807d00f601fc04087d5102e15e48709424882f174c2ed8816881b094440943f78ad20fda204c043008a178c185911687ef0114023929287eb178c02180450f8a0ba41fa91170f510fd618587a887c709cc0ef43d99d1e3b6c25f8ee0875717cc9164339808a011c2b684ea84a74fec4144249860e1d920ffc85d05d220e2073c24901ce0ce412981ff104e0ba4422927f100e21c413982cb0baa539c3d6437588a6108c25c4349859609cc1494265809a481a073c253067209941d5824900f6020420a80e706720eac1a481ff0bc60dd4939873f21ee4fec414927f05d221221bac043008e229444484232a920e92073c1ff00fa011403f837501ce1f2444481b707fa0b740598fdc81cf07fc93987470e8a1cfc8ec869d21ee4fec3d88305220620a4073827326c90dd6405881927f6456c939426587560d240ff83390bce094c1ba93fb0f62222413294730bc606dc40543b3836e51ca1bac5d50ea653b4377873b07661ecc448842106e90ecea76842306ea1f221d5c253067221f40ff88ad0bce551a1a4c3b3067207fc1a4888924924fea1d2d10122264fea1bac7550ea6476437785d50086011c94e86030916114c2f18818869351b4129433984921894437833907fa220a19cc1ff0492094c31287c511b221bc19c88a30846492c3a486350e8e1a3c36b855f23b6178c40b81b7060a1e1c88280ad2a350ce68ba888284a7094c198c2511171094e128825284cb179c02180470ba649cc3a2873f0dde1bc4301873b0916114c20b84230842448c4484253849221ac45e92730e7e43dc0ff93fb10fd09260ff807b008201140238081222209ac2bf856b04be094c285859d049222f4132889f096e0ee49e942498a1615ac022911103fe14341988181049222043df857722e6509445082f505fe0ee4a7189d084930114888850b0a1a0cc40c0856b04d615fc2ce83f903fe1344124833905d220b48b98828867307fc19c887b0f66213c2bb927f284a0c14407433983fe0ce48b9887c867317540ff85e721fe45cc91e84c10b5e1ec4424860129ce49fc40543318ad609ac2bf859d07f207fc44488cb0aee4fec2688755049220e436e88a505d20ed442e83f704420c7494142d38aee4cea132c1ff10fe06048b9425f91b2011488888b90aba01ec02080470102220c8b988a3096e0ee49e983e284a70114888825f0302099443e87b70aee0b4c12985e310220c14a1242d3896e45cc44e4265808a4444023825f0302174c2f3804305a6180c245844f04ca12dc44f917310fd0b4e2e994d684cb011488881810ba6010c023915528e61d1439f86ef21ee1cec9fd88770f6210840db84530bc6202a12fc5e70086011c45688bd0f9222242ea93fb0eaa1d4c8ec86ef253a180c39d8819091622642f191e683ff238412888c10baa1f3c2bf818f03fe21cc124888d11520ed447391532519094e03e8043008e0204227931308a9094602280470bbe092e2b484ea849312dc849847883ff239c3e788e1116249cc3a386d7111a46443ca41df8992))) (q (q (ReplayFast.packedGroup 6 0x174c2b282ff0c361d14377826b0afe15ac1a08559058e0a741118607006a122c1ae84528537121c189899b04fa1f842438313133217b41878311121e173c2e685c30b9216ec2e992730e8a1bbc1358341058e0a7414d86070c0a122c2858453283202849159332890f24ec49e8771125624b447785770ac60bfc10b84870c3e169c27a87468ee324f418a8905127615fc3b8827f0502173413885c90ca615ac2ac88ef04260bfc2b2932b0c3d201e8b9892c90070594aae80348fff0a7489947a18f424fea0c0c5cd0301105e10b84168ffb449487b827b06264c920ffc1ff221d1fee2f194b88d6f085c17f86b68fef4a248c1401f80a6007a0e2c1a903891fbe09d813f028239fa3f5c03b25bd0dfe02c83a106fd1b1e07783a32805193e1c3834507e24fac1b886c70c9d1e8e26085a9098517e62fc893c8b47080c0d941e18b461e8a0d7c1af03c11f8ea3380f48fc324ac4ac8313127d1f6e188893c8fb33fd4147907e8fab09d413d8a688fa30c4418a8abc8f471e8c4eb4155834205523e7d55702c91ee602b8203011d126609e8498835706ac0e54287a816174414381648bbb17743dc47cb82da05ac747478fa692075e0eb822b046236d20ebc1d71b3d1e1e3c38d8b1f1605b474147878f1e05a43c347c9862e23aa3e2cdcd1d86059c7cb47c18f1a0bdca5a47bf84621ef626c878c8f771dbc53147b99fd208b46e345e18bc238ac1168d508f6f2b041898b588f672b741898b8a8f47267c18b89b68b47168c3d147b1807e00f401c8d988f5f1ebc5908ae3062229523d7c7af14520c5c55747af862a0c4c50a42c38be60b0a3d6cfa509b23e6a154c0330451006e00d82a902c91ea685790c109b23fc228ec4d9072614723d2cab504e629d23d1c9c50622269a2d1c31506262672254c52d0b4612a23d0c7570c6a446a3cfc5db05f654ba3cdc2f904a51e3e8bb8eb88f1b27dc3c689eb0f1e27d23c6c78d13e91e5613f81c68f1f26fc4fc85f324451e364df89f905d2057c4e746b9877a1ae23a0c4c50e82187a364c5d1089a0d3c00244dd8baa1b2437784dd0c0a06d416382ae8f17056c01a47879d0605ac6b34783859617b4303477f82da361a3bec5f711d51dce87a877322551dde104820f05651dd60da82b28ee7147ca634509a8b21142225c44b0b0614223b7c9fb06260c5c503476986d2177c2284519826a0e2c28c4767857a06748dd811e85c30bec17045a981c2181c30183f724a1162e4a482ff131d043e2cf85a90b15026e0fc810e802307ac97886550182003c008809a8ecb0af40924205840a0aba3b1c46909791d862d782e289f713ec89546918ac60c2434891048ebb068c0d0808e8eb70d8408b80348e670edc1a6472980661c7e213834c8e2b00e401f8ddf1b7218046ec4711807200f401f803b1d3635841ef8e968e1b1dbc18487a28dd3176c37447059bca369c2778df089bf00f401f855d09bd1bb6393871523ed15ce18b85728dd300f401d82fb299d1b56464803900761ef42b2878306121b5430d87490ce605ca36ac5d3118d137e2ec84de8da707ac15f828d26091b460f181e5011a00cc1be401f803e469a361c01f15451afe00f8a008d73007c5c746b3803e45a2356c01f0d711a7e00f95068d17007ca544689803e52f2342c01f224d1a0600f94708cff007ca3f435f803e0d7a336c01f286d058600f81608cd7007c9b5465f803e491a216c01f085910ae00f842a8cbb007c8cc4285803e0a1232bc01f2345194e00f916a884f007c213464b803e44ea324c01f226100d600f8034811f007c04746458af214d231dcdb320aa0f14825457383a215ca314c1eb03ee402a2fac22f0e851786117822b1a911776117822b1b3516964e489e1060223d22ccd535062e0c5455845938b96536c002458d8aba17549259217230115ce2b987152521162e8f884a48a5f14bc299862922a9047e099811e8adb0cd42f0436b8aca0daa2afc27d2531156e306871e89e3175427845358be21c4228ac5650d59016e118805a83d307a4a0a451389a6453a288c0d12a45143e2f1926489ff178c92a42af8bc60aba15ac5e30569002e026800a89fb178c90d44f78c2214d227ac60f290d13ce2ee869e89d700fc9fa449983ee4d5a23dc309060a249a170c633221209d4986852f05c1110e4c391fe881b17eca4b440990be20ec17488dc87ef04fc09e860687eb3cec1f88f40878701640298fbf1c4e0fc47db43ab874e0d9c294436b842e0bfcaaf42b38bc60aca1a9c3531bce0e2c6f0435387120e546f14339823e19ac18c43318c2e09f49a042d5a166393c1f890b484bf0e3c1cb90ca84a300ec01c8d5e84930b54122d401024908de120823f203d086671e8e33047a393a0ffc2f7042e09d49954181803e1724142918681cf09cc16580b2810300b4018816480ff0e441aa405f826a04cc8404047813a05940c59202808b035c1f880c6806f0af49e5401f806e20fc022805f008e0bfc00f4047803e0114122805e803f011400f805f21161cfc892870f0431011603f803710c1007e03f80e7008e007c42b80450101039e073805f003e0114023818103fe4bd43dc82ff10621c3c8ac874b11724f8c02f41ff81ce017c00f85e303fe1ee419c87a50f5a1f1411b824586021d9211bc70f233a43ea0ffc18100be0bfc07381ff0e1e) (ReplayFast.packedGroup 6 0x280613f82b293f720cc446863c93f336bc0b38ea891a7234c87448a581260302451c8a3114a3f340fa903493ef019c9c48005231613ac4c386ab19fe31fc6698c37051e4f624face8902da36324f5ce7d1d0e39fc74281f709d5275e6b98dcf02ce3b124e7c16902d635aa4dfc2f9060e2aca4cec08d25e5261e0028c0f180604f4275496f82ce36d24b1cd7f02ce39ca4b0c91d13120bec4a34237846e08624adc23d0482384a151c42328de480ca8740ff829e03fc15180be92933f1c6f8816b214d250ea1180b890df223c2758fe687c321bc1f08e8c90df52240b581691add0f861f08d8e90633e64748816d1b25182e43788308c13025c9f8459f8c12167c305490782ce3562473d3fd0321088e12a825b00ae155c10f82230e3d238e7e7902d051e3a92470d40f1e1d236678b9065058240220ffcaaf137a07fc57048d593fe0bec4e9471f8e3e00d2469c393071a430a060c0c1047e090480e41bb837639e473f828b1d0105260a493fc919f233c74448d182724f1a467cf81051e3d52465c051009e012c71748c5807600fc01c8d689027204c6a340dd81ba2312424c051109120c64188e69026639fa464c1e703c620ca451c8a51145231e027804d1dcd037606f80dc918b037407180db1b19230601d803d0072358245ed38d2ae61e32441c005175a32a466287bf18e90e7e1cf919284bf0e2412f48819102220a2c9c5b70b2522e645c906f1e560afc80e48b991723c6415d8f0491730af4160900a91670af4160900e91630af41608f5c915b151475d48ab83ee07ac7ae4889809a2222446c04d111921b606f886c91530aec773485f90be21b2437c13710dd066609894cb0331217e071885e914b07e40f881f7113e3f8a451c89f113922861c48fb8835706ac0e584d50ba1227e0f39351106522760f981fb1fad2266115878c9123012c447c03d09b20e4c9b8488d80a2013c7814889809e012c70348839fbe07d4843488183e607ec7fd487d809a21f23d6c7ad1ea506ee0dd828d051e3d4243fc4bf20b9207e40f848490fb012c702487b80764eb243bc1fb015d066e3f7819a90d712fc6b64831827204dc0978eea905b20c441640cf819e21cc029808e81bb037406c80e11b5d03766c280dd1ee103464358e1501a23612439c87310ee035e06e80d71a8d21de6c680d11c4121ce06c80e101a63552438c1bf0565067e82c819f209d21be09e81311cd5039602980e5011d21b696592c91c7121ae06c80d31a99219e1d6849e90c309fc140866d0cfe0d32323c1370c8d217e06a8e20873701641cd808e90bb06bc89582b48e2700ec0fc80df026e1c4a42bd0e9097e43ba330c0570cc1213e116878c90970e641c98ed09093012c7054847845a1ef241fc0d501b6351a353c3990016462a330c66d006a069c15a4647827604bc77a4621826204fc738437b87320e3476b419f80a2067a164c03f05ae1a9c3558687288e462a057c3992785001e3238007015d044611e82411be9005600a8620816b02d46368847026e18542a985410c2e34bc07084bf1a6e34f425c8439078234641f4838f06f63494275834506aa1b1436086630cc2025c0b280f702064bb40888c4102d24f2c67c82c90666338a1bdc6b3073e20fc24e86150c2e02041bd483f988203e4005839f00b234bc0708137107e127c32b816908b2330c67c938b0cd20ccca0981f719c5211e6978c19097e34dc21e8d3c907f127c22c86838e324ad434146b3873e11c40a2c149093d02d669781450d6602d430a85c70b6a0cfc19e883f07420e9c8e7844d097234dc6618ce31a320f0407181f7108b0504275483f8a9215042ce40b58d6634bc30a833f067a0cdc69b8cc319c633e41ca80e303ee050469e84b9016a20fc69240b5878201442758d19088e0f7c60c8bc702da08bc05a483f8c2a34bc3598d371a7a051419f833d09720f046718141198607dc071839502ee2fcc1bd922900960d0c68c803f243d1ace0a292eb0a9215041d69426828b05d469e85bd0b8e1224241839f028a18542a985490a820cfc41f84b90d6610e41f4859d0a460df4016912c907f18542a98541097210e493741458b8e16f40a28151090520f629f854f07d120e6027804b1c2520d641a903103e23f7a41ac1f303ee3f4a419c833106a07e40f59010906b20cc7fe81ef206920ce0f681fb03ee401a418c1ef03f63d72416cf6703da3e22414c199237e0302413c0fd29a101ae035894c90471acc1d6922a903f061c23f4037825e0af401b940105a1206e2fd84849033492498c48178bce493240ac31f269d004611f8010902738547088e291c26004c70e481183d607dc77e464f845a193a405c27d129a09f405b8929129e17cc405480f86ba00d2405c8f10aca4a544a544f5824e055205bc27d016e13d44a545a7a2e6250227ac0b704fa253c4a684878ba6250447893fb22b64a3214dc65307d102de1388487062602dc17a89031336085c2b289990ba6556205bc29b090e0c4c4818487062626644cd85d313160c4448781a3032609f42e685c919da159405b861b0e9218d427a85a68ee30d3c88e89688b4f09f43f0898b098a0ff44b444f58afe1e6413f82810b9a1724329856b0ab2088c01a835d24c20fa214dc48706260c444878799061e09fc14085cf0b9a17242dd89990bda0a6c329899b1206)) (q (ReplayFast.packedGroup 6 0x141c295845107c20ad427280690fc224341f789271206264499984f2921b441c189911912091f865c987c185fe2fd2295d21307ba450a272c3e10a390d6e3028af10e6214ac91942a9855232ac30a84b3031a05741ad826b0b22161c19d8559045206c40d482af196e296427281e106121b6617f830512250d6e655818b02b205740c6842328ce0d0407a835b0ad2177c9ea922f08a20d948a1435b9956062c07a818d06821b642bf935908be09542ce821f040222ec285803510060d6c1a7918f22860b6c22883e10a3a01a465b84db0f811b66655818d0db232dc52c81e115e633b418482ff0ba61f84494844311d51b66655818d196e296428e8b99194513964868b93062a30e2154c59b07f2108ca33861509ca12cc0c582a9047632bc190815d02b24b6c2ca8c7b069e084c10f8035199e33f467f86d919da33ba67fd03d214e372c72589c983f20ca236cc6d906020c244e489cb13a6271c24683a48db318345fa89412a22162c17f857709921b6449f4cfd81a214744a48aa503f2099c3498651192a2e64678cced14052e665cc8c38992b372c2888e4a97332e64a844c3996222cb42468c3897330bf418989c28ed32bf4aa18b3e8a3b253464a899689cb108ca3784b50b2a0efc65792db07464ddc3b485df2832147489c42a98846185425982a90bc648bc228818d02ba0d042ca858f18f61c2411484e500664dda154c4b308461854657815d25b644e41d18769055231ea52cd0b9216a12fc7d04a578ba64a8250bca59142e28ac1748a5695e3179c987860494172cb452e872515e124364868a0b145d13c65cf8b7717322e745b1848d09e133ae99193770b39336e3778cd78f062bd2667c5df06c248ba665c5f10be62b32663c18d2405331610f952c80bf2efc02f8ef6997744ac0d48255045132de8508f95097e4272655ccab1f8932ce2098411011d32be045919e8a3b07043ad41f583ea1472655d0e7097e43b2654d16f267930de61b8b1e98f7161463d487185b221c2430c5e30852218263fc005111e13ac63f4ca394c246e45984ca1a3ea3b6264ed25727f5326607483cd2a52033264bc9f316422e4457182170aca174c13d9558970f154c1f3948e9637104c07a487184fe21c24b7c96f1d59258e4b18ef68c57179c3154907920e389215bc2b729de44aa56dcb8716360ba456d4c95aa76266a61bcc37172132462fd934c991b262c645c93305d2251a644c1f903e207ac7e54bd797ae08f41208d4a97af2f5c6a9411182223a8411f8dfa946b28d43e88afe97132b845c487f714a532062b58557044e22b41f68413225931f61f585850ab131ee2c7855898eb0284a55914898e715946244c6d963e2734a628b02953f2e4454f89f315c6174c88792190f0531861d683a90b3931762be85230a0531664f88b9129e22c7ca6e8ae09893085caac4c4387120e3c8634c4181be03646da41db9cf608f474141d984aa15fc0ed81d92429234e12f88d2987f0ea4a1a4c3b800a0e4c1c38d2698732bf41d28b08986f0ba45704be1a2b250c23a0c56307fa1d025bccbe11ed9187e2b88b788953187c254861c986b0bac0c84c2da5de1672613d0f722f5308e8b791710c39308612083288b031604a4743bb8776033229ec54b0a7a0fac21c83e690c321842f745538a82154c1f44c1985d2285260ac67f27cd25064b4896512820ba44964bbd8d960dca44ec1f503f620cc15b8fcc8fab090428847a5a4da2ef2141c1570505066e09b819a8c231844a5043ef8faa1e92119c0a5046509360988764813f027c126412f825e0fba310c1f71139038609b862081af038406b40e3807a555204dc0e301351a2e2fd868a8d13178c34448a1872e2282609cf4f045a361a608c02923e930360c89479020600d2604c0510096395a5fec1ad035208425fac8ff11e20ba447748a3a9261ee412b489f913e228a5f8c46b08e606425f4c617252d2f9e30b82ed0d7e17425f2cd75045a3b925f0cd8b045a3d4a5efc2bd05763c225ebc23f1b452f562ef930a849b093489e4bcf83ee00da579c599179e2cbc1888af2979f166452f41a5834a1e625e5d12d010a071a5e3c53d0a8a095a5dfc13d02623c725dec64d03ca09fc1574bb9a5560f825dbcec11d6a0a2c74d4bb1826e3ad25d6cecf1dba37f44488e98975732fc65e80be974b03f40b249f99b0a3d347b78f6b0f7e3de241fcb1f05f22a72068c83f01a1238e4fc8f7090db21b44714b978cda0ad2141c15b050600d2551cba51f3d28ee0d681dc90db28ec751828b1d2520fe06f883e90bf21b442f428f851e00da11bd055046e035472c401181aa004211bcb9720a9086611b82191546410a369c0f90da52e966e881671d8d2e8e01b8ef2954b40f45528f74971f2e8c5c78d6302d63a925d1cf6b1b0a05b473e4ba18c9a0aca5cbcf3f20fa409472c8a078266281a5c7c16702d236aa020c54500812d6e12d935900812c7619982b2835f44ac0d782b293af2c747ba483193ae20c25acc2bd27b92d56492891305fe23b2483c9071c012c766d981671d552bb629f854f07c92b9629f854f07d91e563ca8fc0901f194c407871e8f2b1e541564ab19f7a42740b58de8954b05ac6d94aa38486400a534c4ab0971296e3368fc09477238c148828d1f9928a69a78034940f0afc0084a05976e3162424c04d1091) (ReplayFast.packedGroup 6 0x280a4d7c309060e26ba519cb4d0612277a4f8d1892272020ca5946198c32188a4f4caa90bb62e7a4f1c5e70be62b3a4ecd1b5194526ce17c82fd136526c62e986029343174c6244983957e2d2a485c55d284922b653382e9154d1ff650e82e914b91d8637993fa8e43179c95846fb948228f41748a108de71d4431992ac8d872b145ae462d862617cc31646bb95922d7a316c27b060214e230fc70f149d14e63fe85388c37106437d8ecc8a73515456f4519860e0c04535425986020962289c5df298d0a5689286f1052a0b963b082e48837106c29684a6899b48dc32f84fe894b18b435d441b8c361cfc37884a7094a14e42d795588647133420d872a852b29243878ad48197032c28c41c9a3fa260a065c8ad01962dbc0af8b7f083227cc5c884a50c4a1be42e9874922fd06062ed81c8819735240658ccb115a49fc14a8181061228cc5b641818302278a14ac323052a27645b64295a572276439f829516c90c8e4f889e9134215e4390425786ba01020c0c9f1134215e464b405d8d86055c1919529269e017432940cb915a057c4b680cb168a2db2065c8ad02be26c4379856b12da0c7c52186c30442055c2bf831d04d6144ca9491ed0302095c0658035075e4fb4a4686250c3e2df45828b568c3f1594485861f2849290e456815f136225b44ecc9d90e7e4ae4519ca5329a62df24ecc5f121ee2a6c9698622936327c44f489e318da26c2379c8ad02be0c7c25c89d90de608842bf831d04d6095c9f484bd27da417c6f7822d1ff11bce456815f0de62db45438b371486176c2218acc8de727644b686f30af229245048a53225e28ca4ecc9f113d2278c4d8912f13b11bce2f886230de61d445be8633257135260af88ac99e30efc1de805d0069325e184912113d131b62ed933c8de71c8437946fb84ea175c30986fa963f16fc67848ad963e22b45908c6d0c4922b64568d490602325c3124d4999960c0431282e90ba62b042bb933b0aca26f25a2cb4518462d926a3d18908a534e628587f683ff07fc53245198c4a14640af8c8c9a6715f42fe4d318ba64cd49564d2f879a31ea3bac14f18c2127a348d5590d2209c43ba4d2d8bfa1fea694c14f073d2be657c8b7e9a4b31ac60b81671789346e4b78f768f9737ac76d81671f7d1f163e587c49a2f1ab4900855703651f2e3e58d9102d235c2688d0731a223cc268ac11102ce2f5a05ed2030179344e726906d1e5240fc503901a9a230afc81044318ba210cc21883ec9a1f394483990451e624084503c0d5140d342e12082432009213e42790369a03242422f489d8c4222747f181f1206933fe07086471d1533f62db85cb2ace001244ec1f9113920f6002834f107933c62db85cd0b961b22676c5cd2a6e0ad24e5c9d3091a272a427cd971fca213c6e145f583ee17d2293c5270a4a023a667c1a928bd18a60f881f70c524fb47ee4c958a86152c2ce41c5a7da0712616c56b18590e9e1d387b8827704d409d81411cd52e96027804b1c692cf61ed80b507a924262a2854d0b390146028804b1c3d191615e811e81a701a406984bd1a75034e33580699212034c03490a502be1912537c42724ce00d24b6cccf167a33b24b0c09717492426069806916764292456cc370c49034e0c5806914de034a322c8ad167a49fc4b0830913d2278c4f989bd0c8a2682456c989131625b44bb893319da49fc32289088a3326244c5896d121625da069c18d030e2cec8508f951e4e392c847813f01a6067433b867b0ca21bac28c909b0f5e08ec64a9467255651f491488ad2902096a59ecccf060e0c244d84b3b99e22c7e58f83090602273258fc9f105fa2c7a537c15f097925865be8b6d17222b845298645862e191241fc961107e2584180830714dd1bce3798b3a95f30ba456a4ab795f22cf41748ab699e32624a1688fa99df16441a04ced923a0c1447d4ccf93e226241818a9c987304d461c410181de0404a044c3982823baa36ac6d51ee6388c7c18ef5140e3d8a5cdc13d02623c6a5ccc241047a38c2414c0b71f811a9e5cc8e5e820349141e740d99e860b04813406980d2061c655947d0306061c0c290bd1bde03649a983e081b332ac7e290ed1cc604fc06c8093105209042cd905e80d301a4655947d214a37bc01c8f471f8a43b42ca859b026205ac06c810121e6417c33e81f90d4d01a603484bc9733396425f8e2495e300fc2954a0b929a249417b8900937f3f140b48ee2841b08344b8492f8be217cc49749abaa12423a489c99b08f6240a486c2f9161121de5cd8a7506022aaa12cc9bf14c507160e2825890af215c7e347e19b7a35f415f8da48dab1b5406f80d31c751b567b980d51c45162e01c87050da914ae0a0887689e704cc77a406982be01a218ec221063a50a2272d1d5045206c415743a387460e741a641bf837e0aba154c201147501a630a8423055215ac901920928220d7403494a528f644b48fc8085010632dc0c686850682331497184e505ba178c2e885e50bfa537c28584f30612078452c44f3928256545fa85770b160bfc2b2862309fa252a272c341058e4b8c65b82dd0bc6174428e85fd29be142c2728cf129e2282c2ea8af089cb1e3417e8b2287df0c244d54069855250441b1835d2406108c90483b90c2a104c3639229031a05643428cc50b364c7416385850b2a31ec0d881a9035a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c70445f182ce37fa2d4cc110681107620e816902d621aa296c8a91dd5146e4e789f48793419c79190390792391a278c77f1cfd137e3008af2837706ec0b4816b1aca0a2c6b044a580ee01d416e44619cda059c6bc40c5883a362470c8f511f1e024c9db82410189107625f83d0880f41a47928e49140e405a202ce451e42281c8094403848238b21f9cf6b1e963e347a8888f1f310e76040837d073a45245c383eb816220f21e8cebf02ce37221e4ca0720290e961f082eb120e0cd43954371a032423c1218e4a86db3e1c0b38dc08647462421e848286373e0c75981671b790c1e1ca863e85c74d3ca9242cf8a322a02166c625152e28245328a990dfa2a7215cc12f256a4f2a149cfff1c6d08d622883d108a508761f886cc83bf12f48524197842e184c38e4181891a1e0a089d09f097e3e5a087c73b02261cc42969342808f011c0878a7d15162a340cb8047021e29f4546857702be2a140c08a88832f29b418087611511043e023810f1502065c53988ad1555065e55591f70ea245b4766815f1525043e02380cb021e065c0ef8ca923ee1d4c3a886ef0c66492c10e815f046a0c048fd8a70846b492c3b091fb154108765488a8f0ba64c7c39d41df8196011c08781971042207455485eb0ba612342b5821d10ee29d495687450e7e1d2437791250c6a1cec30384c10986077c1cb81fb08060654506870f27b90876521873f0de23b340af8a94832f0f045418809101a17c453f85d3091a48f426084c30b521cc491d872e821f032c0238197043a47dc3aa87510eae1b5c3198635021e29e42e9917f1359087653d8aa90437174ca8e41978c1a2a0c404880d14ee29fc2f8856324e6174c2468a570e8a1cfc91e84c109861b9c37790f7080e10140ca873b0c0e46540fd93dd0c620ae415e86cb06460dc4230410f8ac6447c953816b2235011e023810f16ee2dcc0cb8ad083bf130430183f90a16515a0cbcb4d16ee2dcc2bb815f16d206061da8818821f011c087818124fa1cfc87b81df13062c020c0d27d0e7e44943788307031e2c4c5a7827525022dac0c082e7297e084ca968a468303032c93e8b4f0e8e1b5c59c919113cd043e93e873f21ee043c0c0819703bf15dc4f14197a32a0c7c43c8b4b16921afc2f386230af215ac51b94af0442055c13593070ca50606087927d0e7e43dc183818118464fec0af8b668303043c93e873f21ee46543a3868f0dae0c1c5a58b331692179c2b1862313be28cc2998531015a09ac88283c9036e0fe4a558b46821f49f45ba87450dde043c285946515a5043e0878b3924fa2dd43a2869d060e47f45b88ad301ce279a087c3070302057c5b540478196065c08781df0d7647dc3a987510dde45b4766821b043a175c246873b0f06142c2b580cb23ee1d448b68ecd0eae18d42f884c107f2515c3cd83b9096e331c1f28159008e48a48d982d4843b2cb45c088db11ae47ec5ca823513fd086e8fb87550dae086c24683a50ed1086e59f919113fd077e0658197021e077c8fb875122da3b3410d85d723ee1d4c377848d0f061d448b68ecd02be2b5a10dc15f1701077e06585f116be222c44385d7091a077c1e0815f16a6106491c87a283bf2cd44f09467015a057c25e84b91bdd065e0878b9f032e21dc2f58b631662186c5c28615019612340ef850b04362d0c2b5821d05261ce431a84c107f20faa149c0cb091a175c66b421da3f613c210dc48d0bae0ff42608cdb0e05077e2f5861b170a09d424685d7031e1cec39b87310e721c5c88486350e4e13045ce83fd0afa2d0c1498478832f032c5b1848d0bae057c5c28ecd19b61bd2087c0cb0bb60c1c08785f1267a48f493e87450e7e1bbc87b912523ee465431186270a6615e40cb81df091a1e0c92d8aac83bf2c1ca978ac6832f176c93e87450dde1d1c8ec82df03be123439d86070f06130c26082cd059e0c640cb83970d7a1b3c28d84df105618f20efc15f16a1043e06589dd07e60c1c2ed927d0e8a1cfc37786f11d9a077c36d810e83bf032c93e87450e9218d439f91250dde1a744ee83f3060e176c30686dd0bd6123439d878322ae130428583f906da09d43748323147a2af42b583b9096e480c8fd8159008e061c1f281df05c60b9c914841d0636087410d8849094928f613a8307297d0db630a8aff06da15ac1f5c3b9096e537c1f546dda4fa1cfc89287470dba063c1838b2f04ea52fc17182e714be0c3c109853304d654b422f91eb1681277606583f30bb649f43a2873f0dde1bc4766815f17061b6e246878315b10fce2ed927d0e8a1bbc5b0848d0f062b2a1c0c31517c227721b6c0cb10ee27441b683f315fe15ac25b8381061a426a1f9c6db07e527a62eb87828f471bfc39787a287df0c041f7410f965e09d408747fd82da428a27bc7fd145d043e5c18b9f13d2106430e810f09ed26be4d78a928f3729343cd8b1693670be44d98a7285f30c0c17c830713a926d651e847b060e26d2395c24113ad187e58c861f15b114de1968189030a0c941958e4b1e4e41ac81e8a072031077e39581df0a6e0b9c59249e393c6188a543ceb51f0a059c6df4a6b9b6e3abc7bd42eb85d647924f1c5f113c5290e4da8a4315511b6e36d86332441290e2e9917e946728dc4ef8a3329922d2a4d7c9af1481276e95c92ad254e276a520d2ad24fa2a4251ecaab0606) (ReplayFast.packedGroup 6 0xf348fe8831171e034422988c503f216d49a38c7b018a018c154823b063a099c17c86970c0637141e883910c79018e062888900c50316070813480c72e3c41881f9118a03443c380631a2a1a6c1cc884b02d20f42031c1f901a2204c28c831a80a3018c022818d00120d04163818b030e011c67e84b9094a03142c1820f05ba04b412886db00a10946107856b008e11141ae83ab0bf60934a4782f907dd0936141842c80a3142c3c38b8f10be108422988c5008216cc2dd85df090a0bcc45d81cd15e61ebc0f08051111217742f0848f083a3d2c18d40c58f0e2e3c1a0856b0782108422c91fd192a515c2ce8909268e0fa42be9149090a170c17987af05f2078406285dc80c701140c680090b510146579859f0e621cbc31990f7033e4ab493e876f04b10026022818b030e06340238cfd0972108419984f500a22c6c0048595049a08d403186170619018e2c1856b00c61562126c56b084216cc222848507d20e84324852323dd002625c804719fa108400483d7079a114c2da806318f5076e38086ff0c6643dc30e819fa36627646519183145d0026022818b008e06340c3805101a20ccc17a84b90ad60f042108459192a515c2ce83e90ade15f48a488c9090a21242f282cd00060adc0cf800903b62a8c12880d1033601c431886e50cc60ca418d85f1049a1252194c63f1d510c6e120869a849b1cac367419f83363ecc31886630cf21d0c5f28c130eca2de2001c2cd109203440cd819f0006076c1268aa305be276457985d3255a1cfc37890f7224a106c311861e859b00ec01c80011ace35140bf8d62849b03440cd8849033e000c0ed8aa3049a09461a9816706f63b72126c8b9109227ec31886bd0cc60c640928d151e21076e424819b097e0c6c2f881db07120e5c86f41db8c6246ac33183f12162093479c419f84a23ecc31886630cf2076c34d4051866633f421084b908b2510c1ef933f0b6616d42ef848500a2160c1ea806385de0c32028c56b28ae537c36888891192186c42f819b078247d4043808506fa07341a18711243e103c03886310dca198c0288357097e125483a8601219d01467d88f7f27721b52022c047084254040228185068230443e24045808e1084a80830d008e060c2958cfd0972185c17782ed063a34bc25c8b1b008e04a4199819b09ea0c94a3c8cfd0ad60f0421084590d5e174423b8453046a17ec1b183670ab2023c2c181e7033e0adc38880510f96011443f84bf1cc237b461090ba80a30ccc0cd8047064a11641668051008a233a028c0d10336067433b867b0cfa1944031404580a201120cfc19b033e1f2c465804510fe345425f8e61065237b2022c0d104a23ecc31891ab0ca2386c7138fb71eee0904022419f919603440cd819f04a23ecc24946af8ad610842d985df088a11fc1f383e90b3a194c990952a8a5712e4199819b064a33f41e0842108b21abca2183df267e185c177831d10be16cc2ef83d523ea11fc2be8583010e02140f1861b11920df40e683430e22103c3708bad21c61f6483f8ba50a5643aa370c61b10be066c37084bf0e6e42ea370c19b0dc11cde43f84bf17322e9434d46e18c3620e490f8fae881f066c16687370cf61b840ce840f119d1d5e787886d1d4a00dc816472787a21804535446194d6182c12484608a330e641c98faa859f146448682ce8b7316cc2dc848284930af412446eb92da191a366cedf21023fdc1478f42872b0e541c490da8c8f095410c8a53147229246118a5488cb11bc232425f9c4a3d9477b8f85140e3dd2090c84904be462c33481211a2605a473a41358c8e33fc09a8e688d5f064409494908c530c7c2d4461b8d9a186c87283932199125e314900103da40ba001c19b033a19dc3318003092e1abc45c81250f05125e0ce867b092e18f2001c03b0072000c0908d5c892f013c0268efd1e1a3c1c30084968cf318fc73e41db8cf2076c11e87191ddd19e677387191cf50d5e83b8f33049a42aa006c6790d0e19ec31e804f009a00341ab8f00833f20cc465819b01ba067433b867b0cfa1944375863d0eae0d4c0cf88a50ecd1bae01d80391ae1124e03886e509263f0a004c19b033a19dc33d866300121e6c357c397072a1abc3bf824d06350026375819b118218f4249804d00120c6c3938f2c8f372a8c3c1824d0e323ac23c1c77f07323cf23bfcd8302ce39da39cc67f03c9018e0cd80dd0e72018c3ab83531546067c3ea87678be21b3ca258e5c8eaf0e5c1ca90f08e731bac39c863c8d331a6413347398926012c2f847378dd618f4249804f009638c2366c3950d99137e62d8c5318e2137c6324287907a53442da85bd0b8e0a1a395c5f10c023972367cd4f1bf2059c70b419b83361fbc36747278e4e1d9c73881671af91c9e7458f57051e3bd21f7cbb518ae059c60342f993660be41f7470f8bf60df2381c13f18711bd6019802f06fa022c08d446188c23bb2374c04107d20bcc14285c30b9e496236ec5fb18291b6e1f38b5a87770eec1f4430383c20bf418187ba8d9f3e0c09c813d1d1517c66ab85f11c451b361c7839721a11aee1c5839121851a3e326914d22b9189e313863f1d4607b474e463f8e3235dc0b38ee88c4f07dc40881eb0e323a7a30dc3910732433a203c40720750f461e88f92850f0a1c23f85410739184e9d18c548b0313442c04603809a)) (q (ReplayFast.packedGroup 6 0x4d2c58f842108b20c1c34781e3106a17eca55881b086e22ec3d8861b06460ca41ab8dbf20e20d666108e4086af0d5c7068e5f1c9e3994124c60104910d5e025831b14b21262194ce3d209641847e9863b11210c8ea4c8f751c4a21f418d430784be1bac11b82cfa58a1a9c25f8f43204e281c8404283861a09660bd818d00120d04899802923ea0f82101c4f714c107fe2c2810083af491422f411394d65214089413b86da3ada089c4f11ef503dea7481e509aa31ea054c56b07ae507c8a44009808e00240d081a303ae02a425c8429097603dc2c1858904061ee41d3864918c24cc424085b31a8d03de02380a9097212ec21481d700120cbca8f817702ea05640ae80f708be24240d686dd050503de05484b903ae12bc0ae80570cd6057c30a80f7227a31ea07bc009008e075c05484b902ea12ec0af81ff066e4fb417c80f7087231d424040f789d20b3a054c00902ea00240d081a303ae15ac023817b0152160c10187b90c92318424040a98012075c19e81a103fe05dca8f817b0ad6015c19b832f0326011c22c825907f216141eb83cd196623140f381fd0226538c11d82f901ee180c18386750e961c2c15484c7015204ec34d80db01aa3542183c16f02e2036c13386970d26199c32887190a223822167d0a91fda425c3c787bc8227011c089881502ae056c34581e4822715ac27382f90226213a12cc56b0b3a01442be8258855318949568c3682271ebc08984c483af00240eb84b902ea011c25d815f066e0cf40bb82a8859b17a457741d7801205d4004833703fe075c2ca80470b060adc2c4832f067a05ec0bb82590dd20aa215bc5fb29ea525c291875c83af002419781d702ee09520ebc009066e05ec0bb817503ae12e419e815f05530be46894283a7ee09642dc845283af002419e817502ee05ec19b81d71a25093611e840283af07fc0238009291605ec0ba825900a210441fc833d066e064c8fe824d102a072c10881d70eba1e343e687c70f4e1f0c37e879c84b310e4988424d907e21dc167824d0aee179c57992bc849b20fc43b82cf098a550437f41ff81d600220e2d065080a40da0d5c19f255a2bca0cec2bb1e1504d68099037047e3912090d3e904a9044e37f81db15e643dc2e9819e81ef1d5c81b40c1907e21dc16784c3193a1bfc5798c2681530e641c8909880e3044c851403d983e2f446298a07189500260238009085212ec0af803d231244e489983230bf6022418682f90682062419081e31a2501be02c83470d0900f60238009097601bc0af830d0f89000601d803d00023a4c74a817f1be501bea338009008e011625d9202801b012c18d4009808e10840049189087a44e4899808b001a0d0418f818d010212043878482801b002422384b9002644e409680750112022c224913301fa10f48c481090ad60f04023842108b20bd419280450a16160c2ca83e901ba04d41d786530bca17ec37a85290902135c125818b036a4fb40e2807102de05cc006806f092e1b8c25f80a90182414410e8e3a815307ac0fb900c801b00e442493ed008e1164054800d018213ac82884bf209d030682484bf208d00360ce825901ee0032054c03910924fb40238459024202a406086bb219a13ac86a40c1897e0e3c1c490c4815300e40238459270e18f431886390152195433192f906ae12fc0608e52824309649ab80f7860e1aea038c6710cde19d434e86f10e96129c4d78a411702175c14b82cb15ad01162b580510b0a0f34061830d0c2e52b2009d139010647d2004c013064a06343e28013031a0c7c1958185064a0c840238009093601142c19525244a025c25c91f505f208a40428a5107aa2cf46178cc9191e0afc0ff404580260c7ca4881050312510c25c818d2a4a0c941958321030a002421d84390ad6011c8fe889f0b3a15242a3857d08ca079444680f710be182c1e0804708b2072c17c871107e604841e4401380120114a308009087201c4462804506662e3c25c80470936127421d856b078210848fe883100a207e42c28413268e192ca4581ab049a16f42df8bf108de50ec64c943d111a0be411d8dc50726004c06f869b026204dc73640139ebe3d440098d88849b15ac02382830e66093417c83ef0c26523a126c4a504990a0e2b58469237a02c41ce9557193106ae0c387c480e301141998047001210ec25c862929220414a308063a886025c2b594570b3a4e942a4854717e25482022c0470012126c24e843b087212e42b583c108420d0402285830b2a018c02088a3026a17ec5f8847308de11aca6a83bb010a14a426b804708b201c403786270cca1a1c1ac825111563dba038c88d0c16037446281ab00e21f2c1c4838f219109663128a9f1a622e22038c8c500e21b041ac82519bba059c76a41ab8c1627ac7d380710c621b0433183590e323bc209ac83d17d22e1a031c43b08424fa41a08bf1061a47d40398be6808b0d040238009087610e425c856b0842011402883cd00c6014c04e943d061a1afca944063808e2fc48de80d123fa0d041e08421026a182c44f830d0c2e2fa40d58063117904d60238bf10682108402a8be7061903866008167175d018e002898709d6059c5dd40518ad632541f44045a5ca510ca2b859d274a15242a38bf10ba1002625c83c1008e108467e8045031a061c0c58009068201442ca944307ae) (ReplayFast.packedGroup 6 0x2400782ab05420a94185833505a10fce0a7839f10ce141a168c5550a8a153407e94d1097612c40c5818d287600242f1837105a25294209859507e608a412a805714dd0fce0128bfd0d3d0b462aa85450a9a03f4a6884bb06e200242f184b10ba2032c0c3818b031a50ec168890907e6451412a43f384520f4e0d6801286e315342a2877485a3062c06885550a8a153407e94d10976061c0c6943b0012178c144817d0b2a50649178ceb006608a411d83072062410c1b882d1057a3c4a168c62105a23c4c8308fd320b64abc355430781a20e9c1e9837103ee099c34b86930d52194416b8307057a0fbe6bf85111c190e9e06883a707a741c41acc83506b236fa1d3c3710791003e0c6818b030e0cd40078333150d003e48391e513ae09041d381f7001e05fa1e8d1d5140208a21e4c1f704ce47141684371827a0dc21abc46d06ad0eee34c86aa848b091489b43a793ae07dc8f280d104ce1a5c333864512c50e967da91e6820b172408294d0874312ac20883d7097a006c24e91e68713185489a437b9436284c2468a1486e304cc0a08ef486db08f415d8a111436287c3b08a1c86af31840a2416da7462e9c62a816d17f10ce62758c5e865340f47f58dcb1c96425484e864f21350c8e72c824120a90c1e85f90b90c0241c2181cf7d057e3d82032c4ab07c10006032800085bb022c04682dc85df037419442ed870e0e4468f42eb8ad65292167c76916850b363818b9b09e63e0a15bccad17c633346498a0718650aa61268292852b090411e8306851f3b2c0b38fa284bf549412a825f26a90a1ea059490850717b4166425f8bf6160212cc18d05e505560aa88d91e420afc80942499d7a371c0b38f90846f0d9c2ef845283af111c07e823307d106ee2dd842129fe3eea060c0c1210904a637d8a22824f3fbc821822d1ba5035e2be82b7250d011e3d7862505521cfc87b829525522c8201ec03d189d002606b8009065a0cfc19a826b008e27c45dc411394520592023c009066a165c19f92ab022620c419d832d0f0e035ca3c826b0b22166c2c380470252057c17c8af30e4e5454093849b0cad04a69559479097206ec09481270cae53d424d83630dd20a1a0ddc26b2a29044e004832d01ae0cfc13589f081af044c11b81d7008e12ec00485910b2e166c2c38459067e0cd419d826d04d625241f0818b030e44e407e934b025a06ec9a7945311022ac406b839703ba2224092908f196e0dc40aa8a14824b54240e68bdf024a462c3868836839b3e140b58dbe824b19a43558bdf27a204947a141bb85f2059467a8cf32875044e004833b0225055646c82bd05763bfa089c009067e08dc19a85870b36164402384bb03ae12e412481130b2e20c40fd818702aa1e1c305818b10e609b48fe81cd078209ac12c87630872126c4248657037621bc6e2425980120cfc11b83350b0e166c2c880470976075c25c82490226165c41881fb030e05543c3826d23fa0734210826b08b209641b1865703761c9c23041bb837626d440283170fad09663c3804108a616ec17983030e4e2bca124c83d227203f422380750aa60fa4a68934f0ca508de955800883af0cb400440c19cc6417c7a38a072051004e11b82cf04bd002600480470026057c25d80c103ae0a0c12480090182011c00984bb1db2075e42c918922724d2c65784810b7231d491740c18012011c00984bb10b2519a049c8b317be3c72009c0130012011c12c80930506030418f828f066e05dc76481d71dc605b46f7428f8012011c009825901263b62141c333067a0f82060c093008e0024009825901820926197833702ee3b2417c81d7a0d640f47258dcb027307dc61040c1808e002412c830d07c1024e0238009002603046088157063e185c12c85930842025c0eb833705da0bbc9f4947d28ce44b461a809310be0f045ea80850d66513c0e68433106a00041248139027a2ec209ccf8502723a32124cc090492434a0ebc31f01d60d02060c0470012004c12c949102520a0c24e80c105ba0cf4195802904020484a5940c1808e5244094800900260964141848b051e0c3400480130682064c0d1817703ae0304852428f808e116419789bf064a0c848358ec11e4e14dc38c864d0cca527432c812e850716e49344259a3124d2c041c421090216e424195050899004e0bd818b030e002414182590666004c3058083150e0bac14789d682ab12740aa43079a2a384a147c1f705be0e944b1890727220af400783388107004c141825905de0bb4199818b063a056c0ab861702f606340c38047001251f4a33912d294e020a049c421089e17041e9881f0afa4522041c0850106024a124c3070491024e41a80010782217c305809308d61d8c219884904920a3c183c4eb060e395a147ced320f242b47f9828f1e690c1e85990d718860c6a124d04b09d6414a049c307089e078c2be83d2810702149f681cd060e118c5ea40138506096417783330c2e05ec0c6818b030e011c004845922724d2c0098b1f01160224041812d01a20c8c2ca841518f60f048fe83cb039a22741ab80931c1a397c7278e6504923902049c04b06da05fc0498d9d1bb6223c6f8436d9fde42fc44790ac83733d640dc878c86af38f4825906111223f4a191c283001205ec009825905da0ccc17a818b063a06340c3804701a244e409680890c2e))) (q (q (ReplayFast.packedGroup 6 0x333c9a78046813300242f180ff1f6a02620dcd43b04fe09f41148046829b166c05f40e3865a02fa070c22d01c502fe02180010012178c07e818d06820f7414e8709029a02fc53484ab088e0f04888818b05c612f406c861724fe451c0ad833108ea28ec020880f0b2a03840dc87f110021fe43fa87df0b1a1fca0dcc1b913f20a4c0b58da1048635320dcc24d04822f5c0b5881281c3213c07081d703721fc43fa850d0fe5075e7e890410f7e36b20dccbd7045e05ac3d6878c81c3375c0b58fa481b315ac07e816503ae008465940bf8002063402183410012053414e83dd0bc602fc93f914714760dc40c5815f01b22ac497e890901ea086425e9227231e1f9c3f683fd0fc903660048001031a0d041ee80bf228e49fc51d818b00860a740af85e306e2185c16f8aa50e12165464484bd066211d44a480d1154a08642c582670d2e1a4c328864307de26ac18c80d907324a3a05fc001154a010c0c683410e1200240a6829d07ba03f42f1818b020a019410e89491212506461681f908be02fc25d847501c2059410c809102524e4416a85e103c102fe0008105154a032c05f80d314b232dc03c80270092015c02c81e1045e0da438281b8817f000405f8d29088217f442484ed03731ec45588949072e2a940fc81b9065205ac9d5822b1b39087607e80010012178c2c1858929a2011c25884bb05d60dc42e880d30bfa48bc01394ab19d501962c2858f0b2a0192082cc6919ea05ac5e1406581fa000400485e30806534491784bb086e48a406985fd00ae53e2021c00100120f840328a690ad6063417180430676161c2b6850f0209010e000806507c2063417180090bc629a42b5834107ba0b6c0c58b1b046a47f40e38043056a0e842e1821c846b15ac2c182350086041415a42358b2a08d48a3822500820d9c0e34235aa4a006c29281c6843b006c1b18b8680030cdc00041db8a8e14fc1ab419580f201dc528412f825e31440998c1c825f04c409e8c2a81870e4c5ac4001830e0cd400085bf064a002409785cd0666151c2e5853f05ea030c346859d056653042ba88c3090a10f45d58d05193e0db466e40c380020c94004812f06160ccc0618595091602c461d938907f2063c2a38551099e134426a82f528fa062c12d819503ca130438086ff0c6643dc0d592a91409065631294b115b6242c62c412f800212f42df85cb0b9a171426a84d30012178c34284ab10aa1b22093c57f2429000619b800081c3078c0ee802f283502be3268a0103b902661f985fc808f0e24a68403da56a04ba007c2410d4d000e7da849e8003061c0c6800101fa0024185818b05560a84152809905ea0a24001833508be15ac01e861512c2059406880210122003c21e8119088e075c65987b107f216540f384df008e06540578af3024e038415e8c2902fe2f32070d1b30ba6076c260848f01c1049e653817f17b903869ee8601009a3112057cc33199a340c686804d015d00f62b580fd007a12ac119844712c231ec1f4403d8ad603f401e896102ca029463e403d8012178c25d84b108f234cc2e8401384da32ca001c00914d2063400080fd0616062c15582a1054a026417a8335000618540b28091001f20d46838bef02fe32fa001c18d08be29a40c380fd0012178c001952502ca029463d84bd08ea3ed464881e50026191a001c18d08be29a4a3381870012178c14484b3097612c463d80cb0ba2000c2fe857d29560e242c4800f258a1a9c52c8241060d003e41a946701a2110469487b10372234c4248bbf05de4e1c34d8127062e0c441918a3507fa2c2a001ca6928ce00241448003258a1a9c52c8241074d000e00485e3051211040a7849f1a52092c433838510921ec4068883503722efc177874327ba0d640934001866a000c000944327d20264004830b05ea178c14484ab14d206340c391f52a4a0f041ef8609267e117c042831b04ba11a422c81dd06660adc0078bd9197232c410e8cb4801f003c01e8cd119aa08745ee403d83ee0db45ff80371849003e66c836d1935000619a80030666519c004830b23ea0214000949125ca549408382b317aa071a000c0090132000ca33833327d247d4a3e856b0c2a12cc25d84b108f20f942be8d2d0001000e1998325001e0264004830b05ea0cd425581870316002422f80030b920acc326803d056e038457981e1052a080c95c873f0de243dc094928127f6293a001c18b08be29a42b583c1095654940c380090bc612f422c8421046a15bc2c185850afa2324028853d03ca02a400185e5103d08d62108559291e11ac11a409980120c2c168840500120b44152825f0a9a15542a29469061615142a685550202155ca4f83e50882491403993e9013200242f18961030e03f425d8a6f07a6032a168c25f248a15342aa8545293e0b441ef831b80120c2c2f184ab29224b9400e8fb504b90b462a2854d0aaa097c080949f248a4fa4a3480990a8a155c1f28909066600040d484e1179500060c3860b031a217c00482b3000209fc97284bb00de032c12e8849258a1a9c52c883506361b341ca838b21ad097e19a82d100120c2c202825e87230e641c8907a880b15342aa85450956209a12fc00906160b44192854d0aaa151400485e3095650ec0c5948f020a54941148255097a17ec12f912b05650dc62aa8fb506e1100e7da817c85a3) (ReplayFast.packedGroup 6 0x65402c80550b7e172c26784d124b221549b08897112622542868d408003000400384cf09a21e443c487810f0a010c2e9924b0bd2143424593348003001c03a807300ee01e42a885cd0002096400b40438696065402c8055099e13443bc87890f021e142868382802f12ac00d400780860cfc021859b008e001c0218017273e22fc196826b16761ebc6734047866a010a003c43d000d010e0038017000a010c023814b009610f433584b907820cf465980b103ce33046708bc51a6a348c06d88448097010c02d4047800e012c153804709aa14fc002834f008647cc21e805f099e072c14481e7020a151c2ce866b09720f0405884eb01c6349a025c0430096011c00b824c8097001c02582ab13fa022489c404b800e011c00b843d0666017c02181050246001401f8d41190a338469a804b0c0207d2023c007002e165421e806880874d7c003c007067e010c00384cf008e01b40328883024207342e68065056a154407782f9065e0bca036c0470b2a016e41e866b0971011e075800680870cdc003c007008e016c021816d2a6e33b419d8c05099e134448f8921124623b410e850d0281016eabf8cfc808f4aac0034043866a001e002803f099e0364021804702da04140328125110604840e6878d00b60e4c07984d917522fec13481370d2a001c9c3405b839a321c60d8bc9257e07c402d813700da1faa077c4cf0f1a134447688ff11fa143495f404781b214fc2a394430b39010e29f854701b2005c2ce84cf09aa03bc02181cb0512011c33584b907d60532023c0d90a8e005c29f859d01de3492021c53f0a8e036400b859d01de0414002834f099e22f4199819f008e04fc02184b9078213ac1f58d2281df03bc07f40d98356165426785cd09aa04bc0b6883d16f60ad406c85cd09aa133c5bd82b502da00141a784d10b6e12e467e92f7008630145aa41ab8b2a133c268812f107a12e467e8043075a29449f98209033d04beab791f481ff005c1ed80bd0971005e00b833f002e166c07f812e8283321c1188bc8825f04bc2cd8016825f005c0a0812f2a6e00141a793b30356173426784d1056a0cec602876b1246247c490938d0a1a025409f8c1b190e07cc67241ab8b9a133c26a800928be0ad20c3c153003d050619a8016825f165c00b40e3800a13ac0718cd30c02347a092c005069e133c0924017802e10f42df85470b9614fc097859d016212ac40f84bc825f005c2ca80ff800a0d3c2a7853f14d24d7c1f4401782f6005a032c5cd099e135412f81ca802f33f43b681411876005c2e684cf09aa03fc7e0889f03b64e240e5806481ff33f400b81410eda30ec19381db2b0a4e8407f806580ce14fc2a3859d000a00fc2e682b50012510c03281ab2319005e67e876d028230ec0008005007e13441998a69030e06341e08067025e4e240dc912b2742487c275801719a6234460741b9a71204bc0338c3b000a00fc0238c7f13ee31ba0a0ccfd075a294426784d127e6076c09780670412079c3b680050b2a06e4534818d02820f0419c419f8b9a067a12fc0ff1f81012e00284cf00962fac5ed847d17a509361268cf684b700141a78aed256d093600284cf1a822f143df8c84846b133cab6878c845732f464f823f17d908760028c7909b233ea0f9c1f310f5075e002834f099e33cc65e8d3f190654cc44c41cd845608bc5d441b9800a0e1c1c78d1c835704dc0988bf6833f0acc18641618556072a0a6cd4118d633046918713182d050609f8005007e29a40c383c113ed04fe09b813d1805038e00284eb01c60b246694125988e4e34abd878c80cb00142678064824300142678bb318f2211c67d4105812a313406d8ba681ff00141a7853f09aa081c8f940e385da001206cc005069e153c29f83e9099e55dc63c8953122a06dc4794047808e55a40f88c7680bf017c32d8c62817f00141a780fd087a2bb4618409984120aba034c5bf0b964e7ca60847f019501966238c55174e1efc6374063a36627648e1405f828204fc6284047aad23292021c4d509a6058c0b04023830e000e02180010012025c001827d031a055c12c94670a8a1534922947d255616740398001269e002413e86170bc6109c40784ff08ea13e42fe400380864aac02180970002002400184ab12c20204a48802314b60b1c0838281031606342f18a69267e0f7c24584bd074a018c2aa850b08be011c57981e10b3e1cc4397863321ee06ac184819e808f302c674816918b5000e955800312c212ec06586150012025c9f8818b031a00042f18341053a174403285e50bfa52ac0238069245e296402b812103ae08643f487f10fce2bcc28587f9100247dc2ae84fc808f110412e8942800700045dc80010012025c9f885e308aa5034228818b031a0d040a98003073e15042a485550b7a172430a859d04b60ad4a9292250895000e04b93f10012178c22885090006054c2e1849f09760a1a001c4510a12054c001404381c602fc1368043000200240a6804714d212ac22380410232451c06c4047817e0cec00080090bc602fc13580e3020a0534558818b10e6010c07e8cef0b0e165ca1d81b912920abc1cb864d008e026427180ff03ae32dc02f8459111207340fd812483af034c02c94f90bfa10da07fc2af03821894065929f23fa1d6c2f28869116a1fb441788af0ac60c5c94a4047a8be)) (q (ReplayFast.packedGroup 6 0x18dc184899e868b28b42f385d308520d2c3a987510dde18cc9398a21096e48c41a2434b945a4fec5114345a49628aa02ac0551f0d0a9e6208f7701b63642087c5d3021d000600082a6846b000411a405f8002017a025c0010095004e0008012867300043ae41ab800206aa194c0011a2d0c9e00085268647000443040d38002034a18dc00119650c1e00094768607000452d42f980022e5a177c0010e3d0bb6000880285cf00043ad42d580021d7a168c0010d710b0600086ac85370004317428580021a2212cc0010d090936000868083db00041af41a5800219b20cfc0010abd0676000865e81ff000421640f9800210aa067c0010cb902e60008284812b000432b408f8002194a03cc001084d00d6000803480ef00040474075833e03fc655407380e622c418140738a5a3bba02cc04702760af40ce405790fe415a02ac24d20fd009685d84bf216d00860008447022e0a6a00dc73f0de24494172400180020cdc000833d00020cbc01281a500020b4400d830106120082029c3171a1d008601287c70f4e1f4c3d5879d0bce057c18b92850f69006e02a8053067e0252000c1a5000201cc03a807700f2006c18f802328f1000603b80b900f201d40398001240610540678021004a069402c805700a6015416a83c310b609641608459090210e421e88c500061f2c3e28e03071e0ccc0b380f9027607b46d442c180ea01e4065849f05810b560d2888502be51e42e9884d061e14bc8e342c1834a0164029805521ba096425f8deb21b205ac22d8761112d02e60008073017900860009479061e00840af8865034a009416a88750ac623942e991d705cd00860d282d510ea008403980b900ae015425c82ed031a1f4c05688431ba635fc1608da685db01cc03a807700f20bb400d42d580ea01cc03b807905aa006c00082ed863e51e2000c1a500aa000216ac3b9096e069402a8001240108be17a8c22804b23743e681a500e60084896805305da0c743fc8059004a23a42bc8009063e057c18588a710760c5c11782d5192214d444d422f842a015c6d19013045e18aa176c40911d107b609981ec85ab0b543fc42e78642200216ac8cd03a220ea168c05700a653320d2c79105a21e143cc81a502be4cbc3bd42d18f3215f40d28789081a174c3bc933d02be1dea164c5c124d2113c23f85df01410ade885861c854f178c33680ee854b374c6d9823d1b4d0a764d482ff14cd0a4e0048922851f17dca328920850f1bdc3aa911485071084a85426585fe55620f6c1ed057e0992134c2890011097e5fa890284b7513c23380ee84b30fd4707424d897e420a121c3130be61ac211ac3ad29fa023a032c2f900c900f601e871881670c1405942318a3e47749f69418845708ac25d823113162b8c5bf9279172108c61748ac105d212ec16f93fb15c22b5464583010c6d08ae16f85d3186d087635a82e70df2553a08fc6f926f5005615e81330472090c35286630c82005408f409580ae02540aa87de812b0aa419e81c4809f025402741ff925e17e44ba407d92b601f2032c065141507d62e9933683e707cc48787db129d07ce3e48929062a241205fc0bf127d07be04e943c83b736040b38e74800709447d740018002000a0ebc0011a5d008e0008022839b000423241cb800207fa0dcc001086106ae00084cc833f000459e419580023312080c0010201063e0008c7a82db000463e416180021fea0a6c00129a105060009528827f0004a90413d800252ba09bc001287504be0008478824b00041b74123800213fa090c0012815044e0008476821b000494f410580020f5207fc001079d03ce000855881df00042e840e384f624f206cc903221e249a05fc92b05d22552058c5e70be624e204ac3010612274a045c361038d01b6a3387c480d30c2c28740678aca158c47940658db223c417d88ec80bf4d3c3c5405b8bce488a027cb2d05fa27fa025c31f0616056c0894049a4fe1df2023c28f1ba900fe2bc8380802f00b400b40078116001a013c5e70505005e0138728800f023441140058aca105a000c001002e001c2c9885508b2065402c8c3b00aa019c02b8049000a00fc1a784cf09a230f464f8d211a7e07bc1a284ef116e0dcca9986cb054e18c40998cdc8087322c3124017802e001c0a8848b032600042a3853f008634fc19f8c610b3a0fe4078833d066e023c19786bf19ba075c0fe818f1a0a327c46f87af0b320aec26385e70bfe48f48d940438002001c00b85cd099e1344abf83ad2ae24fcc10486bf031e165419b825b19e60abcab682f917e9005e0008c67002e17140008b1f10aa11640ca805918760154033805700920004002803f187a327c6908d3f026207bc1a284ef177a18c200bc001000a0d3c2c9801726be2b9200bc00700860ea42cd936d00022f0400280070b26053c00b8d3f0726319c04a803f099e135465e8047054e337409e89fd03fa327c02785f502c233ca023c001000a0d3ca998234808700040038593000234ac0a7801718ce001469d876d1a42010c0028345000234ac69f8393012a0d5434386df08160fc40c58bec80870f1405f8bc0802f00046338095000a00fc26784d12afe55bc1d69571197a4fcc3dc81e70412337464f813d009e005c3a1869b2ada08ec9d2822a802f00040028387071e34840588d2a800f0434000c0070002) (ReplayFast.packedGroup 6 0x49684490631e9240ac5038e66814f15ac1f4401380260cfc19a8bb90046075406980a72312020a053c33f04de09ac0098335065a161c2c8859b004604940ea80a701a610845dc833b04da178c08c9227012a0e6c1b2847f05c6517c98a40a781a6185405e82eb240251bc09b82c90aae069417987af1676029c6e141d5824a06e40654125867e008c00983351772166c2c88587065a09ac05a8cab029e025424d812511cd06e624e849b0129004e9558013067e008c0dc4013a556075430a84b90012111c08c80130aa5075607e826b066a0cec19685870b2e164409b800903aa09f48a382af023a333a0eac13709ca08cc07941b9866a1f12007c4a12406008c00741b1835200d407e8302832b0b043e7416d868205dc12a81c511d60dcc3929594804b00947d140bf817e256205cc903120201ac05c878d11ea23fc2f3951711fa47f428585d327f61bb43a988f70dde108491840b991ea15dc47f93190ea218cc9258900801f02e4021941106ba0ee4901842300d65074663942103160964914819511d6003c0b682eb04ba47d20b6c43f0ad60ee430a818f0d8e16540d681b1037253e42fe400f8ad60ee430a800f05d605b42cd81ad0431003e0e592ab06d2003c96240b992fe23e42b2895d130215dc05c8045060a50944be40b992fa25744c0857711f20d9c2b2860f0ad601ac2f380b912d647dca1287550ea60bd417f89450c2e49fc40a88eb12624a942b9897b0afa545c4bc84dd0e6a142c1d7850701e648a464040b9930202e44a286b7126102e693f833111d624c44bd87f70a1a0752035c4b700d602e44c041d58a1647f44bc40b980d602e410e81d51206010c4cc85d3251a1d1c38b927f11d624f40718975066226542fb850b23fa4cca10ec06b03aa0114481847b01b226643a286ef0d3a0874117c99101ce24f210ed1fd0a16519449e40b981720756035899a817301ac0ea9581017226620eac06b129d050610b82ff2252087205cd2ad22521cfc37881d480d702e425b806b11de24c42b2880680d702e425b85f300d623e491188fe80d717cc05c84b70aca01ac47587c923061d44319928d0b42174c87e897d076a2592035c0b90aca01ac25b8141045e25f42e9927f22aa01143a28305059609cc34e8349016606d48888978845f02e42b2917312ca17cc91180b88283169c4a240b9932e12dc4bf881712cd01ae16f806b05be02e40a0821b05fe169210dc31304f617cc29c4141925a02e625b80b912620b7c1b98c22817315dc16f86b717e901161588287043623ac48b80451236249c4928141017208bc9084287922a245c022891b124e45d4492421b922e011448d8927124a086c8ba89148437011448d8917124e249414391730e2e157448f829327f61d4c8fe95170dde142c1474045924a086c48c804507050ac6158892687070a4c49389170aee179c2e9924123fe245210dc91700860e0c48a821b05250e0e1c185d305250e0e22c83830aba47ec48f4383924e48d448b428f851e244211fd021208a08fc728434d885e0d32031c06319450dce1b88372870326d448943278bbe0c9a1a4c5d706910df62ea872c81ab13eca284087876e4c5a003c087000d003606a800c853b0df414e830505f626da1bec9c315660bdc533437581f20d3214ec29d14c50dce494893b05fe23ba193c365064e531a1b8c371060254f21b8c9b706122aca1aac3550602080a11cd59512820dbc05f87a11295024e049823886df14743e0959486db1e3417e830916450dae2f383150de64ac215dc5bd0b8e120a11cd01f01263cbc15f907083d30eb43dc41bd857608e40de81e885cf50e49bb41d182a6127a002c937127a23bc2b8800481b303644cd410d88e60432045c0330115029e05389aa83931084241848909360df208ec5e3298e07041734043808625dc065811d12be0ed44c584591312183431285e704564fec8b189470ea61d444a886a30dde18cc49981d1123a51944f4850b0732072484583e305ea107c02e91d30f924a8a0e8c95f1316262431293fb0ea208ac4a385770662261447d84cb0ab654e208ec93313160db447587c9023a26140e889890c4a174c3908b8d0ea2142c286863323fe072208ec0cb06d624cc4c5836d0f9210842f985fb066224741b787530d461bbc31292a3023a27a21b7c93313161f242f994fb12bd0db61b5898b24fe257c2bb898911f625b42b294250c490dae64686248087262c0af804286d329640c68caa839307244a84367816e0014405426586ea113a0fdc79f1259038e2e9826501c61cec285836703f5038e2e9873122da18cc071898124ba128a071c15f129e1cc4319927312b21cbc13285d30c1a17ac22c91fb1322132407185b084cb10644c0815f129e12342f5826513621cc4884863306d6240a132c50b04ca0d9e2b1855d12b247f44c84265883226040af894f0b5e174c481821704c907ee2e991550bd612343a286e708ba174c8aa85eb091a07d43a286ef0c0e07ec3a486350dce1e5c3c9838d091a17ac261845724ee13021b1d4750e890836106897480bf055c02f42c98842020c8c482c8803300649e2435f82da0f2c61643599bda1ff4770435791d628bc5168355144a17ac1ab873f21ee28c4a9f862286af28b42e9917f133d0d561a28a2e8697142c6984345946223ac1a28a270696)))) (q (q (q (ReplayFast.packedGroup 6 0x22c975899d067a00240d18151066e0c9c3ca40ff81fe451a118c11706020b3a116c17b2405072e0e5805a844f0bfc63942259e5241b415e9090843b2e4c174829c841b082c10640a1914202847d4420fa3fa34e44c9420b841623fc100836f0402082c4cc87591271082e100851d04be0dbc2b2820b0126010a105c5d30bd60ba4169892c840f422c90c837c8403253c4a68487129507fe170875105f64b348ce910c83e30c1417b8b2c83d325c45b98b7503d22c3c180821b159d07a60048b7303e21d4431981e883e32dd4a98927f148907a695d89e483ab177c11841d1a2da18cc25440e38a3e038a0e5c0ad157506fe7ce81d082670c5c1ab4117927e2bf408b8309138d045e57f8af715fa1d8457d40e38afa15a42ef94c72a4e1934a4594f681170974a31808b086a0cdc19f832f0296127c21e886703fe010c2458193192a3e74a10805f041a130c38086ff22da43dc049862323ee14c4251895c8127266c071899881170cfc19783370012022c21a843d28420ef408b854b0a860efc01a8c610265022e0bb817b28c60cdc0658009022e052c21a82e30116059405180a501020cf421e8441016a01fc68093ff10b6024a045c33d024648dc02593150a8a2674433808a812705d404093ff05c600242f18093037e4a943d2864d0b86483c0ef91e906d9072602d89ed13aa090c50141c5996e12ac03841c3829609ca0dfc15103d106c60fb81f11fc105b610e8bb6826f161c2c8813680b705b402d837282db27144dc89c30ec2270202dc05b02be26ea02dc9c51386016c4e040b9817223ca0a9c3bb05ad04d61f0832523c904ce01581330202053c181413380ee040402940fb9cb612fc73040f982ba000206bc2a90269033606d823e812708640498a10816f054c433408f81f6096c9a9408d812e02ec9f49203186a0592033c06b0971015e02b8f7680bb3ddc0b58db4805b032c003c17b000e0024134833d065e0cdc0ba8067005a01744a0851d0bb6097c0328565221e023c3a28999127a1a740aa80e701f22642016c1a303420cfc0ba8337065e0cf4003800911d609a4016808d03e6036c9eb805e811b408484890731e62343c82286d3019a4e14765402d8c9a00b4848907305163fc2016c1f300be4d3c0ab802d03ca077439c85fb18b9019e003826900120cf4197833702ea0cfc0d0808d0086250428e806504be176c033910f0e8e1d1436b869d011e25644cc893d11c20d24116911e811f02c4169408d84d2055c0af811b0972075200fc19d13e5001e0bd8337003e0cbc1718289067a11640ba833f000e170c2fd8fc101d603f4046856b011e02dc21e8021090200540409432816f020c22083ec811b12e40994007803e1084091808102ea120c144833d065e0cdc22c833f0392035c00382ad087a04ca029c27f037d007e00f833929ea0cdc19f8177065e02343d2815f067a05d40c99203016e014c1b881c50f5e46cc15481290e82283a05bc16d0085007e0ae8177065e057c30a833d066e05d419f8193240606c402180b7055e007c9a08cbb0e4605b60f98239038902de0af84290b8602dc13f880b09060b0421e82ad03fa05b20d8c175066e0cf4214815d02ee0cbc0af86150bc60cfc0d081a303620b44241848901de000425a8439087a09c41bc8235055a144c0fe8cbb0e46014c1b880cf038a07848d98af3055215844d08344836305d419b833d02ba05dc197815f067e06840d181930b864c542fd8fc1003e005c65d81090e46014c1b880cf038a05bc8d9867513dd014e0aa958100a60d520cec625137a0ba44e641339e8e42f4842905f022b0af4099824481f3108488891fd09f6001a079c0f908fd023604694f5024d03c61ab8c1914a9001e0fe864d22560ce40038376819f2ba4575878d126a4aec39f90f715ce4fec561407f8b061624079401783860c9c03b401580fe005c13e82890c2e0b7c93f85850b3616542c780cf01e20cbc19e9147269e072c1578557044e05d40bb817b036206740d58343011619341d185fd03ce141c1a38014819f01fc00b861701a6045498e80cf09720bc40eb40cf822a4c7400b807f01a6163c2c284af019d045600b807f01a60b6c16c831b022907b60458034822b057c25c410185b60b6403b407f80fe0c7c8a3407f8a9a185c18f8101044e089407c855700be0e8c1a1827d04424a9408a801705120b7c0f6817502f60cfc0788177090201dc1a381e705b2005620a83c11a1e005403f80db9a1638d411e8e3e802b356c6e08da9002a360203fc2010d261b1406d905d00fe413206dc0db04cd080632886430a220c6471a8e43057e383a0f6c54d0c2e0c7c0808227044a03e42ab805f074609f40af8221254a045404a83dd063601dc2ca84b901d208644758aa50046252473189c91bdd022e04591f2822b0b6c044827d0a1e0abc08a8caf0b1e161430b81010b2a166c40a81c723e607b4223822706bd03fe2ab8227044a0bba04cc20f0131007e10081fd055d005e13e85e30c2e0c7c8a3805f0aae007c0a78441002e07349fc401f863e0ea413e85e31f820ad40a9820700ee007c078849f17e203fa102c20b040909ce0a780d2825700d4095811306e909a60048044807b00f41348682843b52747ef829120d507568528ee3051a4212008c2cd0daa101c0b587e11b6235f46ab80111b49) (ReplayFast.packedGroup 6 0x36a00cc30b003101160b38d80808749fc00cc009002b005428e8015132e00544cd893b0be600644b9815f12fe019c4b383b529861d543a986ef00860124475927f063a01140c5818313d2122c0414049802a259c49d899b0c1e240411d8735131e038c1074043802a25fc4cd94c30ea245b43a78956803300544cd893b0be6010c24680190ea61bbc4f4804502be49fc4bf87c9083226944b34019802a266c9fd8966802b00541068019125e01240f485d302be48fc4b54049802a083400c8043009245948fb857911d649fc022813312ca23d48878745125a1bbc0c04049802a083418f8049000a005410685d90ba604cc4c6810b03e206aa024c7510c664a343a886330091005600a8093003202c405594c3128102ae1008751048a0742049c015003202c4049804524fe23ac2bc86188127005400c80b125150056003809302be24c400a804512fa23e488783050e8a1a7437780e7069251944bc81b50295005600c85f3063e001493f830b12fa1f241a085d3259e0052049c0190402091412f8565128215dc35b8234809347fc05c4019803226642e98049132a024c481928d0e8a1d2434e80ab0bf60cc4022838103aa08ba055c981023e25d2049c019130208040a08902809326642f484ed0032260448185650092264499983b3008a178c0218067021e136c0fa828312e9012602480d90e7e1bc43a38381005215a400c8981012623ac09e83af094d024e00c89030aca260410a857b12d1012648185651332174c00c8981012649fc4759155042a0122049c9030aca26642e980191302080410b851500931d1c30889688033010c00c809312e9006600c825f0032080449e827b1332174c11340199332066402184b712b249cc3a286ef0e8e1c5c36b85630846240c00c80ab1322058c49e851f28ca2654024804481570ecc022827d0616048c2f284dc8033066402189990236124448184b712b249cc3a2869d0e8e1b5c2b185d30f2e142c300816313224ccc1988969008a0e0488f911d016606dc14b80ab06a209e413b801882c715a43b89204823726640cc84b712b249cc3a286ef0ac6174c0f9850b2906181c163893d13d20114198806902c6046c99941f3a90607d20ccc1f312d2010c21489990ba607ec42c873d12b2155c2a5856323fe0ff43a386d7078e0d3c0ff81990916455a0ccccab03324b6a0ffc9690086064c8ff83fd165107ee25d81f382be08320f8d4ab0bf907b6173922e83d708242d141c38a46148403b41b9842201da0ccc12f195d00f6747803d1df1054e7d9816706a504c60fb815281df179ca5140a98152014206fc05709564b1204ac0fd07c101963c791e90f1900fe25c84ad0c2a03ba014c30d00ca002400280430012147401f82690bb60024100893d0386002401f823f06420d0400480950262250416e80292406256420a83fd213d00fe13481310012080413a879f007e07fc475830f207e0024105823f06823e5c06f81991e524c0c0c18254812b0024100809504d104c6004820104d2083425d8095812a25a40fd8966812b08fc10082750372266c0f68341058e00fc49d83130be6025416282c30eb23e2c81b813103d6098a0f6c321127623ac2f9825283870adc47541b9837226041da915324f506e6611879f1261067e17489d48297142ca1c40158616005400282c7065618140a5923682db0a9c09d83c91a35052e2858908826f073c895871b0a165062099c5d30bb60a4a04cc09911d600240998005063e48dc0858a5f134e24240d580170ba645fc28585e506c5026609b830f11d604cc0af80991346292c8c292ba813304cc2e985e7001248dc002810b1212142c00b82c706b5005e185827d246e0014085890901324d3c00b413791d6002413e8133000a0c7c0af830b246e042c9a789090a16026409b85e70ba64b3c30282c7002f01a41a082af0296068c00b81c6826f2c9c525413394c2057c5268a5d102e28fa08ec0250482044607d8e2680f7044403d411b823a50e204ac3130129012e0af804a82170c2c00a4087884a021a076c3bd0699006601d8018817f0c3c14a40958d421a8c88487530e9a14cc98d406baa120dc4ac082430265004e15e8f44800b0cd4196806b03720014009826b067e0cec98e8043017e12ec0af8094817f010c0228067196e29641c087c9016224c4945893a812b01c401281f117260874099829c80d7004c19f820d012a034c009806a812b0254002832d002608349a79453008a02fc035816c817f09b4a03409581fa004c002820d0236070c035c15f00cd0016009826d065a0cec2cb8591000a083430b934f0a1e09f409b80fd03da0aba002c0050b22165c19d826d065a185c9a7819f0a1e04dc07e81ed26290016135801311d6010c0dc85970b0e166c19d826d065a0984100806b012a3f0405788290a3a0dbc2e18505000a086c0858994812b09ac00988eb037209bc196833f0232025419394f5088e215c52c8315266501ae10085e3244e01ac07680bf03e60dbc846424380c60bfc0f041f183e2090a122c2df06dd07c60f8829284872354149423f800e0832079d12b034e17ec33f80f284731f7411c8825062a210211cc7dd062e0c444314235a84a24e2013cc370ba627440138b8b0f6653aa0a8c08b041a0cfc0a892eb27f2219c18f833700be109464a8f9c8117)) (q (ReplayFast.packedGroup 6 0x6140c4801f010200a404b806c803f001c4b0800e800f0cdc075817b012600a400380cb02f2064c02980fd045a0b8c0b280a3004256040278067003e205c64e848d161900862b581df19f2075c0104053812600a4003808b02f205dc0d081a302ea001419e82ad0132017412a815500a5017632681fd0636017204cc0eb02f6032c1b99581009e0ba404c835881274adc003808b019605ec0c980ab06e6560402782e90be6024c18485d31396490a049c093162212346f640ab82f64adc05589db01260cdc6e64093859e024c05689fe815700a419e81930e7e1d24892867302de05c408483371f8209c405580ad24a6045a055c17b02f20cf419b8175044a016a041c11700ca07843e890f9141d01962d6927100b501762bf8d0103865362029c40701ae0dea023c04700c60c54925873f21ee4fec55640478bce15e48b087510c66492c2bc85e722c21d448848ab30b5a016a021c0630aca287c51a8ab5042a1a4201ed3e9096e0baa01cc00900d2006c05a848b000a0d0417a85e302ca04842f28ed9097215ac29e8047007a16741a58af2802706240c1860b002500b600280dd0012056430582890566173c13f824d0006238c1e48f1f05723ac2009c00903160a24002823b00261f14199816c8027062c3e28047066604ec15e81db1df1004606280090512001411d93e90f8a0ccc02c816c8017088404e80fd02ca062c10f82c1006a10940648029048e027c12785570aaa151411d800b0202111c17783a306fe515a005c02906820aac166809d01fa0594014801b27d20a24153800b0026037c02a80110792020c01c8042802703f41198029051216540c78447013e1ec4419943d0476004c82290331faa06f4802401380161a6c00883912105004609883c91a22123c009400f804606441958023000a0044007805d207d004607e802303220c8400280d1003654940b280a501460044016843d133a0774060402d80120a2406984b90ad6111c010800b0b2a063c68c8ce31a6e2bc46a1401180220aec240807f031e32ac05484b8802300242f1843d08820304326922528320192007c02303220c840028009001e10a4008843d0e7a0b0416880530bf6078c060401180460644187801b001252dc1428481262a004439e945d06d10046002802303220c8400487a500220b340ae861501a2006c14484af015623248ea818f00aa02a463a802d0c020492007c15d0c2a008c0c88321000a002405080d3095e003c055c4e500fd003e00280230142034c257815d0c2a06441908009001e13940c7400f800a008c05080d3059a064418780d1003601c41b9958100ce1c1c00587550dae013c00d802300aa07dc00784470462186c38a83fd0ace1d0a050c43d029e05f44338c952401026e08294668133123458883010612272a049c2cf039602b40cf8a02810706c434d407d86ae297c3168a1a80ef08141ee4073822a258a036c32b0605018628d8248807b2874559911915e900b644482d70d564f3c8118f37209a281c72a402780420c1a00fc2fd0602072200dc625186e174c00d8b21003e2b8a00dc0270c4a00b418092ad0e7e1bc4174801b007a1eda013c0cb0052189401682e906020dac07892ad0e7e2b041908061156e158c3a386d700e600140139309050a0b0400185670339009e0308625156e0ec40138197033900b63128061019600b403985d3022e47fc3a287470dae1cfc0368029155e110c1ab8321160601dc1d887170ac6178c002807d050a000c2b389cc80fb2abc30789d10e3a16341098adb026e1c8a03bc6ef022e214442985e724020efc05d89cd015a159c0028d8f1b660fec1ff83f7165501b60308117162a45d458140618c4a30dc0308b2100da2c545818b3b184501ce016802280db480c11680228037189461b830115f2006c95640618c4a30dc18080cb0456480c956873f0de2449403082e515f101863128c370602032c11592ad0e7e1bc490185d30f6e00f400fc27b044e007a01ed28115a9000e001800702a1000e25584af095a10f421d8439007a097405e8149133a09740af8029002a05640ae86150006018419594b280c300a41e8807f00c2531c3ca4061864a52ca001c005118a08ec190806d000601840398f77013607dc7e480b7027501ce3e2896f066607dc09d400384760fe400280dd118a000c005838f0d36346a036c57f000a04b4305849f06663e746308661178d00f6255815f005212dc21c843b002a057421e84af0c2a0fe422c849b093a0c8c002806d06660c94a33807b0c1601cc11d949300ee079c1fc80dd118a000c005803d071e1a6c4b7407385120f4403f94c7119204ec039915f174101ce30583f901ba2314039896f04a20164005838f26b501ce1fc80a100e6231c9ee407b88e611c4076805e80db01b400a4027986e009c18089d0804f009c56e827b13a1019e00a85a506120bf4584405f8c2a12b407c404980aa20b403981d31b21010e6c082bf1b51006600c8067061e4d3c02480430132017c0af8015001209f491b92a5000a042c9f4825709722a9411e9019054a05ac7b24067861e01240ad801500ce008c0c84067861e005400492370aae09f49a78043254a178c0ab80990092185c002834100fa035c16d8169025601ec223821880930c3c19b934f067e010c04c8015001209f4952817702f6) (ReplayFast.packedGroup 6 0x4407e84b908720acc1f3805100821dcc45180590071000600783330016052401480070046006c00680b52a4a02040078005064a2674aab87cf034a4fc400080fd056617f4a5581c6801b002c01480070046003ca3e83a9001a12e421e8413020200740a4801e803b002c006843d00520ea400384b90826040400e800f28fa008c00fc3250322004ca59401d800e003425c800b093a0c6c0f383cd004600140818183030a059404880a30042063a006c00f28fa00140068333003a040c0c1818502ca0294051818f19be2fbc6838bc3027232fa00ec007001e008c22c8011064a0642008c007000a00a4144809d02ca03f409a89d700e62a1a006c00b28fa001c011817d1db1002e01480070046002c006809d02ca03f400880e9194212e41eb801c802300a400280070036008c0058081001a060c00793e9013a059400880fd020e0694a9285e3195602d425c813f066615ac11b85fd056615f428b401181fa041c04e81a509025384a198cab0972007405487770755003600783330016549404080070046006c002800d181a024405280a308be007c0c7801103ba079c010ccc31a1205fc5f9401f80ae015408e81f727220442008c0070046002ca928081001a30340518097014a06442c78595031e16f42e391dd1a7a00a42f184b907ae0e74229881f26a50036192800e8017003c1928029000e008c00581590c2a003c2f1800d0022064404f8021055616142ca818f025e007a010c00d000e008c00881910016003c1998029013e00840ac8615056607bc0c781a719e1008630a85c30b9e0b440c740118052003c008802100560a64013402b801e2c740144021800e008400680290046002c0ae81590bc61dcc07983d7195e4ff2013c00d000e16540088183000a009c0ec857f004212b401480230016178c2e1802b27fa02240d7850300de114a015c029000e008c00882850375009e01084af0022003401480070046002c0ae81590c2a009c1e8818e804f051c142926c804300440038183001a51f4011800523ca241c160905f048207640104011800e060c00680290046002c0ac8615001e00142f182a105564d4c9018285022616142ca801101ee007e11983bd03d900460ec8223088e0b02006c007005205740ac86150046006c00782f5000a178c1448cab00ae009425783330022060c42f811d001a0a8422381430256076400f400d80aa07dc13386930ca20f640cd803b0262009c01580fb001a031c200848f21c500ae6558d91096e519a013c1670272389a008c01b000a001c014802300ae003c199805503ee0094144819127d200441ec80371b02059c77c4011800a001c00793e901ba00a4011801b195612bc30a800b013e01fc19982cd00aa015c14482ab002208ec1e482bd088e360477d861b01c1004600782f500c62bcc0f092ad0e7e1d248928673005d002e003801b001e0bd4013818303124fa40058011195600940318af303c24ab439f8749224a19cc018802f003600140038057001e0ccc02a81f703c232ac257815d0c2a0bd4014828907b20f4401b807f1b0202a40154031800e003c00d8027030606240058011004a018c17a802919562bcc95687490ce61cfc892800500ae0ccc02a81f703c208e425793e901ba0b340ae8615051200bc1ec83d102a600dc03f8045009100be00782f5021205cc25b802b815a020a008c007004e060c0c481ef00170014391800b0021009e0078325000a51040668021801e0bd41ab820300fa4ab42e9873f224a01940f08565044e43e42d58a1f05a604a200fc06315e60d5c09481e10ba61d84113827b143d003e00f9467000e00840c687c50042001c0c28189001d0086003800500460084013805301fa00ac0ca818308be01ac852402b800a001c1a08029003e006c01080530ffe1c2407e80270046178c25c84ad095e10f4223803f0c2a05740c7878f05da00940f087230a024d52013c0050042001c0148023003600cc015802f2a4a1854013878707c219842578723031e078403180610612000c0384027aa4a1854014827f005600cc0108007000a008c00d834105b60f7400f85e30e12108c0d98001004e12d42a1854b006233ac22094190b2a32aa018c023084612d496d80a117e203540c38c94804f0084014827f000a001c1a087090366073ca9286150046006c16385e3095e10f4223818f0f1e092c0e2802500b61e34027958103c24874174948d13a1008600380050052008c00d85e301460084019827f2a4a087c0d681a905f20ca421e84470f1e092c0f0878d004a16543d4402181460014003801f0052008c1a082db07ba178c0108031010251bc013819111ce00d43c38b8f00ba0d3c21c806f06c20a147dd812710ba0ad403180bf036a50ac50b405d8bc601ec13240358146155c2aa87ff088e04aa013c007003e028c0108081004651bc0c18027087a002c1144027800e014a010c259006a12e404a401f800e00a4002856b003e0d041ee82db0636006c01180b500420b8c04080270a9a028c0a68c0d01fa4fa43e240278042020400f82e3000e00a4002802300360f741a082db063602d42b58027012e30349d280e50afe318403a4027800e00a4002801f07ba0d0416d831b00420b8c2b5805301fa009a029c0230f89008600380232405007e0c6800703120614901801f0f8a))) (q (q (ReplayFast.packedGroup 4 0x23421c80dd1546238c462801d003e059c7c08f691745007e6dd8bcf1af5007676e8eb11cde3b3c0fc804d0185004e003800b0002008c0028011192a480421e8909001e0c940068615003a15fc680809b00250076003800b000200a40118005002232549008003087a12b40078325001a05740ac861509160bd42f1801d04b2007c238846f237a1ce4037867f02c24fa445c94c7154600b40678af300c6011c1038aee803f10e4076401d800e002c0008029004600140088c952402000c21e800f064a00340ac848b05ea178c019827f10e2017c15985ef015e513c5f893e9038222e4551805b007a033c579806313b61754103874700862ae44e88a190a761b0a008c00f064a0034000800b091600a4003802305ea001428583ad00220b0485e801d15e6018c0f085d31a6216ac11380ee803b09fc2c1821f0e46076498481eb27d206bc08c88a28023002c1d6800f064a0034003800102ba18540148023095e10f403f83d10022006e0a2843900f500460c893e900250036199800e8003003c199800f064a000401480070046006c00680b52a4a0204005800509361274008828125ca0a7c0d287cf014a028c04e92dd00fe117c07a8c9103ca06e2008c0010016127424d8029000e008c22c801b001a02d400285e3021a0644aab87cf27d2) (ReplayFast.packedGroup 3 0x4001830b02ae012c18f827d00ee042c002923712120064011834102b6205403c8557000e002c16d848101fe021c0c187e305a9002e14d827d0bc6185c0e6938106c203fa003c003019606fc012400382f2000c0008009067a01a2001c0012a3e0cf400b4001801e001c01485e30046002c000800307520034160827f0666004415981c105450046160827f02b218542f182ab02fa053c047941b10b20ca4a898c3f010a064419081e2801b002c00183a9000200a400d800700160004001800f0046480c1928c3f0321000e003800102b2002c0148023001e0014144800d064a004464a9201087a000c00981490c16)) (q (ReplayFast.packedGroup 1 0x9f42f180030c2e001400c830b0216008c0af815b02ae012c18f8815068248dc03b80790aae2424003800b001a044c8d08347032212e49f480a6801b) (ReplayFast.packedGroup 0 0xa80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27460 : (runProg 6 (evenMask 217) (s27460,get4 s27460 0) p27460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h79 h86 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s27460 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4252 u127 127),Z7572,(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5191 u86 86) u124 124) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2035,Z6124,Z2035,Z2035⟩,⟨Z3072,(R Z6897 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z167 68),(R Z4534 u103 103),(R Z7723 u46 46),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),(R (R Z5371 u103 103) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6382,Z2237,Z2237⟩,⟨Z3491,Z7072,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4766 u78 78) u86 86) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1510,(R Z5533 u103 103),Z1510,Z1510⟩,⟨Z2659,Z6578,Z2659,Z2659⟩,⟨Z3759,Z7219,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4882 u78 78) u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1816 u103 103),(R (R Z5835 u124 124) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2845 117),(R Z6761 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z4028 u78 78),Z7438,(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4311 u127 127),(R Z7602 u47 47),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),Z5223,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6178,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3183 u46 46),Z6940,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z214 65),Z4630,(R Z7759 u46 46),(R u65 Z214 65)⟩,⟨Z1320,(R Z5405 u124 124),Z1320,Z1320⟩,⟨Z2295,(R Z6438 u47 47),Z2295,Z2295⟩,⟨Z3574,Z7098,Z3574,Z3574⟩⟩,⟨⟨(R Z515 u15 15),(R Z4794 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5571 u112 112) u127 127),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u120 Z2698 120),(R Z6638 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3806,Z7248,Z3806,Z3806⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5066 u86 86) u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1854 68),Z5954,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2916 57),Z6806,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4128 u86 86),(R Z7457 u46 46),(R Z4128 u86 86),(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4367 u91 91) u127 127),Z7652,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R (R Z5267 u103 103) u127 127),Z1137,Z1137⟩,⟨(R u106 Z2177 106),(R Z6224 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3357,(R Z6988 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R Z302 u15 15),(R Z4690 u127 127),(R Z7794 u47 47),(R Z302 u15 15)⟩,⟨Z1358,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6482 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3613,(R Z7133 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4815 u78 78) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1653 96),(R (R Z5706 u124 124) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2739 117),(R Z6702 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3874,(R Z7280 u47 47),Z3874,Z3874⟩⟩,⟨⟨Z899,(R (R (R Z5099 u86 86) u91 91) u124 124),Z899,Z899⟩,⟨Z1924,(R Z6014 u46 46),Z1924,Z1924⟩,⟨(R u121 Z2937 121),(R Z6836 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4171 u86 86),Z7477,(R Z4171 u86 86),(R Z4171 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4418 u127 127),(R Z7683 u46 46),(R u4 Z146 4)⟩,⟨Z1182,(R (R Z5312 u126 126) u127 127),Z1182,Z1182⟩,⟨(R Z2214 u47 47),Z6326,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3420,(R Z7028 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4726 u124 124) u127 127),(R (R Z7827 u46 46) u47 47),(R u4 Z352 4)⟩,⟨Z1469,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1469,Z1469⟩,⟨Z2602,(R Z6522 u47 47),Z2602,Z2602⟩,⟨Z3691,(R Z7164 u47 47),Z3691,Z3691⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4853 u78 78) u103 103),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u106 Z1746 106),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3954,Z7414,Z3954,Z3954⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5146 u86 86) u103 103) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,Z6066,Z1969,Z1969⟩,⟨(R u121 Z2981 121),Z6863,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨Z4198,(R Z7519 u47 47),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4269 u103 103),Z7578,(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R Z5201 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,Z6134,Z2052,Z2052⟩,⟨(R Z3077 u64 64),Z6907,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4546 u103 103) u126 126),(R Z7730 u47 47),(R u68 Z171 68)⟩,⟨Z1288,(R Z5387 u124 124),Z1288,Z1288⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨Z3501,Z7076,Z3501,Z3501⟩⟩,⟨⟨Z440,(R (R Z4777 u78 78) u112 112),Z440,Z440⟩,⟨Z1520,(R (R Z5540 u103 103) u126 126),Z1520,Z1520⟩,⟨Z2665,(R Z6592 u47 47),Z2665,Z2665⟩,⟨Z3763,(R Z7223 u46 46),Z3763,Z3763⟩⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,⟨(R u4 Z1825 4),(R (R Z5845 u112 112) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6783,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R (R Z4040 u78 78) u124 124),Z7442,(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4326 u91 91) u103 103),(R (R Z7627 u46 46) u47 47),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R Z5228 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2121 121),Z6188,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6944,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z236,(R Z4646 u127 127),(R Z7766 u47 47),Z236⟩,⟨Z1329,(R (R Z5416 u124 124) u127 127),Z1329,Z1329⟩,⟨(R (R Z2320 u13 13) u46 46),Z6454,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3583,Z7112,Z3583,Z3583⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4799 u78 78) u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1638 96),(R Z5579 u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2716 u124 124),Z6654,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3833,(R Z7254 u47 47),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5073 u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2921 57),(R Z6815 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4134 u86 86),Z7462,(R Z4134 u86 86),(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨Z88,(R Z4378 u103 103),Z7662,Z88⟩,⟨Z1160,(R Z5285 u112 112),Z1160,Z1160⟩,⟨(R u106 Z2181 106),Z6298,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z315 79),(R Z4701 u126 126),(R Z7800 u47 47),(R u79 Z315 79)⟩,⟨Z1396,(R (R (R Z5462 u91 91) u103 103) u126 126),Z1396,Z1396⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6496,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3641,(R Z7141 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z581 68),(R Z4820 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z5720 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),Z6717,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3878,(R Z7290 u47 47),Z3878,Z3878⟩⟩,⟨⟨Z914,(R (R Z5104 u86 86) u103 103),Z914,Z914⟩,⟨(R Z1948 u46 46),Z6022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2941 121),Z6843,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4182 u86 86) u126 126),(R Z7486 u47 47),(R (R Z4182 u86 86) u126 126),(R (R Z4182 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4488 u112 112),Z7692,(R u4 Z153 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5326 u91 91) u127 127),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2220,(R Z6336 u46 46),Z2220,Z2220⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4732 u126 126) u127 127),(R Z7838 u46 46),(R u68 Z367 68)⟩,⟨(R Z1473 u13 13),(R (R Z5497 u91 91) u126 126),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2610,Z6536,Z2610,Z2610⟩,⟨Z3725,Z7190,Z3725,Z3725⟩⟩,⟨⟨Z664,(R (R (R Z4858 u78 78) u103 103) u127 127),Z664,Z664⟩,⟨Z1761,(R Z5794 u126 126),Z1761,Z1761⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6740,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z3986 u78 78),Z7423,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5165 u86 86) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R u57 Z3001 57),(R Z6870 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨Z4220,Z7525,Z4220,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4286 u112 112),Z7586,(R u1 Z13 1)⟩,⟨Z1018,(R (R Z5211 u91 91) u103 103),Z1018,Z1018⟩,⟨(R u120 Z2068 120),Z6146,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6932,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z175,Z4590,(R Z7738 u47 47),Z175⟩,⟨Z1305,(R Z5394 u124 124),Z1305,Z1305⟩,⟨Z2261,Z6414,Z2261,Z2261⟩,⟨Z3540,Z7080,Z3540,Z3540⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4784 u78 78) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1564,(R Z5557 u126 126),Z1564,Z1564⟩,⟨Z2670,Z6606,Z2670,Z2670⟩,⟨Z3784,Z7232,Z3784,Z3784⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4893 u78 78) u127 127),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1833 4),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z6790 u47 47),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R (R Z4044 u78 78) u126 126),Z7447,(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4346 u91 91),(R Z7639 u46 46),(R u65 Z32 65)⟩,⟨Z1093,(R Z5234 u127 127),Z1093,Z1093⟩,⟨(R u106 Z2163 106),Z6198,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3323,Z6966,Z3323,Z3323⟩⟩,⟨⟨Z250,(R (R Z4670 u112 112) u127 127),Z7777,Z250⟩,⟨Z1337,(R (R Z5428 u91 91) u124 124),Z1337,Z1337⟩,⟨(R u77 Z2334 77),Z6464,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3591,Z7122,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4805 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1643 96),(R (R Z5586 u126 126) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2728 53),Z6666,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3859,(R Z7262 u47 47),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u86 86) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),Z5986,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2929 57),Z6824,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4146 u86 86) u103 103),Z7466,(R (R Z4146 u86 86) u103 103),(R (R Z4146 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4393 u112 112),Z7668,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1172,(R (R Z5295 u112 112) u124 124),Z1172,Z1172⟩,⟨(R u106 Z2185 106),Z6306,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3382,(R Z7006 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z335 4),(R Z4706 u127 127),Z7810,(R u4 Z335 4)⟩,⟨(R Z1415 u32 32),(R (R Z5479 u91 91) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6504,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3647,Z7147,Z3647,Z3647⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4842 u78 78) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1718,(R (R Z5729 u103 103) u124 124),Z1718,Z1718⟩,⟨(R u117 Z2748 117),Z6721,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3882,Z7401,Z3882,Z3882⟩⟩,⟨⟨Z935,(R Z5110 u86 86),Z935,Z935⟩,⟨Z1955,Z6044,Z1955,Z1955⟩,⟨(R u121 Z2945 121),Z6850,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R Z4187 u86 86) u127 127),Z7503,(R (R Z4187 u86 86) u127 127),(R (R Z4187 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4506 u126 126),(R Z7701 u46 46),(R u4 Z158 4)⟩,⟨Z1235,Z5334,Z1235,Z1235⟩,⟨Z2224,Z6344,Z2224,Z2224⟩,⟨Z3454,Z7048,Z3454,Z3454⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4754 u78 78) u86 86),(R Z7846 u47 47),(R u68 Z378 68)⟩,⟨(R u77 Z1487 77),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2634,Z6550,Z2634,Z2634⟩,⟨Z3733,Z7194,Z3733,Z3733⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4873 u78 78) u124 124),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1788,(R Z5806 u127 127),Z1788,Z1788⟩,⟨(R u53 Z2817 53),(R Z6745 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7428,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5176 u86 86) u112 112) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R Z6090 u47 47),Z1984,Z1984⟩,⟨(R u57 Z3011 57),(R Z6879 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨Z4232,(R Z7536 u47 47),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u126 126),(R Z7593 u46 46),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z5217 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z6160 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6936,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4614 u126 126),Z7746,(R u65 Z207 65)⟩,⟨Z1315,(R Z5398 u112 112),Z1315,Z1315⟩,⟨(R Z2268 u42 42),Z6426,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3548,Z7089,Z3548,Z3548⟩⟩,⟨⟨(R u106 Z482 106),(R Z4790 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5565 u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2681,(R Z6620 u47 47),Z2681,Z2681⟩,⟨Z3795,Z7242,Z3795,Z3795⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4902 u78 78) u124 124) u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R (R Z5862 u126 126) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2904 120),Z6798,(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨(R (R Z4048 u78 78) u127 127),Z7451,(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4362 u91 91) u126 126),Z7646,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,(R (R Z5261 u103 103) u112 112),Z1102,Z1102⟩,⟨(R u106 Z2173 106),Z6210,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩,⟨⟨(R Z277 u86 86),(R Z4682 u124 124),(R Z7787 u46 46),(R Z277 u86 86)⟩,⟨Z1342,(R Z5449 u91 91),Z1342,Z1342⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6472,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3606,Z7128,Z3606,Z3606⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),(R Z5679 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3863,Z7273,Z3863,Z3863⟩⟩,⟨⟨Z885,(R (R (R Z5091 u86 86) u91 91) u103 103),Z885,Z885⟩,⟨(R u117 Z1905 117),Z5998,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2933 121),Z6831,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4166 u86 86),Z7472,(R Z4166 u86 86),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4400,Z7676,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1178,(R Z5302 u127 127),Z1178,Z1178⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,⟨Z3413,(R Z7023 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4722 u124 124) u126 126),(R Z7820 u47 47),(R u4 Z345 4)⟩,⟨(R u96 Z1431 96),(R (R Z5487 u91 91) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2576,Z6512,Z2576,Z2576⟩,⟨Z3677,(R Z7155 u47 47),Z3677,Z3677⟩⟩,⟨⟨(R u79 (R u77 Z638 77) 79),(R (R Z4848 u78 78) u127 127),(R u79 (R u77 Z638 77) 79),(R u79 (R u77 Z638 77) 79)⟩,⟨(R Z1738 u42 42),(R (R (R Z5737 u103 103) u112 112) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2752 117),(R Z6727 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3886,(R Z7407 u46 46),Z3886,Z3886⟩⟩,⟨⟨Z944,(R (R Z5131 u86 86) u112 112),Z944,Z944⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨(R u57 Z2951 57),Z6858,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4193 u91 91),Z7512,(R Z4193 u91 91),(R Z4193 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4520 u103 103),(R Z7708 u46 46),(R u68 Z163 68)⟩,⟨(R u57 Z1245 57),(R Z5360 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2232,Z6362,Z2232,Z2232⟩,⟨Z3470,Z7068,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4760 u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1506,(R Z5525 u112 112),Z1506,Z1506⟩,⟨Z2647,(R Z6560 u47 47),Z2647,Z2647⟩,⟨Z3739,(R Z7199 u47 47),Z3739,Z3739⟩⟩,⟨⟨(R u79 (R u77 Z734 77) 79),(R Z4877 u78 78),(R u79 (R u77 Z734 77) 79),(R u79 (R u77 Z734 77) 79)⟩,⟨Z1805,(R Z5818 u112 112),Z1805,Z1805⟩,⟨(R u53 Z2821 53),Z6754,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4016 u78 78),Z7432,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5182 u86 86) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R u57 Z3015 57),Z6890,(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4248 u126 126),(R (R Z7561 u46 46) u47 47),(R Z4248 u126 126),(R Z4248 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4254 u91 91),(R Z7574 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5192 u86 86) u126 126) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2039,Z6126,Z2039,Z2039⟩,⟨(R Z3073 u64 64),(R Z6898 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4542 u103 103) u124 124),(R Z7724 u47 47),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R (R Z5372 u103 103) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,(R Z6386 u46 46),Z2238,Z2238⟩,⟨Z3495,Z7073,Z3495,Z3495⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4767 u78 78) u86 86) u127 127),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1517,(R (R Z5535 u103 103) u112 112),Z1517,Z1517⟩,⟨Z2660,Z6584,Z2660,Z2660⟩,⟨Z3760,Z7220,Z3760,Z3760⟩⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R (R Z4883 u78 78) u112 112),(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,⟨(R Z1817 u103 103),(R (R Z5836 u124 124) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6762,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,⟨(R Z4029 u78 78),Z7439,(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4314 u91 91),(R Z7609 u47 47),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z5224 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6182,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6941,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4638 u124 124),(R Z7760 u47 47),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1322,(R Z5407 u127 127),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u47 47),Z6442,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3575,Z7107,Z3575,Z3575⟩⟩,⟨⟨Z517,(R (R Z4796 u78 78) u124 124),Z517,Z517⟩,⟨(R u79 Z1593 79),(R Z5575 u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u120 Z2699 120),(R Z6642 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3808,Z7251,Z3808,Z3808⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5070 u86 86) u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1857 68),Z5958,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2917 57),Z6809,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4129 u86 86) u91 91),(R Z7458 u47 47),(R (R Z4129 u86 86) u91 91),(R (R Z4129 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4368 u91 91) u127 127),(R Z7656 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,(R Z5278 u112 112),Z1146,Z1146⟩,⟨(R u106 Z2178 106),Z6226,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3359,(R Z6989 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z303 u15 15),(R Z4691 u127 127),Z7797,(R Z303 u15 15)⟩,⟨Z1363,(R (R Z5458 u91 91) u103 103),Z1363,Z1363⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6484 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3620,(R Z7134 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z574 68),(R Z4817 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1659,(R (R Z5707 u126 126) u127 127),Z1659,Z1659⟩,⟨(R u117 Z2740 117),(R Z6704 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3875,(R Z7283 u46 46),Z3875,Z3875⟩⟩,⟨⟨Z905,(R (R (R Z5100 u86 86) u91 91) u126 126),Z905,Z905⟩,⟨Z1931,(R Z6016 u46 46),Z1931,Z1931⟩,⟨(R u121 Z2938 121),Z6839,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4172 u86 86),(R Z7480 u47 47),(R Z4172 u86 86),(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4419 u127 127),(R Z7685 u47 47),(R u4 Z147 4)⟩,⟨(R Z1203 u32 32),(R Z5313 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z6330,Z2216,Z2216⟩,⟨Z3422,(R (R Z7031 u46 46) u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4727 u124 124) u127 127),(R Z7834 u47 47),(R u4 Z353 4)⟩,⟨(R Z1470 u13 13),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2607,(R Z6524 u47 47),Z2607,Z2607⟩,⟨Z3692,(R (R Z7167 u46 46) u47 47),Z3692,Z3692⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4854 u78 78) u103 103),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u106 Z1749 106),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z3971 u127 127),Z7418,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5158 u86 86) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1970,Z6068,Z1970,Z1970⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6864,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z4199,Z7520,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4270 u103 103),Z7582,(R u1 Z10 1)⟩,⟨(R u68 Z1013 68),(R Z5206 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2053 u56 56),Z6136,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3078 u64 64),Z6910,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4547 u103 103) u126 126),Z7733,(R u68 Z172 68)⟩,⟨Z1299,(R Z5388 u126 126),Z1299,Z1299⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩,⟨⟨Z452,(R (R Z4781 u78 78) u124 124),Z452,Z452⟩,⟨(R u96 Z1527 96),(R (R Z5541 u103 103) u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2666,Z6594,Z2666,Z2666⟩,⟨Z3764,(R Z7224 u47 47),Z3764,Z3764⟩⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,⟨(R u4 Z1827 4),(R (R Z5846 u112 112) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2897 120),Z6784,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨(R (R Z4041 u78 78) u126 126),Z7444,(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4327 u91 91) u103 103),(R Z7630 u47 47),(R u65 Z29 65)⟩,⟨Z1087,Z5229,Z1087,Z1087⟩,⟨(R u121 Z2123 121),Z6190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3237 u47 47),Z6949,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z238,(R Z4649 u112 112),Z7771,Z238⟩,⟨Z1331,(R (R Z5417 u126 126) u127 127),Z1331,Z1331⟩,⟨(R u77 Z2325 77),Z6458,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3585,(R Z7114 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4801 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5580 u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3837,Z7259,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R Z5074 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2922 57),Z6819,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4136 u86 86),Z7463,(R Z4136 u86 86),(R Z4136 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4379 u103 103),(R Z7663 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,(R Z5289 u124 124),Z1161,Z1161⟩,⟨(R u106 Z2182 106),Z6300,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3376,(R Z6997 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z321 79),(R Z4702 u126 126),Z7801,(R u79 Z321 79)⟩,⟨Z1398,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3642,(R Z7142 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4823 u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),(R (R Z5722 u103 103) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),Z6718,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3879,Z7398,Z3879,Z3879⟩⟩,⟨⟨(R Z915 u86 86),(R Z5106 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R u121 Z2942 121),(R Z6844 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4183 u86 86) u126 126),Z7499,(R (R Z4183 u86 86) u126 126),(R (R Z4183 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4490,(R Z7693 u46 46),(R u4 Z154 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5329 u103 103),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2221,(R Z6338 u47 47),Z2221,Z2221⟩,⟨Z3428,Z7042,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4751 u78 78) u86 86),(R Z7840 u47 47),(R u68 Z371 68)⟩,⟨(R u77 Z1476 77),(R (R Z5498 u91 91) u127 127),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2611,Z6538,Z2611,Z2611⟩,⟨Z3727,Z7191,Z3727,Z3727⟩⟩,⟨⟨Z666,(R Z4868 u78 78),Z666,Z666⟩,⟨Z1765,(R Z5795 u127 127),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6742,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z3987 u78 78),Z7424,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩,⟨⟨(R u4 Z976 4),(R Z5166 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R u57 Z3002 57),(R Z6871 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4226 u112 112),(R Z7527 u46 46),(R Z4226 u112 112),(R Z4226 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4290,Z7588,(R u1 Z14 1)⟩,⟨Z1023,(R Z5213 u91 91),Z1023,Z1023⟩,⟨(R u120 Z2072 120),Z6150,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6933,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4600,Z7739,(R u1 Z176 1)⟩,⟨Z1310,(R Z5395 u126 126),Z1310,Z1310⟩,⟨(R Z2264 u42 42),Z6416,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3545,Z7083,Z3545,Z3545⟩⟩,⟨⟨(R Z466 u42 42),(R Z4785 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1566,(R Z5558 u127 127),Z1566,Z1566⟩,⟨Z2674,Z6610,Z2674,Z2674⟩,⟨Z3786,(R Z7234 u46 46),Z3786,Z3786⟩⟩,⟨⟨Z758,(R (R Z4896 u78 78) u126 126),Z758,Z758⟩,⟨(R u4 Z1834 4),(R Z5856 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2901 120),Z6791,(R u120 Z2901 120),(R u120 Z2901 120)⟩,⟨(R (R Z4045 u78 78) u127 127),Z7448,(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4359 u91 91) u124 124),(R Z7640 u47 47),(R u65 Z33 65)⟩,⟨Z1097,(R Z5251 u112 112),Z1097,Z1097⟩,⟨(R u106 Z2164 106),Z6200,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3331,(R Z6967 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z251,(R (R Z4671 u112 112) u127 127),(R Z7778 u46 46),Z251⟩,⟨Z1338,(R (R Z5429 u91 91) u126 126),Z1338,Z1338⟩,⟨(R u77 Z2336 77),Z6466,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3594,Z7123,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5654 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2729 53),(R Z6674 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3860,Z7267,Z3860,Z3860⟩⟩,⟨⟨Z859,(R (R Z5086 u86 86) u126 126),Z859,Z859⟩,⟨(R u53 Z1879 53),Z5990,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),(R Z6825 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4158 u86 86),Z7468,(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4395 u112 112),(R Z7669 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1174,(R (R Z5296 u112 112) u126 126),Z1174,Z1174⟩,⟨(R u106 Z2186 106),Z6308,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z339 4),(R Z4707 u127 127),(R (R Z7812 u46 46) u47 47),(R u4 Z339 4)⟩,⟨Z1418,(R (R Z5480 u91 91) u127 127),Z1418,Z1418⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6506,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3649,(R Z7148 u46 46),Z3649,Z3649⟩⟩,⟨⟨(R u68 Z592 68),(R Z4843 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1724,(R (R Z5730 u103 103) u126 126),Z1724,Z1724⟩,⟨(R u117 Z2749 117),Z6722,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3883,Z7402,Z3883,Z3883⟩⟩,⟨⟨Z938,(R (R Z5112 u86 86) u124 124),Z938,Z938⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6852 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4188 u86 86) u127 127),(R Z7508 u46 46),(R (R Z4188 u86 86) u127 127),(R (R Z4188 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4510 u127 127),(R Z7702 u47 47),(R u68 Z160 68)⟩,⟨(R u57 Z1239 57),(R Z5338 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨Z3456,(R Z7049 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4756 u78 78) u86 86),(R (R Z7849 u46 46) u47 47),(R u68 Z379 68)⟩,⟨Z1495,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1495,Z1495⟩,⟨Z2635,(R Z6554 u46 46),Z2635,Z2635⟩,⟨Z3735,Z7196,Z3735,Z3735⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4874 u78 78) u126 126),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1789,(R (R Z5814 u124 124) u126 126),Z1789,Z1789⟩,⟨(R u53 Z2818 53),Z6746,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z3994 u78 78),Z7429,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5177 u86 86) u112 112) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1998 u47 47),(R Z6092 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3012 57),Z6887,(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨Z4236,(R Z7542 u46 46),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4308 u126 126),(R Z7594 u47 47),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R (R Z5219 u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2097 57),Z6162,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3180 u64 64),Z6937,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4616 u126 126),(R Z7750 u46 46),(R u65 Z208 65)⟩,⟨Z1316,(R (R Z5400 u112 112) u124 124),Z1316,Z1316⟩,⟨(R u106 Z2270 106),Z6428,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3550,(R Z7091 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z487 u78 78),(R Z4791 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5566 u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2689 u56 56),Z6622,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3799,Z7243,Z3799,Z3799⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1848 68),(R (R Z5867 u124 124) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6800,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩,⟨(R Z4122 u86 86),Z7453,(R Z4122 u86 86),(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4364 u91 91) u126 126),Z7647,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z5263 u103 103),Z1129,Z1129⟩,⟨(R u106 Z2174 106),Z6214,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3352,Z6977,Z3352,Z3352⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4683 u124 124),(R Z7788 u47 47),(R (R Z279 u78 78) u86 86)⟩,⟨Z1346,(R (R Z5452 u91 91) u126 126),Z1346,Z1346⟩,⟨(R u79 Z2440 79),Z6474,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3608,Z7129,Z3608,Z3608⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5691 u112 112) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2736 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3866,(R Z7275 u47 47),Z3866,Z3866⟩⟩,⟨⟨Z887,(R (R Z5094 u86 86) u91 91),Z887,Z887⟩,⟨(R u117 Z1907 117),Z6002,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2934 121),Z6833,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4167 u86 86),Z7474,(R Z4167 u86 86),(R Z4167 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4412 u124 124),(R Z7678 u46 46),(R u4 Z143 4)⟩,⟨Z1179,(R Z5306 u127 127),Z1179,Z1179⟩,⟨Z2198,Z6316,Z2198,Z2198⟩,⟨Z3415,(R Z7024 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4723 u124 124) u126 126),(R Z7823 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1432 96),(R (R Z5488 u91 91) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2581,Z6514,Z2581,Z2581⟩,⟨Z3682,(R Z7160 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R u79 (R u77 Z639 77) 79),(R (R Z4850 u78 78) u103 103),(R u79 (R u77 Z639 77) 79),(R u79 (R u77 Z639 77) 79)⟩,⟨(R u106 Z1740 106),(R (R Z5740 u103 103) u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2753,(R Z6728 u47 47),Z2753,Z2753⟩,⟨Z3907,Z7411,Z3907,Z3907⟩⟩,⟨⟨Z956,(R (R Z5135 u86 86) u124 124),Z956,Z956⟩,⟨Z1965,Z6058,Z1965,Z1965⟩,⟨(R u57 Z2953 57),(R Z6859 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4194 u91 91),Z7513,(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4522 u103 103),Z7710,(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),(R Z5362 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6366,Z2233,Z2233⟩,⟨Z3471,Z7069,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,(R Z5529 u124 124),Z1507,Z1507⟩,⟨Z2648,Z6562,Z2648,Z2648⟩,⟨Z3741,(R Z7212 u47 47),Z3741,Z3741⟩⟩,⟨⟨(R u79 (R u77 Z735 77) 79),(R Z4878 u78 78),(R u79 (R u77 Z735 77) 79),(R u79 (R u77 Z735 77) 79)⟩,⟨(R Z1813 u103 103),(R (R Z5820 u112 112) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2822 53),Z6758,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4020 u78 78),Z7434,(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5185 u86 86) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2031,Z6114,Z2031,Z2031⟩,⟨(R u121 Z3039 121),Z6892,(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨(R Z4249 u127 127),(R Z7562 u46 46),(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4256 u91 91),(R Z7575 u47 47),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z5193 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2041,Z6130,Z2041,Z2041⟩,⟨(R Z3074 u64 64),Z6902,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4544 u103 103) u124 124),(R (R Z7727 u46 46) u47 47),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z5382,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6390 u47 47),Z2239,Z2239⟩,⟨Z3496,Z7074,Z3496,Z3496⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4769 u78 78) u91 91),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1518,(R Z5537 u103 103),Z1518,Z1518⟩,⟨Z2661,(R Z6586 u46 46),Z2661,Z2661⟩,⟨Z3761,Z7221,Z3761,Z3761⟩⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R (R Z4884 u78 78) u112 112),(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,⟨Z1818,(R (R Z5837 u126 126) u127 127),Z1818,Z1818⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6781,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩,⟨(R Z4032 u78 78),(R Z7440 u46 46),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4315 u91 91),(R Z7619 u46 46),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),Z5226,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6184,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3233 u64 64),(R Z6942 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4642 u126 126),(R (R Z7763 u46 46) u47 47),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1326,(R Z5411 u127 127),Z1326,Z1326⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6450,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3581,Z7108,Z3581,Z3581⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4797 u78 78) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5576 u127 127),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u120 Z2704 120),(R Z6644 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3823,Z7252,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5071 u86 86) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2918 57),Z6813,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z4130 u86 86) u91 91),Z7459,(R (R Z4130 u86 86) u91 91),(R (R Z4130 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4374,(R Z7657 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R Z5282 u124 124),Z1151,Z1151⟩,⟨(R u106 Z2179 106),Z6228,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3372,Z6992,Z3372,Z3372⟩⟩,⟨⟨Z304,(R Z4692 u127 127),Z7798,Z304⟩,⟨Z1364,(R (R Z5459 u91 91) u103 103),Z1364,Z1364⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6486,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3632,Z7135,Z3632,Z3632⟩⟩,⟨⟨(R u68 Z577 68),(R Z4818 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),(R (R Z5718 u103 103) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2741 117),Z6713,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3876,(R Z7284 u47 47),Z3876,Z3876⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5101 u86 86) u91 91) u127 127),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1937,(R Z6018 u47 47),Z1937,Z1937⟩,⟨(R u121 Z2939 121),Z6840,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z4178 u86 86) u124 124),(R (R Z7483 u46 46) u47 47),(R (R Z4178 u86 86) u124 124),(R (R Z4178 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4420 u127 127),Z7688,(R u4 Z150 4)⟩,⟨(R Z1205 u56 56),(R (R Z5320 u91 91) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2217,Z6332,Z2217,Z2217⟩,⟨Z3424,(R Z7032 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4728 u124 124) u127 127),Z7835,(R u68 Z361 68)⟩,⟨(R Z1471 u13 13),(R Z5494 u91 91),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩,⟨Z3696,Z7188,Z3696,Z3696⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z4856 u78 78) u103 103) u124 124),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u106 Z1752 106),(R Z5789 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2762 53),Z6737,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R (R Z3978 u78 78) u86 86),(R Z7419 u46 46),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5162 u86 86) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨Z2999,(R Z6865 u46 46),Z2999,Z2999⟩,⟨Z4208,Z7522,Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4271 u103 103),Z7583,(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z5207 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u56 56),Z6138,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6913 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4550 u103 103) u127 127),Z7735,(R u68 Z173 68)⟩,⟨Z1300,(R Z5389 u127 127),Z1300,Z1300⟩,⟨Z2248,Z6410,Z2248,Z2248⟩,⟨Z3505,(R Z7078 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z461,(R (R Z4782 u78 78) u126 126),Z461,Z461⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),Z5551,(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2668,Z6596,Z2668,Z2668⟩,⟨Z3778,Z7225,Z3778,Z3778⟩⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R (R Z4891 u78 78) u124 124),(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,⟨(R u4 Z1828 4),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2898 120),Z6787,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨(R (R Z4042 u78 78) u126 126),Z7445,(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4338 u91 91),Z7633,(R u65 Z30 65)⟩,⟨Z1088,(R Z5232 u124 124),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6194,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨Z248,(R (R Z4666 u112 112) u126 126),(R Z7772 u46 46),Z248⟩,⟨Z1335,(R (R Z5420 u91 91) u103 103),Z1335,Z1335⟩,⟨(R u77 Z2328 77),Z6460,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3586,(R Z7115 u47 47),Z3586,Z3586⟩⟩,⟨⟨Z546,(R (R (R Z4802 u78 78) u91 91) u103 103),Z546,Z546⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5584 u124 124) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2724 53),(R Z6662 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3854,Z7260,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R Z5076 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),Z5982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2926 57),Z6820,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4142 u86 86),(R Z7464 u46 46),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4380 u103 103),(R Z7664 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1167,(R Z5290 u126 126),Z1167,Z1167⟩,⟨(R u106 Z2183 106),Z6302,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3378,(R Z6998 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z330 u103 103),(R Z4704 u126 126),Z7803,(R Z330 u103 103)⟩,⟨Z1409,(R (R Z5474 u91 91) u112 112),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6500,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3644,Z7143,Z3644,Z3644⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4824 u78 78) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R (R Z5723 u103 103) u126 126),Z1706,Z1706⟩,⟨(R u117 Z2745 117),Z6719,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3880,Z7399,Z3880,Z3880⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5108 u86 86) u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1952,Z6036,Z1952,Z1952⟩,⟨(R u121 Z2943 121),(R Z6845 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4184 u86 86) u126 126),Z7501,(R (R Z4184 u86 86) u126 126),(R (R Z4184 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4491,(R Z7694 u47 47),(R u4 Z156 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5331,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2222,(R Z6340 u47 47),Z2222,Z2222⟩,⟨Z3430,Z7043,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4752 u78 78) u86 86),(R (R Z7843 u46 46) u47 47),(R u68 Z372 68)⟩,⟨(R u77 Z1479 77),(R (R Z5500 u91 91) u124 124),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2613,Z6542,Z2613,Z2613⟩,⟨Z3729,Z7192,Z3729,Z3729⟩⟩,⟨⟨Z669,(R (R Z4869 u78 78) u112 112),Z669,Z669⟩,⟨Z1782,(R (R Z5800 u112 112) u126 126),Z1782,Z1782⟩,⟨(R u117 Z2785 117),Z6743,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z3988 u78 78),Z7425,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5170 u86 86) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,(R Z6086 u46 46),Z1975,Z1975⟩,⟨(R u57 Z3003 57),(R Z6875 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R Z4228 u112 112),(R Z7528 u47 47),(R Z4228 u112 112),(R Z4228 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4292,Z7591,(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z5215 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6154 u46 46),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6934,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4604,(R Z7744 u46 46),(R u65 Z202 65)⟩,⟨Z1313,(R Z5396 u127 127),Z1313,Z1313⟩,⟨(R Z2266 u42 42),Z6418,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3546,Z7086,Z3546,Z3546⟩⟩,⟨⟨Z469,(R Z4787 u78 78),Z469,Z469⟩,⟨Z1568,(R Z5559 u112 112),Z1568,Z1568⟩,⟨Z2675,(R Z6614 u46 46),Z2675,Z2675⟩,⟨Z3787,(R Z7235 u47 47),Z3787,Z3787⟩⟩,⟨⟨Z771,(R (R Z4897 u78 78) u127 127),Z771,Z771⟩,⟨(R u4 Z1836 4),(R (R Z5860 u124 124) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6795,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7449 u46 46),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4360 u91 91) u124 124),Z7641,(R u65 Z34 65)⟩,⟨Z1098,(R Z5257 u127 127),Z1098,Z1098⟩,⟨(R u106 Z2166 106),Z6202,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3337,(R Z6968 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z254,(R (R Z4672 u112 112) u127 127),(R Z7783 u46 46),Z254⟩,⟨Z1339,(R (R Z5430 u91 91) u127 127),Z1339,Z1339⟩,⟨Z2342,Z6468,Z2342,Z2342⟩,⟨Z3595,(R Z7124 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4807 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5661 u103 103) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2731 53),(R Z6678 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3861,(R Z7268 u46 46),Z3861,Z3861⟩⟩,⟨⟨Z864,(R (R Z5087 u86 86) u127 127),Z864,Z864⟩,⟨(R u53 Z1885 53),Z5992,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2931 121),(R Z6826 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4160 u86 86),Z7469,(R Z4160 u86 86),(R Z4160 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4396 u112 112),(R Z7674 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1176,(R (R Z5297 u112 112) u127 127),Z1176,Z1176⟩,⟨(R u106 Z2187 106),Z6310,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3385,(R Z7013 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z340 4),(R Z4708 u127 127),Z7818,(R u4 Z340 4)⟩,⟨(R Z1419 u32 32),(R (R Z5481 u91 91) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6508,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3651,(R Z7149 u47 47),Z3651,Z3651⟩⟩,⟨⟨Z595,(R (R Z4846 u78 78) u124 124),Z595,Z595⟩,⟨(R Z1734 u42 42),(R (R (R Z5735 u103 103) u112 112) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2750 117),Z6725,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3884,Z7405,Z3884,Z3884⟩⟩,⟨⟨Z940,(R (R Z5113 u86 86) u126 126),Z940,Z940⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u57 Z2948 57),(R Z6853 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4190,(R Z7509 u47 47),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4512 u127 127),Z7706,(R u68 Z161 68)⟩,⟨(R u57 Z1242 57),(R Z5339 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z6354,Z2226,Z2226⟩,⟨Z3458,(R Z7050 u47 47),Z3458,Z3458⟩⟩,⟨⟨Z384,(R (R (R Z4757 u78 78) u86 86) u103 103),Z384,Z384⟩,⟨Z1500,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1500,Z1500⟩,⟨Z2637,(R Z6556 u46 46),Z2637,Z2637⟩,⟨Z3737,Z7197,Z3737,Z3737⟩⟩,⟨⟨(R u79 (R u77 Z732 77) 79),(R (R Z4875 u78 78) u127 127),(R u79 (R u77 Z732 77) 79),(R u79 (R u77 Z732 77) 79)⟩,⟨Z1790,(R (R Z5815 u124 124) u127 127),Z1790,Z1790⟩,⟨(R u53 Z2819 53),Z6749,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z3996 u78 78),(R Z7430 u46 46),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5180 u86 86) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1999 u47 47),Z6094,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z3013 57),Z6888,(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4244 u124 124),(R Z7554 u47 47),(R Z4244 u124 124),(R Z4244 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4309 u127 127),Z7599,(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R (R Z5220 u91 91) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2099 57),Z6174,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6938,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4622 u112 112),(R Z7755 u46 46),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1317,(R (R Z5401 u112 112) u126 126),Z1317,Z1317⟩,⟨(R u106 Z2272 106),Z6430,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3566,Z7095,Z3566,Z3566⟩⟩,⟨⟨Z493,(R (R Z4792 u78 78) u112 112),Z493,Z493⟩,⟨(R u96 Z1581 96),(R (R Z5569 u112 112) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2692 u56 56),Z6630,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3801,(R Z7244 u46 46),Z3801,Z3801⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5058 u86 86) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),(R (R Z5868 u126 126) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2908 120),(R Z6802 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4124 u86 86),Z7454,(R Z4124 u86 86),(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4365 u91 91) u127 127),(R Z7648 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R (R Z5265 u103 103) u124 124),Z1134,Z1134⟩,⟨(R u106 Z2175 106),(R Z6218 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3353,(R Z6978 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4686 u126 126),(R (R Z7791 u46 46) u47 47),(R (R Z280 u78 78) u86 86)⟩,⟨Z1347,(R (R Z5453 u91 91) u127 127),Z1347,Z1347⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6478 u46 46),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3609,Z7131,Z3609,Z3609⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5692 u112 112) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2737 117),(R (R Z6692 u46 46) u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3868,Z7278,Z3868,Z3868⟩⟩,⟨⟨Z888,(R (R (R Z5095 u86 86) u91 91) u112 112),Z888,Z888⟩,⟨(R u117 Z1914 117),Z6006,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2935 121),Z6834,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4169 u86 86),(R Z7475 u46 46),(R Z4169 u86 86),(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4414 u126 126),(R Z7679 u47 47),(R u4 Z144 4)⟩,⟨Z1180,(R (R Z5310 u124 124) u126 126),Z1180,Z1180⟩,⟨(R Z2210 u47 47),Z6318,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4724 u124 124) u126 126),(R Z7824 u47 47),(R u4 Z347 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5489 u91 91) u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2582,(R Z6518 u46 46),Z2582,Z2582⟩,⟨Z3684,Z7161,Z3684,Z3684⟩⟩,⟨⟨(R u79 (R u77 Z640 77) 79),(R (R Z4851 u78 78) u103 103),(R u79 (R u77 Z640 77) 79),(R u79 (R u77 Z640 77) 79)⟩,⟨(R u106 Z1743 106),(R (R Z5744 u103 103) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2758 53),Z6731,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R Z3931 u103 103),Z7412,(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5136 u86 86) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,Z6060,Z1966,Z1966⟩,⟨(R u57 Z2955 57),(R Z6860 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4195 u91 91),Z7516,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4526 u103 103) u112 112),(R Z7719 u46 46),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),(R Z5364 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6370,Z2235,Z2235⟩,⟨Z3472,Z7070,Z3472,Z3472⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4763 u78 78) u86 86),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1508,(R Z5530 u126 126),Z1508,Z1508⟩,⟨Z2649,Z6570,Z2649,Z2649⟩,⟨Z3756,Z7216,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4880 u78 78) u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1814 u103 103),(R (R Z5821 u112 112) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6759,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R Z4025 u78 78),Z7435,(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5186 u86 86) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6895,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨(R Z4250 u127 127),Z7567,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4266,Z7576,(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5194,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2045,Z6132,Z2045,Z2045⟩,⟨(R Z3075 u64 64),Z6904,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4545 u103 103) u126 126),(R Z7728 u46 46),(R u68 Z170 68)⟩,⟨(R Z1282 u91 91),(R Z5383 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨Z3498,Z7075,Z3498,Z3498⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4773 u78 78) u103 103),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1519,(R (R Z5539 u103 103) u124 124),Z1519,Z1519⟩,⟨Z2662,(R Z6588 u46 46),Z2662,Z2662⟩,⟨Z3762,Z7222,Z3762,Z3762⟩⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,⟨(R u4 Z1822 4),(R (R Z5842 u112 112) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6782,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩,⟨(R (R Z4038 u78 78) u124 124),(R Z7441 u47 47),(R (R Z4038 u78 78) u124 124),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4322 u91 91),(R Z7623 u46 46),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),Z5227,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6186,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6943 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z228,(R Z4644 u126 126),(R Z7764 u46 46),Z228⟩,⟨Z1328,(R (R Z5415 u124 124) u126 126),Z1328,Z1328⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6452,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3582,Z7109,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4798 u78 78) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1637 96),(R Z5578 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u120 Z2705 120),Z6646,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3830,(R Z7253 u46 46),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5072 u86 86) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),(R Z6814 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z4132 u86 86) u91 91),Z7461,(R (R Z4132 u86 86) u91 91),(R (R Z4132 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4376,Z7661,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,(R Z5284 u127 127),Z1158,Z1158⟩,⟨(R u106 Z2180 106),Z6294,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩,⟨⟨(R Z306 u15 15),(R Z4697 u124 124),(R Z7799 u46 46),(R Z306 u15 15)⟩,⟨Z1394,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1394,Z1394⟩,⟨(R (R Z2480 u46 46) u64 64),Z6494,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,Z7139,Z3633,Z3633⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4819 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),(R Z5719 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3877,(R (R Z7287 u46 46) u47 47),Z3877,Z3877⟩⟩,⟨⟨(R Z913 u86 86),(R Z5103 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1945 u46 46),(R Z6020 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2940 121),Z6842,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4180 u86 86) u124 124),(R Z7484 u46 46),(R (R Z4180 u86 86) u124 124),(R (R Z4180 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4470 u103 103),Z7691,(R u4 Z152 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5325 u91 91) u126 126),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2219,(R Z6334 u46 46),Z2219,Z2219⟩,⟨Z3425,(R Z7034 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4730 u126 126) u127 127),(R (R Z7837 u46 46) u47 47),(R u68 Z366 68)⟩,⟨(R Z1472 u13 13),(R (R Z5496 u91 91) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2609,Z6534,Z2609,Z2609⟩,⟨Z3719,Z7189,Z3719,Z3719⟩⟩,⟨⟨Z663,(R (R (R Z4857 u78 78) u103 103) u126 126),Z663,Z663⟩,⟨(R u106 Z1755 106),(R Z5793 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2763 53),Z6739,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3982 u78 78),Z7421,(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩,⟨⟨Z970,(R (R Z5164 u86 86) u127 127),Z970,Z970⟩,⟨Z1972,Z6074,Z1972,Z1972⟩,⟨(R u57 Z3000 57),Z6869,(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4212 u103 103),Z7524,(R Z4212 u103 103),(R Z4212 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4282,(R Z7584 u46 46),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z5210 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u56 56),Z6142,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6914 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4551 u103 103) u127 127),(R Z7737 u46 46),(R u68 Z174 68)⟩,⟨Z1302,Z5391,Z1302,Z1302⟩,⟨Z2259,Z6412,Z2259,Z2259⟩,⟨Z3531,(R Z7079 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4783 u78 78) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1553,(R Z5556 u124 124),Z1553,Z1553⟩,⟨Z2669,Z6602,Z2669,Z2669⟩,⟨Z3780,Z7228,Z3780,Z3780⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4892 u78 78) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1831 4),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z6789 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R (R Z4043 u78 78) u126 126),Z7446,(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4344 u91 91) u112 112),Z7637,(R u65 Z31 65)⟩,⟨Z1090,(R Z5233 u126 126),Z1090,Z1090⟩,⟨(R u121 Z2126 121),Z6196,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6964,Z3321,Z3321⟩⟩,⟨⟨Z249,(R (R Z4668 u112 112) u126 126),(R Z7773 u47 47),Z249⟩,⟨Z1336,(R (R Z5424 u91 91) u112 112),Z1336,Z1336⟩,⟨(R u77 Z2330 77),Z6462,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3589,Z7118,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4804 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5585 u124 124) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2725 53),(R Z6664 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3858,(R Z7261 u46 46),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z851 65),(R Z5080 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u57 Z2928 57),Z6823,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4143 u86 86),(R Z7465 u47 47),(R Z4143 u86 86),(R Z4143 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4390,Z7667,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1169,(R Z5291 u127 127),Z1169,Z1169⟩,⟨(R u106 Z2184 106),Z6304,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3380,(R Z7005 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z334,(R Z4705 u127 127),Z7806,Z334⟩,⟨Z1410,(R (R Z5478 u91 91) u124 124),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6502,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3645,Z7146,Z3645,Z3645⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4825 u78 78) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,(R (R Z5724 u103 103) u127 127),Z1712,Z1712⟩,⟨(R u117 Z2747 117),Z6720,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3881,Z7400,Z3881,Z3881⟩⟩,⟨⟨Z917,(R Z5109 u86 86),Z917,Z917⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨(R u121 Z2944 121),Z6846,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4186 u86 86) u127 127),Z7502,(R (R Z4186 u86 86) u127 127),(R (R Z4186 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4502 u124 124),Z7699,(R u4 Z157 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5333 u112 112),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2223,Z6342,Z2223,Z2223⟩,⟨Z3451,Z7047,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z7844 u46 46),(R u68 Z373 68)⟩,⟨(R u77 Z1481 77),(R (R Z5502 u91 91) u127 127),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2623,Z6546,Z2623,Z2623⟩,⟨Z3732,Z7193,Z3732,Z3732⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4871 u78 78),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1787,(R (R Z5801 u112 112) u127 127),Z1787,Z1787⟩,⟨Z2806,(R Z6744 u46 46),Z2806,Z2806⟩,⟨(R (R Z3989 u78 78) u91 91),Z7426,(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5175 u86 86) u112 112) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R Z6088 u46 46),Z1976,Z1976⟩,⟨(R u57 Z3010 57),(R (R Z6878 u46 46) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨Z4230,(R Z7535 u46 46),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4302 u124 124),Z7592,(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5216 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,(R Z6158 u47 47),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6935,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4612 u124 124),(R Z7745 u47 47),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1314,(R Z5397 u112 112),Z1314,Z1314⟩,⟨Z2267,Z6422,Z2267,Z2267⟩,⟨Z3547,Z7087,Z3547,Z3547⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4788 u78 78) u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1571,(R Z5564 u126 126),Z1571,Z1571⟩,⟨Z2680,(R Z6618 u47 47),Z2680,Z2680⟩,⟨Z3789,Z7238,Z3789,Z3789⟩⟩,⟨⟨Z773,(R (R (R Z4901 u78 78) u124 124) u126 126),Z773,Z773⟩,⟨(R u4 Z1837 4),(R (R Z5861 u124 124) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6797,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R (R Z4047 u78 78) u127 127),(R Z7450 u47 47),(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4361 u91 91) u126 126),Z7643,Z35⟩,⟨Z1101,(R Z5259 u103 103),Z1101,Z1101⟩,⟨(R u106 Z2171 106),Z6206,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3341,Z6972,Z3341,Z3341⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4676,(R Z7784 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1340,(R (R Z5447 u91 91) u112 112),Z1340,Z1340⟩,⟨(R u106 Z2379 106),Z6470,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3596,(R Z7125 u47 47),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4808 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5673 u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2732 53),(R Z6680 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3862,(R Z7269 u47 47),Z3862,Z3862⟩⟩,⟨⟨Z882,(R (R Z5088 u86 86) u91 91),Z882,Z882⟩,⟨(R u117 Z1903 117),Z5994,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2932 121),Z6829,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4162 u86 86) u112 112),(R Z7471 u47 47),(R (R Z4162 u86 86) u112 112),(R (R Z4162 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R Z7675 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1177,(R Z5300 u124 124),Z1177,Z1177⟩,⟨(R u106 Z2188 106),Z6312,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3412,(R Z7018 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4721 u124 124) u126 126),(R Z7819 u46 46),(R u4 Z341 4)⟩,⟨(R Z1420 u32 32),(R (R Z5486 u91 91) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2560,Z6510,Z2560,Z2560⟩,⟨Z3675,Z7153,Z3675,Z3675⟩⟩,⟨⟨(R u79 (R u77 Z637 77) 79),(R (R Z4847 u78 78) u126 126),(R u79 (R u77 Z637 77) 79),(R u79 (R u77 Z637 77) 79)⟩,⟨Z1735,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1735,Z1735⟩,⟨(R u117 Z2751 117),Z6726,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3885,Z7406,Z3885,Z3885⟩⟩,⟨⟨Z941,(R (R Z5114 u86 86) u127 127),Z941,Z941⟩,⟨Z1961,Z6054,Z1961,Z1961⟩,⟨(R u57 Z2950 57),Z6854,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z4192,Z7510,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4518 u103 103),Z7707,(R u68 Z162 68)⟩,⟨(R u57 Z1244 57),(R Z5352 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z6358,Z2230,Z2230⟩,⟨Z3469,Z7051,Z3469,Z3469⟩⟩,⟨⟨Z387,(R (R Z4759 u78 78) u86 86),Z387,Z387⟩,⟨Z1505,(R Z5521 u103 103),Z1505,Z1505⟩,⟨Z2639,(R Z6558 u47 47),Z2639,Z2639⟩,⟨Z3738,(R Z7198 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u79 (R u77 Z733 77) 79),(R (R Z4876 u78 78) u112 112),(R u79 (R u77 Z733 77) 79),(R u79 (R u77 Z733 77) 79)⟩,⟨Z1799,(R (R Z5816 u126 126) u127 127),Z1799,Z1799⟩,⟨(R u53 Z2820 53),Z6752,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R (R Z4008 u78 78) u103 103),(R Z7431 u47 47),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5181 u86 86) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),Z6102,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3014 57),Z6889,(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R Z4246 u126 126),(R Z7557 u46 46),(R Z4246 u126 126),(R Z4246 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4310 u127 127),(R Z7601 u46 46),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5221 u91 91) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z6176,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6939,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4626,(R Z7756 u47 47),(R u65 Z213 65)⟩,⟨Z1319,(R (R Z5402 u112 112) u127 127),Z1319,Z1319⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6434 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3568,Z7096,Z3568,Z3568⟩⟩,⟨⟨(R Z514 u15 15),(R Z4793 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5570 u112 112) u126 126),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u120 Z2693 120),Z6634,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3803,(R Z7245 u47 47),Z3803,Z3803⟩⟩,⟨⟨(R Z784 u32 32),(R Z5059 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2914 57),(R Z6803 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4126 u86 86),Z7455,(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4366 u91 91) u127 127),(R Z7649 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R Z5266 u103 103) u126 126),Z1135,Z1135⟩,⟨(R u106 Z2176 106),(R Z6222 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3355,(R Z6979 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z281,(R Z4689 u127 127),(R Z7792 u46 46),Z281⟩,⟨Z1349,(R (R Z5455 u91 91) u103 103),Z1349,Z1349⟩,⟨Z2472,(R Z6480 u46 46),Z2472,Z2472⟩,⟨Z3611,Z7132,Z3611,Z3611⟩⟩,⟨⟨(R u4 Z564 4),(R Z4814 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5705 u124 124) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2738 117),(R Z6694 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3873,(R Z7279 u46 46),Z3873,Z3873⟩⟩,⟨⟨Z892,(R (R Z5096 u86 86) u91 91),Z892,Z892⟩,⟨(R u117 Z1917 117),Z6010,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2936 121),(R Z6835 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4170 u86 86),(R Z7476 u47 47),(R Z4170 u86 86),(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4416 u126 126),(R (R Z7682 u46 46) u47 47),(R u4 Z145 4)⟩,⟨Z1181,(R (R Z5311 u124 124) u127 127),Z1181,Z1181⟩,⟨(R Z2212 u47 47),Z6322,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3418,(R Z7027 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4725 u124 124) u127 127),Z7825,(R u4 Z351 4)⟩,⟨Z1447,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1447,Z1447⟩,⟨Z2585,(R Z6520 u46 46),Z2585,Z2585⟩,⟨Z3690,(R Z7163 u46 46),Z3690,Z3690⟩⟩,⟨⟨(R u79 (R u77 Z641 77) 79),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u79 (R u77 Z641 77) 79),(R u79 (R u77 Z641 77) 79)⟩,⟨Z1744,(R (R (R Z5750 u103 103) u124 124) u126 126),Z1744,Z1744⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3950,Z7413,Z3950,Z3950⟩⟩,⟨⟨Z966,(R (R Z5139 u86 86) u103 103),Z966,Z966⟩,⟨Z1968,Z6062,Z1968,Z1968⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6861,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R Z4196 u91 91),(R Z7518 u46 46),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4530 u103 103),(R Z7720 u47 47),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),(R (R Z5370 u103 103) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨Z3489,Z7071,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4765 u78 78) u86 86) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1509,(R Z5531 u127 127),Z1509,Z1509⟩,⟨Z2658,Z6574,Z2658,Z2658⟩,⟨Z3758,Z7217,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4881 u78 78) u126 126),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1815,(R (R Z5822 u112 112) u127 127),Z1815,Z1815⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6760 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R Z4027 u78 78),Z7436,(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5190 u86 86) u124 124) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2034,Z6120,Z2034,Z2034⟩,⟨Z3067,Z6896,Z3067,Z3067⟩,⟨(R Z4251 u127 127),Z7568,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27460 ok27460)
