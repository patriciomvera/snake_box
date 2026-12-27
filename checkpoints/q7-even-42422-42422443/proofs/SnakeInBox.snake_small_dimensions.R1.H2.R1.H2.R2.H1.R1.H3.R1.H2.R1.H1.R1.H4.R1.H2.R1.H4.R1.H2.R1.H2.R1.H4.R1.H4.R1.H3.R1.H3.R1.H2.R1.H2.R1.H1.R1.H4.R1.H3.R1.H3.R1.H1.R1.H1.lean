import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s29250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 140753059430504) (lf 90117)) (node (lf 8412526037914533249156) (lf 1080981565829988396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1022438072430329888) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 8560117995003019984918) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 98965106622469) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 8265069186607118663734) (lf 12819193999) (lf 12819193999)) (node (lf 12618104419557713788950) (lf 1044959920871243838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 8117396142730743578656) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546404981246148614) (lf 1035927978913873974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9298239990318203011150) (lf 1499191) (lf 1499191)) (node (lf 15101321423) (lf 140752387670028) (lf 15101321423) (lf 15101321423)) (node (lf 139104127525053) (lf 8560118003799113007142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832279693) (lf 1035945571099918422) (lf 14832279693) (lf 14832279693)) (node (lf 1564859) (lf 124803965648908) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266394278) (lf 846764700808249364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 8117459206319666413624) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 6863008549512073887796) (lf 2751782949) (lf 2751782949)) (node (lf 13624713357) (lf 1044959919126413348) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 1153049058022850582) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 360455) (lf 13892722831) (lf 13892722831)) (node (lf 16174686377) (lf 9371972910223507357750) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 127558583386192) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023607) (lf 882793493264105504) (lf 2023607) (lf 2023607))) (node (node (lf 3825475609) (lf 1080966174210916410) (lf 3825475609) (lf 3825475609)) (node (lf 105015642742935) (lf 131956428636256) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323032608) (lf 1153006176531857422) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9445881521099733975230) (lf 855787295105073200) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966595727) (lf 1035953267547095140) (lf 14966595727) (lf 14966595727)) (node (lf 4765294659) (lf 140754333843470) (lf 4765294659) (lf 4765294659)) (node (lf 16175145189) (lf 7010591491709087449108) (lf 16175145189) (lf 16175145189)) (node (lf 3375405) (lf 140750777450566) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 117659824472116) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551566) (lf 138001327194160) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1153054011731837104) (lf 8117423161029972967450) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715087) (lf 819754097153851444) (lf 10805715087) (lf 10805715087)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 14564384921) (lf 1152999579327774732) (lf 14564384921) (lf 14564384921)) (node (lf 16443580633) (lf 1153042461624074272) (lf 16443580633) (lf 16443580633))) (node (node (lf 50031738707979) (lf 14362386518) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416639157) (lf 9371972927815693402198) (lf 12416639157) (lf 12416639157)) (node (lf 1892579) (lf 8117396132835138928654) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 8560172052492199690288) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619536014) (lf 1144052852877934716) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 56630687948871) (lf 1022407285433204758) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 999907978860085268) (lf 811051) (lf 811051)) (node (lf 3359035) (lf 140750239694910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 11068262641749675245580) (lf 9298185932829023305780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502259728) (lf 1022435875017654328) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 6494001599448057430048) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1026919680147488820) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 117661569302606) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956382669815962) (lf 7969786150348663422988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 1153022670682914852) (lf 1007707) (lf 1007707))) (node (node (lf 10805797005) (lf 15436128358) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150619963546) (lf 9298194966416557129828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 999920073085517838) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 8560280138883256778800) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1135009369000722476) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 999887088273063958) (lf 1663147) (lf 1663147)) (node (lf 3293509) (lf 999920076843614278) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1135026961187029036) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107521091) (lf 140754333990944) (lf 6107521091) (lf 6107521091)) (node (lf 7449927759) (lf 7969849206241004863510) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 139646903238663) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 123157516910646) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 119311441748119) (lf 1022438074846249028) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 855787294031331360) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1144014369366392839) (lf 14429642899) (lf 14429642899)) (node (lf 31339772698647) (lf 126458199326806) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587355) (lf 6789068429939049660430) (lf 17114587355) (lf 17114587355)) (node (lf 9335178535360133824700) (lf 1153025969352065062) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990879889287708812) (lf 1008926172358901850) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325175) (lf 140754333827084) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 999887088138846228) (lf 1908841) (lf 1908841)) (node (lf 3178785) (lf 1044936275599687736) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 9371765743541136310324) (lf 3288670245) (lf 3288670245)) (node (lf 15906414733) (lf 1022418281623388198) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510795824) (lf 999887088541499418) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 123151745122309) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 9372026953419035902006) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 124809469689944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7969885240535582031904) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 13825515598) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925142) (lf 138553766936676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179297) (lf 8560009904213916385294) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249067249) (lf 972880885416919088) (lf 17249067249) (lf 17249067249))) (node (node (lf 14966546583) (lf 1135032458745249799) (lf 14966546583) (lf 14966546583)) (node (lf 13624729795) (lf 1022408384810631188) (lf 13624729795) (lf 13624729795)) (node (lf 16175145161) (lf 8560117993903508357140) (lf 16175145161) (lf 16175145161)) (node (lf 3522861) (lf 140751985410136) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998051014) (lf 124806381568048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 958563) (lf 990876586591518746) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 927840488345157684) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 8043744288718243676218) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 666609716033650700) (lf 1794139) (lf 1794139)) (node (lf 17248886969) (lf 6789149506826970382372) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269899) (lf 14630821978) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 9372081014206750490710) (lf 12416622745) (lf 12416622745)) (node (lf 64328477483045) (lf 140750105985038) (lf 64328477483045) (lf 64328477483045)) (node (lf 3211529) (lf 999907980739133488) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 12080021548) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 124807187447830) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941731) (lf 1153040261795479572) (lf 1941731) (lf 1941731)) (node (lf 3506491) (lf 1153042463637340222) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786243596) (lf 9371981916323250487348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 140754334187576) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 6789194540624220913696) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1080962875676033076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 131955220676686) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305051) (lf 855787292689154060) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 855774094523088932) (lf 2056411) (lf 2056411))) (node (node (lf 12684845205) (lf 16107233392) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 9372081021903331885156) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 1153049057485979662) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 855787295641944120) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 1008919572671741996) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 140752723329050) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 7305658333195195957270) (lf 8389533805) (lf 8389533805)) (node (lf 3227975) (lf 122060286918736) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 1080989262411497516) (lf 11342766243) (lf 11342766243)) (node (lf 1794251) (lf 124807187562532) (lf 1794251) (lf 1794251)) (node (lf 16175194319) (lf 999907978994302998) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155211) (lf 100064484048940) (lf 1155211) (lf 1155211)) (node (lf 1071961176731336846) (lf 139650191573046) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 135804250415303) (lf 1022438074980466758) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1044938478381236256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 12483338298) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 123159932829786) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9371954918371161194702) (lf 1153002877996924942) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1720444884832141374) (lf 1153042462026727462) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 990895282853150860) (lf 1026943867054456839) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228325409) (lf 1022413881966198798) (lf 4228325409) (lf 4228325409)) (node (lf 62129454243881) (lf 7231862348601457147924) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326241) (lf 1044957171689521208) (lf 3326241) (lf 3326241)))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 8412553066105004310580) (lf 7046832169) (lf 7046832169)) (node (lf 129755929673868) (lf 1022425978204897318) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192074417) (lf 846773497304055834) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957263) (lf 126452763508780) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 8265069188806141919290) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 140754334482524) (lf 1777753) (lf 1777753)) (node (lf 17249001689) (lf 972865486348484640) (lf 17249001689) (lf 17249001689))) (node (node (lf 12416393365) (lf 1008919575289135182) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 141302345441441) (lf 7305658328797149446158) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050849) (lf 140750106263600) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819030159) (lf 1144039658738401380) (lf 12819030159) (lf 12819030159)) (node (lf 1613893) (lf 1022425976996937748) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 140750106034196) (lf 893027) (lf 893027)) (node (lf 3473717) (lf 882809985938522174) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 3020251147) (lf 8412679166894570913844) (lf 3020251147) (lf 3020251147)) (node (lf 1071978770998018190) (lf 140752723509296) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 974931) (lf 1153040262198132762) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530148) (lf 8855419042361449857082) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388745191309338) (lf 6493974566855176880140) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153056760913526968) (lf 846773497975144484) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12550627467) (lf 15033475168) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 9371972930014716657754) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280612) (lf 891790796914212878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 990888681219424304) (lf 3326217) (lf 3326217))) (node (node (lf 1843361) (lf 1144013269854748716) (lf 1843361) (lf 1843361)) (node (lf 127008023044291) (lf 1022435872735952918) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 1153006177068728342) (lf 1958115) (lf 1958115)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 12819243175) (lf 7600896327959819272246) (lf 12819243175) (lf 12819243175)) (node (lf 14430134467) (lf 15235252304) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7305703374689027883040) (lf 2056403) (lf 2056403))) (node (node (lf 10182836929063844724740) (lf 12214255621) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 9298122896727891165262) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 855760900383555596) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 140752387866660) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832607387) (lf 16912539772) (lf 14832607387) (lf 14832607387)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 675621313334919188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 140750106329144) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 14362001452) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 1022413883174158368) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 7010555464011580047382) (lf 8389500973) (lf 8389500973)) (node (lf 3457359) (lf 140752253059152) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1144040757645852716) (lf 15503515811) (lf 15503515811)) (node (lf 13893197963) (lf 1022425978070679588) (lf 13893197963) (lf 13893197963)) (node (lf 1958119) (lf 122055857668118) (lf 1958119) (lf 1958119))) (node (node (lf 9961593089371192508422) (lf 102263641554988) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703085) (lf 9298140897932261146678) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631447) (lf 140754334302278) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 855771895499833376) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 1008908577555300357) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 138553095848026) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555735073) (lf 999881590177972238) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887647) (lf 8117396151526836600880) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805764239) (lf 1144037459110920197) (lf 10805764239) (lf 10805764239)) (node (lf 175926021652512) (lf 1022435872199081998) (lf 175926021652512) (lf 175926021652512)) (node (lf 13282160193960214593576) (lf 792714903646765076) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309861) (lf 140750240579646) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 7896134304032744914996) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 140752723427366) (lf 1695823) (lf 1695823)) (node (lf 141303419314353) (lf 828746999200677914) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288604689) (lf 138546786959365) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 140753059471464) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577667257) (lf 140748226428960) (lf 16577667257) (lf 16577667257))) (node (node (lf 14564139161) (lf 1080977169327194190) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 8486511197877514797142) (lf 3825639465) (lf 3825639465)) (node (lf 1153045214430691488) (lf 792711605111881742) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195139) (lf 8560145030894435418160) (lf 3195139) (lf 3195139))) (node (node (lf 855771900466610318) (lf 1144040758250029158) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15369543875) (lf 1044959918052671508) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 8560145015501272629268) (lf 909411) (lf 909411)) (node (lf 3178809) (lf 999907981678657598) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 1400971) (lf 8486484157588052852788) (lf 1400971) (lf 1400971)) (node (lf 53331750412305) (lf 1022421581366280248) (lf 53331750412305) (lf 53331750412305)) (node (lf 679987) (lf 1153049058291286042) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1008905281637974068) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 8855464078357723643962) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956933029675210) (lf 1153009474932572172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153055660596461752) (lf 846777896021721124) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550627467) (lf 15301910628) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559987) (lf 9371981940512506298464) (lf 105016045559987) (lf 105016045559987)) (node (lf 134705812644037) (lf 122055320797198) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 8117540266714912718896) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 927843783054671916) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1022405086678351898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 7010483406417541988374) (lf 1859787) (lf 1859787)) (node (lf 3178821) (lf 999920076709396548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 16040583345) (lf 8855274924974350483510) (lf 16040583345) (lf 16040583345)) (node (lf 981902380672499858) (lf 17181728956) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 981884783385329718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9298185947122674466894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321435) (lf 122055186579468) (lf 15101321435) (lf 15101321435)) (node (lf 14020088513050675347548) (lf 1153018272770555942) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684894349) (lf 17046757502) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705591) (lf 1022413881831981068) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 6789095454835348815892) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 8560145035292481929272) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436579) (lf 15435874348) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 1022424878290599968) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 1153018271696814102) (lf 16980484325) (lf 16980484325)) (node (lf 3244369) (lf 140752388292696) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (node (lf 1026919682161262724) (lf 1135024762163740716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214723) (lf 124809469231136) (lf 5302214723) (lf 5302214723)) (node (lf 8523751535) (lf 855787293360242710) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403045515) (lf 100064618266629) (lf 10403045515) (lf 10403045515)) (node (lf 12819161231) (lf 9298086854736732602422) (lf 12819161231) (lf 12819161231)) (node (lf 12618104419007622332438) (lf 140754334236734) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072821) (lf 999900283083882528) (lf 2072821) (lf 2072821))) (node (node (lf 12282175639) (lf 1080963975187660854) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796951) (lf 9372081009808703979598) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114603743) (lf 1153049057351761932) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 855787294433984550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832607381) (lf 1080981567373705302) (lf 14832607381) (lf 14832607381)) (node (lf 17114325179) (lf 1022435872064864268) (lf 17114325179) (lf 17114325179)) (node (lf 8781695141208057757862) (lf 7010483405318030360596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195163) (lf 999907981276004408) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 100067638165556) (lf 3288670247) (lf 3288670247)) (node (lf 14832722061) (lf 140752723410980) (lf 14832722061) (lf 14832722061)) (node (lf 62129454063665) (lf 6493974574551758274586) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171595) (lf 1105964) (lf 1171595) (lf 1171595)) (node (lf 16174686353) (lf 9298194941127789690934) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 17181728848) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 999906880153747488) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 1135009369739460666) (lf 5972959257) (lf 5972959257)) (node (lf 135801968320663) (lf 138553498501216) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025212121) (lf 6493974567954688507918) (lf 123710025212121) (lf 123710025212121)) (node (lf 9445881521099197104318) (lf 882808892869345328) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966841505) (lf 1035953265466703879) (lf 14966841505) (lf 14966841505)) (node (lf 13356277955) (lf 1022401787740766228) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388489) (lf 7231952420594004721684) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391789) (lf 14899707984) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 119858847760436) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 1022421580829409328) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731804336) (lf 999903581216161818) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11879456911) (lf 819754097288069172) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 5903624713299868942348) (lf 15101272265) (lf 15101272265)) (node (lf 16443580601) (lf 1044957170078908448) (lf 16443580601) (lf 16443580601))) (node (node (lf 1270046982567772170) (lf 14362001415) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416639145) (lf 9298194958719975735382) (lf 12416639145) (lf 12416639145)) (node (lf 1859779) (lf 1153022669206519822) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 1153029268558086192) (lf 3547567) (lf 3547567))) (node (node (lf 999903581216882830) (lf 819754091852234796) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98530627489893313900199942) (lf 1022408384944848918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 122055723450388) (lf 614443) (lf 614443)) (node (lf 3391803) (lf 8117540274411494113342) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292772) (lf 9371972909123995729972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396716465226540187664) (lf 1022438074040942648) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007251) (lf 6789149504627947126816) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 1035926879268028468) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 119860592590926) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 1153018271025725452) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 103365099520036) (lf 1007675) (lf 1007675))) (node (node (lf 12684894363) (lf 15436144742) (lf 12684894363) (lf 12684894363)) (node (lf 9224218816401005428890) (lf 9371981942711529554020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 1153042460416114702) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 1153042462697816112) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 1144016568389681196) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 124804905173018) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 8560009908611962896406) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342661) (lf 1153042464174211142) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 10846928731713944436742) (lf 1035951066443415596) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107521035) (lf 1022408385884373028) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 1153025968278323222) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887652990688889487364) (lf 98959536521221) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731369638) (lf 125356540198966) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122610110881991) (lf 1044959921273897028) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 103364831084576) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 1144014369970962486) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038159) (lf 666610815545278478) (lf 14967038159) (lf 14967038159)) (node (lf 2089087) (lf 999907980068044838) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853200020) (lf 1035947770123173978) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114325175) (lf 1022398488803180558) (lf 17114325175) (lf 17114325175)) (node (lf 62129454243941) (lf 8560009907512451268628) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211553) (lf 140749837041720) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 7600896326860307644468) (lf 3825541157) (lf 3825541157)) (node (lf 15906611341) (lf 124807187578918) (lf 15906611341) (lf 15906611341)) (node (lf 13577312605488242360368) (lf 8560009910810986151962) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1140973581) (lf 123154362794028) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9372080996614564446262) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1044959922616074328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 999907979665391648) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 13825531982) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 139653278580836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490593) (lf 1153009475066789902) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249067233) (lf 990895283926433840) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819062927) (lf 1144039658134208517) (lf 12819062927) (lf 12819062927)) (node (lf 14161600707) (lf 124807187431444) (lf 14161600707) (lf 14161600707)) (node (lf 16175145129) (lf 103364025778196) (lf 16175145129) (lf 16175145129)) (node (lf 3244337) (lf 140752253845596) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1022435874480783408) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 958547) (lf 122056126103578) (lf 958547) (lf 958547))) (node (node (lf 792721505079378060) (lf 12080021509) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1482805) (lf 8412679170193105797178) (lf 1482805) (lf 1482805)) (node (lf 51133398212635) (lf 1153002877862707212) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248755897) (lf 747687703466000420) (lf 17248755897) (lf 17248755897))) (node (node (lf 1532059) (lf 14630469639) (lf 1532059) (lf 1532059)) (node (lf 833265998702641304) (lf 9298167939321234718810) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 57731139018789) (lf 1153025967741452302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 8560181059691454447664) (lf 3227913) (lf 3227913))) (node (node (lf 1297089471455625232) (lf 1035926877187244076) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127007486189767) (lf 138001326981142) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056429) (lf 999920073488171028) (lf 2056429) (lf 2056429)) (node (lf 3522875) (lf 140752388079678) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 11879669927) (lf 9298239976024551850036) (lf 11879669927) (lf 11879669927)) (node (lf 6107619411) (lf 124807321976894) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 846773497706709024) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1144013270325116980) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 138552290541646) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 103363488907276) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 8117423166527531106340) (lf 2056379) (lf 2056379))) (node (node (lf 14832328853) (lf 16912449541) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 9298240003512342544486) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 5682272796012252938260) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 103366441697336) (lf 3178773) (lf 3178773))) (node (node (lf 29140078370853) (lf 1035941170838618156) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 140754333941786) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 747680006884605974) (lf 7584194605) (lf 7584194605)) (node (lf 3260743) (lf 1044953867785797712) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 12282306727) (lf 1135032458745249836) (lf 12282306727) (lf 12282306727)) (node (lf 1663115) (lf 138001327095844) (lf 1663115) (lf 1663115)) (node (lf 1974511) (lf 8560181045397803286550) (lf 1974511) (lf 1974511))) (node (node (lf 1187981) (lf 100064618266668) (lf 1187981) (lf 1187981)) (node (lf 1071961176328683662) (lf 8043744286519220420662) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311441649815) (lf 124809469542470) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 140750106132512) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 12482723847) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 125358956118106) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 6493929531958414721038) (lf 1843297) (lf 1843297)) (node (lf 1720444884832075838) (lf 846777896827027504) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805797015) (lf 1035951066443415559) (lf 10805797015) (lf 10805797015)) (node (lf 4228259873) (lf 124807187382286) (lf 4228259873) (lf 4228259873)) (node (lf 62129454227497) (lf 6789194534027151147028) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 140752388030520) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 8855274923874838855732) (lf 7046897705) (lf 7046897705)) (node (lf 129757137682572) (lf 124805710479398) (lf 129757137682572) (lf 129757137682572)) (node (lf 141303419347177) (lf 7231916395095520575514) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214731789) (lf 126452897726508) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 8412643141396086767674) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 127558584352872) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001657) (lf 990879885126402080) (lf 17249001657) (lf 17249001657))) (node (node (lf 14563877013) (lf 1026933973798649934) (lf 14563877013) (lf 14563877013)) (node (lf 3825655861) (lf 138554572243056) (lf 3825655861) (lf 3825655861)) (node (lf 1013431976714764448) (lf 999890386271125518) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952545) (lf 7305766433879904206896) (lf 17248952545) (lf 17248952545))) (node (node (lf 14966513807) (lf 1080990363466727526) (lf 14966513807) (lf 14966513807)) (node (lf 1459205866317692932) (lf 124804502519828) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1007725) (lf 7231979442191768993812) (lf 1007725) (lf 1007725)) (node (lf 3522869) (lf 999906882167013438) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335897) (lf 3539313) (lf 335897) (lf 335897)) (node (lf 3959775267) (lf 8855401024664405458996) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092016033906830) (lf 140754334122032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 999920073890824218) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 963869285364187188) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741530132) (lf 9298140900131284402234) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388194831515674) (lf 846764700271378444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913395896) (lf 7969786163542802956324) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698373275) (lf 15033171975) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 8486529217773582450784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598382910851810972958756) (lf 8560181040999756775438) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178765) (lf 122057602498608) (lf 3178765) (lf 3178765))) (node (node (lf 15100813465) (lf 837769590141796396) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 1022438071759241238) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056431) (lf 6493974572352735019030) (lf 2056431) (lf 2056431)) (node (lf 3473729) (lf 972885277557784644) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879637135) (lf 102266795671606) (lf 11879637135) (lf 11879637135)) (node (lf 14430134419) (lf 124809066807384) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 792721500716531744) (lf 2056371) (lf 2056371))) (node (node (lf 1243022086067363844) (lf 12214902838) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702322458773) (lf 9298140911126400680014) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843421) (lf 8560145011103226118156) (lf 1843421) (lf 1843421)) (node (lf 1711436586065756268) (lf 6789194543922755797030) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805747853) (lf 17046683653) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 1022405085738827788) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 8117243013746342936596) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293461) (lf 7305766438277950718008) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 14630469676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 1022418281220735008) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 7305703369191469744150) (lf 16175177957) (lf 16175177957)) (node (lf 3490127) (lf 127558247841872) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 1135039055815114796) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 124805576261668) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 140747555340310) (lf 17114718415) (lf 17114718415))) (node (node (lf 1216014781417381894) (lf 113258757996588) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 7583703081) (lf 9371927874227233570870) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 124809065988176) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 8117423164328507850784) (lf 2089207) (lf 2089207))) (node (node (lf 2214797333) (lf 1008908580172857402) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669463) (lf 139652607492186) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287299617) (lf 1153003977508569102) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358756543) (lf 999900284157624368) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12819112087) (lf 1144037459580928096) (lf 12819112087) (lf 12819112087)) (node (lf 175926021586976) (lf 124809469083662) (lf 175926021586976) (lf 175926021586976)) (node (lf 15638257893) (lf 8117360107336654782484) (lf 15638257893) (lf 15638257893)) (node (lf 3162407) (lf 107764756643908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 8412643138097551884340) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 140754334040102) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731837160) (lf 103364428431386) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5436088337) (lf 138547525812268) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (node (lf 1549291054346862616) (lf 5903597691702104670220) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 17248985321) (lf 8560262115688654241824) (lf 17248985321) (lf 17248985321))) (node (node (lf 7969822190145161576596) (lf 1135020364855738446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 9298167937122211463254) (lf 3825639449) (lf 3825639449)) (node (lf 827491) (lf 8117360104038119899150) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 1153025970023153712) (lf 3260675) (lf 3260675))) (node (node (lf 999887088542466190) (lf 1144046255808168048) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15369576645) (lf 140752723279892) (lf 15369576645) (lf 15369576645)) (node (lf 909387) (lf 1153025968144105492) (lf 909387) (lf 909387)) (node (lf 3277113) (lf 1153030369009254462) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 9298140896832749518900) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434513) (lf 1022424879901212728) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 6493992592248802672672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 1026919677798285317) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447603) (lf 9298185936127558189114) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675162) (lf 846773496364531724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 7305739405685070168100) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 15301640199) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 9372026976508780085344) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644005) (lf 140747018469390) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 8560262124484747264048) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 12482723884) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 1022407285701640218) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 7231844335302459260950) (lf 1859755) (lf 1859755)) (node (lf 3195205) (lf 122059078893638) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 16040468623) (lf 9297996782744185028662) (lf 16040468623) (lf 16040468623)) (node (lf 1761367) (lf 17181925564) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153018272367902752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 9371972923417646891086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025162959) (lf 140746884251660) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304224719037) (lf 846777896155938854) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832377997) (lf 981902375571374166) (lf 14832377997) (lf 14832377997)) (node (lf 12819325111) (lf 1022418279878557708) (lf 12819325111) (lf 12819325111)) (node (lf 131407143297191) (lf 1153006176934510612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 1153025970560024632) (lf 3227927) (lf 3227927))) (node (node (lf 125906229469349) (lf 16107044908) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 1022425977802244128) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 846777895082197014) (lf 1941733) (lf 1941733)) (node (lf 3260753) (lf 1044957174105440348) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 1026919682362613892) (lf 1144031961552699436) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107553867) (lf 1044959918857977888) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 140750106050582) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 1105925) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 117659958689846) (lf 16040386703) (lf 16040386703)) (node (lf 122610110882003) (lf 1022425980218163268) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 8560118000500578123808) (lf 2007269) (lf 2007269))) (node (node (lf 14429659287) (lf 1144014369366392837) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930791) (lf 119861129461846) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070935) (lf 5534689832924518449166) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345131196) (lf 140750106181670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607373) (lf 1135024762902249558) (lf 14832607373) (lf 14832607373)) (node (lf 17114325179) (lf 1044959917515800588) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 7305631310497920057364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 990893079265935416) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 8855256909476329340980) (lf 3825541159) (lf 3825541159)) (node (lf 15906611397) (lf 140754334023716) (lf 15906611397) (lf 15906611397)) (node (lf 13577312605488510992464) (lf 846764701210902554) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706443) (lf 117656804573228) (lf 13892706443) (lf 13892706443)) (node (lf 131953274978448) (lf 9371981917422762115126) (lf 131953274978448) (lf 131953274978448)) (node (lf 9076798002144061571270) (lf 17181925456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 8560172043696106668064) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 5973155865) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490653) (lf 846764700405596174) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 891816092124102704) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10403111055) (lf 1035953267681312868) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 1022405086275698708) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 7305739396888977145876) (lf 15638241481) (lf 15638241481)) (node (lf 3440941) (lf 127555966140496) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 123157382692916) (lf 15637815465) (lf 15637815465)) (node (lf 131406606491847) (lf 1022425978875985968) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011597586608) (lf 1153025968546758682) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 6051198665889813790732) (lf 15101272217) (lf 15101272217)) (node (lf 16443449529) (lf 140752387833888) (lf 16443449529) (lf 16443449529))) (node (node (lf 1270064574753816586) (lf 14362402902) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416639129) (lf 9298239994716249522262) (lf 12416639129) (lf 12416639129)) (node (lf 1859747) (lf 103363623125006) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 891809488611885104) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 837768490630152236) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1022413882503069718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 1044916484390387732) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440955) (lf 1153040264614051902) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786292748) (lf 8855473082258443518004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553901350691461298454544) (lf 1044959920468590648) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 747685504442744864) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1035926879402246196) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 123159127523406) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057755) (lf 846777894411108364) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072827) (lf 1044938478649671716) (lf 2072827) (lf 2072827))) (node (node (lf 14832378011) (lf 16107044869) (lf 14832378011) (lf 14832378011)) (node (lf 9224227823600260169882) (lf 9298240002412830916708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003056068993060733092) (lf 1044957168870948878) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 140752387964976) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 13825065004) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1022435873004388378) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1153009475603660822) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 1044957172629045318) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 1144037459110920236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695947) (lf 1022413883442593828) (lf 1695947) (lf 1695947)) (node (lf 16175194343) (lf 891795194960723990) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206973497100812292) (lf 98964972404780) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071953479747289230) (lf 131953610063926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 135804653084887) (lf 124807857963078) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 972880884343177248) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429905047) (lf 927843786880041018) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 138552827412566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17114587351) (lf 8117234003248553295886) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832141422) (lf 990883183661285414) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 990895282853200012) (lf 1080983766396960858) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 2089151) (lf 1022405085873045518) (lf 2089151) (lf 2089151)) (node (lf 57731273498665) (lf 1153009475469443092) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 8560280143281303289912) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 102266661453876) (lf 7046766629) (lf 7046766629)) (node (lf 129757137682628) (lf 138001327112230) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577312604388730732592) (lf 1153009475872096282) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731791) (lf 125351036813317) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 113262180548666) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061472918) (lf 140752723837016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8560181050895361425440) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877015) (lf 963883579015348302) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 131956831289446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345474265) (lf 8117306060842591354894) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358904033) (lf 122058408591408) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14966546575) (lf 1144039658604183652) (lf 14966546575) (lf 14966546575)) (node (lf 14161633475) (lf 138001326964756) (lf 14161633475) (lf 14161633475)) (node (lf 8855486620552901755048) (lf 972880883537870868) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375413) (lf 17181687996) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 3020251171) (lf 138550545711156) (lf 3020251171) (lf 3020251171)) (node (lf 1071970524325265550) (lf 138003608895536) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 1044919782925271066) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8855401027962940342330) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374922) (lf 1153003977374351372) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 15638143161) (lf 1153012775078117412) (lf 15638143161) (lf 15638143161))) (node (node (lf 1794203) (lf 14630838362) (lf 1794203) (lf 1794203)) (node (lf 1531963) (lf 8486529214475047567450) (lf 1531963) (lf 1531963)) (node (lf 64328208785445) (lf 882783597659455502) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260681) (lf 1153030368069730352) (lf 3260681) (lf 3260681))) (node (node (lf 1319065) (lf 1080962874132037676) (lf 1319065) (lf 1319065)) (node (lf 118211393151171) (lf 1022425977131155478) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 1153042460818767892) (lf 1941707) (lf 1941707)) (node (lf 3350935) (lf 1153049060707205182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 12819243179) (lf 9372026952319524274228) (lf 12819243179) (lf 12819243179)) (node (lf 6107586627) (lf 124807724630084) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 7010555469509138186272) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 837769595174993974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 139651802185806) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810651) (lf 972880883000999948) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 1153025969217847332) (lf 2072701) (lf 2072701))) (node (node (lf 12684845197) (lf 16912523388) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 9372081023002843512934) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 5903633724897170210836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 972880885953790008) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 1135020364117164076) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 1022407286104293408) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 6789194535126662774806) (lf 8389501029) (lf 8389501029)) (node (lf 3342663) (lf 140751984590928) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1144039658134208556) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 1022421580024102948) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 1153030366324899862) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 102258474057733) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 8855401025763917086774) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 1044959921408114758) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7231979448788838760480) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555800657) (lf 846759202847375374) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529086) (lf 7305739412282139934768) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797007) (lf 1035951068658057312) (lf 10805797007) (lf 10805797007)) (node (lf 3825606689) (lf 1022425976594284558) (lf 3825606689) (lf 3825606689)) (node (lf 13282128667113555558440) (lf 846773496901402644) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195173) (lf 104466221760574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 9297996781644673400884) (lf 11342766245) (lf 11342766245)) (node (lf 1062970471896088716) (lf 1022435873809694758) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507057856689) (lf 8117360110635189665818) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473613) (lf 131948911886343) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 8855364999165921312826) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348761) (lf 17181728990) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798361) (lf 122056528756768) (lf 16577798361) (lf 16577798361))) (node (node (lf 12416458905) (lf 1035941173053407310) (lf 12416458905) (lf 12416458905)) (node (lf 3825655849) (lf 139654083887216) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564941984) (lf 1153012773601722382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157564759124345056) (lf 855780691592855600) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14966841495) (lf 1135033558256893957) (lf 14966841495) (lf 14966841495)) (node (lf 11953940559313576148996) (lf 1022435872601735188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 8117423157731438084116) (lf 893003) (lf 893003)) (node (lf 3408183) (lf 1153029269497610302) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 1400995) (lf 9298122882434240004148) (lf 1400995) (lf 1400995)) (node (lf 62127843434569) (lf 124807187726392) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 8560280126788628873242) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 981883683873701940) (lf 1812127763) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 8412724206189379584058) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610379350227) (lf 720652911562194956) (lf 122610379350227) (lf 122610379350227)) (node (lf 1108019664322756792) (lf 8560081973902582349860) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12550627475) (lf 15033491552) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 9298185957018279116896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 1153030365788028942) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 1044931877553176624) (lf 3195149) (lf 3195149))) (node (node (lf 15100813457) (lf 12214255660) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 1044959918186889238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 6789122477532624715798) (lf 1958091) (lf 1958091)) (node (lf 3522881) (lf 1044942872669454404) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 16040468647) (lf 7896044233139708969014) (lf 16040468647) (lf 16040468647)) (node (lf 14698569923) (lf 124809335242844) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 8117360113933724549152) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 12214919222) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 9371954909019137376334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980386013) (lf 1153025967607234572) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756252) (lf 846773498109362214) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12684894357) (lf 17046741118) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 1022407284762116108) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 1153003977911222292) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 855785089639366712) (lf 3326229) (lf 3326229))) (node (node (lf 88255274378863047984037892) (lf 15033172012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 124807187529760) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 792716003158392854) (lf 16980517101) (lf 16980517101)) (node (lf 3178833) (lf 17181687888) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1144046255204073516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 1022435873675477028) (lf 14698504331) (lf 14698504331)) (node (lf 2089199) (lf 999920073622388758) (lf 2089199) (lf 2089199))) (node (node (lf 1187983) (lf 360453) (lf 1187983) (lf 1187983)) (node (lf 7583703057) (lf 9298167919530025418806) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 124809334456400) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023655) (lf 8560145022098342395936) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 105015642841255) (lf 125359358771296) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401323098192) (lf 693632413309550606) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106334) (lf 8560118009296671146032) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966595735) (lf 1144037459715145824) (lf 14966595735) (lf 14966595735)) (node (lf 175925618933792) (lf 1044959917650018318) (lf 175925618933792) (lf 175925618933792)) (node (lf 16175145191) (lf 1153018271562596372) (lf 16175145191) (lf 16175145191)) (node (lf 3227943) (lf 990899682778251332) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 8486430114392524308532) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 1022418282294476848) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014896) (lf 972880883940524058) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5436219409) (lf 139646903238700) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 639588118269378572) (lf 15101272279) (lf 15101272279)) (node (lf 17248985305) (lf 1153040262600785952) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269787) (lf 1144027564110495822) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 9371954913417183887446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 999895883829346318) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 882802289357127728) (lf 3293443) (lf 3293443))) (node (node (lf 999903581619568790) (lf 1144052852273938437) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1026930679425286276) (lf 140754333892628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 882786896194338836) (lf 909355) (lf 909355)) (node (lf 3309881) (lf 972881979022901310) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 9371954894725486215220) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 1022425979412856888) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 846766900636844064) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1026919680013271092) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 9371972912422530613306) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 7231916387398939181068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 8117396144929766834212) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 15301927012) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 9372081019704308629600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474179749) (lf 999917874062229518) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 1153040263674527792) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 981886979388424236) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1022413882771505178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 7305631311597431685142) (lf 2056395) (lf 2056395)) (node (lf 3227973) (lf 1044943972181082182) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 12819194023) (lf 113261912113206) (lf 12819194023) (lf 12819194023)) (node (lf 48934106488855) (lf 1022424880303865918) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 846777895753285664) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256632912558071889926) (lf 1026920779524898870) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857884217955877012) (lf 9298194954321929224270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 1153040261258608652) (lf 15101321431) (lf 15101321431)) (node (lf 141304224653501) (lf 828753596270444582) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832607393) (lf 1008923973335646294) (lf 14832607393) (lf 14832607393)) (node (lf 12819325111) (lf 124807187365900) (lf 12819325111) (lf 12819325111)) (node (lf 135805189808295) (lf 6493974571253223391252) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 8117450199120411656248) (lf 3277079) (lf 3277079))) (node (node (lf 810740302977712260) (lf 16912449580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012101) (lf 124805307826208) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 828744800177422358) (lf 2072813) (lf 2072813)) (node (lf 3342673) (lf 140752388325468) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548871) (lf 3178841) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1035947767908483116) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 140752723378208) (lf 5302214667) (lf 5302214667)) (node (lf 8523735143) (lf 855766397941694486) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 131950455947269) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 119858981978166) (lf 16040583311) (lf 16040583311)) (node (lf 119311441748167) (lf 124807723745348) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 1153022670414479392) (lf 2007221) (lf 2007221))) (node (node (lf 12282159251) (lf 1144014369836744758) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930775) (lf 123159664394326) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967070927) (lf 5903624714399380570126) (lf 14967070927) (lf 14967070927)) (node (lf 9445872513899808129212) (lf 855775194034716710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 846764701211852940) (lf 1144031962157006934) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1564855) (lf 140752723214348) (lf 1564855) (lf 1564855)) (node (lf 9076870067985174806694) (lf 720657309608706068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 122058139369528) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 9297978767246163886132) (lf 7046766631) (lf 7046766631)) (node (lf 14832672909) (lf 1022413883576811558) (lf 14832672909) (lf 14832672909)) (node (lf 13577312605488510992432) (lf 720660608143589402) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695887) (lf 119855827861548) (lf 1695887) (lf 1695887)) (node (lf 1466419) (lf 9298239977124063477814) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1022438076188426328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 891800692518862880) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893333) (lf 1144016568994218042) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 131956697071716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490649) (lf 720654011073822734) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249067261) (lf 103365904826416) (lf 17249067261) (lf 17249067261))) (node (node (lf 12819062935) (lf 1135032458745249797) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 1022407285298987028) (lf 14161584323) (lf 14161584323)) (node (lf 15638241449) (lf 828743700665794580) (lf 15638241449) (lf 15638241449)) (node (lf 3457325) (lf 17181409360) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 125356405981236) (lf 15637881001) (lf 15637881001)) (node (lf 122609439662223) (lf 96763667677232) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 882790194729222170) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 927840484519739397) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 6493920523659648335884) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248887001) (lf 1153049058693939232) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269907) (lf 14630469637) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 9372026971011221946454) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 972880883135217678) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8117459201921619902512) (lf 3178761) (lf 3178761))) (node (node (lf 6509830169) (lf 927840484519739436) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1022418280549646358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 140747421122580) (lf 1958125) (lf 1958125)) (node (lf 3473723) (lf 8560280146579838173246) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 11068532857727317475340) (lf 9298194940028278063156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396716473473078722576) (lf 140752723574840) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056439) (lf 8560036935707285307424) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1080962874132037637) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 126457662455886) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 1153022669072302092) (lf 15101305051) (lf 15101305051)) (node (lf 2089211) (lf 140750106165284) (lf 2089211) (lf 2089211))) (node (node (lf 10403094669) (lf 16107217008) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 9372026978707803340900) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 140752387686414) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293455) (lf 1153049059767681072) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 963883575726948396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1044959918455324698) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 846767999477399574) (lf 7584194661) (lf 7584194661)) (node (lf 3211591) (lf 140752388145222) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1035953265466703916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1022418281489170468) (lf 1663171) (lf 1663171)) (node (lf 17114734831) (lf 8117459187627968741398) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206988890464952324) (lf 98965106622508) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1071961176731369614) (lf 138550679928886) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122610110881943) (lf 1022435875957178438) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 990895282852692000) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026202252887867526) (lf 12482723845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 139652339056726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587343) (lf 999880490666328078) (lf 17114587343) (lf 17114587343)) (node (lf 14093884496544902529086) (lf 122056931409958) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282450497676) (lf 1144034161180262490) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228325425) (lf 1022407284896333838) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243913) (lf 7010501419716539875348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277089) (lf 1153042463234687032) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 7896044232040197341236) (lf 3825606697) (lf 3825606697)) (node (lf 120959836651660) (lf 1022424878693253158) (lf 120959836651660) (lf 120959836651660)) (node (lf 141303419363561) (lf 6789194537325686030362) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473615) (lf 125353251864620) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 7896134307331279798330) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 140754334449752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001705) (lf 1153030366995988512) (lf 17249001705) (lf 17249001705))) (node (node (lf 10805780629) (lf 981897977524863054) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 138553901154406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345474209) (lf 1153011674090078222) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050865) (lf 1044938479454978096) (lf 17249050865) (lf 17249050865))) (node (node (lf 14966841499) (lf 1144039658134208519) (lf 14966841499) (lf 14966841499)) (node (lf 8338874188302428700867) (lf 1022424877485293588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 1044938477575929876) (lf 909421) (lf 909421)) (node (lf 3424565) (lf 140753059151976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 1071978770998050958) (lf 1044959919931719728) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 974947) (lf 140747823775770) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (node (lf 11363446580124630417428) (lf 8412697184591615311930) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12765696388745191374874) (lf 6493947545257412608012) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153056760913527000) (lf 6789194542823244169252) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12550627475) (lf 15033171973) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 9298185953719744233562) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076773038304280644) (lf 1153029266276384782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 972874282441506864) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1135006070465789996) (lf 1319057) (lf 1319057)) (node (lf 127007486173379) (lf 124804636737558) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 6493947550754970746902) (lf 1941675) (lf 1941675)) (node (lf 3375425) (lf 891820483728162884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 11879669903) (lf 9372080995515052818484) (lf 11879669903) (lf 11879669903)) (node (lf 14698602707) (lf 124807858847814) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 7231916398394055458848) (lf 2056419) (lf 2056419))) (node (node (lf 1243006692703223812) (lf 927841587856785462) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025301) (lf 8855401038958056620110) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 140750105968652) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 1044925280483409956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832328845) (lf 16912449543) (lf 14832328845) (lf 14832328845)) (node (lf 138551150198964) (lf 1022395190134030348) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 6789077440436839301140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 1044938479991849016) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 1144027563506122796) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 1022408385615937568) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 846773497035620374) (lf 7315693613) (lf 7315693613)) (node (lf 3359055) (lf 122060555386960) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 1135033558256893996) (lf 12282290339) (lf 12282290339)) (node (lf 14698537163) (lf 1022424878559035428) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 990874387568263190) (lf 16040911055) (lf 16040911055))) (node (node (lf 1215980696489771014) (lf 102263507337260) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288702993) (lf 9298122883533751631926) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 140752723689542) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 7305766425083811184672) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 981886982408585274) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 131956025983066) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800609) (lf 7305586271203111387150) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358953183) (lf 828759093828583472) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14966595739) (lf 1080987064931844192) (lf 14966595739) (lf 14966595739)) (node (lf 175926021652528) (lf 124804099866638) (lf 175926021652528) (lf 175926021652528)) (node (lf 13282160193960348811304) (lf 7010555462912068419604) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227941) (lf 972881985733853246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 9371783757939645825076) (lf 11879653543) (lf 11879653543)) (node (lf 129757137633420) (lf 1044959919260631078) (lf 129757137633420) (lf 129757137633420)) (node (lf 141303419347121) (lf 1153018271965249562) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957261) (lf 131950455947308) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 9298086856935755857978) (lf 12282405043) (lf 12282405043)) (node (lf 1549287205854838808) (lf 17181925598) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577798329) (lf 1044923081460154400) (lf 16577798329) (lf 16577798329))) (node (node (lf 14563942553) (lf 1080977169192976462) (lf 14563942553) (lf 14563942553)) (node (lf 3825655833) (lf 139654889193596) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564909216) (lf 846773496498749454) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 8117423173124600873008) (lf 3162371) (lf 3162371))) (node (node (lf 14966841487) (lf 1135033558995271782) (lf 14966841487) (lf 14966841487)) (node (lf 1459221259681832964) (lf 124809469132820) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 892971) (lf 999903580813508628) (lf 892971) (lf 892971)) (node (lf 3424567) (lf 7969885257028256448574) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1532075) (lf 8412697181293080428596) (lf 1532075) (lf 1532075)) (node (lf 62128917192783) (lf 138001327259704) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 1153042461221421082) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1008905279020367877) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 9371954898024021098554) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 8560009903114404757516) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153056760108089528) (lf 1153018272636338212) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14698111123) (lf 15301640197) (lf 14698111123) (lf 14698111123)) (node (lf 11585104749883086422042) (lf 9371972933313251541088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307766132901) (lf 990869989521752078) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 140749300170800) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 1144014369366392876) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 140754333909014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 846764700942467094) (lf 1958059) (lf 1958059)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 12819243151) (lf 8043618185729653817398) (lf 12819243151) (lf 12819243151)) (node (lf 14698569875) (lf 127558584074344) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 999895885037305888) (lf 1859763) (lf 1859763))) (node (node (lf 12147957909) (lf 963870384875814966) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 8486529207877977800782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2072797) (lf 8117450174931155845132) (lf 2072797) (lf 2072797)) (node (lf 1711436586065690716) (lf 8560081975002093977638) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14832378005) (lf 17046683655) (lf 14832378005) (lf 14832378005)) (node (lf 8523341879) (lf 1022408384273760268) (lf 8523341879) (lf 8523341879)) (node (lf 135805324288167) (lf 5903651739295679725588) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 8117423177522647384120) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 15301640236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 1974509) (lf 7969786155846221561878) (lf 1974509) (lf 1974509)) (node (lf 3211601) (lf 1153042465382170712) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1144052852273938476) (lf 1384489) (lf 1384489)) (node (lf 14832722117) (lf 1022438072698765348) (lf 14832722117) (lf 14832722117)) (node (lf 1958095) (lf 1153042460952985622) (lf 1958095) (lf 1958095))) (node (node (lf 13892722831) (lf 1089580) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914660876304) (lf 9371954895824997842998) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 15235530832) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 1153025968949411872) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 1035930177802911802) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401323098144) (lf 8117261024846317568014) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9445881521099734106302) (lf 1153022671488221232) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819112079) (lf 1035953265466703877) (lf 12819112079) (lf 12819112079)) (node (lf 1597507) (lf 140752723230734) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 846777894947979284) (lf 15638257865) (lf 15638257865)) (node (lf 3309863) (lf 140750643232836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 8855364995867386429492) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551622) (lf 124807187660848) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367919587504) (lf 140750106083354) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9731956877) (lf 139647037456428) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 14564384969) (lf 999877191997177868) (lf 14564384969) (lf 14564384969)) (node (lf 17248985273) (lf 8560280130087163756576) (lf 17248985273) (lf 17248985273))) (node (node (lf 50031738707987) (lf 14362001413) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 9298185951520720978006) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876195) (lf 1153018271159943182) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 7969876242132420296752) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619568782) (lf 1144052852273938439) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1630279) (lf 1022405086409916438) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 8117450179329202356244) (lf 811083) (lf 811083)) (node (lf 3326265) (lf 1044939574134571070) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646727) (lf 3449251) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 8855464075059188760628) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 124806918438968) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 8560027928508030550048) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 1026919677798285319) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 9372080998813587701818) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 792710505600253964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 8560118002699601379364) (lf 1040507) (lf 1040507))) (node (node (lf 10805797013) (lf 15435874309) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029082) (lf 8855473108646722584676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705543946405) (lf 1153040261392826382) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 999920075367219248) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1080966172666970156) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 124807187480602) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 720658409120333846) (lf 2056363) (lf 2056363)) (node (lf 3260741) (lf 999917877820325958) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 7896134305132256542774) (lf 11476983951) (lf 11476983951)) (node (lf 12618104419557713788998) (lf 124807321092158) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566517) (lf 828750297735561248) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 1035927978779656246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 9371981930616901648462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202833862863) (lf 1153042460281896972) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224522429) (lf 8117396146029278461990) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684796045) (lf 1026938371845161046) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866551) (lf 1022425976460066828) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394310) (lf 6789122476433113088020) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293463) (lf 891813886658396216) (lf 3293463) (lf 3293463))) (node (node (lf 1026913085091496068) (lf 17046683692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 1022435873407041568) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 8117396137233185439766) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 1153049062720471132) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p29250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326422683c11265456e06391590a4632da8acc5dd0865455e65280bb18d2048432f86670da216a436985130a322fae6588cb7098e06140c1817108f6123c5c48bbd17d62f5c017807701a2010c04680ff22ab1d544318778a2a3197c33391470da216a436991290c42018426284c102662ef401886e90dce329405d91531962454421c8511196d454e28c8b1ca2a332942ee8171030a2fac5c4843100ee0ef404683a30eaa326443183e30fee118a8a7c05703ea45363ca87488e9b1d3407788470ee1452e25d908580ae42144065147a2721b346579129228e06140bc8cb1181214e428b8b1ca28f44e43668caf194a17743108b89016e451c219514980ae119c8a0d1410e95451e8a2817d181145161f781230a3612ec8a1c4671016450642e87f8a27f1774218513d8bba44ee01e8037086144e62e9863aa26f177c2e9906100e644d602482928f2f21743cb5133935a26c403951298dd644a41b75131854601ca897d015072d44b643d9117220144ae09c8072a25319bc33386870b421b441738562a24f184c1475125822e0494240512388de0eac1ea5121858e0b1486050cf8dce1874867511f8dce1a8c30a871ea23b1b8c1bc8822a237093c12981f28e271b84389480190be20023f9c8250fe544663eb87caa22f214441a50918dc60de4848471386ea1c4a88ac3d30afd444e43987c10e1f1b7c387865306a144468228864a21f189c14a828aa21b1b8c1b99090a21711ac2664c978782325a884c8691041441e43287ef90ea1fba84ac53d2129441634786070e19440e2ec867509bd44061e0856ca1ff103421650fd87fa01ca3c0c8610f0143ee3c790f9a10a015a806c6eb0bc2096c12e900c8f7b20743de50f788d612023a2c7450f4143d62fb863aa1e7180c38650f18c261902420c8410b8943be307871ca1871bac33c82c5058e430c27050ed8dd6136c33c83648e7f1cfc43350eb8e8a219437950e984ae178a873d0c10bc54396053844e86bf052c1af481190ea2042871c6df0e2543861e98f0aa1bf182c389504f90ce21a43e848238d261c42409c6dd10e621dc3a2873f10ca204c82747418e82208a1afc6eb057e0df41af50d18be2434438650dd8dd60e1439250db8dd60e041b250d98d5a043419744ad909218a2253c4ad0cd6129a20ac419082a00b286bd09921ab1b7c34786070e1d15c629e8570a1a7150430b83d30d52161a868d0990ded433e1c1871ea19b0e2438f50cb847608d42b1483b8e8a20ec2e2453789fa14da864c5c510ca21d441d48198e822062855c6eb21551bc636f90c70de240be4328745102221cc81750c7880a182c36f86470c961c3482184cca18b21a440950c3883600b2860c413081e00b2821d043102542fe14c8626a17b162c2b750bb906621e285cc5430a8a00b285bc46f0a0a138285ac6910e1942ce37e85e2a163189c857c86710d2212a856d013109142ae1b58708a153180c853c6df0e1d429614c8628a1471bac1c08257211d428629f86890bf2158a84fc0a704ae0e04147509d84ae0a3a84dc6ad021a0ca284cd08b10e5425e33c84ae9067217c419483d907a171284ac3c10ae1424e41a88511005424615883508e1b1b7c386508f82960d92846c811211721d443250898c320872843c0d701f14216423874ca1070b0c33d80e3065142061d183d6a0ff00ec11a81dd04010bfe18a834a85eb0bd433282fea0fb1db483dc8630f1541e623784daa0ef037406d867aa0130ae41ae4f83856e0ca2785c6ab20113ac67c182251e153aa6242848d0cf53a9e7538ea907c63ac283ad0751cd208cc73c5075845e08c4742507381ce135c23c4ea787ca0fbc7535071807204c4039449d8af20fe424e506f83ba07fa836c68705f141ae02783a9081a0f52834d0691d4a0fa475b444388860ea41ea506987e20fb475050078886401a833c61720cb10342f14001801a00041d9449d809a1272831c231045a396a830c04d047201ca24ec21d00560f6224bc49d092e19ea82fc04f07f201ca82ec59b04013b1e76386231d71416e2a086e70d4619ea82cc34b0d0e0bf282bc17302f20bf23cac8630f29415611a804d03ba0872829c00d000a000402b83c30e8e1f9643087e4a0a31b743e087c90e8a1d044328819209f133c268864b0b6a1be2826d0490df2412e43287450f8221541a885c10cb541262d885b70cb60d4442c885f0f89411e03384c682b71a7c25f84a482af055c0ad802ca08b21d43e050438e7e21da820c10d0385402e80584e0a03f14ec34085ef203d40fe1998398a07b0434254503b85720bf281cc6e509ee1c2281bc1bd04ee06ea81ac53f0ac140ce3bd885d0ec540c60f4829504c540be36f860b080a1c3432884cc8fab21fc1cd87438e861f52816c6f70b6e0d42815c3b9005940a633f85f10de5409e36f9026a0431b7c810874510ca40743e1873f10ee409e38887130c8e16bc379501d86a6193480e502590ee408e43487c2a0431b7c3e0887306a6194c388501f83e2155280ec3550b6e1bca80dc6df1022204c3a2873f10ca21dc37885af0e1940662e28877107b21a441e501787460fd434283bca02b1f3c809c87510e540462f886f6a01f137c33c8362a01b137c805c47508ee00b2804c5410c32086c2c3500787520f72802c6a70e492bde300860515ed400e033806d0549) (ReplayFast.packedGroup 6 0x20b44489153007a158446e85ed0cfa018434e86a111c645d4460406192da1194416889122a6095c36e803d0ac2237433e85ed0de6219443a8873112e423c03080630cca0afc460834b06ee1b4486a859d11c5225e1b890d511c6150477048918d36433a416c2cb112220b41b78c78912325b4165806100c61194416836f11220d2c8c348918c2600f42b086a1219a23fc44889ad123a0dd47cc4891807622447738f9903e20dd444b51138f621e9e42887a691ff19fc01e856106e23b84889867f007617b444890d71dce07c44584891807645bc45e482d88ca095c89e8381105a19b4847482d80c20b2c031834b007a1584867882d135a23f419983771ef520b686780610596018c1a5825712da00f42b0846522e220b43688665211d20b62f686dd0cfe1bcc4368851105a14ec2c4859d0aa223fc0f88377112145c603082cb00c60d2c8c15113935a45c44574ee18c2616742c08271222523fe33f85ed21ae00ec4588ee111fd461e01c803b230b3b9c6d882cd1ee1460e01d8907117a3b8619981f11dc144f612b84652279460601c803b22ff2eac60882cd18a945f61b3903b807200ec343903aa2f723f433e88fea2a700e401d88eb0d0e454a8bcd015073145de3c08142a2eb0ddc86b48ff91fa23fc2f690d68deb1b7437a51738b3a1a744d251718be2435c4d0516f83e23b9a889c59d0c1a18f2845c46b099d3f36379908b22253ed67e6854b1f691fc642887f0a1d743ac3e0516d90e21d0c1cb50d78dba435c379514d83e245328b3c2c90cf532be3438caea2c721fc86a515b8f42098a8a9c2b906ce0bf28a6c5ef0a761a0415483330aa2450e1689141905a21443d8513d857e0dec8475139849e44323d2c82b10be1e92894c2a906660c3265bc5d70c8132be01c803b056e0d0417d4ca583e2304261dc221186d30968948056981309bc13b8364811f015c894808e977b184431d4b898c1e1c7a4d2c60d0b0124ce34d860f071a1c7a405d0450f9d158629f86850b421582232d13d08c91e46428882c8ebf314c612825f1711026e020809a8e9721743a580568db71ff40e587cd0f2115b68a0805688cb2ef432f8667134a44e42d585d30c8224cc2b68c3b22d2162436d86730c42302423286cd0ebe01cc0998c691015326602b914d03e531a633e85ed0a760bec0f485510de62f5e415885f10d5202e375915a8ebf31a40908ca50176019c06380c317122e8403a804101321d7c430878922a6072a232cca50cbe199c8b48c09017632bc1f781230a3611943fc885d101612ea5dec65f0cce269489c85ab0ba61904499856d187645a42ce86210872329460480bb196e1b4c65783ef0246146c8a183db22c63264061804700e641c40958bbd22ce2f5a8a1cca5195e0fbc23d9143097132de8b684c100e6030c8b1848b196d45b621c86e90dce0f6c8b180c300e632dc2628510a2d7122c24981c0906b20d425c5169a2a2451c3695167819e11f425c80ff22cb201c3bbc8610eed45862628072a2bf445c40b5147826a451a61dc5d30bda16742c4853b0bba0124027844d18761b348af916322c1215e43488570cb5458e6528c9908762e828b0c6710096013c33384ab125a32bc23e8c98a2bf012c5eb4c3b8bba01242e9804f089a013402586e90dce19cc333865f0da60cac8af8bd718760c246344c3b809a30ea8afc4b1121623e448088ef0c0e457c25e88f708d60f04849515f921623ec378c4e50de1457623e892c8e9b1d3402b513183961c5638a877aa25b44b407788090edb218c3b6512d87d612ea894d1570e9141ee06780fe8adb174c2b686408eab41ec3aa4c83809201341464ab786e62aaa53dc30f10f21ede42f87b694ab1a0442cc85f10b2196a501c78913db21843af483590161c5642e878c8adb44e42ce85ab0b1224cc4d286670cbe44a4369915d225a0d2409583450dd61f0c2a382050ada1c523e1c37506ee29ea2b6cc8304ee15b238ac6eb06de285c8988a668adb14ec36d86710cce17742e986eb0ada1c543e188348adb1a3c303856d09551c563478607089a15b61df8715217615b241ac6eb06de29548988a028f871a3c303871510f621dc4288869106a1f0c8808ab713da2a0c89bc24f212144b62d5859d0cce197c369915d0b1214ec36d86710bba174c151913700e6417c1b88277009626dc255844d0c0e1a3c8968984a2bb1b9c4e086eb0a8e0a8c0398a1f06920dbc1028a6f226307c46095129a25244c2849c69508fe424c2b651318dce2cda894d1390b3a16ac2c489330a7626942ee9129098a12f4898915d0d221b6c2ee85d30dd601240278923136e0dd42268607225b1c54896893aa2bb01cc0638cb70a4610ca8abc8630ea944c64c29130a2a7455c63d512992e226944998547227232dc2d586cd0b3a1ba437386730dd6197c8a9851122520f640159131026607fc17d915b86de31ea8a9c4c12261454609b9147819201ca894c5dd0ba6029c2264beb8b4218ea4d2c5d312ff16a431d493398f6199c32f91470da625fc4998137181124ce4bf865f0cce451c36885a90b5644a460485dd0ba61904652913d019201cc82f8049193211345d0843b126525fe32f8667228e1b442ce85a90b561b4c89485d318d204848a88641194a02ec4bf84bd22a62faa4bfd13d0bba174c263915b00e6417c02489a512fe)) (q (ReplayFast.packedGroup 6 0x16d42dd86f921321c328cfd013099a16ec386519b8b36466a8ced0990de5466e30c857ea33307840fe519787460f52278c4f12235465630a86a307ee0ffc2bf44f589ea1c0a8c9ceb923233abc21d8d2aa31f4314266518d87661f3402b518b8bf21a2438151899d7a3abc23e8de4877717ec1dd9034a30f215c43b518384ae0a4a891c5f9224545f634190cca2f7091c2d6517584860d2a8b9c74922e31e7c105516f851e0a4412a821c902b11fc4008814a2c7089c3a5516185560d4a8a9c91d1ec9451e2f886f8a28b13cc29c513d8e721d82896c1010eee1cea891c6892069446e2fe8702a22b1034224471d8c3a1a6c38e510b8bfa44062758702a1a317f438247078bfa1c1a866c5fd212713dc38144ff8c3613fc38e508b847a081283dc6830da141ce12285aca0bb1014266504d88de1362824c69b0c361c72816c80108fd112e2ea844aa03b0e8c1ec408f805e023a634c6dd18d1404636e90d0a01f08fc82e500b8dba4132687c6dd2059302629e909290eb1ba480545b38b664122434c6dd2039218e05d914490c31a54880485f8dd6403a42ec53d1a1d1b6635686d890b71b9c86648558dd63022428c04320f5213e1219146908f1b7c84548458066446a421c6e12215210636e901085ff04ac17f48238dbe208a41fc48520e520be06382a486ab1b8c1aa454f8a76153a0fac03303e907de01981f683e700cc0f943b3806a0eca1dac0350769022e017808a811b00bc04641018086040207fc04301fd03f602180fc81e300c407840978082025a04cc04101310836022820c841f0114107420b808a082a079c03101e50ede01a83b681df00c407743c5808e0f121e3c047078d0f0e02383c28e231b7c388456f8a7a15ba3d1c8690f4520a64348828904b21d441f47fb90ea20ba00ac84700291f7e42387de8eb3211c3ac4765908e1d923f5c8470ff51fa642387ea8fbb21743ee479d90ba1e723bdc85d0ef51dbe42e876e8faf21743f447b38fae1eca3d4c7d70f512016412880490732144420482b90a2213a3d7c85f0f5d1f8e42f882a8f9b1f343f1480f8f9a203a3fec7cd0ff91fb63e687ec903b207441c479f903a1e7a3ccc81d0f311ce643187388fb7218c3ed478390c61e0a39bc8610e6d1e6e430879a8cb7216c32d483f90aa196a2e2c8450b891d4642185c48e9f20fc2e240578ea2015a3a4c74f00ad1d1e3a480568e771d1c02b40158e76005239ec73d00291ce639c8014a17b180429e90bca1bf1b7c86f43518dc60d421a9c6e306a50d5e37183568df31b7437c46f78dba1bda268c6e109a1134e37084d2899b1b8426644cf8dc2133a2a8c53b0aa1154e29d85528aab14ec2aa43a9809e0ea2031c6e700c52e263738b88934b15044d248b18bee22c2232c6e508c944260279122a1df1b9c8775089809a4222865c53f2195421e01c9086a103013c840509f8c3e427a881c60b216942de37490b6a0f31ba483c50098dd64022803c04f200d110e0278442a0df08d4837449d8476127210ec04d04390f6602783d887bb013c1ee43d7809e0f5a1eac04f07a90f6e02783da8e431b9c390471f8dce1c7a391c6e70e451c76373871c8e4b1b9c39250058dce40120ffc03b03fd137637484dc89b71ba426d43658dd60d92270c6e909c1136637484d889bf1ba426f41e78a8a079a1d7c543075d161e2a08586821f012c08740f9807203e22b1c53f0ac5159629f85648b0b15042c245838a82160a2c0c5410b0115fe2a0857e83fb00ec0fe420580760812100c03b0401080e01d8202877b00f41de435d8dd60d721b0c6eb06c10d8e3758362a0531b7481445678a7e159a384c6e50e111c1e37287068e0b1b9438247038dca1c0a2b0c5f30ac143ae3749102a02f00f480b47378e6e0052847c529098d03b602b80ed0eda1d2281ec3d90a860eac33d4fcd8cf603a476d447388e211cc0164fb59d263e9c28d8fa89db7176c76d4ee1823e00d48964edb8bb2021c85c4ec9864e06d41954dc39dea3c4c1848dee9b833a4c7b883951e613616199914d03e23b6c2b58ec89a1f181c2b743a987520f5a683c6610cd21b3a4d0c541043645ca499c5ef03e2098a492c69f0c2215042ce9114923f013c253491d9f260e5476248ff8d1e1a445a146d989fa40f21a1c34506851b5e36b865d0db123f629c84c322c123b609c834a86870d0c03948e38d4216ac1a186d091bb361c683843b1b0923166e18d0f08763702460c04b009a0cba458c6110c8122be350834502060ca23e5c7cb0fae458a44bd013104d219e88488668f831b747e647458e8a1f02439c67d0bda1bce36e86f2905b15048b940638d362e22030c82d0c2600f42b0806100c621cc48e88dd115e093c1ba8caf11fa42443e587d710fe43544d0888d8b3a18ea439c96d00c6018436e803d0ac217b433e86f310ca21d44398caf112e22341bb837511d9223636e85ed0cfa1bcc43288750f8200ec01e90d71dda22342ce8fb4912f1b74379886510ea1f0401e856106e2435c44685410d3a3b82446d17b116244e448f487390e61f040318061105a2314446836f049e42441ba8f9911821a8444b406392da0184416803d0ac211944718caf12661b7401e8561124a26b445e89070bda19f403148e38c261b7446e88c5111a23ac2f6867d0d3643344608063a1d644e2030d17d12da) (ReplayFast.packedGroup 6 0x41fc69782cd0a96237a13ac0451a6a011c6aa8ba1173e09d4096849307ee0c7c0878029252215f41ec431f80960c8c18f83170da215e481e4275894634ac0228d35008e355413a92ef008a34d40238d5517422e7c2278029004e038410e849b00e20f62227c129008a34d40238d5517422e7c087849b0336078c6a5821d046e08e469f838f1a8509d62518d2b008a34d40238d5517422e7c1908323063e0c5c6a590830cf6126c6a183ab08f20e3c0ce8d3f25e60f7420b8275089d4bce022821b1a69128e0238d5517422e7c97d849b25e6011c6aa804525de34d224dc49b094619ea97dc0451a6a4bec0238d55063e078c977821ca5f708dc11c92f99a7e0e546a152f58f161db407852f3808a34d40238d5525ea127497992f782561b5a97ac323062e1b4a979c10f093a009c36b92f184720872977c5790afa1b3a843c127210d4bb60ee81fca5d7080483f82410b014ba62b3824120694b9e0638430a5cb1acc35f867aa187012c02481c290eb430c43a44e78822139c26e487582ba21d41b250c38cf2430a43ac5e104b6097443a52e3827a4b8623584d2a5bf0dfc80252dd8d26429a96dc41109b13bc60f88ef0911b1834446508d8d420ca2322c69108d61912386d19d0e19196e0f8865a90c311ac846464589ca406a321c6450b8e190a26bc53d10c1135633c84d509ae40341b2508d89ca1be4846905ca5b3186c28790dca5af468485790bea5ab0a64628510b8d061c9c88552d39ce63a641c78e7ea5a31fec43250c389c2107486152cf8e7e1bca833c54120cd4b361d8854ea3a71bac8e952cba23221fc85352c986ee429a963c58b0c0242fa962c50b021a129a961d0a70b7a0d42960c29904c54afe354857ea17f17ac85f465ba42e0aa432d52bd8c060dd491152bb86ea093c90f52b98b361b5295bc3c1220621ec3f8843ea56b139482e881910de1bda959c80b072d4ac637386a7255f0adc33d52ad85320e5a955c24f06a14aa6414884aa54f0af407a82f8a54b17ec21652a38b16153a950c5891056189a94fc6a106823e0a94ed0ad0e194a6e09984c6a533054c23791a6a52f0e2c087529593ea27cc27289fc80c316ac0308072a3db1b0435a867a83e70b340f9506b87b20f5483591eca527043c948c0e301c219ea3b4c7ed0ed14a3e942873a886f033c078442f886e173421744238856108c2f146db81761b6c230528d858a096c1b1528b87c20e84077926fa4de0eca944c56b04194a1e05d878d039541961de85fb20c94a163bb80fca50700bc05b873a892315d424883d8a50302cc0178043019e1d3293fc5cf0bc210ca93ec2eb01f107be0f783b488a30e841d9444b8896114293dc51b1ff149e61d987cd0eb949de038806d098d003e07e800f041549d63ab808ca4e70fe41ed52718b8e1754219526f8f9a1dd2936c7cf073140063119000a29f00cc2c7858b229d42c62f490b0a4d70f9c3a552698bd2499e33f86f2a4cb0adc90950978d5a043484b90d8a4c71aac30c821b0b0149863458708865b08ac0198043022e43e2192c32d0cda0c9292fc11f019e11f4080525d8916131a92dc61f089d4966077876f0ec5495e072867aa4ab033c07747ab8ede1eaa929c1e104010bce120802720ee0bcc928c55b0401493e2fd924d8d0a158a925c47b098d49262ae83bca48f03440775245a466022a921c77924831db4077523f8012023291ec0cf247703bc3b592398eee214291bc79b0f251dce3cc8772a46b0e8c80e859b077948b603a922ca467455c3b051ef81e247bc07f5231874612ba917c075013148b604c92290ec148ae06a814501fe1dec3c245598ab20ef2914d15701191c3e80990450e1d489e3e887cf2046404c38752258cee19a419552238dc6488441c87c710f61c3a910c64f0cae487e853921da04a0d4290dc23d040142c685886f8a43308fc0ff52178552485619982d0a4271a8419350fd807a43f2908cb1f09ca2c52907c4790cf548363298350a417035407e5209815e02b4739520780fa0262902c0bb0162348a6c8c031006a00cc6c8520387de3282900cc8f186a15ac65551ff8e9220742cc51fd88d62c6a8fdc4f30a6547e623984a8a3ef03a4016501d87ea40728fac1db03e5295e33f8a56a133426437b51e5857e47928f9c295051947c607891ef8eda1de28f6c6170bc547ae3d782d28d2f0aa434b51e984ae470a8f3c22d21f147961bd91e384ae0d928f0d0f923c145968b284b6a3c3203425b51c98d4247228efc6910e21477610d832ea3b719442dd84cc861f0ccc154830e86bb095c1ae51cd868247328ecd0e30e2216bc8ebc6470df147562eb8364a3a70afc33d51c98d0e47228e8c6170d520f4c2bf51cf83e21a042a851cd856e41b28e5c5890aa1216e353861d10b547261a086d2a38f0adc1a082f6a38b07c41684a118bda17c450851a586ce0ae48d251c386ce40228e0c6f921321c428dfc5fb237b1a3481a45bf8b7e13328a3c67f228d0d761b2817106b946ee154867f0d2d46e62f889fa8d2f14f434b8858a36f19fc37a4825904a21928dac74b0ec51ece15883528cb71ecc32d51b38b12158a8d8ce1d08fa3f828d7c2b905f146b63528724a35717ec1de51a9849e0d528d3c41109da137a8d2c25706c515b62b68462a34717b433e86f8a3371a748cd51a18be21bca80dd01b099a))) (q (q (ReplayFast.packedGroup 6 0x1ddc1e3820924bd1ade35b907683df0c6c6f7821f004e00a461f8c4104023b441108ef5043a15a42bb90771b2a4e4c1d0805508fa0f1c3f3876d0fb607ba2bac3d70632009c32e86c30ab7087c79782271dea0874844857e87af087c01383d71e5e08b4768855b0d0a1a1c100455b843e0c6401383d71e5e089c77a821d0d3a08b47688c3f188241dc0fe8d95043e0c6401383d71e5e089c77a821d0d3a08b47688c3f18820b2c16e80e71c624e2c18d8def00aa014c0288f27086e1dac3ba89ed101e12ec28d8e6b1e5a06846748d3687af0c6418d8def00aa014c10f8017004e30fc62086b707f21b0c36692f520ee3ca477a8d9504423b441eb859b201e4dac16584370ed61dd44f6880f0aea12da1ebcf290636015402980510046007400b8027005230fc62083d707b210e423d8473095212dc33d8447100e039469b89ed0ab54bd62bc821c8af74bd40e5457580a200a461f8c4108f64e341ea8f2d0aea10e49a9867b1a6e039c2add2071c610c66011801d002e009c0148c3f18820b0c2ad8ed1044208b477a8f2f063215ec2bc938d08e61b0c33d457b8ab63b441168f2f063637bc02a8053043e0334792834506821b34794847d0af507be02a805303de10da9cac427266e336a9c9cf23271f0ff41de455b8d42156a9c6c3f907b1156e6208c3f0586156c33d8027043e0b7434282008ab70c0406e855b1b294e2e79486cb1e61156e029831b1bde033407e87790eda156c16580f08ab7087c01381fc8637087c61f8c410ab64e34789831706363bd411382211e5e4e2c768538d8ab64e3c61f8c41044a08ac1198ef51da23cbc19193928ab7087c2ad8f1302564e341a5455b84563b441198f2f187e310410f8027044a3bd410e857725221a1c2ad53938ab64a429c8c6c525214e3e06b938d01c241b29c6d3911e5e4e3410f8c3f18824e3c18b86ab1dea4e2c1108ed0a71f4e340718c3f18824e4c77a8221271e3b429c9c12b27223cbc9c680d701c2087c61f8c410aee4e2c82c5391a71a038c61f8c41045a08cc7688f13271f1a7416e538d843e009c9c68f2f044e08cc77a932f1e254e3661f8c41271a1a1c948538d81ae038432e86b705f14e2e071802725220b749285389843a3bd29c3c075012d4e160d08d36a70702ac046538187f6131a9bfc0b701194df60b9815f19b638c49bdc0b7266f01dc046472382361c8a898c115226203fa921c11324864cda9bcc31704720d2a9bbc3fb00e54dd603a80ab0131018e3948062a6e71b343638dc08e47033c83e461b8c361c8a9b8c22504423c4c1758ed0a4d7011c935536f802e007403942ed83c20b2216ec2ed05ba19ea9b6c69f0d3a0f629b5c2dd04014da607c82df05de19ea9b3c3a3203a0f5430b8580a48f046c923524987fa49229b2c23525d94d8e21d80988e9b00c43a653618062047c1f7874c818b00dc0628072a6bf186c392535d8c3e1122387c375049e1c3a9adc69306ee0ccc89790a6977b17cc5de535984de09ec2f1535781a24a2a3a4c47d01fd09a606882cd01e1098613085b704d1156e2ad907e841f01141f3856b0e921e7c1075355822a035489880fca6a7111c1ea504780d6411a9a8c22103b607da91ec113247941f60e5907d01dd4d3e1fa8447232d4d3601a83eb21f133a603e809699cb33941c88ce8a6970e44635483188fa2f52414c82910614d2661f839518a94d1e04190b8a68b2f9428d8be2a2cb0d048b25343809601349125341829242e299fc0ad172d4cf63118bfca6772e9408f8bfea673044c99bc0cf01f94cd63ab81c70e954cce4158816a647152c6085321a642322c1f48ca098774c8c61d8c20a663048c08d8bb4a65f0c5c10e532d8ee203ba995c0770115486e29f854524354ca605e80af172d4c9e0d08292a64b31c428d8c72a64708b41138c0a982f00d40198c16a6430fc41f68c869933076c64c531da63a1d1a98fc0b301762e0298ec76d01e52ebe0188035175d4c6e1759164a633328428d8caa9807300c654cc9f0a3632a298bc0d11dc14c5605590f8a6271d540e551658a7e15148b24bf98a962fe2988c11501fd4c3e3ef877c979b011c0218bcc98c72fcc28b8c62a61b4c3428d8519194d4c3664e851719354c2e29f854504820802984c46b099d4c1e29f854307794c1629f854122f641cc5cf5303903a1d22980ccad1946146c60352ff8cd219dc1c38328a5fb30845dc82cd18c94bee29f854116562cd42c58b3086a721dc8118352a5ef14fc2a0805f00ba16b2979c19906514bbe6328395189d4bae607854b18b5459611f8200a07b1a042a582d097432fcc5f682cd17492e7e6038c67072a31424adc53f0a8201bc03685ac919f1a24384480b8c36143c802457d86e644e4405839a8af70d2c1809165020109d602182751a35128e2e385cf051d0c7e0968493021d09d613a8687210e34440228d35063e0c5c6a18275008a34d446782cd1a5e1a1483f431f808e355418f849f1acd126e3439086889f0e8c1de431f84ea011469a80471aaa12746b4831f00de01c40878027089e087218fc31f008e35540228d35093a35a424d92f7021d126e13a80471aaa00a401383d9089f011c6aa80451a6a15ec32e8687202e1a149758d4f1a5e152c4ad431f808e35540228d35093a35a413a812d021e035c34390170d8a1a146888d4f1a86) (ReplayFast.packedGroup 6 0x38c406e80db0046033401480bb03ae124466d9229006a3c8c00180bf02523ca428d913108f60bca094c01d002e04cc9bb4003a452000c25b8f2f0052042c06d80dd03ae031473580bb01ae37bc08a80d91c6203340138d370aee3c942ac843b0ec61f5c3bd83c5025203f22bbd229006a3c8c1fa80cd0046042c06c8e3101ae37bc0628e6b0052036c06e81d70922336c05d8115084e3cac28c86db0aee44c2914c0290216036c06e81d7018a39ac05d80d71bde045406c8e310086008c066873b21f227b43bb878f01fe11ec9148f2524be34dc903843907aa0fdc9178f28a4bf042c06b8def018a39ac08a80430052036c06e81d70176008c39d92291e4a0364718849119b6007400b80bf24be3ca4099928387ee01ca92fc0230216035c6f780c51cd600a406d80dd03ae045402180bb21f21e3c917c51b039548a608580d71bde03340628e6b022a0364718877701fa0c044f684b70176009c1df87491e523cb42ac8d37036e3c84183830b1e263bd4844821d0d7215fa2acc07d26c512de014810b01b603740eb80c51cd602ec06b8def022a010c01180cd187e3104914873b0eee15647928749096d48a6014803500663c8c9248ed08ab30fe406680230216036471880d71bde0314735802901b603740eb849119b602ec08a801d004e27b43bb80fd01fe0c0423d92f507aa370c21c9071240e02fc69b41d787be0fc41f18f2f03ae3c92248c077005e02ec08a8043040348a43a341d7987e31041f483ef1e46124479440c58216037406d801d005230fc620812f1e4e075c9b780c519b608041f883e907de0f8c7978f231e523c94248c559092219ea100c0d91c6201dc01782008aef10e423d83d48403035c6f780c11a6e02a4021802326fa1d5c3a9874b13da3cb408c93631e520f5c79241d79e4e042c01383df03ae3ca41ff83f707f63cbc7928f23074203d49be87570fba08041da41ef8d721b1483b41d787be3c9c08580d71bde010c011811903ae3c941fa8f23006a3cb48cd81ef0e8d0c6e06680ff0ef207be8ab937c83af042c06b8def02323c9c06681ef0ea64df2094c3010aed042e917925f025246d40858f2f03ae3ca41f9831b1b2a008c066801d002e1d3407780470082001c3b88f251a6e1f7c060807307ea0ecc791525fa36a075c794831b1b2a39ac793851b019a41f2928d313011949060d98d37015a067473552399cd6066469b522f82163cbc0eb8f2907e60c6c6ca8023019a37bc021874d236b3cb48cdcf27017602c49c28e6a897343e440684b8a11f0334104500f9e420c1c78948eda4721cea2bbc5690ad64e22100c5470a96080476841d782163cbc79383f103ae39ac05d85771e4a0fdc18d8d950062008c014900f07aa10e48478def01be38c44768d37008246d4903508f8176008c06680430e99403e2458f2c91db111c79648098086201e87c86c38f1e072a2bbcf27187e31042bb8def1e621ade35e86b1252115de023810b1e5e0f9c6ca80310636008c0eb8e6b01761cec3bb80cd01fa0c04023802302163cbc1f3831b1b2a00c487c8771019a03c4165833311da3c4a2bac5190395075e18d810b1e5e3654011801d002e04dc79383f103ae37bc02185751e4a15dc062807319b602a406092831a6e27b421d922e8aef03341fd928b1e4515d679683d787ee04dc245908e83af04dc00e801707ae3c941fb849300e6075c26343d781be38c40858f2f026e0c6c6ca80310046007400b83d71e460fec062807319b602a403b855ba4d649d21ebc0df26ae38c218dcd950226047c08e8def1e523c4c18ccc3f18820bbe35c93908217365400e82ef0216046c08f8e6b06323ca2179c47d1e5a4d3c792410b85de00740858f2906324dca085c0cd1b2a03bc3ba880f021612ec1f78f268217042c6ca8023019a0c6c17782f31e5607240bd8e6a85e7145479342ef9b2a0bcc66d82ef19b6365408580cd01de1dc43ac8c3f1882023403b8e3101ce03941eb84b7a3da3ca21ebc0cd00460c6e9b08f268217010c0858dee86330ffc18c42f3823e047479486cd1e25042e0138029008e01141798f251dea042c1fc857907b10bce02380451e4a4bd477a42ef816e3c9a0f7c7770e91008e0f78f1304663cbc1158ed1044a3bd410f8027187e310401182f30aee1a8410e402383de3c4c1198f2f04563b441128ef5043e009c0148c3f188236549248f2305de0804928854707ae0874161802323da0c040f78f13044a3bd418d8def00a601440668c3f188219ac07390831c620a0c69b8ce9092f40cc07e4023843e07bc78982251dea009c10e82c3060208cc797831b1bde0154011801d002e00a461f8c411e5212dc792938d08e61ab424b84a8896f0e8492f930f07690f5e0f78f1304563b441198f2f004e087c177859b04010c6609b80c485df07bc15e906c841312dc920880883df0c6c6f783d71e4a07bc165820905de36542ad86cd1e510bbe10481ef057a0c6410f8027187e310406e82ef26e219ec77a85770439156e23e805500a610dc3ba880f096d08261eb8319043e009c797855b044e3bd434e821c83df0f5c18c821f004e07bc797822d044e3b4477a8201233608720f7c57507ae3c9418c831b1bde015410f8027005230fc62086cd1e5211f40f785472336087477a82211da2492479183a10d6e36541da87d90fca)) (q (ReplayFast.packedGroup 6 0x1c9433584e08843108421485e2a3c70e0c8f153cd881a43929e5c5c70baa10b29e4c3fb07794f1e2cd93c58d3a1602815c5fb206a40ac2b15009870240229e1c0570ffa11829e0c6850b3603929dfc13301f14ef602783d100594eee2ea84e0a77341bc1458293276f08f49d253b58bce162c96392a9239d1fee3fd8848a767091415251dd8d5647729d8c04b009207021d6c3ad08f143b687685e109b94ebe0269134a75b052c1b053ab8b1242fa9d4c5eb04c94e9e2178433007a43029d2c0c305494e8e0a5939890eb057427c8874a7432014241539f8a02029c0df502b83f240aa974c56725d207f29cec14b23c94e6e88b8570a7330afc1be8364a1cb187c872539786ee4b7286dc25721b5463e85a846b231e21da9cac83b10914e4e9c9837506e62a429c9cac706ee29ca804c25720114e4604f844aa71b1a4c8099045214e16f4886510984aa085c0f34443a4c63c2c1fc91090886137a9c5c5ed0cfa15429c4c47508361362946d28d03fd4e162f393770e8a4aaa9c1c60305324d6a9bec72b0d361c7a9bbc1f1049e4b02887c61924c6086c2c4910ea6e71bcc432904506ea1a4c88685bd23394a1643285bd25094dc6785926307ab0fe41ea536f8f5221c28ced19d214d4aae15592aaa29f16448a740618b52018280cc6df20314a8e2f492a28413047c104420f844e083a9b4c13126d141f608d907ca1231a4c848504d87e641326aec5e91ab944c606a9130a56f04540e55281822a4a02910c60b256d16e62dc9220a5bb180c96e4fe980763fa2079c11d01e509a608e82688ab302c42ac536381624d8a9b3c3f526cd1d2608c8748a6db02ac9165289844e4a220f9c22b03e548d61fe9234a6d7031c91c4ef586da3bd297ac23b25e947d611091f4a4fb04c493e52658682499226bc60909ad4d4e11e81fea41302c49045205817a4812508c5e914212176347885c90a3044c428483f874e20fa9a7c243105d125e398849684eb010413a444f87ea113a405c38b10154c3e1fd9306a32f0fd48cb44658b961192840c3f5210141be01d906ea597187c0538292a1230de49659090a03314f480c90d49e5b0af479652a3a33a4b72921d243164217ac4fa4f2b8d363caa948c1cf039a01ca942d04506a1497e2d183baa4af104427684dca4ab2a244d08b1ea48727d42f88b230e5e27d42f78b1d0be22c8c920c4f72315487e2d785b7243d48ee3558586a257090c8955239847a0a92914c23d03f946f607283bc8b0b1aa42c251b5808604643a551ab83fa46f40ff519b80e201ac30982a4a2e31a742bf40998786003404c50ef897a129a857c61f0899423e068811f01dd413611981250e953fa683793650d1a0eea3eec0350fba1d2c00383b281e70b340794fdf80420ef2797c69f095d3cb615d802c97131a945c44f2b8e5243ba792c61d071a1c7a77ac4f724c105460a88dc3829e42e26aec299234213c68578628892f1a0c2784291a40e035424b42898522175c1444cdb8a7a180441d4c418b36498a528c25706c1233e2fc88ce91db21dc81187b28faf46ac21943198bce4a8a177cd5d1fd210ec7ef41298782162c60440e18a0a413206ec0cf2485008e08992548007038417780dd1bde035c6ca8023019a000c79280471e5a49043a6400385de03746f780d71b2a008c0668319000634dc020874c800700a40018071025211ec9a98f2c863303746f78f27017602c491c412985de03746f780d71b2a00c40018023019a03840948f2f047609041238ef51da23c4c02282cd01e21dc48da90f883af455c99b412981ba37bc0948f2901ae365407082ef211d04a62c481291e4a03746f780d71b2a000c0388029187e310418c84931e260f541ec936d0c2e4a442c090170d0a1a1c11a8f231da2152c1668a5081c303746f780e101c600a40eb8f26825303746f780e101c630fc62087d707ca0f9c09447d78fae34dc06e8def03663cb23ebc0dd1bde1f5c0568e6b033a3cb23ebc0dd1bde037c718807d008e0bbc06b8d950062008c3a58763012d0bbe06e8def01ae365461f8c41023e047479482ef1e25037661f8c4101ba044c08b81191b2a3c4c0f78f28896f1d8c67440dd896e3ca406e86b11e6103763eb8f13000612dc79480fb0046033461f8c4101ba08ec12086c11b863b4483b8d95059a0cf494287b881bb1f5c06e847b000601c403684b71e523cb447680dd1e5a1f5c23d800300e201b425b8f290d7a131c2948dc091db1b4429384c68faf12dc9c540e781ce495a25bc0dd08f6000c038802908fa3c9479683d5088a0f6425b8239048e4db42c0457780ea4e0a25bcf131e5a000c79383ef0046010c8cd84b71c6203646ca803121f21df43b880fb019a03f46e182351da20b3421b44b781ba3cb423e8f250052000c038847b07aa3c9c1f793531a6e10e48cd804301f6008c06692070ec61dec3a580fd00663b4411f82351b850c6e8b8877e81bb3c9c06e8113022e04646ca8f131e52310461f81ee81cb17ec2b140dd81ca365406e831b1cd50bce1f880ec81cb033491d40dd8086008c014811501ba38c407380e501b236540188f270176075c47641299e5247b479740dd81ba3c9a085c1db041503760218115019a4c443be877922ae008c05d91310a323cac06293951e45031601a83e921f1000e79380c51cd6042c06b8def01b2) (ReplayFast.packedGroup 6 0x51f41e68217042653c48fc92c5095202141e48679051e213c19454f1826e01cc1fb844a879b0e1c285909721b24b2c1e6825927c551f6053861f019251f2964c693259153be32586f8a9db29c48e88a74a9d71a6c3924c9984423262007c77b0f3a003aa74c04521f1539e34187028e2b072c38a9338a9cb0fec01e8049018644aaa71c6c5091219ea501c0ad256e280c6744f7b87263deaa70c11f01a203b2a6fc77101e11e1e00a878702850d8612b814b06c152462fb90db0cee4484a2c50b18c0a42c28a3d14703e2524443554dd8c2243d2a6dc1e904c15366235905ca9af4fa443254d5a7162f5c8d154d3833e0a32a68c5f70c81533e067874ca223444489c54c588d616ca2c0d0a126ca1602a38c67728e14fa637093e8a8b31baca2c53fd87da50729f2c5fb27c9136e27484da8ae31a3c2b847218d4a1c828e7c5f71f8505662ed81588a0f141c9fe485f8bde473a0a9c4ef06d6054c1b18665298a217aa66c045251d450e2f791cf03e2450aa65c11b0e9950fe351943ea99310cc2179271081e4e3c87a54c78c2643d2a1dc5f9287553162e687089043208428e54c38c0a115c31254c18c021892915c07d245547be08980cf23dd52fe281871c94a73bd452954ab8d5252aaa5ec7b70b8152ee5eb86f8a64f068c993409f813e032aa5cc611089952de22b8628a96b180c31252cd8c7e10b42c492cca38313948e04311808a010c18848378f2a20daa59c5ef14bd52c62808534a95306bc0c5545da8ba52a2a56c61f295947ce30f80a7040e47caa57c3f30e9552b6053828ca9570f4c2574a3f8c1628faa53c24f294d52a630590a6a8c70ac41bc9462a94f180c84854a58d5218642c054a389e614d2a50c5cd09b9527e09e939ea93b052405181bea93702440a4818ca93302442098432a92f177c14754958bf64304a4a802c824f049c0875495877210b2a49d21f23394afe30c92bea9170074a4552a38c064a8aa48c7af05a1523e2fb913aa91b17a437c548b80b603e281cc5fd207152260258049037147ae8f5886aa737093c84845bf90d6219442c88110b7d200e9cd8802a90f053420b54858256043aa41c257275b0dac9d640e1882213ac0704847908e410e82190b4a903180c85a47a58f4a24caa3fc2ab05ad45068a082d6a8cf17f4a33526186da4982a3ed0e528f717841475479a08a209a345c68b06da1c129ffc6130dd217dc9ff5477814e0702816d02d10f14b6e27692daa8eb085c19345718c0e15c2412c2ab104a499aa39d43b00e551c6330853f20de0bda9f1c2c127c551be0a69078a0430dd4810546d8d4a19eaa14c70f0f41105e20b850709b941e62829078907b182ca2b42e185c219ea270d023285220f226cc4d902e21382a35c4af07ee0ea2a34d17921a940663039018a0830e1c820546789d61c22a32c6110c7d518e90f9372a8c305748f250a58bd64292a2fc3871f055176821905c8b831f1443c92c28b7317042dc545b82e205b421954598c2643a2a2bc5f1233951561fe9306a8a73b047c783951ec54fa629e840527d15146373861d21d11c862868720885314241c2815d08514376352850d21b9513e2849257829a495a9ffc41109da11d68d390eb08ea11dc9ff85e29f8710342184f599f860e4c7ac544d83721c6c0dd52df819e044c96f544b871a5126287935ea88f0e2c84d5445a4fe0a3aa21c1c5031151061b5835e85f30adc07b833f05f150fe30a857ea87b143439251ad8c3a0e348d6543b807a00ec2b35439870a47a2a1bc6a50a1a50d630e9433871a1c92a18c411086550be09880f8a73314f43048405107140c62f9863f2062158a6e1c86b2341056633482bf06fa4e640ac88c11b8543ee0e5804521f5412e14a863e8b671b741b982b10d3216cc82586f290eb0df443a542d86ce0d7a887c387221d50ae28093cca7133cb433d4443a6e2110c9c454298b82195c1a8475b867a1d6c04654278e6e1d4aa12c0fb040e0cbaa10c5892841508e350868706821b52a10c3310da9507e9fc8f18a83b152c1da541b87e2201aa0cc68525d1505e1f8874aa82b198c26f47bd87e211823adc7bd0eb50d861c08360a82728542c58a18a8230e049cf540f8cca19b436a540d872e0e6c1f88233017604844035111a2224682a05c33305a550262c49262a80f01340278586a7f34fe479b52ad8c3a1c92827d1a1209e4ab2a02ca030395494603b80b324a13a6e1c783951d354b7e8f880fca3ab0344078457b81a2046c2bd437f857e0dfc8ea92dea7cf07449f3540389ae1fec31353a18c0a189a3a8c6950a7a10141e093a10ea1500609083f10db54f5e29e93d68e7b1e7c39e5109858244228b3c0290056459a9ffc25904aa00b29fec41721c94fee10b9264a38f1a1c8e346b38d664da28eec38723b94fe61c88e74a7ef0ec4044842ea7eb024c9f9c09d01954fc61b987b2a7df0e1c9f344db829a13e426d53ed8a7a182441c53eb88de19ea9f4c60910754f9e27e810d03794f9601583b925d14f8e161802ca7c30ef42174ef58bfa3bd29efc3951d214f7605d8f50a7b702ec89853d9870e4e7a273c4f9029a139a959d2b325554f5e34a88588f331e6439e53d58c2a1a8c2c053d38e964a1a9e8c2990735401630e838920094f3e2068432a0570e048f44a5187062942346c68d205510a61b285d70bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c57f89ab097e0fdc5a0863f070e0c9c1039545142a42bc420872515f526ae59b92f3268614fc0ad86690cc21624368873316ae2bfc4d789ab0daa18842e886770b9218fc14a8c5d025a285442088710e8632741f89133064e0dc41cd83970176071c11991fea26714fc11b9132993b162462f8c9d04664c3c9908c7102fa2ff40e481c723fd2bfe29f89ad15fd44ce1519132a5e716242e4815b0ba218fc2ec85c922764bcaa5dd16d10e54bce1a0916502b6162459b8ff70e661b2c14a833125e621cc33b88710e8653a452e8397073a0dc4a5d54e990e21d0c33e85ed0cee0e5c1ce837126162834a5dd325261a0d761ae836ea61721ac3d7886d0f2207c460e8c1b0aaa0b4416c851b055e3b82979c53f16ae298c50a867f234221c43a1839d264a05641b7522582a20d8a7fbc5d10b9218ea62ec6690cee0ca41389224987f551476d4bf997f22fb2614d32517e92d265a48c1096a317442e4863e96932da40f88a1e95ff138c272815716a1222634a856e82af15142a181568f7f52ec2a745ad8c02181457f44f58b92198427a415b82b60d0429f85412a7914be15582d08a5b1724330817902f61c22292c06500be19a433a86770cde19840bb81651f99056e33486770cc214b40ad8ff68483308c628825f170d056e29694031692150429f895b166a1b1c9798c3f0a2614bc3df8c4b187a2fc4624812501760fbc25d880d02b616b410f824104763034613803329d1056e29287310b1217442ec83f90892056a3dfc52f0a260c0429f854518521efc05c829b072a524c44447bf8a262ff45f98bff07de08bc092833d0f7e203c25d4c298a5e144c165930b053a0a6c44483951742060c5fa4889981e31845f98c5f0066048c1f784bb101a43e4023804511123174614823b20bd30fe39a92f30dfe2d2461f8c55071e0e1c63552f3a5e614b2a01c53f0a8201ac03485aca5e714fc2a1938f21d71764858c5c9085941ce30092d69693150429f852d048a41cc57bc06b0549056e33a853f0a82138c292815b16922d8c5b48afb15ee2d042f4940296932d245b68aff0cfa42c25a4c5e70c02189c426884b10661cfc8d18b0309ae2d223dcc29913fd14b697d852c82af055c875452da5e614b460287b90ba2176c1c3828ea5df097c04747b98cd219dc06482a5070e084c193452d98ca14b4610822b060219a433b812125de0e446408271065630dc0ed820b0f361ee419e82cb210e4bf2979d5452a9e19a433b819f25e5553e9778c04aa9b0dac560554b8c463142aa4c6690cc21b4436a87350a4e4bec659452d8a7e15142968202aa8f1b4436a84bd0e6914b629f854526a614b2aa2c6690cee09dc13983268a5b14fc2a281ff0cee14b43348235064e0cac0cd9413a6922fd2296cb350a7e1504296933d1972314414c9412a67b14fc2a29352a5ff17442ed838725fe0664147475188d61d42296c36d0a594c16602933d17e114b633486610daa17642e487350a5a130c983842c943b07c450e4ff79fee1b4c193832b07fe066c98255438cd2198436851138a7e1514a49493385561a0412781f11266444c16855418bb21724219553f8da60ffc839534781be4d1a7fbc6690a7e1504330823b0da60ffc2d64c4398b2310c1ca8bf68ae3441485d85709d833b047fb851b1fe154f65278b3113fe2cd49da8b2aaa771b147544fed8a32145c7f655398b5216ac0394fef9fde358421d8fe09fcf3fd47f3843b1acd3cbe027804b08de3cbaa9bd105158154d602f805b098d54ce308804f009254c6206844c8c2b18543519406a2371a0c88d552f8b3a45c2894c69306ee44a2a96c4e9082d4b46025804f095d24de49c893700591c96968909488530574214866d0cf21c92a95c3931f314a0e0279282a2bf1014421915f212954a643b902329070dd495553898702520a92dc40d24b5432632686f2a12b1a5484a44538d0e1ba42ec841d271110660bb82fc814b10640528452a01704348ee465788d61b8c9eb834f27d1195629d85ed219221ca327c6550c92193c32b900aaa4f21b4a92c79110bd4dce33e9372a43b093c1ba87c18f825494326921caa4b429c32387c0aa470de496e55218bd21bca961c2b10d264b0aa8fc64d06ad1a2e2fa868aaa3b206443e881b22325412a49c24103fd096e162825b06c94fae12f8b72a12b182484a51b38dfa46cc31352858d221c3232cc6e927d5194632c86510c960dd490f9493250a1bcaa8dc687007600e417d4c99808a3262a8cc1b305114eee55694d915711c969dd8724aa2f196426955158762544e2168185086154462f0842caa1f3d0c2a58ed6907b0ddc41e550d84ce02d4131550baa16148405c80b304c9542e05e80b704c9467e408919eaa13498c54b550786ee208aa82c375241b438c38885bd24195096a128482aa071424a1a51a7829a469a3adc0b3038e1d6a8f8c0cf022647c2a80d11910fe437a401c803090553fe30190e2a9fb162c26b54c18b165302a31c69328c518d631a85e2a9f7011c0228570a2ef45dc3b554f98bee5162981c60f17d5165e9818596a9ef1a7c36a4beb8be62faaa7ac0c9054953ce21d8e1aa8fb19f48d051018bea1cbc3419100a093143c82452ad871a1a6c95652db8b12217a962c46f0a0a4b6a1e6c4e523450f2628593cc810b0434356850b0c3e029c1c390410382) (ReplayFast.packedGroup 6 0x15245e480650a7e069c0cd81b117be504c5fa8b9300fa09c40568c2b012e1d8c3cb8c2f14c629bc51b921b0cfa304488891f4985f19dc60bc53f0a8a19849a982f68a9330540328c5502b219dc29f85410a8a19841848c2b043a415411d82f7182231dc4e88a6314de28dc2a49110982b01941998c548483012c026824096cf13cc39a452b8a8201940ac86770a7e15143308c5518d60ccc53482f720aa30ac1848bc903364d4ca094419866607c4607424197920c2461540658482019420c86690cc24c3c36744198832056441b8241052e30ec032930f260e0f7c39992fb186e30846558ca1008a00cc65985130a56301409180bb2295218e03780710695106620c815910c601bc0388ef50695106620c8b3696a32ebc646495b96ce2fea431d30700c91066032930f0482341c032853f089e1062292c52507e60fc464d4525a40632aa20cc7350832149414a824300ca0cc40ac886312b60d2a431c5410a7e2d8c0ac8aa50bb652ec1b8837323862b02292c24116a1106639a8159106e0904900852508322ebc1f280470c42056441b8241052e30ec03285d10bb219dc2e486610c7e090c983806f069610cc431905716cd218e091851b017626648a444198ba21724120873500ca18fc1218159106e18845d7930700de0d2c14b86770cc2218c5b3817d08312ebe650856b18652d9e5f7856b180914960329307191a2d9c2138b250a362fec649819d034214925b3cc910a2a2c9250ec05f260d256e0379306917b151429f81fe906f15042a292f080cb01942ccc5d90b92544a2a6cc6d182230ac1f6854b26a220dc2cc45398bb217240c0842c80cb019414b853f16564c8c63642978a7e151490c4065848232e436582411916056433b853f052e256c29c805f00ca01bc1a588bd05ce30845958a91166e15344ff9111158e266e0a890da852f090463b8241047230dc0228243189e08fc610821f191632ac1f580350a7e266c5dc8b2b13fe07c414b825f29c22e140b68be6933708e461b80450486313c11f8c21043e0fac174908702ea05fc5ea8c05170a046405c92ee8a7309042a2853f03fe308429c8b2b12f225d44ff81f1149e0d2403982a316a1256e1208cb90e5e14e62a2853f24324bec29c88bd848231da29ccb35048214e497d853f0a8230846458b2b16622cdc2a6860125ae27fa29cc53f0a820db4a9e424182b2091c36686c9048222f497b895b280643f41a5899b05d6230433b86610302415c29c499b9336091c0ac88bd12b614fc2a2867703fe41624cdc247117a256c97b940321fa266c9a788c0933722f497b9403048e256c87e815906960ba417382cb0d9214fc2a0917b07be1b342a2821d1846266c6518c51175e02f46568c391776047c14c8c98933722f459a493396ce287453648e38bb619dc91248bd8d921b3445e86690ba2176433a85410096012402789b9089a12ac49e8c97130d22f629f81590d9222f42c4897513fe2cac5489539229a0d2452744f58ba25342120c6c902b2162429f8241133626745ab8a9f09ea22f4a9c834914ba453450648bd8ba21724151864089eb0904a01824716b61b2450682a525a9090636486cd0a8205642a28247043a17442ed9301264e32d20adc85f28f24aaa0acc15902b619843978669048213d49a18c5d0da21b4c09688bd054654e245ec5d90b9244ea27ac4f502b605643978ff689eb090445e834106620a5433081590b92056c39787050e0614fc36684f502fa0dac9808ad716ae24cc52e48bd82b619840ac872f11c619a445e88bf1fee16a43669169260213d450642418a8a14fc0ac815b0cc21cbc47181ff182a09044ff4c158b92198438281850e052d262e885c90c7e1b2432048c18bb21724218420f84ee0cba0acc20f02b223041a0836f18ee1b2463c48c18cd219dc1bd88c1182d1c965b98bf104be2fb21bec8bf117a05420acc72516923054a0986770cc2321417d815902da47941b741598e4a19dc3308b49182a321417d941306de05645a08c2f17e20e441be8c4282b322f40ac4c85a82617642e4818318fb05fc2194c2f872a4fac5f64c15841e056c6178c14987f18e46334c2f8e4a4d0c33b8661185e0dbca8d82fb02d203d40bf8c3e985f4d0c60bc15b0bb24794a47815096931c945a48c16983f19dc330836f02ea0bea60bc15b25fe083c60acc770c7231e2605c0e91f9a024485c4b498bb619dc3308b4902ea058c17d8bf986ca0dba5a4c6770cc205d417d837b06dd2d0661e8c0f04be2dea4d7c53f169214fc8148865182241140f892ab15b91c960ad85d10b92444c99e863e8b2f084c124420f8e4a056c33486610b124bcc36a85d10b9218fc62e812d0b2e26ac99e930f0ba217242c4815b0c7e4d0c31085d9041e08dc151913b00e5083e97585892642317418086690cee0c9c0cd820e935715042a1849307b1165e334858925e6198436a85d10b92056c31f8c5d0e4a1884180807107be0fec1fb89af135609c40cd933d25d6083e1198c1717f2048457f8045041e306c60c80bb0ad6165a107c54b03b6321c64280bb041d2bfe605854b185d26ae29f854503fe26ac97549af8bb21724271842c935726bc2a58c8918fa26ac63649af9822305460f89ab82fa0e445fc472582b619a4330858925e61b4439986d526862cdc2e885d90cee14fc2e4854116c6)) (q (ReplayFast.packedGroup 6 0x2f4a1fec3e301620ff4534d54102ca05f40bb930f0a7e150c983938f00e229a49b68b7094d300c4020853f0a8a07fc5ef8b7d18e631dc608807d011a047c1168c2487fb05ec0bc8c7481e70f8c05880410b32172427180f314d255040b0817317465264983803d0a7e15142a1805f00e20ff41fd802d03fe2f9c5f280cd17b6047c116874c94d32f6429684e32a8114b60b68bf481e7138c2ec83bf0ba202542268675027a137c53480f309ca2b8a079ca690a2a138c2ec83bf0ba2025422685c908662bac03e853f0b9215143308ef50e061c24296820302fe2ffc5f68ba526c61d8c3b780f30d962fca534c3e3016211843fa89ed0ab128de2f6867d21ad28a665c954b1945286629f844e942b40cc42849e3993e10ec64947bf8cfa17b43df49ab87ee26aa4ebc5d90b9210d24d7d3130aed26b69088b2e8073012401c49098ed627b4483c0ad19d1022e12f8077016a022a482c23124d516662cc8c6c86fb03441be48eb8bb217240c2842c878f0c0499c4013a51215ac00983c68fab11ec428454d81564e1a20cc0bb039503b606780ec86fb046c0784363844a0c2410542418faa43520acd34b18a901961b1824106e205642e885db0a82019482a890480cb019433b866105f6546c120837102b217442ed8419009a266c1be828e8833019433b866105f6546c12083710ba2176c149804906fb03d450c43638a9a019433b836311d6152451b43638a8a14fc101854d120e176c33b824106e20d941b18065121210641be49098a7e26b42a4490786c6019429f8add0832278a482d33d05151536120837306c513d633486610da21b4c099953886c70564548424180ca172433083630a9a2e7c63c824102fa1c0a120c1590a7e09045508aab0a9a0d8c5a085890cfa150455284f5155241cc4eb454d848205642a68aab06c619842e490928a9b0d8c03286690cc21b441b1858902b214fc1208aa10cfa17b499e899b052a2414484806518ce308c61c8873194608ac0ed886d10e21e443a1854f07360fa409080bb22e50d8e0ac853f04822a844838aab0a9a16241b1887310da1e449c581e900ca19dc33089d70b1a217c51482fb02ea3212483c36302b21534120853f154215144eb94930b1a241c5e48c0c920f09040ac89d705321cbc554458d8c7229ba1b1c54d02b2090429f8aa100ca19dc2a2866113ae524c17b83628a9b05642a08241154a14fc5508a690b162aa4399872f153e2aac50a8a9b02b20904483890b11c605641208aab0a7e2a842f6867d0df221c43a1866900ca19842a08aa50daa162c554858d16d24c3c9a4899b267a275c4d7854c95370564483890b1535285633480650cc228525b4c5d10b92412c1cd4a6982b20904483853f15422da455589d718ee29a46108bc983e20db45144a698a7e151499e8a6904052da60ac82410a7e2a842f6867d18ee21cc43687912716153c0f48b6902b214fc55080650cee198497e8c6914512da61d88b689537138c272815715350d8e6528a2884830d8c12080650cd214fc2a186610da24e3c2cc4a638cd214fc2a086612a7e1b424cdc5410a8a08dc10e4549933601342e885db070244d44cd43638a920d8c5318a6f181d298e39982410a920d8c03286690cc21cd431c8a158daa4c3c2cc49338cfa44422a4c363048201940ac85d10cea176c33b85450a86320c49988eb142a298c5e48549051a06ac05181b1005a03a407a8a4e8a930564032854120aa152460f954e981f0194aa44bc99266176c2e88c830cee0194475899a942b17441b185c90b122d0450a863f0e69266e33b899a91d7546c4754b698bb217240c1817f086929a62ed85d1190619d433b85410a8a150c82a82f1051a0a2c05181b1035647da50cc0a3217124ce1b180650a7e1514165893316d2080c20c8a1e9267286449980650666319250cc669126601943308a190daa0aa41998c5914d221cc43587af207a4c3c62d4a698a7e29a25a0c0652a8524ce0ac858914c60e044994a6daa4e21ca01cc0390a8a150c04180d90059298e2e885db051615246404a19869a24ca50ac73325f524ce165836306de09021b1c24106da0904032836318b2298c53689330e5e1724330870302fa2e7a499c53f142a150450c80650a8a080c60781590ba2176c499858b18ca15241468c6700ca1bfc363873118c228340cf8c6294db14fc50a8541143201942a28203181e29b4499858b14de3192536c065187e0194334872f20f5298e29f80650a8a080c1b18a6318b2090420c8bc91682305414a8a6c982b17442e4863d8e5e18f25a0c53f136226b42a2820300ca05642e886750bb619dc2a18549182a2d04146807f02fe05b401681b101d130560328c3e979314fc03285450406303c499806518b20a6429f8a6da56629a61c08adc94c70d8c0328a630e5e319a531c53f00ca298c4e8854114d229b42c5829918ca30f4537d40327650d8e120854109ee0d8c1998a6886c7172433087030a7e0ccc1b583628a9315042a2852b84760872120c52b18d615241208c150cc2172438280650ba2176c33b853f06c60bdca38933d29a6504a1b1ca3713a2298c89c872f0f8e29b441592c68483019462a824106c60ccc537454980ca31541208549179246044714bc980ca0d8c62a824114df23ac47143638cee176c1b18c550482546c0a84549982a) (ReplayFast.packedGroup 6 0x1962cc853f0a864e3c01c8599261a14943fc88bd00ca03cc107808f17322e3c3928123006608b402b87fd172e1fe4983806b07ea119c2308621054a055a047c0390b3200f42e485450a86023c0919331022a2f4406b804b293200b2047c20f007216643fc88bd00ca03cc292930d007a0a5c0478c3b045a01345738bda811f16643fc88bd011e010401c930d100d023e019808f0a5a059c5ed420f807201940798599261a2e74655812303961e244f6930701360fd45a841578c462e4421d8c4480cb166401e804900ca42e403f954082a3011c0228c3080cb166450c930700ca05440a38039261a2a8468387f9117a055c5a482731876083c06b9331011e06cc64f8c93097232ca107c2730cd219d433b80e901ea083c431415780d619d433b85c90cc21cd43848ef5054a218c0ab82fd2a8205b407442fd8bb2172463e41578ba2176c17f8317051505462cc8a1902a2012401e80391a0e4c3403287290e4e055c29f81b315ce143404582fd0a66162c58e453380724c3459042fd8a8226b459c8a6f1921054633485d12865019601c81c50a660544281806482a316643fc9307007228646838731261a15040a882fd0e662dac57b853f0a822d844da8a170532313c6258c49188a164c09184b9817649ac94342fd80721664683930702a21ccc03587f9117a1494986853f0a820a9417e899f1346283c5af8299189e312c6068c49024612ec11680bb21090bf62cc87f900722a8468381510e660cc445e867d0a7e28442a089f9165a4684827837106ea4c2c56091e9149105465508d07220a21ec43b87a70e7e0bf443985990ff20124399803d0bb219d42ed86770b9215142a184332932022401684b911c605441b2817f06ce0bfc07444b98a7e27dc55f8b27049e0a649d442fd807207142998aa10b32341c882887b10561e443fc80490e6200f445e85250bb219d433b85c90a8a150c33084b908665264016859101ea0bf40b681b301d11646399859114d64b1c4e745918d02407c18c8a1a897300e4882887b222e53ec41586070b321fe4983873100d6286498687330a7e2d944d38a13054a42fc14c8591189631246228123017615ac25c8c2708fa20dc18b8bc48ff301c49834725808e28645ca452d806600bc5ba429780720806a028ce881e702ec99f408f806200cc5d3408b97ce32845ea93db195620c464a40398b3200e4045808f01e605ccaa040f3807a2da4aa0408f807216640458177009200f42a2854314d2028c016408b807203cc2cc8aa9143a00f433486750cee19bc3308ae7172605e47e6819d173500e64f180f30b3214fc2a18b8d271e301414b8bed045a00cc024803d0a8215145fe83f1011e4c3c5ff820117e24c1455280bd00721e5c8da8bbf01ae42e403f8725011608e4997408b97de47d41659086807302f401c8bd90eae1fe4045852d1801022e213808b16e514b69878bff0a2a119a100d30f0cd2198436a808f0092150c2a2803d17fa080405b8b7300fe00b406b8bbf261e2ffc2138c010a2a09cc06180390cd219d42ed86770a82090c83883f517f6256c255847d167214cc28181b700ca2fdc1b283751581080614b8bed04e62fbc047930f17fe00e46028bfd07e208b40198049007a15142a1820116e601fc01680cd01ae2efc08c880c84032fbc0228bd9180a2ff41f88bed045a00cc03b8201261e2ffc092811917e62efc84382e917e9023e6028bfd07e22e942968b73016e023c42a811d023e2fcca728bfe90ab0a5c5f6827317de0114602822d006600f43a3915710aa4cdc5ec485584e62fbc02485450a86020c9a3802d177e0334406d4cd061609dc5fb408f97fa14b45b980b7174a30141f8829717da08b40198049007a17442e493050c7e1c9445a880d268e2efc089808e901b22d45b98ba517b24cac3ab880d0e9514b65d2852d101b047c5cf452d8092150c2a2803d00fe00b40668ba517fa301414b8bed0cee14fc40680bd17e209cc5f781db0a5a4d1c42a8ba101e21dac3cd928916812e861658ba117ea4d3c397836e8a5b19d433b852d01d12036602829717da08b40198bfd07e22ebc87c880d084e4c3c60083f117fe145425d4baf8a7e011c5a04b9fa61e2ffa552c6690cc212c436a4297852e2a925b4c5450a86012403f8b6893c7166498789e296d300b433a8677033206540744a69809219d433b8ae7033203a24f1c59928aa341a079c59901e629a42cc93070a8210e484089e300be02542cc8aa9007a19a433a86770cde1984573819d18152d46650843b192929a62a0843921022fec21d8bfc81e7166429f80f314d22d062278bfa95cf051c9a04a698b3214fc2a1938f143229a40bc8c6e94d3286464a8a3d07e202c45344a3d8a7e113c64640f38b3203cc5fe8a3d155305cc0bb9540947b515465083e7077e174404a85db17662aa451e8ae70526266c180831701ba2f3a573c0950ba2176c1474a3d98fe17641df85d1012a113462f8a3d071e312251ecc5f176600f433486770a82198499e8c1b05f60b3451e88c9175e08dc36a83fb22a12aa65d985d90ba202542268aa904e22d442a08ae695533284020809518924ca41188a9b03362f3a552d30f154319a433086d49537044ca6747678f3e1d9a1fec317106d03ce2cc80f307fa30040588427245a2dca1fec0f307fa1662537cca708fa))) (q (q (ReplayFast.packedGroup 6 0x401435381b3065d29ae00b908321cd29a6305846b080a517423f8515087d29562fb888c8fd310349ac41d7805e075a100c0ad040102663b287e901310b7e11c813105be0d2a524c3e9006a02ec0908746947b04cc07c868724fa0fec36686b9237a0e9c9b44a1d82660fec26386c50d721b340f7936924fa11c48de4a1b826e14a426386b903de12149b44a198d421b52509c6ad021a12aa508c0a70c3e0e048c140a5802e187c35483d30b0e4d740528219082a11cc08484ae941f0e541c88f3293c702cc99b47b187d20fc47e8463d806200bc66142d196560aac392824f165607c42f7858913c60b443d887a704c64ddc14a8b350bea184c31e42d185562cac34082cb05a2485c1988a910d061a8493186d10e5e54f24f1cb2b0bde2cdc4bb9267136b093c15581f10d0217bc436886b10ca1e443d387af208a407c131950d0a5e0b5c1ab83ed045e047429947258d02093c3929143071e056a4d3c0170ce64484874499f92ea3a7c1c78e8692eb0e547bd43b387d60eca4b6c03323cd259e08c80fe92c316d437b495b84ae0a2a4acc7330c85254600b80732256091436849498c324f1c9b293c08be717cc2d0924c928302c421d809a87b3124c18f802907b124a601a83e9231924462f0843091e70b3472d44ff8d361cac27f48cd8d02471218dc31b1edd20d641a81ca913f17d4341872f0e091dce306952e8e270aa4418468b90f620aca5a45a3866210d2281c72f0d1510d61bb8299225e4e5a1b4c0a7037500f689790e28077180c31340378bea1dca00cc603217d005e00b8369195e140c466896d113e40a443688650f22404c88289611882498c96d8958802f140c00b8941113e0064301860b0c0e259c494892512c100661b48435288224444a48caf119a140ca948712802f0da42d18435129232bc46686810a761a0c37286a10a061b7c00b801908f61a442358479006e259ca40887b10f220ac42c82a70cf615044b092c7113d00de24b843506d232bc2d188cd0a061c2c01b803b007a1cbc8e7889f0a223bc22d1c5a312b123ae103882c91c7010c54d436986d2140c01d803d11e625642b0868512ce15942c4889f117b180c85f90ad272d0da628188f32a0e23cc45e887910ee1ebc811889f06d251f44b64369a2720da40f882a90d02485245ec8652026140ca8388f286d323344888369207510d62fe8037007a10d21b4c8cd06d2244221ac41109d610d245ac043225921560f894d4906f095c10d92ca906314ec52a480d88d64ad23fcc5e90ded140e4ba869b286e0e34792944b286a140ca8180630e4e250449489511292259c4b687ed88d617a495a47cb8bea13dc3b9415384ae054a3d2c075015649149c347738e5e539a392c7a510bd1c5615282888cb31ab434382b70cb1168e344943a8b331f2c9554591809a012c33c866b065d156e02680490bc2175414945258d0e0a942f985a328e50f0e1d080570fda492c1e1415582aa0b1c86d44b9805e010498a41f383e61dcc134431b859a36ba17ec5d900720ec4858429780720ec42a58aff25d60c245e0415780720ec446040f3a63e02ec01c83b111d631c2045c79f251101ae1d083c280cb0c6c07e405387c643e2028c3e721f100e62cc930f0b3251542cc8065084e01ac029808b00d600e41168aa1043e08c40ab805107fa03ca0abc53f0a8a07fc60640f3906e0c041399165174e2dd45e08b8f270e023e819933880a7087c29f854503fe30ea01cc08b00d6087c55080390a7e151498c8bb903fe014c0288039187620dc18083170e2a2f52045c06b1542166403280390a7e4c6c2278c3b02d620dc18b80f3011e4c64045408fa63630ec41b831700a2087c116808f02ae2f045ed851b226103ce655822d183901ae2cc80650a4a00e414b8c9b195602ec07982fd084e4c1c5c1816b00d601c45f293370eba1ff423386210c460a9462542fd852e0bf464780f30072326c05d8cab26622ed4018926b106103ce2cc853f089e2a84198855b01e60a5c5c18039193602ec29287f909722f9499a93368973019401c817126490a5e01c8725039200e43928aa10a4a0bf43fc8591024612e4018874722ae166403280390a3632a4091842717020a5c2bb81ad172d12e601c87250a362a842cc80650a4a0bf43fc81230662109c25c80f31702075e0eb87468e4b166403280390e4a01942cc85251542164417e880d0ff200e40918331116a22f407988550e8e015c8ab87fd266e238c5d8816b17c1238e4719307097205ac035807108ce188431182a517b9238e5d98ba308762e2c0d68bb690ab1fe401c8123066203cc02b87fd10a922f62138598916b149455082fd0ff200e409180310e9620c63c6883090ab2e045bf8467087618843118b6f16f2030c12182a49063072c01c480d8ff200e409183310b3200f4983805f084e4c7c079874700ae455c3fe8461191a2e0499b8be3011a15dc8298b9708fa4d1c5e740f3806200cc01780f316e11fe60a883fd17991c96213931e8b23166429f844f0072328405d93190246149464a80470ab62e1401788068ab7166421380648a6703443a6452d8c420a9225ccbb302d62f8a17eca190b310a5e01c859901664d1451e8077005e156a107c24721f9055e2a08545263630ec60c821d08fa0c5c5e040f396ea4c6c5bd408f846608b462f931b1835) (ReplayFast.packedGroup 6 0x332405d8cc2985702dc0598d86947f180c51f41c38096013419240c1a186070c0de80c100e5309e58b89f3294e2a1a610c04d047601ca60fc0a722dd30760f08202983711ac4f84c19a4f63fd260ac2731e09303e71b8e4f0c463962606ca4f13fe0b445634c0b9ab6153467d4c058b9e171c9d7430d8d260c32600cdb90a9636ca5fdc02900560b22377c5b50c961bbc2664bf18cfe518a5ebc21b24c92a6e932906f15352d1615d81fe96871a1c1a086d096030aac1a844538836114a433c52110ce1bda57ec6830e4e4342476c8ed2a452a9e015802708f12a8e033834a95370adc1a082fa8e4b0aac3924a698b16217a4efc3770d260ac4494921f10ca1bda4dbc2a30142113432049af86620bea4d2c1bf038607340874965a1ca0e1c2f08415042e4b2a4afc2ab10610f3e10d83ce92b30dd4853902522c10b9e17381fc927f0ddc8bc9506924b49e49bf48f181aa0512032c53f0d0a19ea007c6f90e22438c40c91da8017088c0078763012e00240058064906f04cc9c04823815626ba1e7c61724760f3c05383870526096412a8bcd005a041c8ee48058df220143f983c114d11be643e871110fa1be487147c98d3a166c380c6850da11be634886930ca621f4a7f87010df24354596869d0f9216f42ff860b280e2ba4478883706a224fa380c87d10de13948ec46f990fa438c38086f910fa182c38888230d222562380c7010df221f486a882315451c0643e90df0e021be443e90d513422bf2380c70106021be443e89250b3a477ca8449258e021be443e88ff0e211c0637c887d21aa24944db80848df300dc4af86f912ca1c0437f887d21aa1f24906888d2a99257e43e895e92cb1be443e889f12bf4354a7f8b2d21be1c444118ae90d222a348708b0a92af28cc4ef885f15b11be6271887d29fe21bc4af8965134a437c38890e30c8e16bc37c895912ae2c024d2c87d23bd259643e882292bf21f4411887d23be21f487184e310fa21bc2d7895f23ae1c424afc87d21aa2d0c43e90d5154626dc305808515f925662ce9509124a26845414957954e43845a24947aa2a00e249fcab514f2438456648f1814a2a52465c24f0c060a64a1493a8912b03dc17d4885a0664dd23b3c245046e269239ec0450e7a042a2b7c9070ece082a2a9c091179d0dee20783ae84bb1ac45de414f8bf61bac2f1825d27ca00b207ac5e921325202001cbf1128e000c07a8bd712ad03d634280f5110a259492f85a10e6645144ac884f0dad03d64b285f30b42221426184c509e61ccc4ac90f5047a49c404980728007257c30080330062000c33f926917ae21b4435886512ae445c3d790130d0a0b6416b8895242e0cc41538653121e23c407a85890ade081c1bd921281eb1a8450c86d1097a1cac49f90b512e5000e44285e90c0200bc01988cb0d0e22742a9829912ae09842fd87a10f4e1ea443688530dee42fc27185890776526434680f51536243c1b3814f171a000c427818a953741142f486dd049e2a6c2658cda97ef0dd4853887720461cfc37a864d1a1d251e273894697c700d45f18f9c97e3125c4b54bef853200bc01982608aa7154c95492c68aa7179c2a941d58d363c920e9c1d303aa01ca5f6c4d72176440a5f3c72b297d2ef683b93be915b16845de4895806600c4a3f488b806600c444588ad112a1a0415591410aa9154e01980350b16154a5f2c24f055600bc019803129060dd43e387c50f4e1ebc13382d70c8e487a5f1c02f006a00c467b817f1b7d155601980350d0215525ebc5ed10e62f5c01980350cfa15525f0c0d502852f7618492de89eb1dc421b4017802e13d2573c01715cd152600b854897b7005ca9c4453802e114a5ecc01725212f5600b9282810b005c0424bd3802e52425e8c01729e12f3e00b9494979b005c9f14475802e11d25e4c01727fd21d600b8874978b005c9de468d802e1a325e0c0171e59135600b84d49773005c8fc4473802e11ca5dbc0171f992ed600b8eda91fb005c47e4343802e0d0a5d9c01722a1213e00b884e9763005c8064415802e10525d7c01721812e9e00b90b89747005c8304ba1802e417a016c017005901ce00b8072973f41541464b9d8e66531a1e1c3e10785097e677825f1dcd2e6e373946c90af14ec34082a910ad2e6608b80fc972f1a7ca7147518c121d42029c04700a52a6e2f88a9a8cab1b7432a4b938cfe451a50ed30f1439029628580a4972317b49b9452f8cfe14ba21bc113086d29be30e8a6e80d70f8403543d987ee0f6241bc37b106d042e110810a88530e1421442f98d0e0be25c7c687235d2e3634392a68cbf1a1c95842f78d0e0bda32ec65f0cc2198c32e9368971717dc9664b858bee53222dfc6e10b7d2e0e9839064970317ac9604b7f81724f725bdce9b27f124a61bb938c8e5b1cb4a5f47dd802e0ffc1229150801b1f743ab808d000a00344944b79874e4e3a040c01726a602040b7949480a702ec0294b759d260e447b84b718e7e408c15592670b6e0d42537c2c10716095410b8a6f05252dbe2fe906696d71a0c85547098d061c225b4c6a9280d2d96027804916812d7e1b588ce96a32534272897096831034857444d8b8e17342264b39819e044c9454b278cba198c2554aff8bf2498257bd18b0d8e448a554c47d05dd2a96708843b1c312a6e127951f0de50bee34382fa94df)) (q (ReplayFast.packedGroup 6 0x411c3109277054a320c0d08ed102f6244614784a31221021e20980869da3378c1474ebf83763afc0df4ecb98420a0c0654e91a0aa087417d4e5f9f8e0e447c64e0f8086383a659c38f1cd50bd617a906c968b32cc74842f5968a0bd2074c6770cea03a2093c0d7024d375672f8cc31baa39e275fc12d252d36ce10e82f680170c2400541919b6633dc6e9804301d9063e0c88197031d32460218c909d431e3472d88069cdf39bc3118ea09d6731d46c3874a9d5b0fec1d391bc9bbf0f8c1f88f4a81bf04b406f4c61872a31826c5d41f16f60e4c7bb4cd599aa367a60ecc1d1b163b3c1168f1c997b0b8465e4cd596f633547c24d9f9bbe3aca6cacd95072a367a74fc245185d3a2e6b68e8a9d3b08dc10e4cb39cd6188c7454c6f996631ba1edc3f707b529ae1608a6a9d3709149d24597864a4d942cb45ad8c0616b22cbc1c30b2e01ca32ac24f0ca93a667688f13059a3652743c61d22dd0c6e18d8ee49a0f341c6fa4e8584060bb40324e75a01e37ba6fdcdfb1ed20c2c77d4e639dc63e942a58f9a97a301c402f8bd1033e4d7a72fcd6d25a5396e1f683e71f9d364e08d8d929adb35b47b54d938242364a66accd5283d37f61c78dfc9cb3046c0908da69c9f4b4c7278d0e99ab188c66a4e4f872a0e4c7ba44ab8956360270ccf6b1b560b347714dc59f123bbc1668dc4999304342a14cb5999232d2479cd7d11e639a2299c11b0a6534c60238045008234c2700d21b047a466433d4ded8bf24ba265ec1fd24a6386205accbd016935fe7ee83e11fa935b61c88f949923011c6484c6f98de35b408b8d7e9987330c66ac393072a3de25d3ccd5174d30766c58c1c99ab04540908ded0c46380265ec0b9197902d665e80bd016a3352662c031006600bc6624e079c0e3fca726c3951f0d0c760f1831d0591381e28c8ffa9bfb3a743118e988f630f8c3d84deb9bd63dd470383091e0d37ae7268dfd060a37aa726c30706163bf26dec031006a36f26f1c5cf2a212e9e08a81211bf903a60748ba68a87150c8b346c38176010c08a80c50d85374e6e986231bc5377e73a86231d7d32266448cf69bab188c9ef8df2991341a483a8c891bbd1e3605d81cb0f1a1e3c3a580530f61361e0218dd4994b02e46524cf799ee361a719c05d1799325e64b8ca49b5332e41ca83931ed133261ca83931b41318e6648c629967046c6594c97817a325a6c5c231045208bc7088ede9a2b36a468a4cdd99ba075c7194c1d9c22362a101cc1d040638662a2867a9c23087c9768c749b530fa41f88f409b1708ac1198ed499ef35f43118d8a991332243118cf69b27364c3118da89be739a43118e849be30f9c3ea4de9859a2f726efd06911c6377a6eac047008a37a2094c601025136fe11582331cbd36e6026823700e536ce83483f107c64d9c75644ab9cfa0b3472e44a5894a12aa2efc5df052536be2e782552355365e11682271d9535ce018931c9ae33e2c1c88fc0994f02ec6534c6f823a046c0898dd498db31bc6364c2f809230ba054c0a9197601240394d6f9c6e35ae4f18ce29a2f01340394d159eaa0fb479e4d138e6a1a6ca244cdf86120cf2668cd3f26da338a65eccbd016602ec66f4cbd99a202dc7394cbb997a344c05b80b11975344e66a80ab1a4d32f605980bb015a32f265accb51b25343e78b83911e69341e78b83071e69004e1f380129a0b374470d8d1b0ab23852507ca0f1e292d0e3508b4299ef39cc73c8dd307e2238a66dcc650ec533266b885191ae5330e78e83911e7132e66f683911be132d61c88d96904704544114cb3824204546b74caf9ebe32ae28c8f529953012405f8072994f02b46ad4ca5a412481469c4ca1847a090c17d462d860e4b7a315c62d0b5e18aa64fc5191ead327678f8e7b07223cea433c4e510cd326630c9406992f02bc6934c959bfa0e546ef457b9c9a15ec6e24c9382560c5c0874c918082345a631cc63040235aa080c0cf0201323e00f8072991b15142e4867723560bea645c6b7021d0146023805081bf037c0874a498eda2922644cd8b11c6378a3eac04300621cec3bb87d5098d321e3108734990b00d48c64c83826e4e02640c6e70ba6172c37287350d8e18fa63fc5cb22b11da61fb84c680d710ec2ac876900d531f634382e50cf531d663a8c7d0462088c7804c7d98ea3bcc1138f1c98eb0894119822f1ded31be11382331cc531b673382251d0931ae18a948498d304b45ea4c658466505a631cd1502fe3412252c1a90949318678d8f870c463e4262fc02b25d12496689843b1be5004677080090022249262dcd3f08763d3262cc4f70e4e446a628c22b045e3b5a006c3e90019097e12f8f30989f279422b89f4989744dc812911c8e8b093c89c874517010ebe22b8605080a139421f9107291901fe024807f175e0ebc016481588d62054a6c4537897a14da624c24f0be243241a84857aa0e1a4c42b8876988b1ca49814c438d0e150435592ae977351ac5dc49a78cee269a61fc24f0f81195620286050ca90b8634382e08fcb077c0fe40138f361f94009455d8aba41ba104c47d019e082261ec137098d209636e882497db48843118bec890344941cc8115024612022b3c53f0ace506401381e1241d30e67758f77059a36d260fc61f183d08760f1821c986f3efc774854b1f6130c628d8e4e985f030c0394c2b9856) (ReplayFast.packedGroup 6 0x4be41ca936d19cd375614c839513ee3df47c6854b1db93716695936d19b136ce7ab8e371cf6367464f80d11b5302ec83e44198a3210626cbc36d0e6936566ef86da99b72a6c6918e731cf2336c9034d939e3234ec6cd8f511ec20104903803119b536167fa90011ec934066b3936d1a0135fe30f947b215d16567a28d9916723cf223ad47b08e910861f88594850f38cc8cc4281876200e41438281084135d685490ad007533ee67d8e489aaf3b0c73b86231d6934567118e2b0c46389a687cdf31cfd341e08e93569a07048408a8dfe99f738d43118e54840b08f41024ce596ae283454f8b591b0a297266ed29d0c51323e2f385eb13ed0bb619282ed05920924647420585ea0812630c17f1b811f5e3eb8c61277e00a41de4cc584be4caa65ec3ff098d02f605880bd1a7d32be0a381490d1a052c1b742e185c20e9c3804ca58456089476644f18bd213c4a904701a79249243804c97823604546ba457b8af6365c72c8c888af737142bd4c8d8272131a645c0ad0166330238fc69b0c3a1c7a641c2e518c2320a644c78d100e3a846bf4c83885e06341de87d700524efa630c6850bf6493483b927d0da130de88f885b1d0d2f4674291bc976f4c3c2104aa7954e3d9a33ac6610cee19d45db4ba786de062a5a2ce211bf2188c70d4aa79df215ac7a64a9b994a325a39ec1db0e790bce7a882f3015e355a507c6d120ee4da20a2c783028924466b1936d19fd079618e82c903ca0a32479c05d12a10bce1798f509183031c4a8483f847e4662404cce31a06188c67d47e58c3a4df23ebc68705d21b42391c6231c2518f631e8ff08d6f1a0c1b68bbc8c7b3d8c3118ffe8a63543c7b340c58d3603147924449853614ca215c0c312a1104e7638e7a81bf188c72740c5871a10ac06284131016037c28794768857031405384130a1e1b9c0dd8ebf089626ac35b441f885e49fc20683fb17060e8c22444138a62143c61e90470d622f421edc2e30cf50cf6343836e8637318465742f39c2e3e147868d57022e002a172d30f21d5064664b8c88818b03143589434831f10bc01284130fad031629380c5031e20dc0b58167085d063e06285270d961b1ca9a92770322063c0b882f5171a0524346418f8a4e064436592772a6a0b9417a8b8d20da063c15d855285cb149c823862124ee0a9406281ad0e361c640b69444843b1464a0d41918a4e031438d87170e321b1c36586bd0e4e052c8238197035a188493b82a52a6a1b9c10e816f15ce051c727891106de06a420f883f084a19ec0c885e2843b149c39380c50e361b1c36586bd02960dbc8238197035a188493b82a5031e393c38c871b1da20dbc0d487190e2e1c6c373930f107e1084073867b03231f940f282c9060206445a28d9525be36a20c8c36f1d32188c18d40c58a4e1af436586c70e321c5c38d86e7018a04cc41b84c7232a03b412e90770322043c9328fe9238e05fc0c1842e832304cc26383bb208e188493b82a5043a06440bb8e4e843b4a7c3109047106e03b409984c707760f7c93b8bd5054a06440c08177030613b405a82e505ee087463a8d871baa188c5a28ba719ca075c71842e5a0ee0b940ff867b005611e20c8d29f106e411c3109277054a10bc6f1817f05164ee46d940eda1d6060446040c58a4e411c3109277054a1af436586c70e321c6c3738c830e4603b409681b3098e0fec1dd8191122203142154191825a1b2c3638a9b191a322a062c527208e188493b82a50e361c6436386cb0d7a320c39180ed0366481409684c707760fec63486e7040a307448881852826375435b8623021e39ac7918e990602364c0628047141d031606287bb067a3c4a076c5270e461c6c38b87190d8e1b2c35e87271906411c3109277054a513407682f30322393a179c427030a46fc17a4191a53e0b2c63784ed208e188493b82a5016a061c0c88cc50c5a32d4661862307e232e402192df086e1dc487c896d066a3b3a0c8c6e7032246fc46081ff154e32f20c8c0b5059631bc373930f232e0b84a1f83a71d2211e463a8d87019a064465a8cc300620bca0c8c0b50c7a0642076cc83208e49dca9a80ed07b610ae0c28e8a87b71884152818706de096c0fe92d302aa15245d7814f28a210946878299072630dc4fb40ed98de188415286e71012061c0488427085603a481a8423040a09fc6c88c1d27aa0f6c3d88d871baa18b43118cb5017636a474c80ec901331bc31082a5030a0dbc05a825b03fa331405181550a922ebc0169451073e109460e862d196a330c31183f11972010c02b87470e7633743e6876d0eee4ff421b933906663b3a316cdf31bfa18b2391c5270e361c6436386cb0e4e320c0c581890122411c3109277054a54d4373944f1daa5134074880905961c8c4798d0719aa2f7614c929491e733549699295196a0a6496f8df48e470b2c31088f31bc646fc9dc8cd5252a0a643168cb9196a02ec28c872291e731bc04486e7232e1084a1f824b04fe33544d692950c0217ac14c93a90f52214c31383f111e632d405d851900623acc94348f399ee374c6f98bdd1cc12026373836f04b6095c0fe8421183a202466a92d3252a0a6468748099b2231bc66a92950532345431680bb0a32202465c462d99ee374c6f988f30c5a39b276ac6bd0d8e04b426383fb0776378c87586b7021e4e8c54d836e9907))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b4a37819301062d440498073068e0dbc3758359172e54ec0dd40c18312032c0058139097e2e8c144814d00161b34365863d0d7206bc0d380c116a210bc65784708183002c09c84bf17461b14365835b0e05020e365911a80ff123424a81ba801703040bf80c102f201fc005808328a641e494a82991b6501fe88d800b8d3e01fca1a862100161cd203fc00b0c42143439a400b818205fc00591ad0016020c06081790df61bf437284bf09821a7c36380cd1952087c172836d0212037c0c88d9f1bc64f2c5f18b7f00fe079a084c0c106da12fc2608ca90d3e1b940418493090e06f41408af7085a080c20682150751037e06080cd05ca020c0bc84bf098232a410f86c70d3e002c37d86e50322378c9e5836b01be01fe2448109036219ec03f81e30515037e0de82831aae361c637824901be02e42ca8df4849314643c681e5923226644548be511ad037e6de80df1911064634f84bf0dca0dac0c8810d091204240f0c54317a1064614081bc819b03040bc80830d8e1a7c25f800b0df61b940c981bb021a1224084836d06d6150c74291bd0199037e7268caa819b0b949e581e50cf5002e060817f018205e404186c7098212fc245848d090a1bec37e86e506da0dac00593cb15ee0e8c2bf8203019a078467d8d9f091e31bc2458a9b1baa34a2066cd91091e122c06681b718de393c316851901be330c4c8858b132503362478c6f0916324454d819119121464170400b8126121424682e50cf6130425f800b1b3e2dfc06681e1836e3352066ccfb1b3e123c637848b091a12140c98d290492158c9b282f30c460972005c093091e130425f848b091a121423d800b036e32a410f85970a864f248de854721963a140668d8718de393c06f8d0f1ba603fc3bf881d1bfa39e47388e610ad6108206fce4f196a037c05d85d28017024c242848d05ca19ec247848b08f6064c124856326ca2a6c63781e11a1e336c6918c9500163992124d3c9040609220f0ca9b1922024463783b90ac64d940f0828718ea0b2406682e10a32072c3c4878f0eee4c4463180311a2a014c39142e19536324463782e1072a369c71c8f891efe0f9c29942e19bea36647a28df11ea909761ca8f8c849300840148073063a09220f3c1e7008e383a0f3cd0306363222060c0c10266020c310842f24fe31fc1fd9307031e1a7c0ba82e1009209743eb86c10d4a2ef433c8489090a11cc17881bd1d96079a12ec3fb260e1b1c35e825d05e20b8c6cb8ead17350b8621783fb18fe4c1c34f817505c218843af81bb090a1a9464186bd07b51a9636086a48ebf125483c8621210e1a1c1b683db0ebd07961ac81e48ebf421c244868705e20b8c33d8cb10ebe4a52352d1ed05c62ef21edc7350dce513402580d7210e12245da83da85c31b9434f86b7261e275a0cfc50b0896124c0dd411d8d4a50f2060c4c1097e04745dc8083085e0b840cf81a103322214060411d8d3e12fc6108bb9010641e40c48bdd1fe209d46e68f8f1ec633fc72b8911017a11549bd8031045e04746124bdd885e2d445ec8c81089e2f745cf4c818d0a169c3684c2181062ee40c48137097e1a7ca73907b0b8e173c0e78c2105192de68aa89e2910b1a7c60e86d10b4e2de4442441f8a16107a5dcc2e1177206848d682e11772067c02486210d7a1cd437e84bf17b249fc938821121960a2a5dccbb924fe49c41474bb98c422ee41c6873488e34f242278471095d2d465a8895497730b840d191ad0dfa1b1c31086bd1b2e2ee210ac21504912ee625f842f24fe49c421983a5237a4d9414642e181060622108c433085e0e949e441938372123c0df408382da05a40c98195042206ac04184bf09821a7ca73907b0b8e173c9f98c210515020e0c98211010606940d68049029631fc21782e506de1a7c17082fb0cf248c45e04885889e12ba13fccff1b9a358c70f888510a1064e108827f0352064c249816d1fce37147f38ddf173d09fe0b1816d01962ee434f84c1097e05a4108827f20f6539c610835b8b8e173c146427f83820d6c23d827e983b1a7c3319017095d2ee6108848b035e05b44cf8b9f9eae316c6684ae7a5f20e543d28ce6923b3cec6fc83071e3d0bb64cf8c9c84ff0dbc165827f123a37e48f78d9c84ff0b2c0d78d3b12ea32d48f78cb884230bb40d691ad05da06940ca8083035606b4024814702da052c573841f0c421af46cb87350dfa1b9435884c10d8e12fc024827f08e64fcc12a8073042249c4145427f809212bc33d8b9f178a0b245dc832504fe0a142f14b9f805607848de842e85db058c176400b8016349a176c69f0d7a0bb22e9c0311a290e8e7088c1c85db05b426086c7097e0bb464081a7035e032c938842f0746121c756857f070e49fc9388b9e87474b442578073074635f2176c2ed091a12540e042ed8d7a130436384bf028e05b40a580cb05da012c0d4848900e650d43108d971992174ca4b4cc9829633246be42ed89821b1c25f81c10a1a12143108d9701960b9493f927118fe19ec176804d03c62ebc85987349afb01740a3814915ce00b433d81e303c2092269dc99f1cf534a669d8f511e8e10ec6c940df81be330a478c07d11e1348e3118dd31a52002c7334d158a32365422a880699b734546918d7d1cd239cc73880410062047421d8cda883f4f3c93885cb083d37ce8be836e9bbf) (ReplayFast.packedGroup 6 0x69c2478ea9035a31bc1928d8717f646f40d580132726376474b8e951672360a009c7b11b221e3405d85190e8e1cec72f876d03620e447c080131dfd06c67208c3923aa36d20d5c325272606aa0d3c07f001600040cf86fd0dca18849ac84bf0d8e09cca5283a9276e428413b87270d961bfc34f86b706d6425c13d827704de08440b68bb704fe4e4c0d88fb31c8636dc9ab8fb880031884005807f033e1b1c37e86ff097e000406481792472428404dc1a70865000603f819f0e4e1b1c000848b257e16b403f800b033e1b1c34f86e50d060db42428e0121423aa4245848f0e4e1b2c37e86ff0d6e12fc1b5809b02da051c0d783db078649fc9d78a6b03c1026e31092bf192231bc25f9003052a11ec0c9818906e209c413c826d070e20bc5db821f1b2206ac3d8809b0f1a33941cd901529fd026e6c88c9118de115c22f90f90e761dc43be89ed0136079417382e283cb146468f8d2d1a1a09a46a041ab991e18a4424901321c63032000c00b00fe0dac1b686210dca1a7c35b819f0dfe1bf480186c70d961c9c000816d19761a0c25f847b086610bc938840f077a46f42c0936507724204698848918de06ac12081e5050e37847618c6d07e24f0c3ea88dc850f34c40e587890f1e27b414382e11a320b9465f42e192823ac2143d0f900a611541f8809b1aa509066378cbb08ae11741208de118da1f546c442418a32372c7f08d61013238720d5ccf91ab215dc919854c8003188434f86e5052a11ec0df9037031241041b8827104f209b4249936b105e2edc69885871b22428410f85ad191e00040d58ce5050e0e6c12087cf15821c3c50542878f1a048408d8da31af234240358da4835706ac13fce831c523aac6c48d071d4506ae28c8fe11ca63f640358d6080033644698862910a61d0c1cd8e59000215ec0568d4d1a1634749ab8d50800339647038d59035602b43a587470ec61f6c67480970002391a0cfd17d00fd066e024842a8187400c06488f329e901fe03f80a7018506666b88eb881ff1034a8940c381fe05b40b880c281ff01fc0cf817d02f2030e20f807f8016188403f804904de09ec1398277286e1cd407f80c3091a4c9c0d68199105e400c038819b1181066663f842f03120fec0998e9f1905030e31087350092002c0618179033210bc1fd94e5110a2f62061c6210e6a002c061816d269e06f474d84950da2066e332868717f1030e061804918fe10bc1fd819b0d3e130460e895083370fec24a812d034a3a7c3eb818881ff002c03f80c3009203fc13f848d0982066a13fc07f01fe002c0b8817d018601240de8495025a066e25f89510cca1a1c1ae40ff84ee002a03fd2c5001603fc1ac807f019204dc0bc817524e210bc93f83fb1b720a4c09b83fb0d3e03246dc847b0336068c2388c1d278e25448408b5104fd069e20793e080ff03fc23d807f22d6064c0b68169029632ec0d3848f04fe0b841d18c97063615d20d3c721084101fe07f807f18fe10bc0d383fb090a12340d781890d4a320a03fc00b0c42031c0b6882f00fe400c038805d07020cf44a841a7882611ec65d82f3034e05a47628c97050d0bce34f842f07f631fc0c481bb1906122435242878636072a07fc62105e605f40c28cbb02e2064c0c1847b08a2123c245828701fe325c3c4876b03960e04170836f08ae0b2c26c8ccb26da344226cd1ef23aa3742228c17d02e206140dd84931fce3402214c46f09b109fe6b18fe31fe210ec13f442183823f9c209810d15ea27a455894a71501104e7fe8ff50a323b121edc16d02e210ba1e1c5d50b8e516a1dcce010abe422a1d1ceb9232237121adc26d04f2178a1acc62105e750dc39a41b1823604846d0400b801605f40d842e19b8e302c50a8e1a8503172c89f40ff992e27b43bb8d0501fe214406a8d7a8363002c0c282e1091e0a043638ec503620b8424782810d9a1b1c1798f6483630b8414086cd0d8e06c469d828105c206c424786c70d9a25d47b242e1801605c4170431d93da1532173c85101fe03546bb42e39bba0b8c6ed42e185021b340058183030a1b1c23d82e709160b8218dc7890f161ddc8ab831b0aee0b9468d431b9996214466642e1816a0a1c17081b7173e0bce14c8ae685c3267c65a82e11bf10b9e14086cd0d8e454a170cce305c238da143cd8d19b238b41438de48503002c0be82808133214404c877c85c7011c1e1428185020b8c2478d8485c7002c0b8828105c50b963c4878b0eee455c91f80fe85c7002c171818510110b8e209847b181e2d1408a80d516f203fa170cb7910a10b268ab89e2850350dc140428790a2455499b428381aa4c42140c00b0dfe321a006c0b7001909769878a3c84931b843a842158dc24e62101c5f51119079e30989b683c717a4a6141d787c211420d5c3f11cb5040608981008323184488a41098e6622b206fc23f05cd0336284842881971a248d940c18166075a041c2450a49002e041800b02fe0ba436586b90d9a1b145148c7f1779020e060800b0106068436586cd1b0903060608083001604e425f86cd28de18f406580bf1746446c94a8d85091616144d68299154d032e0248189029606ac065834727e601ca065c36f29ce171c2e793f317460a2a060c6cb0015020e005808302f204e425f81cf174649fc938828c810703040058139097e1b2c3668a290c7a)) (q (ReplayFast.packedGroup 6 0xfac64d43fd8cd219bc026827307fa19d248cd331267503ce01c80f318562ffc5fe891180222dca479c03916ee30d46198011175123760c28039195a0fac01c8cad19462eec0088b8691af01140218bc2916322c45f98117177d22c608a8121178d22b6356842b09323e0a353c6a71f0515b621d856c8c6b3f0428d8fc48c6318c431a44a18942049a2d6c5ad1ca122168c4888491530cb43be488d9f563ea428a8fa68e075054381400180020312442cea71b1a34ac6f2919301323aba028c22700a121460da82ec860b0c146fd8e0306123c0a035cf571e9a34fc7a1806b1c6d20e62e78cb6860f08cc1168ed8860b37ec18383051bcd209679f851b1e792076412881d1fd60fb47e9482587de0fa41f88fd6903b0fac1f98fd490130ddc3498a7b25911fee712851b1c791fa611c90888faf01a4551461b8a1e344c30d46f582ba1bd2391c089279d16fe33c846907821a5440088330e45080e39782028b4b11ac2df456d87c615b21ddc6850b4a0eea20fc46b083d1f5651c938314fd1af68f28a948bc31fec85f45678d0a159a2eac38727f50b8e29e82e283f317542f0838703f24ee41c391090d791f3e95e8089080210ca0fcc38703f21af23b3c4050ecd108612a84208b3f1f0c55b43cb8d0e1f3a1d6c6170796167c8b840e381c60eb23e7c1e50da51ec609592928f1b0ddc53b43cf8d5632641e74767aa3a545c1a9475f866211420fcc1f922111d4633e8abe8e47509484a47218c2e4f1237dc66d0da515262a4838129f2156c5e946f58a9205541c0945904b61af2377c7af11991af620e841b0ab600b231fc3770c7d1ade2f989f68d670ac4a5e830c8d4b19fc942468b8cfe2092339c69d0d0a4ae2333c5cd085919161c98eb88c7f19fc951435386ea0d4c871463da23221c43fc462d96ea3e62307c929066649b22e6c5cd0baa18ea2ffc68720da17d633686d08ba7198c33586d08aff15fc89345cb991602ac695431da0060dbc8f291748047008c18e876a89ab135426f45c7847e07f2255c4ab0a3638622afc55f1d19159e62f85668b5b30c4716459798323b122cac1df26a5161e2c88342810f096404342118bee08422c0c6a1085515fe2e785d70c7d15ee7448cb31cf915d6a958f3081b71acc06d92e48abf3e5c1c88f6c8a870c1c5cc4525889e252480e43298cce19cc194450b8b1218aa26ccced26da351a249c5fd2861123635d86af0cf511c634594fe88a3086c192407980f601e441c442b8d0e4aba214c67d0cfe291a0cfc5f1033d108610c828c883f180c82184d2881f0d048e3906f1d910f6e371895e878717a4301921c86b30d64760426d84da3ff21dcc5f124390ea6811873f189107961a481e487472f6c36743599fda3af428a8eb884ff431c32242798cfa1c32136cec50a2e3fe2009c5a90025084e2d4826c83632dec6c58e8083370fec217419384260c92061c6ad28bd027e0cd836b0362066c061809f052a4e740c98367164a490c5918a45151219fc1bb833322da1bca0cdc1b10f96066c286848b03621dcc0618b2524862af45918b1f0c0e48744fa419b836209fc01b8171013e05f4260869f097e1a0c397819b04f206ea13fc0c303623cac04f8b2524862af4591837513ea30fc2ff860704fe2c7a19ec049009e112a13fc4c10d3e12fc3b38b6904fd06c600080c31641064e30790dc8187030c0d88367013e052c19e825b245217cc25f819302fa05e42fb809a832706c40a584bf0982027c061838103260a84617433d870206c2061c1b106d650dc04f873503620e04260869f097e052c86d86650186066c0c941b1a86e06c213dc6112a6109e6025827a836306c43e5827884f70a8c4a842798362027c26084bf067a09e413d831b854209fe151807284f724545a8894d04fe25c213cc1b112f22cdc5638b1b09ca27fc13c884115da2194822827a83630c6c00083590d8e0db40d8435daa02520a1acd17d06371a7c0008b3516662b0c4b48347162e141418d434789ca09fa19ec5051e5e1a7c18dc46f06de114c214409fa86e027a179d09f15c90b9e37b86ef0de90b9633f8a4483c313940f042e38dbe1a3c8c3910485c302145724287989227ca13fc65106ea003ca8e8877099a1cfc4b0427ba2720214548427989ca093c2f88841256a21b4325821522222cc44d08a9084df22c4363824084db17dc2d08bdb0126026a108d2710c7d027e04f826d0bee0842136c5f721e109062fb946484231b1c309863e83cb0d1c03941e1a18e40bc37a41a7821a069a04fc09f0d8e1cd46cb836b000206c659a8ac313f6292c1ba9483223221fc86a90df165a4744574409f800245f404f836725324e745998b3516422c5c4fd8a4b151a17c433f869306ee470204fd2c522fa12fc0008b330362142c4b48b3516422b0c58b84e513be3ff4546818502fa027c1a1915283632cd45908ae915862c5c202865109ca547426641ab90ee003a0d3c387253d067e2f689f680ff21b44da9524802716847ef8bda80030004005c5d90b92251a000c07f00161b940cf86fd00021fa4000801309162d02009d25b00031884005807f033e1b1c37e86ff00024edc850801302f20842009c07f001600040cf86fd0dca18849ac872720061b1c13994a50b5a12fc1d493b7214230bc10f82770d961bfc34f86b70d060db41b5829508f6) (ReplayFast.packedGroup 6 0x1c9c591944f1622038c23c8025074e1fe443984e3254a2c7210ccb2503aa2c8410c829913e908660ea8b210c06490c01d88490e1e27d20eac219164a1ca40ea4241968647348e485a92535075610c81d516490866215829f148a1a1c4aa83750a061aac12082a1054627d41dc860b0c0e2b9458f80a7105a1a744d083ad043209c468b86d10daa2a2417c8bd9025a18dc4ef81b909c6051c0b693a6848310ac1ba86ab13ea0ee4305824115c91aae2ce85a1163e28dc58e42f98a0610ac14f8a4512aa0be43558a8917b22e4458e81fb0be5140e1ba829f148a0cc41a0850315122c7c34988eb0d651aae14f8a45171a0be43558a8885f30be4a1180c3098d1aae14f8a4512aa277c5c884e3163a526c34645038c0e10ac1dc89f488570a7c522850316450b869318b1e853f27d417082cb053e2c9462c8b2305ca444442d8a88853f093c14f8b2105c2490c1ba86030f8245f4591429f85c245f459182cb05ca1884155924324ce21ac43288710f5e41143a1842b15120dcc1999111207e1ecc90b82d3053e0e5a215d04505c2216c592948313e90b8616592430d562c9421582e106ea2c8c1728bf121ae4952215c6ab0e6a0b8639786ab164a0dd492189551642180c2158b01257a424488c8a8910fe42a43488b0701c22c4420282e08d5731649218b2324ce1716591944f004a2c4214fc22901720a7c3d592468b7f1c9c79244d383060bea012c8650b022c941c6802500c62c84132c9f5049e0992012c0250857093c4fa402589a62b94921895512a61bcc4368865042a20448228b1f221a2a243558f0b0b022c94373943714de2c1c9b894d9004a00a41d584e3085629144fa807f179e2c722c0d04520265412269d24309a62194822910d1512202c592837521ae0f3c58f44d3a4861bca132d2430c9a19f458e84d315ca16fc3d38581223221c437b84e30bf610344fa829904ca022421945bf8f8e1606886835115120dd44058b2489a719f458e82e50c921b8c9218605080a17143a792bd22322c941c69437221a1b9c34d8b07151231042c085bf163d0d3e1a784d2900b19f4a904803900642fa3c3c5eb053219a63d3882b0cd111be05680bb08810cbe25e81d1065d0abe2378453216d0ab615782ad0f0d200e30185eb049e232c14c91a917020e5c314839b04560fc409080c08f630ccc33f935b072e16bc96787d08f1b1394409473d90fe003a382c14d2a591bee15b91c9168622bc65e44a18bd22182191c323094119ee155867a8db319fc8f590288cf719fc8f592688cef1a4485a846b205919d6302883a8cdf50245604669970207a4065428d90720a32322c6451f8119860a594108cbf0dd43c64659aa0e2a1a197c4fd0db219e4356810d070e52742398217065d18c61b38b8e861b0cd4113830c8bc714044b245678dca17e42b3400b801622b22edc00b0c61176600587b08baf002c63e458180161602246c00b091910ae005842a81b7002c06d435b80160d6a2e8c00b141d173e0058a6a8b97002c5de414f8016053a2e4c00b1435163600586588aa7002ca2c40e78016039a16ec00b05b91516005936883df002c0f745418016474a29fc00b20d514e6005865e8847002c21144d5801641da252c00b2105128e00585e28927002c33d43cb8d3e0f2a23ac5cf0bae18ea210d26315810ff633286fa86271354876427f89ca09fa183c0890b95030e08680c281d3045c07442fd8c32108216fc4eb09250a5e18982de8517128c23a42098dc2215a0acc1231069055e213855282a31a5440140f38be230fa074c22519bd01861f28208807300cc39e40178d2a2012008c4a50a21002e01c83b121d6002c0bd8156801719dc00583fd0a72305c00583fd0a72004400b86c700c2522c9a1804d009619dc29f933d05f645fc46188e1052e31da030c2fd01d214e4005816b030203cc5c68bb507fa002c29c827700c103ce0748011210e0ff429c8c5d1336235c90d80170d8e30ec458800b03022fd40b5803918ee2df45ef83ed018103a601c83b121d614e41fe800b0022005c3638039076217642e48431267a03a40b789ab17be2fd45d58c55182231dc638830701e60542030c15917e9005e29c83fd001619dc29f8545002e4d4c17b4017802e004400e93bf07fa486c29c801700720ec48758039076217642e48431007e0a2a00bc2fd07fa19a433085390da2298c00585c90e0a004401c83b10bb24b9c218801700c204b4074c09102de03a229cc01100161b2c63c428b82de0a2a1fec01107fa002c365941287fb002c63c409f897a027a145c039180e328c6118bbb17d2319c1158151949209a2079c67504e60542008c00b0022504c0088aa10cc219a42c686d2802300e41d885d90b9210c40088039076214e2008c039076243ac0088039076217642e4816f08610046008800b185100464a0828b0d9200443378919007200d499e818501e624441fe88f3187643ea145c8dd128100464a389511852300c5a480110ba2176c33b85410a8a1bfc39a871b06ca0dbc1a092f1051525460058940928f4c044a0930111b903b6174948a8023004401c83b101d900460058513128e19bc01c8c7318e22df40088baa928f251c01c83b102de43aa4a3c00b0a26250601c8c7317564c5c5ef49118cde00e45ff8bfd12222e9233ac04700822e52337c03907d2))) (q (q (ReplayFast.packedGroup 6 0x35fc2ac85110ec213240a2406d80fa0fec7ab8f430ab20e8489e406b88aa37e47b281971c6e03540358f5d12ce1df43b287790eda068469f854d02c2338a035cf65032e0684045806900d6013c5ec406b9eca06847ab80bd08aa37e40cb8e3701aa068c79d8d3f017e314c7a6806b00e20f8c03680990efa36742a18a1d1e3d022e1fd83f700d501b63b285591ead01a6036808b00d238dc0b1c1af1ec901b60348e3702c63cc2034c06d00d1023e41b842e80eb027c93b406d817e49dc04f8f3080d301a4198806d1bf2115403a406d80d23d74198806d1cf6023c8ab876d13c6338c8478c611b39023e034806d1cf603540218125043e1de42a18b991eca3cec18481b71df234fc11d8235015a3d9c76b83f300661d1a036c0d500da1de42a1808e80db455c3b6816119c615dc0368d3e82c305cc8478d9c811f3cec0d18f64811701a419882ec80eb21447b2407198b601b60d08f6480d3087c036806900e23c7c5d1823f048e3be476b8f6703b6023c73d8075018205847a6820b084e3d0c29883a1076a022c3f0420b954e3d5c05d8ed700663be402280bf18a63d8c64f8807022a048c08d8df91eba367406b8a1d0cba14c49e585650b062d4a0d2c4191ec5058678f8247018208fc76b803300d201c40368ba31df201140478e7b1eae02ec10f8161017e201c28d8f651eba122c646416180d2017403881150246046c6fc8f5d1b3a035c1a1831e818306947b340759e3e023c73d806900e201b45d18ef9008a091c7b38ce300ea05847b281af1c6e03040d2c3f11ead030610f80c082c339ec08a80b39bf2025e0da8f6480eb3cec0478e7b19c602cc11f8ed7006601a4038806d17463be40ed8045048e3d9c10f80bf18a601d46fc81150616082c3cd879f0e761dfc1f983ed26723d747a18a1d1b3901d610f806900e201b45d18247047e3b5c77c81db0066023c73d8ce31e7601d469f81a51c6e025c091811b1eba367406b8d6b0eae1e74105820d06020c7c5534097843e01a4038806d1746091c11f8ed71df2076c019808f1cf63cec03a8d3f034a38dc0598f67012e1d5c4f14097808a1e743a5926b041608341f98f4d060215a41ec8f5c80eb02cc77c80451ece01d404b87630f3a082c1068301061615a45538df907b23d7409194ae811f08fc047819502c2058c69f8ce304be1e92047c06900e201b45d18ef91c6e3cc40ba81791b3a338c03b8f6508aa37e40d081a31a7e3cec055808e88ab06747b240bf88aa02fc7ae812303a239ea05fc455017e37e462981d11cf6048408d8f1f1b3a035c243845503a239ec0908f1f017e37e408d8d9d01ae31ac84382e90ae9121e24a84890a89115627980bf1bf2074422a8e37035214d222ac4f303a239ec7b180bf1bf23d5c29a80bb08321e244f681b319d234fa05fc1d109e602fa215cd9d019e36a21d6c17f0ae902fe73d81151ec63d5c29a84190f16455c05f8e37035a34fc2bb8ce302da3cc205fce7b022a144c9288ce31cf6144c7ab80bb26aa280c69f853501f6012405f81b71e7624741858ef9047223f21d3cdf903523d921c5c1ad1ec90a7e14f8ed685f30fbc1f183e91eba3d347a184470916465a179c0cf065a0b34a6f42bf848e2e820e9caa51a31056e3998b9d0b5616a40ad84bd0a6e13f407281d282b71ccc52a8b9d0b12056c39682bf098a12c427981d109ce084ca58892b128a258c30484d7078220cc604887908d619648fe42bf83a245120adc15b173a168439984f31709056e3508b9d092e1ccc232815b05e6012c02684f3228a528c36686c103860cac15f82b70b960dbca5442f382b62e742d58733012613cc47e415b973a16a42d585a10bee05840e984f302e605e48f291cd004216249c7842d0ab6228c468895d122a0dc40ad42e58176506a170c09f29ed0a8e29592f10da90a86243848522290a7e82a81dd211245c2047c30b011e025a132cd350612346a10cc4d524fa158a0eac5f123424dbc13140e58096247a032c0650d0a1594a0782dd107d00960ea8b2501ca29140128abd04ae0e049d693a313ea2c8c54482e50d260ddca2b87b10c160a5417941d581ca29140128abd04ae25541c1861d019a50dc0aa8b11160e1b849d6814b274611ac4fa8b2304b6436c54482e50cca1a648d0886b0e262ebc0a78b1c81cb00948158abc804b009454480e5164a0754590939710ee408c89c89f481cb009454489f522721f1c41581d516420a640728589043219b492193a128962b92072c9f501ca2c7410c866d004a2a240ea8b212272446443888050b7e2c8a072c02515120754590829f148a1a1c4fa874503d2039210cc1d516420a7c522868724860864150869b0d9e1c9c59185c50de6540c1328b108543086414f8a450d0e50dc150905b08d21a8c583859b163a3c940128a890e4e2c8c33e85b285432c1c2c48025151207545909243129e254c58f8601071a0dcc34d8f2528961b2457292730782135c7b98fb710660cd419b884d0c4a116c22a914a8433075459080e3a86e0312012c1d516420a7c52282b7004a1624071838b0682508c84d80c481c700942c481d51642038c58e858b05c1038e0ea80250b120a7c5228b430e6a2c845928603248642840f489f5049e0a64387915a804b0a7c52282b703aa2c8434386a106820864373853907161a9ca2384a50df6) (ReplayFast.packedGroup 6 0x1ca4072423f93120534132406181ca18540278049004a0184177826908ae3f6c3638963048e08fa134cf2b12d101860728269004a013c02584b1094e0184394898280c3013c02481b7009612c4253898509ca3fbc0e984571fb6018446281831f4509a60128049009e012c0e9847b04d2115c0628aa91fb509a6394896884cb0e3486140e5836e08ec132897104d203944bc827f004903964bc894504ca06dc11d8971009e013402580e504f6138c86386c70d3e1b2c2c292d108d219e480d832b0d261a3c480427b8092013c0db823b04ca09a42648b511fdd09a6027804b04d243bc4a2426984ca08ec4bc84050092012c8818877218a074497181ba84cb495c4a6423b8092013c225892a836f1cc40db872f0475091e02680490ad634cc21d8f0e847f013c0248fe51aca10ec7f9423b8092013c225823b0e4e24f211dc04f009a1c9c4ce89bb08ae08d44dc8f0f1fb60f042b589871fe61b1c07242358d3a32620dbc7310092013c22581b70e5e24e411a8683047654d211ac049009e112c02584a7125a520443b902309ee17f477a8b6b1192226ca41890c836f1cbc34181b7046a039411dc09f207108d6024804f0096074c02d805f098e0bbc455896908ae3f6c23e88a4836f016402e82a5036e0a644b441b7809e01240db8f48841b013c026860d2475082e30583b883b71814a5b41d98d52185ca0391d107fe434c11d81d9295604b49c8807283b3185c15041b79a7a10ec7a941a586e64aca0b0c4ff02c105fe3438bc1092505a6127863d06a1058e259873a82c30e3430d414589ca1692098c50f255904ae96c866d2145040626982f681db180422b93e9095903a63e3887b241903062f5824f0f9e232a05fc22f0466189a05ed025013102ce30e838329d502663018375100502461c48bd6810f02440434097a42e1ebc6e1405387ee148c92e405180a2012c68d8d67009a34d4029830b0179014e6a4804b1a3605d406e8d1080a335240298d431a56329c02880ed1a2101460258d1b022a014418080dc80a300c40298d43009e35540268d350096346c02d805d06960b2c21b91ef0ee211f40288d5f0d9a35a204ac62129e9014e026804b1a3609940298099012e02546884097816633040178053009e355401080bf060e03041f383e11ad2353c924938f1a5e151c04b40c180a601340258d351a36045c04580d51a4205a46a440bf82ea352205ec1a31a9502ce0bf8d4880a7014c04cc2cb003e0174a458d11059a07f469740538132012c68d804d1a6a014c3dd80e880a7013c6aa8d5b07c6013402582651106346c6b3847d1abe34d4112811704ea014c87c8d2b0a5223ec22c845f11de09ec48140999ab6013c6aa804b009a0cc41928d1b1ace34d411281170d4203a419587bb056e220402981a31a55025e0268d3503b6012c68d8265012e3444a4582cb26a21e4c3cd8362812f0b3404ad1f10201022e1128309116901f604f904680e30e8401a804700af08b402b87cd27f901b6022916280d715cc222927280d301a4038915700d639ec0458d6e80d301a47ae806b1cf63d5c28d806d1a7e01f46fc8f65036e01ac73d83ad0855022e036838b1a7d01c603e8df90f1601a47ae806b1cf604547ab80bb245d01a60358e7b00fa37e408a806d1a7e01a464f8f631eca06b40db8e371e76035404a877901fa022c67180770aea0dcc0c18be100e21e1204ad15700da34fc7ab8f65035a38dc045937b19c5022e0358e7b00da34fc0348f65036e327c7b181850ae901a67ab8f6500fa37e40358e7b01760454021806d1a7e01a405f81ad036e0be471b8f3b256e0e449aa91310f1e3c7c180830b08f61b3482381391df23d9c5ea896d053d01f60368d3f03663d92036c06d1c6e058c0368e37074e01b471b806b1cf604542ba817102da338c7ab85770eaa0692038c06b1cf602646ce406d80d639ec48387630ede01b49238d9c80db01c478f806b1cf6241c3b0808b1e6202f46288ed7012e37e43b1877b00da0c0c1418699027a02540dc837101aa04543c1807d015a010410088f102860ccc23580b2817b0bc49b240b388f61e5c05f8033108a1d2c1a884b30f8a3d74400883708fe0f847a1407180d639ec48387630ef6025c6fc806d060204544f680ad008201c410082eb1dae00cc05986cd1ece0304116873a816701ac73d8f5d0a363d5a04bc0970166022c035813d012a06fc176832301ae314c14b8c930932126c24940b3811601ac73d89070ec61dbc6ce811b23aa0b2c05982ed02564de2059c06b1cf6241c6ce811b0ec61dbc8ea82cb011601a419082ff1e3e09a476b907f0f924152045c06b1cf6241c045806b1cf636743b180998ede491a045c09505120e1c0458f1f00e20ba4798408b9df20254144806b1cf6241c3b1877b01660c240364071826201a41a5406d822a482a035cf650342068c144806b08f611546fc8f65032e38dc06a81a3034234fc0218069017e01c401581d905fa085c0ee8c1f1dae0f740198f4d08fa3d740368c3c80e301340348bd900d611546fc8f65032e38dc06a81a11a7e068c021806907be01c47ae811908fa3d341fc83f51eae3d9c7a180bd006a33a43b1877b209a46d407e8f1f045a0c043f48ed71b5e0a3a038cf65034606840348c3700d611ec0cb8e371a7e01f422a8df901aa02fc1fb8f571e9a)) (q (ReplayFast.packedGroup 6 0x847f3801f00b2013402e84ed0a0a0a9403482892a6a0a640d183591155007e0088013003a25a400f803f80b2017415288bf053201a2010c059009e012402e82a500d20a645a0889a803f0044009896909ce144c0248051009e25345a0892b1fce019420281d109fa464c4a281150402107a00ec013002200745f3801f007e008449c403f8e3a143401f850d018a013c02581a30a1e382c7dd915d1f8900fe062803f00b60124025838d0371016e2cb835900b6013c024804b00ba017c0b7816b035e02a431a8884803b0044009801f009e0124028838d003900fe49880218a1e0cf200fc37100b20134024805d0e29004e0098021003e018c0278049036e24f42ad8c050aa60dd4486401f8042004c3108011009e01240288fc11f760f8c00f80611b75007e00f82cb002600447e0804f1f760f8c02480510162012c70580210c4210dc3b887eb08c5007e00980111f82013c7dd804900a202c40268f090096382c310803f003e0174a458dbb0062044c2b6822103fa3bb2030c0b108c61fd43fb89ed22ae481c2bb8e4502ce33d2010c06100260044027804900a200742ad8c050aa6018c01080df113e539c0be81712911037e1ba892280cb0124028804f00960192030c01300220182032d4f31c290186030806300920144027801d1fce10e403281d109f2522409e814b02da092c48a86dd06ea261c4c788bf06e6101497085f11216205c9f6820d137101962888c050dea25e41ba891480c301240278fe709fa2e240248051009e00747f385050c26156c602816d0aa62da41258061133a0dd448d406180c2263c45f89b909ca17c4a6b884080c301841ba891680c31bc42f88347113100767e0843b1f75004e009801d071a0086008917d138100761c680130022184c1c3838117d622fc4858927126626c200dd351246e042a009c011009e01240098fe70475004e008917d12e21c2c0ad801280230184072801b0dda007439a80110027004c1b8804f0ee654cc4bc802110ee441486f893480431cfc42088a280271bb42718b510a0a068c0a686e900b6016400f802100be17dc20891a7085a198c33584c700260ef48de86d50432037a008c0e500361bb400e873500c200440328b5112f2141427181c500b6016402f85f70822469c21686630cd6164426380130daa0cc449f88f480cb039400d801d0dda1cd4027877312c625e43478607220a2fdc43b873f2346210448a801f00ba47a40fe86b68023013c37687350ee60194a44813d029a052c00889b920422b02008c6ed0e6a04f4027804903a6263c49384e520a24fc4485855b0d42070c2c886cb297200420e9d021220a1e3448b4065933a522409e814b2042246a00ec0610a121ca403087170e361b9c00d86ed01ca016c02e850d02c208fc35f86cb0d9208d4180834b1256074c00e802100be11e424982dd05b646f40328e6312b908d603080e500361c6c394850d047e1afc37681610e2e185402c804b00be08d449c88ef125e24d449685e9253e161c2a0853d0d2a11ac464868b121908d603080e500361c6c394850d047e1afc19887170c2a0164027804b00be091c4c688f9131625ec11a929f0b0e15041e088d5122e383406e867a848f18540258247136626044ca890109424a7c33f88e4848f012c3048247130625f447b8457253e234c33f8d5d1149091e29e80590096017c34a846b048e265c47d85e9253e161c2a088d90d16246a123c3c10d2a1824202803f09ca457ca6c8815102e206425a84b30fe2445c437843f09ae468c22b8459044e221c8ff423f8dda05840e1823f120623dc47788fb0fda23e211fc6ed02c201340258deb03a624aa0a2d2690cfe0aa40a242359312115c4c641d3804a115c4b441b78ab652e20b6c04d0092184c149401b803a006c00f8021036e25c4393816d13762d9449b84f70bfa3bd45b588e9124222dca4183752a0105b6072872702da1a0c4ce90390dfe1bf41b5891b018222aa0b6c72702da2d9402c804f0092017427b85fd1dea2dac15281d30c0a24543718235117e0a642f5824f1e8a311c69c81db087a4e5211ac605009a0124060888f06ea437c074887910ee1fc43db9023046a0a2458088b3070e16dc2e1889308e210fc2b5912883a7074c49e416d8e4e115c0b6837116ca24f4a7f84f70bfa3bd443b8b6b1192408c48692ab113505b622b816d127a13dc2fe8b6b03a72434060889a82db1a0c024804f089a13dc81c93cf02f205b4a4441b78e5e25c2072c061036e074c29387310e6625a4072897081bf037c0c540e5a20a21ec41580e50032228a072c0e516ca24aa072c58b0b12441443b873f24d2013c02580e5128a2c9ca7b8331047e508c47a8435114503962c58589220a21dc39f9269047e508c882887b222e425407288f511460c2421a423f803e017447086850bf607f42b141d38e5625e20dbc23512c5046638788490031039602c804f0092012c02e88a3054a0a644928df480c303943958049009e112c0308931036e24ec0729437125a074c4868119009e012c2728265027a4c2440d881910224464437881f047e4ec40e281652362147a11fc37110d1074e00e8049070a052c1bf89a48233513c497406181ca018411f824712d2115c08c80011f4504660278fdb0092356402581d3094e0bbc08c847d12f648ac0a68e4a848f) (ReplayFast.packedGroup 6 0x97478282cb05d63e7c3668ee71f5e152c00d40339ee208ac0198ee682b3123c7d4849f1f420f94749847b015a3ed40ac40ad815a06cc6a44135836a18b206cc0d5008602ec94740339ee208941198f050aba3eba009c117008608ac01981e902be05cc71f8cef01aa02ac00987471e0a455c11b8cc4815702ac064c1a11a91009e01983fb004e3a4c0228c7b0086045406488370266144c09a8e3f01b209747b8822b100d04d608a8043006649444038cef043e08a402580c71e6103267d383fb004e3a4c08a8043006601140648c8d0d9a148c7d78fab045a0872064cdb103d23dc48c2832d09e9011605d8fa6804f14a461e4007826a03243ef80071f5e0afc0d181951f41001e7d38cef000e3b9c0228db102be38fc03b875926fd001e6778fa700b2059400382eb0b8e009c93e41658fbe01647d0816507f606560eb8f9e82cb3e8467787590fd63e9c05b93371c7e06543de81651119065621d81951a91001e3ef80b71b620f7c1fb83f51f523e7c08f83b70766151c003934d20de089c78240458fbe02dc02c83df045a0b9c7d4811f097225b46a4804518290b9e1ef83f707f63e847cf83a128390b762ab9492847b02ec1f193d280b708f402d40b9846202e447142db8d3e131a11bc23700b50b3618a831724ca421a157cca105490a86301860516050a7e04b8b2a852f53d411b932685270cec0e383988117186410d8f0b20160a4c1e880a301150a3e30f84a2851b1a7caa3428b897a47ea144cc4324c63c2c80583cf07560f5210ec0bb04390a1e37084050ce9098e1c78262812f025c2a38c0c812f293c3409389166e27fc0f8939d012e2a42142c14b0a9109fe204840b0e6d005600a932c83cf2cdc9c48c0c8143042c05081e7093a0a32134c4e505cd09961c38a908483498c364845083f713bca4341d588ae00fa08cc603023106de12781d482130e1c3508325037242341948285036d034e2d381fb2499002e0698abb02122c640058b1b13e60f0c58b828704d2219203fc10900162c6c58c80d315760dd45f88b71150e21dc13290e28017042403f80d306de090401281091632034c55d827f162e27cc14c82890c9a19f4589800b150e0dcc89c87450afa05a43e381e90a3220ac285924e801709fc34d807f04822c5c4f980010d0e1b9c15b834114320e248028091064e16240058b15040e2c1430085e111110a2613f8109163201fc12080d315762c5c4f980010d0e44445438341143202442c49073162909fe0848b1901a62aec3948c45162619f44f9911110b62a1a120c24117ce2c6a120c1091632056c58b80d31576180c1dc89f28213034c55d8c5916360dd403f836d148627cc955911910fe435458a8203162e17f462c8b1b01a62aec27b80c080ff27cc03f8b190482042458d87270e0d042603f8b190482034c55d8109003e2c5a084c07f113e2c6203fc0d3157601fc13f89f302122a1c3968b1b04ca0ee2084c0d3157604245898b910e5a2c6a084c0d3157631140848b1b04162b8a13fcb1701a62aec4f983c316362f9c03fc07f13e509a613f887701a62aec1ba90d512522c544d08a8680ff09a458b827f10ee034c55d828710ca411403f9505163501fe394807e850f09fc43b80d3157621cc5898c4516360dd4813427f81a62aec811873f10e62c4c6228b1b06ea0a1a134c0d3157617a4134884b20461cfc3d19267148627cc1278b81227207a48e38a8684d3009413480d3157617a41ba827f163509a6134829913e509a601285e90c421bb40ed8ae302c22c6c39a828a848313cc1208b1b04d20a240698abb06ea0a2e7cc80d315760e1c613426984822c6c27180d31576227c58c89df04d22a1c37b886504ca1c3c4f94289848213dc39a424189c613cc0128afd163209043948b170ff217a4436882b04ff27cc14c81db02622b8a120cafd163209fc6228b13234627cc03fcafd16323114589867d1e56034c55d894b00fe44445218a870a72090424291c884ff034c55d8b170ff2219442d9045150e44e44f940d386c2095c9d1836b06ce290c4f98a8705520ccc58c867f0dba252c8d086d910d6219443887af20261d0c90b88cd03d207ac58985f327822c5c58a9397053218048398697163604c4278839d0b1e034c571845b299509ee3268647257509a658c85f113e50996303860b162a0f3c57141d989f60f4c0ec424783d22e020bfc4d5285d048e09191e0802300440bf423f80220cba11dc011055d08d600885e2844300441e5421380220c4a107c0110745079600881e4841b004418d41fd8022084a0e9c0110515070e00888c0836f00442e741578022055a0d1c011041d053e008814e82db00444d3408180220202052c0110149051600887dc81070044041410b80222f6a072c01108a5037e0088bd8810b004404240a980222f3a045c011179901ce0088bc880cb004443a406180221a3202fc01108e50176008834280b700445d940598022213a028c0111761013e0088414809b00445d7402d802200b2025c01100e5012634c8144807f180c66e40218bce530200fc5fd0181007678283091ee1004e08b808a80230044009801d003e00fc4b4401f803e004400989690092012c2f4805900ba0a940108069053222ac37888a680970044009896900b201741528069053245f445d40498022004c027804912d2)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1cb8405280242920c6c691007d05ee0f8901f27ee09820bbc1f704c105ce0a480878146021a0b2c38727cd05861ba859882bf007c51841598bd619a20a7d261029a52820a2d12f0e21032ea6d80ca826b53f44148a68825f4124393816082471a7c11d411f8c161d9a08dc6052149045e30e909c822b15ec7b483931e25044e04289e481f3076c48294c281e3085443d910481cf17f405c40dd8c5e18cc2514045808a402c785825504b20b0c5e240af8bd2101430281e308ae076ca6c8441087e14742908231015e0f9c09140d999e6188c67840d7858251d2067c5f707f60ffc33340c98bee10c205cc40d051d02c61d890fe815b162c6ba40ab8bde09e2047d50d011a099a045c69108d6467c43286f70b5e16d48c7403d8d26429c43c87b7062221fc3a1887b105600ec314839b007a015c090821c81030dbc00140718cca17d2035c6931079003608f800c80af0ddc186405586f223b2029c34d0b3d01161c3808a806b0adc14440338dca2dba018c24502160a92014c6a1081d009e37481d2804701340a7401d85ea16842ff401b8bee10b2009c3fd0cca19b40a286d080231a7c04f86d2800f0624174818c8007000c07880111f59000e00d8e05000636c4067811301de00247d4801b1c0a007423e8fa108f63e9c7d683ef000636c40898031008631ec3b890f9000e3dc41798225045e08cc7738f051e623ebc0ee857900d60b74803826b0945001e00d8e050086000c6d88031022600247d48fa707de1dc487c876b0eee007423e8fa108f6004c4468fb5000e01a411882231f5e3c141e3849c803b006c7028003247a36c2009c0091f52006c70280031b62033c021801326c23e9a009c01b1c0a000c6d880cf022603bc3ba880f00123ea402a84ba80133eb40018db100363814004805500223a4c00980dd066a3dc43668faf0172089c06b401380223a4c0018db11a92004c71f81af1d26000c6d8801b1c0a31ec7cc857516ea1b3435c86c51f5e039c11682271dce3c140ee8081004633ba009c909248d0046008801b1c0a000c6d880cf022606846a481971c7e496467440119f4e02ec0088e92801300240088fa7003638140018db1019e044c021874d07c60f5c7d040119f4e02c406440099f4e3a4c05d801b1c0a000c6d880cf0086532c1f183f107d23e847d78f9f091648d2003c17b000d000e7d380110012000c0bb8fad0a5205cc0474011800605dc00e8fa907de33bc05b888d006638fc99b875d0ffa118421c801b1c0a1d5c3bd80d500121d247d09197085d0026001815f1f5a006c7028e3f01aa002423d800302e633bc03b8fa9003638144b3877922ae02ac0464009897e000c0af8e3f00223e7c01a847b003638140218c7b02e633bc7d685c9001202ac7b88013266e045c77387570e96016c11780688023000c01380110a523eb2008cc7b0006009c1fd81771f56057c09782db0e0e3eb40b98485002200a41d293bf09be1a1c2eb85d1028a097c94a401182e60fec0bb93c90d0a172c0c78010804f3eb400e8cef1f5211ec00180270036381406a89670efa1d9400181a10a9a3522019c15f0005009e0af8e3e803b05cc001400987d60f847d4848b1f41000e00191451d26000c0048e3f003a3eac0c08cef1f6a006c702811524a100767d48517004900260018fa91f5a3a4c0b58fab0a2e006c70281ad1a92059c4118cee800700747cf83fb1f5a00242918fab1f4e3a4c09980531c7e063400180270d9a1b040e18dc0804f3a4c09980091f5a3e9c2918fab003a3e7c00180450a26006c702913108f604540e5878f008631ec7d783f112da3b9c08d87010ba600a401380f88007006c702811500861ad434e86b91f5e000c019821c804f1a1c00d8e0518f617442eb92351dce3e841f18026803b3a4c00480450a26006c702801d08f644c471f805382ce014a00ec0091f4e0fa474980450a2604cc00d8e05022a014c0b38e3f26aa072c36d86c30f161e3c10f87db0fd600742338fa1074210ec1da8d490b2602b2029cfad0012148c74980450a2633bc0c6801b1c0a04540e5878b22ae15dc0d68d48801304cc7d6801b1c0a3a4c08a804318f63e9c05d80090cc619ac24284c7106e0f7c1fb83ff1f3e3e847d786d1006a0e8408d80571dcd002663d80091ee207bc35c854480133e9c029813300363814749811500860024263883707ee0ffc7cf8fa11f5e00d4119823c80133a4c7d380bb00a611ec00440539d26014c7d585191f4d014e749804502663eb400d8e05022a31ec0b580531c7e3e8409a84c7106e0f7c1ff8f9f1f4e3ebc01a80711dce046c7b88233072a0e4406c8f311f320c241388f04826b3a4c00d8e0502d638fc23d828303021de41648cee8013006c70281150011007600d8e05008631ec00e8faf046625b47b88ee7023707bc93e401d8602006c70286cd093a0072004c1cb0f16455c3c4877722624c4471f800902ce023467740f1808a3a4a056cca907fe3eba00dcfad033a05947da81b3035238fc0968e93015a35240ac8fa1003636c4018811b01a204d40da8f9907263cc47d383e30ab21d8c3b780f1059645d436683171f5e01b47824159825a059428981590ed105960ac8e93026a06a471f81b31a92080408d8db1059a049a06bcf0504e63cc200dc15918f6035c0da81271f320c045ba8c93210e) (ReplayFast.packedGroup 6 0xdd42e0871110ee408ca4189f7106211ac03f40218176030427b85fd271200dc38480ef01ae0084561846b041217f430194810cee21ec1df879101622b040198f0b13a502c6340812903960c6405889d8804311ac01b80ef0412145407890b510f620ac08a8c8f214a0084312866f13a5045601b8ac281e300dc3018ac281af02ec060846b271213dc01b80ef04120b2c348919f104e035c301860712ae29e4a048b2c81af1a4423580d70086467c41386df216a463c42388790b6a10242058555055a20c2077c9f700da2b62073c0d122ee03ba070c0a71681035e3ff8801218a21e442185bb2169030627b85fd00524e2401b870913ba2b3c56893b5017b00cc56040898052159c3579122808f1a64340865a8087011c0218482805f15ec08a8391072a3c82014c4eb0bfa038405d8029011200bc0fd8153029a3bd44f885eb053203045578a2f08ae4e0c01f8a750d1e110c560408982a60224017910101c22b32044c089005e44040708a00811300a41ba802f220207ec0708a5306ba2bba017c02909de022405e85fd018200a48d384691dea02ec05e8089005e2724065c3750d2243cc43b902310f620ac43c82ab16020f6c90f85c313ee076c5f6894913f102f6044802f220200a477a910310ee408c4fd9483149502260a99101158600a405d869121e621ec415802f08ae054c08d89da805f13bc0a9868300521a4488081fb2236519c77a80bd13b228ac55a82990bd6180c879887b0f221e9c41582df02f60224065802e817b13bc880802903f6279400f8ae88177125c012402998b202ec0a9849715ae125c05d81fb15ea13bc070814d141a2cf412780bd0052297401b8b5b0c0a039c5ab918b119e1e1c3e9838701ad039e39281350b12498c5ac402989de0db40a78aff056e00a205ec497141a02f477a8a5c817b125c01b8b5b0532069454f40bb829a01cc0a684ef0bfa1044381910b01763bd40a980bd12ee25cc5278ac713fe303459a811b016e214c1b893930e86035a05ed10b0176115c59a40bba21607ec57640b7849e1b8c3028457053242942f5884b10a6408c3d184e10e8646a41a893a90806101c1cd82b50566509c4f140ada1aa53fc596403b8d1e02b2019c36b0176023403d86e5053200ec046807b053217ac01982cb27061a0c05e80b7066229d405282e114e2162422b84708067186403d82990bd6180c07393970d2621ec43f8d7510561d0c2c490a503b60e6c28c836d14564f1401984f704fa09ac79b40e786da288203dc2990bd6180c12788cb0232489c95e9091270a01ec2c983970eb60e6a05dc36b017502f637285eb0076288405b8a75014a29c422b81db007e213432986ee81770ddc1ba86e5011a0a6401d8a72816f520443d87910f4e13dc0bd403b8bd6498c01a80450b1200ec42688490fc6404c42f9481145d023605b8a8b017a01e62f582990d260ddc6ba8603272e21ec41590a507e221fc3a188790f6e1e9c9c192a300f22fbc21a839b0c9a09441268337066a02ec188874722ae1e540468176817b02dc545939710ee408c89c938300da00bc56d900914c102de036802f053217ac05e81190076212c39f80b706be039a05ec58900da00bc1af9263017a02dc07388652026441421040e78ea2468205ec06d0c060ee41ba824f0e1e489c4d48b6121aa1e8442480bc816f0d7c56d406d8d0640e4017c60303ae02dc0178a8b27064e6c530836b146100be0d780e7053217ac30180f1119604643879227257a00bc2c48849072e0e6c03d9263214a02fc05d8121011a0fc43ab8c6524d601b42b889a281e303c40ee41ef8b120cc417041dd816e07720d7c0b706ee2a2c0d781dda73a0dba0d7c37715160dd4078c0b701ce0a642f5849706d62b5451881af03a61bfc37e80f11596520443d803f0f4e115c9d48723156503c60708045010a2b3c56080f1156502de1b681dd151602dc9cb41dd83ee1a1c0eb80e70532180c3858621273a077456d8119244e16240f7839683ef075c1ba836715b507760eb8603016e429c348836d167d02de43f874310ee408c43d882b0f4e075c1b683671352026456d4079853217ac30186df117a10d49cb869306ee0cdc43d8879233a1e9c41587b70c9219345f793a9214a0c4405b807918ca49d20ebc6ed03ae0dbc0a581dd23ca2a2a0eec60327064e5c1bb88db11be21ec43b887f034620ac39f874327a2429428c87f883af1bb438586210d0e07740eb8a8b117a10d42c481ef86620a320eec367078617ac3018acb0d221d4438641d787864e7455f40e7849e2afc1b380e704961c2c31083812746052c5458365117a4e0c21a939706ee1994336858911b6237c19881a30da2144c39a40e7849e092c14c85eb06d6039c01f81af8d2606bc54540e7892e2b54372845701ce2aca0d7c68f0d222b040228aca82b305649c48adc82b30b2c1a68c0c82af0a640d2824f05561bfc0eb860102b21f1c3e98b0106ae0dc409e8a9101af0b2c34185fd0dca1a840d780d71bda12940ab804d086506be35083bb06621b2402e8219035e024ca2141d78596252459841d38d060b2c6f990d0834b0ccc0d241cb8d1e29a444b90f283874e2456341af85320e720d4c46b1481068e14c860310f621fc4158743214a503400c419587360e5c3138629024202fc172418f82321c3c91392bd1092)) (q (ReplayFast.packedGroup 6 0x2c5468065289e2cd2032c70b00ca079c1c3820928c200a2032c9fb011a0194561820b0e0a2ba2091c14d0245066e0528b2c8313031c0c4402189fa07441c3802082a30f04304815082df1a440e5410d82662f52061c16f1f85008615b80c3021a1ab486c802104720cfc0e084af095202745ea404388d6010a0bec5111f2500fe0ae803e826f0b1410c400983a21b2c004809f208e1b2c004809f02f204dc0be819a802b0ccc00a82028357088c1a388772a6d041611181aa8127056c4fd85e904524e5c43b873f0dee138c118822b0cfa27dc0e8822f13b6015409e8189020a130c26280930bf6034c025410583a217a4114939710ee1cfc37b84e3046208ac11789db00aa04f40c4860306ee1f042e1889d0cfa27dc326803d012617ec1dd942b03ca034c4f28673009627e409d8bed020a27c2118c22b0cfe2722117c1d102960d9c279818a8457056c1148377254627ea114cbe713fd089e438887f204d089640d887104d10886a27800a8413163437d414389ca002a068c4e5218a1cfca77905c80ef3af41ac8171030606142d68dc919fa034403b89e30eae1d4c3b7878106fa050c165806f869a00a2033c06f00ce130411041c7a05221b443588650f4e1ebc822820925550056580839904a6071c00a4223a18a1cfc134421f8b86023a10cc679058e0dec01642178d361cac8674215a93202a2109c6850b422862104c24f0be2098c29742038552502a0cdd2770336012a003c14d000d08068d3814d0cf2436a0fdc6dd2375003e0078b6683ef003c1504053801e014a0fac00f174d07ce007929483df003c47f41ed801e1f0a0f3c00f0e6907760078b5483b3003c4df41d7801e26f20eac00f12dd074e0078a988397003c54b41c3801e2bc20d7c00f169506960078a3482f7003c5694177801e2cda0b1c00f1539057e0078b5c82b3003c5414157801e2aaa0a9c00f1675053e0078ade828b003c5b64135801e2c0a094c00f143d045600788b88227003c5794109801e0dba07ec00f144d03e60078a5a81e3003c4e740ef801e299a06bc00f1411032e00789e08183003c50b40bd801e2d3a05dc00f15f102e60078ada8163003c5b040ad801e2a3a051c00f165102360078b328113003c5974081801e2c3203fc00f149901ee00789fc80db003c562406b801e2baa02fc00f12d50146007831c808f19fc035403f80a2096c109836508361074163802c807736046d6851b1b5500ce0ec91fa8053003c040401f8ff638ea007cc590052003c00f89f0805300a4019800a806f076c14e808e806702ec0198683001e007c77a85fd09ee4e2481c803713b627244fd83750556547430186f901d253fc1a987f30f2220ac43b813d028204fc8118351049616dc2e18253007648f402389f70d0200fc19881f323960b8201fd4ff10fe1d0c301889d007e0e62023c13d0c06272444e8949008e27e4a34803f901207240e389d5011e044a01dd4ff10f21ebc4e4889d114200ec4fb894913f21a3c01f864b099a011c0a29469059e0a740e38519229e11c2023c3bb06620ccc17089d50b4e043406f8108807f0b4c16b82e3067207d4236879880771a0401d82d305ae0ccc2a589d52986044a01dc68105a607bc2a7403393fe003e77a800f18b2070c1a686ed03ce293c34487cb03a62cd40ab9038801f00cc00f8ef50076003c5208b0b02c2080c584400f806602ec77a803b0052002c1ba803f223221fc86f800f09c600dc05680a515d100fea4187cb149500ee9c487cb158500ce00f80bb1dea00cc01d803f06ea01ec036403f849e180c38781190f42162402340338c0600cc127870f06ea04649c287a10b12011c0464033a7064e2455c8a73007e13dc14c85eb119e00cc56080850d1e0754556403f80da4ed401f4033988200ca023c247214100fe0228ac080430e1c86c821700be05240519040803f1f2c00f802118b200fc165809702b1010e29d8046807f1a249209039166a070c0ab89fe80433bd400f8c59149d007e05d80211dea007c34485f90d2211ec37284f727ca40e48668b5f0f960eec56189db0c0652042f5829910f600fc3c3845704962ab429f80e080774e24516401f9dea008405d807f08d61a2486693e509ee1a441ba871110ee408c23d86e5003e520c580824b0f9602241dd89fb0196279430f8b82803f27243e5801f149500869c4802101761b9401d80432902541c8828ac1040628cc01a8a7880873bd443d882b0d06271451884f7207200dc51992c7017900ee01080bb0d221b941ba871110f621e443b887f0fe220ac40090c520461d0c03f846b0bfa13dc77a803709020304021803b221a44e415893f1049616f42e1888b139a133401e829d011e02e44e3408f88ae110421f80f9096d00ee01d86030c0e28fc51283cf14c9010e4fb815f14bd00ee1ba86910e2221dc81190c508d616e436f887910f6445c415803b10b202c41aa80c109c2132c204840502820acc15a880110fe1d0c240804310fa1d043d38791011e0264445827f0e721f643f3877901fa43dc24184b307660c641e2408f881211ac02188e7139a09fc39c950b0ea61de404780fd03da058c87b40c1991e52cc4e640b18b860d3a01dc3750d22193413d8351243e27dc4e689c30496443c4e594fd217a00ec8f989c680ff00a400540218d221b7c01480210556) (ReplayFast.packedGroup 6 0x2b1c1b889db0c06244c11390e30f522fbc0d1406589fa019203ec077070201b203bc38d06e2023c0498117070e034c034804304e209dc13a80f3028a04a40eb815f02ae02dc001857d026a071428d8b4100ee01f403a8bd4828b09d403d860321c621ec43b887f0f4e20ac8118743013103ce0a2860301e6275434992dd056221ec415921f0c51051609481d702be055c05b85eb227204d43e3882b0c5218ac30085890e420512079c6030bd618a4387884881a7023c14c807a8127024c14c8093011e0e341b880d30a26139ca15800b03ae07640fb8135049e17ac371840509c21f44425819481a7024c289808f06e2034c0798603049e17ac0c740f38c06093c848838703a5034e301824f0bd613e4274814d09ba1004911409380f6023e1c6837102d20a543dc860301e60e1c4ea92dd10ee1cfc047804b93aa21cc04989f703a203dc2fd83bb01a64fd4025408f86e20e340b487b90c0603cc1c389d525ba21fc3a18879100221ec41587f10d2617a444e80250f82277c02a829d0ca2170c27181f3027a51bc20b89f113ca12040474169871a08ec4ff838d04760dc41d4824f0fa208f4034800304e209dc1c38275048e21040b488650c9a0acc1589045036e0d540f4839b072e08c465281831e2215bc6b142478752212c3e885e912e62a441cd839722220cdc19a83310cfa2cac3e48b310c02189c10e8628847b0dc41d4884b0fa217a408b823d12ee25cc1cd8397023702fca15815c817f0484302811b274202fc10e423d86e205a415882648477180c1b880f30476015e30180f30bd21a4c96e82b11aea21ec43c887710fe20ac3db873f0e8618a4188889d0ff2015c1cd8397066e087211dc38713a908e65f7889c846f17a40ed884b01a2002a118c8710e8621948228351072e0a9c4d7422f849e17bc80c40018c42000201fc285007d084e109803e845b15fc01f401b803600fa007c621001d037606e803e8193032401f40cf819e00fa115c475007d08a631082ae803b007401f42238c420a5a050c0a1007d08662ed803e842f534401f41f98c4207e2108c5cd007d083ea5c803e841b084401f420b841e00fa104c20d007d07f60fe803e83d709bc01f41e78c423a6a0f2c621276d0776310882e839718849d241c997d600fa0c8c191007d070e2f9803e8217042c01f41c1a9ba00fa0d4cb8b007d056e0ad803e80e701cc01f419ba06200fa0c2c62126d505b64bf803e82c7268401f41598ac200fa031c063007d054e232803e826f18849a7412b8b4200fa08bc62103cd044e2ce803e82231ccc01f40e78c7200fa06dc633007d0366317803e819b184c01f40bb8c2200fa05ac5f7007d02ce2d5803e80a316a401f40438c42400a016c641007d008e31d803e801b190c01f400583464b72000c89104ae02cc30e838302264e740a5808723c6096c00086c9000a0a5c0e040058c3a05b40598383022e256c0d092f50362109409b40018086052c04381550706096c016839f0c3a095ca1c91e30cca008c9dc8217007e066c0008679286e4e7444880b302261a6c375834d281e01442ec87d710c6036c08b895b174606841518111287e149440e800d000a3d640c280b51e9e3b4c7ad8df719c208b424840b585360e4c06c8fbd09223822002c00d000a02d46cd8d99030a146c9288cc6816b0a641c989f71802363a002c00d103a02d401280e7104a07240028448816b49bc923400d903a367c67b8185016a02ec75d8e791d6e335c752829b001902ee8318e6f01ce001464240438c3a0e0ca1c814b23c619940aa825b004605b42f28217007e50dc095939d019a044c0d4807f00161b8403d82990176072c0a981dd0086058a05dc6e102b2070c02180ba839710140ed933309a106a601f94372872033408987f910ca20440e5800b0352133a0e5c03f022602cc30e943702aa085c1c1819b0002052c8f1866504b622443fc88651022079414c88710e8621ac3d79439004610a40b6939d0d36072c5458333242e080c1ce81eb038a070408b8e351c5e06cc0c284250d92373c667881d250107961108c1b099d072e15386651726508442a41af8bd2115c4334113819a04ac1c18113028604763f2802482271f94089811d035d044e0aa861d033600fc08e811301ae115c08d884d0f5e4e741b3814b03a603e412d91e305520ccc33288cd004602f208ec6e102aa187408e87e503364e741b3814b04b6478c332802303e6020405180ad008601fa0e0c71f023a1f9401f819b0002400c0aa91a523ca478c028810f281e3a6ca26411d8c3a04720cdc14b14a105763958aec825f0de40e041178706045a082c3770c1d02362728104808f1b7443c887710b21cfc2d886f2807f00fc023942b15d1011e4fd803f008e02343958b34811b011c01f94bf1669011e04685f10c16011c097808d16161a94525412f811a082c8158ac2808f00fc046820b158640ac11f8a4b008e2a32032c1d1051500fe032943700ca00fc0468025166a07841118ae910ee44140cd406596160094032812f15d2023401f91b910190196012803f011a13940328b47068e0414566837702961af2032c025007e0234272808b166900fe00581cb00ca033459a950710ee1cfc0ae808d0702469401f8a4b09c646da0e5c00b00ca2b0ca278b35189627ea0e0c7b50f6e408c43c92c280cb))) (q (q (ReplayFast.packedGroup 6 0x16001808f00da075402f807b000a002c2738025016e0dd4a278176800b023c036824f0bd60a640ea805f080a4af40bb8be7004a02dc07683730112024405640038bd2001c001800f003e023c002800b0de2009a002c003003e023c00c952110da20ac00785e9000a00943dc81da803f00640078003000e17a400f800b004200ec01292b5006a20341d7846909622c3c1df8a128077007c00180070016293c010800f080a0064a908865102221ac3d785e903a200ec271803d027a0594587939d070e2b1c0fa82ab0cae03ac8438b310ebe0b4a01ec23f25c22c3a01dd4d9047e2c3a010c00f000e000c00f800b080a0064a908865102221ac3d7886d105617a452789771522080c010802503b6078c2728035035e0a7414d84d107e614ca010c0192a4221ac3d7801f0006293c548921703d2001c04b8b2b03a24f0459881fb23fa0084587401f801e0064a9088652026440c9cb8007003e17a401d8a93000627540088065022d00ee80991030de200940328a84803f54844329013220617a49ce801f0de21604012823f1571007e9ce952110ca404c881801f15920114a9b401faa422194809837521bd006600780030bd2192c33f8019256a007c0138a2d149e0f0c4e44027800a009200fc08f0cfe19f40018a4f139201e49ce8a228033001c005400f800e002c00c942b00062bb400f8019001e04f40a3803b2856009c02a8aac807708d401d400f803e00640e8800f27b200ee55683c313c9003e00f80190006001400f801903a2144c00180290212003c0c5803b0a02421c1b4403b8c0617a401393970d260ddc43c919d0f6e193433f8311138e231c0d1402793aa0f0c538401f803207440a5902b23ca504400f8011004e271a00fc0190006003c85182a702960e0412d81d1282205548f2902b0042007ca40846b0d22011c04380a90cfa19fc51d401f8faa279a00cc5e9004a139437b88652026000c03881170032052c1b391e5214600444ea939713a227bc024909f142201dc5024019804a007c0018ac70bd2139437b8865202621b441581ab01ea4e5c0188589003227641e789d48063498ca7640278c7e275200fc01f000600941a389ff0bd2000c013802509ca1bdc4329045068e44e45488003022e00f404286fa804f000c0138af5078627a2013c003068e2bb200fc003022e01ba001c003004e0004014872b0049000e01380010212007c14c829500ae115c001869b004e04c400085e90dba08844e389d9071a50dca1a867f24ce0aac4f3886b08d653149eb89d513d6086ca8c8240803f1a6ca1a805701c6000c09887190e36117c22b845d000e17a40a186f710de21c43a0874300d201d428f839b073a00c40d081ad036639ac00f8dd703ca03542a188a91cb900c60928031032e067401d8e311a6e37bc73a829080770674111809504d6064c1828a7c806304947358e8f1a4a010c020936d19a606040638185007600c42558dbf1ae501d60e2851b0abd01a622b8331073a146c794824303ba072c26c405780d2001c0138003052a4ab438d869b0dce17a402b82371ada04dc0e28ceb1ada4db435f817f1a8a06b40c34069871a3c9c2f4822110ce0e4c7ca4027807a1f940988007286e009c08e800b0bd21bdc43687a7047221bc3a08865102220ac3f880c5000201a44068943015d01a62f486f710ca4114408886d105627949dd8ae12272210c53e85bb2756508a013c1430049001ea27809309ce053408b807109da105c003802700d20a646274027829a009c01e84e7013e0ba40ba80a10a5a01d412286d6814351bc273814d013a06e437d8126813f08a40e78188804f19b433c80e509bd001e276814d09ce045c0498071007a469c92b8679000e06840e7817502f249c41148026800f00f40cc8007026e1914034409389ce0804014944f022d023e01e91e88107471c1a086871432084ca49407d87fa1b5c17d812b0b2a086203bc0a51d3901c608b800280af219c005404b8142014410440358bd2139406884571041004e04f8002802300a49ce829900d2010c8ba8029070205541b0814b21b61994021801100e2004c08781e70371008627e828a800b00842898035000a276a010c03d004201f40058035158e276c55c86030d22022c05584e3157e4a7c2ea85fb020e0852002c913158e243c9c9800514e500d601e8035078619441ba807713aa015c494829510ca012a03bd29f24ca008407d8207043627c44fc81512856279201ac03d13fe0a6403b939313fe17a40108b0f00fa002c01a813d028e0524a158aed0c0a19542028b2b25c201849508816806b01f40058021161e07444ff824f0bd24e7c57686551656020c01a81b3253d00d60dc80fb04922cc401a86190436177a041c1bf037a027407d810304922cc401a92630106313203ec4f909d2136c0a684dd08ee07e203bc9ff053200f41d487d110960e5c1cd807700fa13cc7e4407d853225cc4bb85e9017e50ac576407785320ea43e8839b038a0e5c425824f12e625dc2f484e7001601dc32786f710ca411414391a9293e057203bc2990bd2046a01ec077071a0e041c3808f022e00f45638687000629cc4ed85a3002100f61c0838d070e01f403b8371158e17a430180930c8e19344878a7313b6404414c803c8127180c2f4919d25461a4453a408f871a01dc1c0851300fa) (ReplayFast.packedGroup 6 0x3c00c801502c60104388801790ee408c00b401580320224007801903de1c4443b9023002a005e056913900f5005600c80810002003c012801903de1c4443b9023002a005c035807b2556007c03f4015802a002a00cc0050027002400a8007001e00940a1800b0023022c1a38053011a07841bb8030801f00a400780110036004c0d380348027006c009939d0039004e0008043005e0122007c001004e000400c82cb0086002401280070016050c0078225236e1a143d488651022210ca6c85c30b6a004c05d819b0051006623d801b008600240128035005217c400a80070016508c40680190025006e0008043004a006c01381428037010c00d88410051006e014800110ca41140239139007e0072006c04300fe01ac05680a321be182c19982a910121a0443c923d0f5e0b540f8807a80130024000803280130024033802c8013002400a800d0032006c1a4802c803700048e480bb0dae012c07b813b00360bb40da9152803700040a9840d00f90026000801b0d0e00540e781cd0042003434f820b00121b42010c0010382006e00081cf039a042a00ac001004d001e0008015000e010c2c48111004a002c272801b29aa07a43df83b1079a21b43c8867d0bda000436480b30256039c06c80db00560aec15e804d0352544c01c84308037000400a8111004a001c005804309ca1b240898051016604ac07380370086067c37b8865208a27dc06f8021285a00f412793e900760adc00d8387020206c2010c001151644e401f803c802b0004003812b001d001e005800102560084a498007022604440128053002a1b2401582b700f601b462580ac8057000401540218002005436482bb004200ae44a810103f900860008007022604440128053002a04ac837802106e2499401140218002077c00a82bb0056044c088802500a61b2402880b30256036c010848d0bba0ef41409513085a00e60c082f4804300040038113025619c406e840100da022403d822f0145001e00080150d920144059812b01ce0ae4318836705ee4a340b58167000d00560008111004a1aec089805102561b1c2c4804500a6013c882887720460084002910510f6445c42e94fb10fe1d0c43b90230f2221e43478607002a02e40b089f6802b1ebc340885f019604541ba82ab12b20f6c90f8141027e11b42a88015007100860788005034a44e401080fc809f014c02780ee80a7000401f81aa809f000401f81ab1582030439280b0808b01140cf804f00a629645a68a6d140d013e000803f009d014e3478607233a28dc52b404f8042197a022c00101f202f406b8725007e05ea016c001019a02d40b6802c801b011400640418d2605ba011c1ed009e0102006c025004600342cb400f801e0a7a027c00f00a5012600782d0808f003c5484045801e1442021c00f02ed0106007814e807b003c56e403b801e2bea01bc00f16c500d60078a4e8053003c4ff401d801e2b1a009c00f15d900460078b0e801b004c011800d0002411c93b80cd006a085c00080b5002200140a9827706b60844085812d026606ec0b8801d005100d6011801324ae00447e5800f1d8a0e440be402d816a0334104802c804700040e681cf021602d40668022801b009400681cd0825003600081fd001a000401a80cf041100d6000802504da07340fe86d7001a000405a8059233605b2019c03f005100be0e181e9038d009e0a6807280430e1c000803f005204240108a190166039c06f802e80430e1c364834500ba082404e822c803f17541c3929f020e013c05380b500322d04041901d2a25006e0ff906f04aa52b200cd04724ee000405d81eb0032006c0ac81c302560eec0e4805b0d624f34070844726ce000409581590a4a09c40b98061028e06e200dc40d21ca000493b9047003210340f580b5002203841eb8447089e043400d80ff018608140dc827106b62eb45e58c1318ae37a46164019881a31a40c881b3041d004636580010d9a054c115800d0032056c64680112336108a008c0010d9a084400880c880330004366821100360046000813907f6056c263400f80020e340314007816a026c095820c800b000401f4003859e193416c4001800a000c007800100d601fc02f801101020064012806d000e05dca27800b080a115c302801f06e602b4010843f0fde2124852807a80430efc1e08f0b0111007e00c802500be075403580b700f5001e15584570c0a1a44881835306ea21ec43b887f243e1fc441590230e8606345808293053a087a000c003000a003c00c8001000d006603f806b002202043028be702ee42d443b9023003201b4a41807a80230044036800102ee00669ce807b270602b2008c011286e05da008c2ab0c0a017c1ba8011004a437c074835310ee21fc3f8882b20461d0c58082930b6e170c01b401186ea11ec28984e703a2002c202811f21be04f443c87b700224fbc056401186ea03a43f88693020a0c3c2379130801f000c002807f026205dc00781d10a0200440408033011201ec9c18161015a4e740364011801e0744001813102ee180c002807f216a21dc811807b29061984036400f8262001e08b80050006004403d40058006023c036800500d604c40bb83750c06075402f807b053217ac127870f0232489c3d08849072e0e6c31480990a0e08cc09083f12232002c10e873d0db5)) (q (ReplayFast.packedGroup 2 0x5c86f4003801e00541ba801300fe004c00180150002003c0b1808902c201ea001c0110002003c0098015000a11ec00681c300fe02b40f4869312520ccc097830f0f5a48f40014015802601b2008c3c90009001e003800f004a0004272803f002100160078019000a00541ba806c802b0064002806d0002) (ReplayFast.packedGroup 1 0x815b000200fc00280030246002c00480050006048c0038011001a00140d38002801b003c011806d00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29250 : (runProg 6 (evenMask 217) (s29250,get4 s29250 0) p29250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R (R Z7852 u47 47) u64 64),(R u1 Z4 1)⟩,⟨Z914,(R Z5161 u86 86),Z914,Z914⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,⟨(R u53 Z2807 53),Z7246,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3910,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1169 87),Z5457,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2212 u47 47),Z6594,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),Z7440,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z517,Z4352,Z517,Z517⟩,⟨Z1341,Z5748,Z1341,Z1341⟩,⟨(R u79 Z2436 79),(R (R Z6882 u47 47) u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3204,Z7586,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z696 78),Z4604,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z6006 u104 104),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2661,(R Z7072 u30 30),Z2661,Z2661⟩,⟨Z3441,Z7714,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z5313,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1957 102),Z6394,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,(R Z7292 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z317 87),(R (R (R Z4151 u42 42) u86 86) u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1215 87),Z5498,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2234,(R Z6666 u104 104),Z2234,Z2234⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7462 u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4408,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1384,(R (R Z5770 u42 42) u106 106),Z1384,Z1384⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6931 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3260,(R Z7643 u30 30),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z740 79),Z4674,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u1 Z1663 1),(R Z6100 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2703 124),Z7119,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3527,(R (R Z7753 u30 30) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5373 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2001 u47 47),(R Z6456 u30 30),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2909 u104 104),Z7366,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z365 68),Z4254,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),(R (R Z5546 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2278 124),(R Z6730 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3092 124),(R Z7485 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z619,(R (R Z4554 u42 42) u106 106),Z619,Z619⟩,⟨(R u124 Z1424 124),Z5806,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6988,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,Z7665,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z756 79),Z4732,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1782,Z6178,Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R Z7155 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3589,(R (R Z7786 u64 64) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1097 u30 30),Z5406,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2052 u38 38),Z6514,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2932 121),Z7411,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4292,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R (R Z5708 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2347,Z6824,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4570 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1497,Z5855,Z1497,Z1497⟩,⟨Z2607,(R Z7031 u47 47),Z2607,Z2607⟩,⟨Z3384,Z7683,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z5113 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z7199 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3639,(R Z7827 u47 47),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5170 u86 86),Z926,Z926⟩,⟨(R u53 Z1888 53),(R Z6348 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2818 53),Z7260,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,Z3971,Z228,Z228⟩,⟨(R u87 Z1176 87),(R (R Z5466 u42 42) u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2219,Z6614,Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z7444 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4367,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1349,(R (R Z5756 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u79 Z2443 79),Z6890,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3209,(R Z7604 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z700 78),Z4624,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1597 87),(R Z6028 u64 64),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2666,(R Z7079 u47 47),Z2666,Z2666⟩,⟨Z3469,(R Z7721 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z5326,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1969 102),Z6406,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2883 u64 64),(R Z7304 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4161 u86 86),Z334,Z334⟩,⟨(R u57 Z1239 57),Z5505,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R Z6678 u47 47),Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z7469,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4514 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1390,(R (R Z5777 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2487,Z6944,Z2487,Z2487⟩,⟨(R u124 Z3295 124),(R Z7647 u30 30),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z744 79),Z4687,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1698 65),Z6118,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2709 124),Z7126,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3534,(R (R Z7762 u30 30) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R (R Z5377 u42 42) u106 106),Z1018,Z1018⟩,⟨(R Z2024 u104 104),(R Z6470 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2916 57),(R Z7384 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4272,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1282,Z5551,Z1282,Z1282⟩,⟨Z2295,(R Z6742 u104 104),Z2295,Z2295⟩,⟨(R u124 Z3096 124),Z7490,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4558 u42 42) u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u124 Z1436 124),Z5816,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2575,(R (R Z7000 u30 30) u64 64),Z2575,Z2575⟩,⟨Z3352,(R Z7670 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1796,(R Z6194 u30 30),Z1796,Z1796⟩,⟨(R u117 Z2738 117),(R Z7166 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3595,(R Z7793 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),Z5411,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,(R Z6532 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7423,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,Z4300,Z436,Z436⟩,⟨Z1326,(R (R Z5713 u42 42) u106 106),Z1326,Z1326⟩,⟨(R u78 Z2378 78),(R Z6839 u30 30),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7533 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4576 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,Z5862,Z1533,Z1533⟩,⟨Z2613,(R Z7036 u64 64),Z2613,Z2613⟩,⟨Z3390,(R Z7688 u30 30),Z3390,Z3390⟩⟩,⟨⟨Z864,(R Z5141 u86 86),Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z6290 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z7220,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3645,(R (R Z7834 u47 47) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z944 87),(R Z5179 u86 86),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6362 u30 30),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2835 117),(R Z7275 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4130 u86 86),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u87 Z1180 87),(R (R Z5472 u42 42) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2223,Z6638,Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7451 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R (R Z4382 u42 42) u106 106),Z546,Z546⟩,⟨Z1367,(R (R Z5761 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2448,(R Z6900 u64 64),Z2448,Z2448⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7629 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4651,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1612 32),Z6054,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2673,Z7087,Z2673,Z2673⟩,⟨Z3475,(R Z7730 u47 47),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z5334,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6422,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2892,(R Z7333 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z341 4),(R Z4170 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5535,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6700 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3084 124),(R Z7474 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4528,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R (R Z5782 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2499,Z6964,Z2499,Z2499⟩,⟨(R u124 Z3302 124),(R (R Z7651 u30 30) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3568,(R Z7770 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),Z5384,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2028 u104 104),(R Z6490 u64 64),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2921 57),(R Z7391 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4276 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1310 u30 30),Z5562,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2319 u47 47),Z6781,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3100 124),(R Z7502 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4562 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1469 u30 30),Z5827,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2582,(R Z7016 u104 104),Z2582,Z2582⟩,⟨Z3359,(R Z7674 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5087 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1805,Z6214,Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R Z7187 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3615,Z7801,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1160 87),Z5420,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2123 121),(R (R Z6546 u30 30) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z7427,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4329 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,Z5723,Z1331,Z1331⟩,⟨(R u102 Z2388 102),(R Z6850 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3179 u64 64),(R (R Z7565 u47 47) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4584 u42 42) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨Z2639,(R Z7047 u104 104),Z2639,Z2639⟩,⟨Z3417,(R (R Z7696 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z882,(R (R (R Z5148 u42 42) u86 86) u106 106),Z882,Z882⟩,⟨(R u4 Z1837 4),Z6302,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z7229,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3684,(R (R Z7839 u64 64) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z956 87),(R Z5186 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1913 117),Z6374,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7280 u47 47) u104 104),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4136 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1197 32),Z5486,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2228,(R Z6652 u64 64),Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R Z7455 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4393,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1376,(R (R Z5766 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2469,(R Z6914 u47 47),Z2469,Z2469⟩,⟨Z3245,Z7639,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z736 79),Z4669,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6082,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2692 u60 60),(R Z7112 u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3495,(R (R Z7740 u30 30) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z5364,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R Z6446 u64 64),Z1977,Z1977⟩,⟨Z2903,(R Z7347 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z351 4),(R Z4181 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z5542 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2267 u60 60),(R Z6710 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3088 124),(R (R Z7478 u64 64) u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4540,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),Z5797,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2506 u104 104),(R Z6976 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3319,Z7658,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1744 102),Z6162,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2726 53),Z7143,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3581,(R Z7779 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5392,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2039,Z6498,Z2039,Z2039⟩,⟨(R u57 Z2928 57),(R Z7397 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4288,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1314 u30 30),Z5573,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2342,(R Z6792 u64 64),Z2342,Z2342⟩,⟨(R u124 Z3104 124),(R Z7512 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4566 u42 42) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1474,Z5846,Z1474,Z1474⟩,⟨Z2600,(R (R Z7024 u47 47) u104 104),Z2600,Z2600⟩,⟨Z3376,Z7678,Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z5104 u86 86),Z811,Z811⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z7193,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3632,(R Z7812 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3883,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1164 87),Z5427,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2131 u106 106),(R (R Z6566 u30 30) u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z7432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4340,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z5741,Z1337,Z1337⟩,⟨(R u79 Z2431 79),(R (R Z6871 u47 47) u104 104),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3183 u30 30),(R Z7577 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4588 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1566,Z5982,Z1566,Z1566⟩,⟨Z2649,Z7057,Z2649,Z2649⟩,⟨Z3424,Z7703,Z3424,Z3424⟩⟩,⟨⟨Z899,(R (R (R Z5152 u42 42) u86 86) u106 106),Z899,Z899⟩,⟨(R u68 Z1854 68),Z6318,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z7237 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3691,(R (R Z7847 u47 47) u64 64),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u86 86),(R Z5163 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1883 53),(R Z6338 u47 47),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2808 53),(R Z7248 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3914,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1172 87),Z5462,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2215 u47 47),(R Z6600 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7441 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z525 79),Z4356,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1344,Z5752,Z1344,Z1344⟩,⟨(R u79 Z2437 79),(R Z6883 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3205,(R Z7588 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z697 78),Z4608,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 Z1594 87),Z6010,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2662,Z7073,Z2662,Z2662⟩,⟨Z3443,(R Z7715 u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R Z5317 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1959 102),(R Z6398 u64 64),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2878,Z7295,Z2878,Z2878⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R (R Z4152 u42 42) u86 86) u106 106),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1218 87),Z5501,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2235,(R (R Z6670 u64 64) u104 104),Z2235,Z2235⟩,⟨(R u121 Z3036 121),(R Z7465 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4416,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1387,(R (R Z5772 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2481,Z6934,Z2481,Z2481⟩,⟨Z3261,(R Z7644 u30 30),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z741 79),Z4675,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2704,Z7120,Z2704,Z2704⟩,⟨Z3528,(R (R (R Z7756 u30 30) u47 47) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5374 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,Z6458,Z2014,Z2014⟩,⟨(R Z2910 u104 104),(R Z7367 u47 47),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),Z4256,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),(R (R Z5547 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2285 124),Z6733,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3093 124),(R Z7486 u47 47),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4555 u42 42) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1429 124),Z5809,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,(R Z7666 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z757 79),(R Z5073 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,Z6182,Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R (R Z7160 u47 47) u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3591,Z7787,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),Z5407,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u38 38),Z6518,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2933 121),Z7412,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R (R Z5709 u42 42) u106 106),Z1320,Z1320⟩,⟨Z2348,(R Z6828 u64 64),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7525 u30 30) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4572 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1498,Z5856,Z1498,Z1498⟩,⟨Z2608,(R Z7033 u64 64),Z2608,Z2608⟩,⟨Z3385,(R Z7684 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R Z5114 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R Z6270 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),Z7200,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3641,(R Z7829 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u23 23),(R Z5173 u86 86),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1891 53),Z6350,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),(R Z7264 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4125 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1177 87),(R (R Z5467 u42 42) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2220,Z6622,Z2220,Z2220⟩,⟨(R u121 Z2979 121),(R (R Z7447 u30 30) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z535,Z4368,Z535,Z535⟩,⟨Z1358,(R (R Z5757 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u79 Z2445 79),(R Z6895 u104 104),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3211,(R Z7615 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z701 78),Z4632,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u79 Z1598 79),Z6030,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2667,Z7080,Z2667,Z2667⟩,⟨Z3470,(R (R Z7722 u64 64) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z5329,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1970 102),(R Z6410 u30 30),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2884 u64 64),Z7305,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4164 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5508,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6682,Z2239,Z2239⟩,⟨(R u121 Z3040 121),(R Z7471 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4516 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1391,(R (R Z5778 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2490,(R Z6945 u64 64),Z2490,Z2490⟩,⟨(R u124 Z3296 124),(R Z7648 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z745 79),Z4689,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),(R Z6130 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2710 124),(R (R Z7131 u30 30) u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3547,(R (R Z7765 u30 30) u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R Z5378 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z6474,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2917 57),(R (R Z7385 u47 47) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4273 u42 42) u106 106),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1288,Z5553,Z1288,Z1288⟩,⟨Z2304,(R Z6747 u64 64),Z2304,Z2304⟩,⟨(R u124 Z3097 124),(R Z7495 u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4559 u42 42) u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1441 u96 96),Z5821,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2576,(R Z7008 u64 64),Z2576,Z2576⟩,⟨Z3353,Z7671,Z3353,Z3353⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5083 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1797,(R Z6196 u30 30),Z1797,Z1797⟩,⟨(R u117 Z2739 117),(R Z7167 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3596,(R (R Z7795 u47 47) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1156 87),Z5413,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u57 Z2095 57),(R Z6534 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z7424 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4310,Z440,Z440⟩,⟨Z1328,(R (R Z5715 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u102 Z2382 102),(R (R Z6842 u30 30) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7535,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4581 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),Z5864,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2623,Z7037,Z2623,Z2623⟩,⟨Z3412,(R (R Z7691 u30 30) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z875,(R Z5143 u86 86),Z875,Z875⟩,⟨(R u4 Z1833 4),(R Z6292 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),(R Z7221 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3647,(R Z7835 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z948 87),(R Z5181 u86 86),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6364 u30 30),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7276,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4132 u86 86),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u87 Z1181 87),Z5473,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2224,(R Z6642 u47 47),Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R (R Z7452 u30 30) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4383 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1369,(R (R Z5762 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7633 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4655,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1614 32),(R Z6062 u30 30),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2679,Z7107,Z2679,Z2679⟩,⟨Z3488,(R (R Z7731 u47 47) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z5336,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6426 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2896,Z7335,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z345 4),(R Z4172 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),Z5536,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,(R Z6702 u47 47),Z2247,Z2247⟩,⟨(R u124 Z3085 124),(R Z7475 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4532,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1395 32),(R (R Z5784 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2502 u104 104),(R Z6968 u47 47),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u124 Z3307 124),Z7653,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6146 u104 104),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u53 Z2723 53),Z7137,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3570,(R Z7773 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3832,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),Z5386,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2029,(R Z6492 u64 64),Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z7392 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4280,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1311 u30 30),Z5564,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2321 u47 47),(R Z6783 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3101 124),Z7507,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4563 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1470 u30 30),Z5838,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2583,Z7020,Z2583,Z2583⟩,⟨Z3372,(R (R Z7675 u47 47) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z791 79),(R Z5088 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,Z6218,Z1808,Z1808⟩,⟨(R u117 Z2743 117),Z7190,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3617,(R Z7803 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1161 87),(R (R Z5421 u42 42) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2125 121),(R Z6550 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z7428 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4330 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1334,Z5730,Z1334,Z1334⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6854,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7567,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4585 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1554 32),Z5970,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2645,Z7049,Z2645,Z2645⟩,⟨Z3418,Z7698,Z3418,Z3418⟩⟩,⟨⟨Z885,(R (R (R Z5149 u42 42) u86 86) u106 106),Z885,Z885⟩,⟨(R u4 Z1838 4),Z6306,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),Z7231,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3686,(R (R Z7840 u47 47) u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z961 87),(R Z5188 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1914 117),(R Z6378 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2846 117),(R (R Z7282 u64 64) u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4148 u86 86),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1200 32),Z5487,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,(R Z6654 u104 104),Z2230,Z2230⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7457,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4396,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1377,(R (R Z5767 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2472,(R Z6916 u64 64),Z2472,Z2472⟩,⟨Z3247,(R Z7640 u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z737 79),Z4670,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6090 u47 47),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),Z7114,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3498,(R (R Z7742 u30 30) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z5367,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R Z6448 u64 64),Z1984,Z1984⟩,⟨(R Z2906 u104 104),(R (R Z7356 u30 30) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4184 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R (R Z5543 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6716,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 Z3089 124),Z7481,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z595,Z4548,Z595,Z595⟩,⟨(R u32 Z1406 32),Z5800,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6978,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7659 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z753 79),Z4720,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1750 102),(R Z6166 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2728 53),(R Z7144 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3585,(R Z7781 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z5395,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2040,Z6502,Z2040,Z2040⟩,⟨(R u57 Z2929 57),Z7399,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4289,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1315,Z5575,Z1315,Z1315⟩,⟨Z2344,(R Z6819 u30 30),Z2344,Z2344⟩,⟨Z3105,Z7515,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4567 u42 42) u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1476,Z5849,Z1476,Z1476⟩,⟨Z2601,(R (R Z7026 u64 64) u104 104),Z2601,Z2601⟩,⟨Z3378,Z7680,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z6238,Z1816,Z1816⟩,⟨(R u117 Z2748 117),Z7194,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3633,(R (R Z7820 u47 47) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3884,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1165 87),Z5429,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2189,(R (R Z6568 u30 30) u64 64),Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7433 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z493,Z4344,Z493,Z493⟩,⟨Z1338,Z5742,Z1338,Z1338⟩,⟨Z2432,(R (R Z6873 u64 64) u104 104),Z2432,Z2432⟩,⟨Z3197,(R Z7578 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z693 78),Z4592,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1590 87),Z5986,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2658,(R Z7067 u64 64),Z2658,Z2658⟩,⟨Z3425,(R Z7704 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z905,(R (R (R Z5153 u42 42) u86 86) u106 106),Z905,Z905⟩,⟨(R u68 Z1859 68),Z6322,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7238 u30 30),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3692,(R Z7849 u47 47),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z916 u86 86),(R Z5164 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1885 53),Z6342,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3934 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1174 87),(R (R Z5464 u42 42) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2216,Z6602,Z2216,Z2216⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7442,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z526 79),Z4365,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1346,(R (R Z5753 u42 42) u106 106),Z1346,Z1346⟩,⟨(R u79 Z2440 79),Z6884,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3206,(R (R Z7596 u30 30) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z698 78),Z4616,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u79 Z1595 79),Z6022,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2663,Z7075,Z2663,Z2663⟩,⟨Z3445,(R Z7719 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z5323,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1967 102),(R Z6400 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2880 u64 64),(R Z7297 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4156 u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5502,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2236,(R (R Z6672 u64 64) u104 104),Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z7466,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4418,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1388,(R (R Z5773 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2483,(R Z6936 u30 30),Z2483,Z2483⟩,⟨Z3263,(R Z7645 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),Z6110,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2706 124),Z7121,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3530,(R (R Z7757 u30 30) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5375 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2020,Z6466,Z2020,Z2020⟩,⟨(R Z2911 u104 104),(R Z7369 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z5549 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2287 124),Z6734,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3094 124),(R (R Z7487 u47 47) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4556 u42 42) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u124 Z1430 124),Z5812,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6995 u30 30) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z7667 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z758,(R Z5074 u86 86),Z758,Z758⟩,⟨Z1788,Z6186,Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z7161 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3593,(R Z7790 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1100 u30 30),Z5408,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2055,Z6526,Z2055,Z2055⟩,⟨(R u121 Z2934 121),(R Z7417 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4296,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R (R Z5710 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2351,(R Z6829 u30 30),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7529 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4573 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1499,Z5858,Z1499,Z1499⟩,⟨Z2610,(R Z7034 u47 47),Z2610,Z2610⟩,⟨Z3386,(R (R Z7686 u47 47) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5138 u42 42) u86 86) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z6274,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z7201 u64 64),Z2753,Z2753⟩,⟨Z3642,(R Z7830 u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u23 23),(R Z5177 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6354,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2833 117),(R Z7272 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4126 u86 86),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1178 87),(R (R Z5469 u42 42) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2221,(R Z6630 u104 104),Z2221,Z2221⟩,⟨(R u121 Z2981 121),(R Z7448 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4380,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1363,(R (R Z5759 u42 42) u106 106),Z1363,Z1363⟩,⟨(R u79 Z2446 79),Z6897,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7619 u104 104),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4636,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6042,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2670,(R Z7081 u64 64),Z2670,Z2670⟩,⟨Z3471,Z7728,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z5330 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6412 u30 30),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2885 u64 64),(R Z7306 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4165 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),(R (R Z5532 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2240,(R Z6686 u64 64),Z2240,Z2240⟩,⟨(R u121 Z3041 121),Z7472,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4520,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1392,(R (R Z5779 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2492,Z6955,Z2492,Z2492⟩,⟨Z3298,(R (R Z7649 u30 30) u47 47),Z3298,Z3298⟩⟩,⟨⟨(R u79 Z746 79),Z4690,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1703 65),(R Z6132 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2715,(R Z7132 u30 30),Z2715,Z2715⟩,⟨Z3563,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5380 u42 42) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2026 u104 104),(R Z6484 u47 47),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2918 57),(R Z7386 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,(R (R Z4274 u42 42) u106 106),Z387,Z387⟩,⟨Z1302,Z5555,Z1302,Z1302⟩,⟨(R Z2316 u47 47),(R Z6763 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3098 124),(R Z7500 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4560 u42 42) u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,⟨Z2580,(R Z7010 u104 104),Z2580,Z2580⟩,⟨Z3355,(R Z7672 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5084 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1802,Z6206,Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z7169 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3613,(R Z7796 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1157 87),Z5414,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u57 Z2100 57),(R Z6538 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2938 121),Z7425,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4314,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1329,(R (R Z5716 u42 42) u106 106),Z1329,Z1329⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6843 u30 30),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3158,(R Z7538 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4582 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),Z5868,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2634,Z7038,Z2634,Z2634⟩,⟨Z3413,(R Z7692 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z877,(R Z5146 u86 86),Z877,Z877⟩,⟨(R u4 Z1834 4),Z6294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),Z7227,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3651,(R (R Z7836 u64 64) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z950 87),(R Z5182 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 Z1909 117),Z6366,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R Z7277 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R Z4133 u86 86),Z281,Z281⟩,⟨Z1182,Z5477,Z1182,Z1182⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z7453,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4384 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R (R Z5763 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2465,(R Z6907 u30 30),Z2465,Z2465⟩,⟨(R Z3237 u47 47),Z7636,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z733 79),Z4656,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1623 32),Z6074,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2690 u60 60),(R Z7108 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3489,(R (R Z7735 u30 30) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5338,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1975 102),Z6430,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2898,Z7339,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z346 4),(R Z4175 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),Z5538,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2249,(R (R Z6706 u47 47) u64 64),Z2249,Z2249⟩,⟨(R u124 Z3086 124),(R (R Z7476 u47 47) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4536,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1399 32),(R (R Z5785 u42 42) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2504 u104 104),(R Z6970 u64 64),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3314 u96 96),(R Z7654 u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z750 79),Z4701,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u42 42),Z6150,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),Z7141,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3574,(R Z7775 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5388,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2036,(R Z6494 u30 30),Z2036,Z2036⟩,⟨(R u57 Z2926 57),Z7393,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4284,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1312,Z5566,Z1312,Z1312⟩,⟨Z2322,(R Z6787 u104 104),Z2322,Z2322⟩,⟨(R u124 Z3102 124),Z7510,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4564 u42 42) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1471 u30 30),Z5841,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,(R Z7021 u64 64),Z2585,Z2585⟩,⟨Z3373,(R Z7676 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5092 u42 42) u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1813,Z6226,Z1813,Z1813⟩,⟨(R u117 Z2744 117),Z7191,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3619,(R Z7806 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3881,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1162 87),Z5422,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u121 Z2126 121),(R Z6554 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z7430,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4332 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,Z5737,Z1335,Z1335⟩,⟨(R u78 Z2390 78),(R Z6855 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7568 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4586 u42 42) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1557 32),Z5974,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R Z7052 u64 64),Z2647,Z2647⟩,⟨Z3420,(R Z7699 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z887,(R (R (R Z5150 u42 42) u86 86) u106 106),Z887,Z887⟩,⟨(R u68 Z1848 68),(R Z6310 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),(R Z7232 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3689,(R (R (R Z7841 u47 47) u64 64) u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R Z5189 u86 86),Z967,Z967⟩,⟨(R u117 Z1917 117),Z6382,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7287 u47 47),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R (R (R Z4149 u42 42) u86 86) u106 106),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u32 Z1202 32),Z5492,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2232,(R Z6658 u104 104),Z2232,Z2232⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7459,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1378,(R (R Z5768 u42 42) u106 106),Z1378,Z1378⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6926 u104 104),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3258,Z7641,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z738 79),Z4672,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6094,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u124 Z2697 124),(R Z7117 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3501,(R Z7744 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z5368,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,Z6450,Z1990,Z1990⟩,⟨Z2907,(R Z7357 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z353 4),(R Z4186 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R (R Z5544 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2274 124),(R Z6725 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3090 124),(R Z7482 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z599,Z4552,Z599,Z599⟩,⟨(R Z1418 u60 60),Z5801,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6979 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,(R Z7661 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z4729,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1762 u106 106),(R Z6168 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),(R Z7146 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3586,(R Z7782 u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z5402,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2047,Z6506,Z2047,Z2047⟩,⟨(R u121 Z2930 121),(R Z7401 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4290,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,Z5576,Z1316,Z1316⟩,⟨Z2345,Z6821,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7518,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4568 u42 42) u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1495,Z5852,Z1495,Z1495⟩,⟨Z2602,(R Z7028 u47 47),Z2602,Z2602⟩,⟨Z3380,(R Z7681 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z5107 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z6246,Z1817,Z1817⟩,⟨(R u117 Z2749 117),Z7195,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3635,(R Z7821 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1166 87),(R (R Z5454 u42 42) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7434 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4346,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1339,Z5745,Z1339,Z1339⟩,⟨(R u79 Z2434 79),(R Z6877 u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3199,(R Z7582 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z694 78),Z4596,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u79 Z1591 79),(R Z5990 u30 30),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2659,Z7070,Z2659,Z2659⟩,⟨Z3427,Z7708,Z3427,Z3427⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5155 u42 42) u86 86) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1860 68),(R Z6326 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7242 u104 104),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3696,(R (R Z7850 u47 47) u64 64),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5167 u86 86),Z917,Z917⟩,⟨(R u53 Z1887 53),(R Z6346 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2817 53),(R Z7259 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z3958,Z225,Z225⟩,⟨(R u87 Z1175 87),(R (R Z5465 u42 42) u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2217,(R Z6606 u104 104),Z2217,Z2217⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7443 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z531 79),Z4366,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1347,(R (R Z5754 u42 42) u106 106),Z1347,Z1347⟩,⟨(R u79 Z2442 79),Z6886,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3208,(R Z7599 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z699 78),Z4620,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z6026 u64 64),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2665,(R Z7076 u104 104),Z2665,Z2665⟩,⟨Z3446,(R (R Z7720 u47 47) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5325,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1968 102),Z6402,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2881 u64 64),(R Z7301 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4160 u86 86),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1235,Z5504,Z1235,Z1235⟩,⟨Z2237,Z6674,Z2237,Z2237⟩,⟨(R u121 Z3038 121),(R Z7468 u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4420,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1389,(R (R Z5775 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2486,(R Z6940 u104 104),Z2486,Z2486⟩,⟨(R u124 Z3291 124),(R (R Z7646 u30 30) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4685,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),Z6114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2707 124),(R Z7122 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3531,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5376 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2021,(R Z6469 u104 104),Z2021,Z2021⟩,⟨(R u57 Z2914 57),(R Z7371 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4269,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z5550 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),Z6736,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3095 124),(R Z7488 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4557 u42 42) u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u124 Z1435 124),Z5813,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2560,(R Z6996 u30 30),Z2560,Z2560⟩,⟨Z3351,Z7669,Z3351,Z3351⟩⟩,⟨⟨(R u32 Z777 32),(R Z5077 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,Z6190,Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R (R Z7162 u64 64) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3594,Z7792,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1101 u30 30),Z5410,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2056 u38 38),(R Z6530 u64 64),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2935 121),Z7421,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4297,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5712 u42 42) u106 106),Z1325,Z1325⟩,⟨(R u102 Z2376 102),(R Z6838 u64 64),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7530 u30 30) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4574 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),Z5859,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2611,(R (R Z7035 u47 47) u64 64),Z2611,Z2611⟩,⟨Z3388,(R Z7687 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z859,(R Z5139 u86 86),Z859,Z859⟩,⟨(R u4 Z1828 4),Z6286,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R Z7217 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3644,(R (R Z7831 u47 47) u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R Z5178 u86 86),Z941,Z941⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6358,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2834 117),Z7274,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4128 u86 86),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1179 87),(R (R Z5471 u42 42) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2222,Z6634,Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R Z7449 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z543,(R (R Z4381 u42 42) u106 106),Z543,Z543⟩,⟨Z1364,(R (R Z5760 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u79 Z2447 79),(R Z6898 u47 47),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3233 u64 64),(R (R Z7620 u47 47) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4648,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1611 32),Z6046,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2672,Z7086,Z2672,Z2672⟩,⟨Z3472,(R Z7729 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z5331,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6418,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2890,Z7332,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z340 4),(R Z4166 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),Z5533,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,(R Z6688 u64 64),Z2241,Z2241⟩,⟨(R u124 Z3083 124),(R Z7473 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4524,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1393,(R (R Z5781 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2496,(R Z6958 u64 64),Z2496,Z2496⟩,⟨(R u124 Z3301 124),(R Z7650 u30 30),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4691,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1706,Z6138,Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z7135 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3566,(R (R Z7768 u30 30) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5381 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2027 u104 104),Z6486,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2920 57),(R (R Z7387 u64 64) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4275 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1309 u30 30),Z5560,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2318 u47 47),Z6767,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3099 124),Z7501,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4561 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1464,Z5826,Z1464,Z1464⟩,⟨Z2581,(R Z7015 u64 64),Z2581,Z2581⟩,⟨Z3357,(R Z7673 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5086 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1803,(R Z6210 u104 104),Z1803,Z1803⟩,⟨(R u117 Z2741 117),Z7176,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3614,(R Z7797 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1158 87),Z5417,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2121 121),(R Z6542 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z7426,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4328,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1330,Z5721,Z1330,Z1330⟩,⟨(R u78 Z2384 78),(R (R Z6847 u30 30) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3175,(R Z7555 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4583 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5954,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2635,Z7042,Z2635,Z2635⟩,⟨Z3415,(R Z7695 u30 30),Z3415,Z3415⟩⟩,⟨⟨Z879,(R Z5147 u86 86),Z879,Z879⟩,⟨(R u4 Z1836 4),Z6298,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7228 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3680,(R (R Z7837 u47 47) u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z954 87),(R Z5185 u86 86),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1911 117),Z6370,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2844 117),(R Z7279 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4134 u86 86),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1196 32),Z5479,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2226,(R Z6650 u64 64),Z2226,Z2226⟩,⟨(R u57 Z3014 57),Z7454,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4392,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,(R (R Z5764 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2467,Z6910,Z2467,Z2467⟩,⟨Z3243,(R Z7637 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u79 Z735 79),Z4660,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6078 u104 104),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2691 u60 60),Z7109,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3491,(R Z7736 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5339,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6442,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2900,(R Z7342 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z347 4),(R Z4176 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),Z5540,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6708 u47 47) u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3087 124),(R Z7477 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4538,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1400 32),(R (R Z5788 u42 42) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2505 u104 104),(R Z6972 u30 30),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,Z7656,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z6158 u47 47),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u53 Z2725 53),(R Z7142 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3575,Z7777,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5391,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2038,(R Z6496 u30 30),Z2038,Z2038⟩,⟨(R u57 Z2927 57),(R Z7394 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4285,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1313 u30 30),Z5571,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2334,Z6791,Z2334,Z2334⟩,⟨(R u124 Z3103 124),(R Z7511 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4565 u42 42) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1472 u30 30),Z5842,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2599,(R Z7023 u104 104),Z2599,Z2599⟩,⟨Z3375,(R (R Z7677 u64 64) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z799 78),(R Z5101 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1814,(R Z6232 u64 64),Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R Z7192 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3882,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),Z5423,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2128 121),(R Z6562 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R Z7431 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4336,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,Z5738,Z1336,Z1336⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6859,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7576,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4587 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1560 32),Z5978,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2648,Z7053,Z2648,Z2648⟩,⟨Z3422,Z7701,Z3422,Z3422⟩⟩,⟨⟨Z888,(R (R (R Z5151 u42 42) u86 86) u106 106),Z888,Z888⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7233,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3690,(R Z7845 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z5192 u86 86),Z970,Z970⟩,⟨(R u102 Z1955 102),Z6386,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7289 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u79 Z316 79),(R (R (R Z4150 u42 42) u86 86) u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1205 u23 23),Z5493,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2233,(R (R Z6662 u47 47) u104 104),Z2233,Z2233⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7460 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4402,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1381,(R (R Z5769 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R Z2477 u47 47) u64 64),Z6928,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3259,(R Z7642 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z739 79),Z4673,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1659,(R Z6098 u64 64),Z1659,Z1659⟩,⟨(R u124 Z2700 124),(R Z7118 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3505,(R (R Z7747 u30 30) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨(R u68 Z1010 68),Z5369,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u47 47),(R Z6454 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2908 u104 104),(R (R Z7361 u30 30) u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4188 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R (R Z5545 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2276 124),(R Z6728 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3091 124),Z7484,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z618,(R (R Z4553 u42 42) u106 106),Z618,Z618⟩,⟨Z1423,Z5805,Z1423,Z1423⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,Z7662,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z755 79),Z4731,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨(R u53 Z2731 53),Z7148,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3587,(R Z7785 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,Z5404,Z1088,Z1088⟩,⟨Z2050,(R Z6510 u104 104),Z2050,Z2050⟩,⟨(R u121 Z2931 121),Z7409,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4291,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,Z5586,Z1317,Z1317⟩,⟨Z2346,(R Z6823 u104 104),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7520,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4569 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨Z2606,(R Z7030 u64 64),Z2606,Z2606⟩,⟨Z3382,(R Z7682 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z5111 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6254 u30 30),Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R Z7196 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3637,(R Z7824 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1167 87),Z5455,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2210 u47 47),(R Z6578 u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7438 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4350,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1340,Z5746,Z1340,Z1340⟩,⟨Z2435,(R Z6880 u64 64),Z2435,Z2435⟩,⟨Z3200,Z7584,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z695 78),Z4600,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1592,Z6002,Z1592,Z1592⟩,⟨Z2660,Z7071,Z2660,Z2660⟩,⟨Z3428,(R Z7712 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5156 u42 42) u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1864 68),Z6330,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z7244,Z2806,Z2806⟩,⟨Z3718,(R Z7851 u64 64),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29250 ok29250)
