import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437472284) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 7822230229749414133804) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 7969822179145682452492) (lf 1663115) (lf 1663115)) (node (lf 7449731119) (lf 7010609514903689986084) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 102263507845178) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715651726) (lf 9372080992216517935150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 6936669407425293664276) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 7969849227131725791292) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 126450682740764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 1135009369001230394) (lf 66524279119897) (lf 66524279119897)) (node (lf 977398781112287384) (lf 7010456384819777716246) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211553)) (node (node (lf 33537319477275) (lf 123157382692916) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548465) (lf 122060287008856) (lf 1548465) (lf 1548465)) (node (lf 16443580613) (lf 999902481704517658) (lf 16443580613) (lf 16443580613)) (lf 3440987))) (node (node (node (lf 1204363) (lf 1105974) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 8486457131592242069548) (lf 12550774955) (lf 12550774955)) (node (lf 120959836651660) (lf 1044956069225103372) (lf 120959836651660) (lf 120959836651660)) (node (lf 974899) (lf 7674674288259443916838) (lf 974899) (lf 974899))) (node (node (lf 9887652997286160605188) (lf 1008923970718318597) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 7969714097152671875092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1139548161054572732) (lf 122060556189758) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10256632912558071889926) (lf 1035944469373550620) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 8486511197877514797142) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 6936768487716607623190) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309873)) (node (node (lf 123156108083344) (lf 116560715481146) (lf 123156108083344) (lf 123156108083344)) (node (lf 1459212463588810756) (lf 7305577262904345001996) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 135805324288199) (lf 6493992592248802672672) (lf 135805324288199) (lf 135805324288199)) (lf 3211625))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 810743595673223214) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123159329702032) (lf 990876589946519566) (lf 123159329702032) (lf 123159329702032)) (node (lf 8121131093) (lf 990893084902883376) (lf 8121131093) (lf 8121131093))) (node (node (lf 3288473615) (lf 1144052852877934716) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 1135009369000722486) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415255) (lf 990888684977258516) (lf 135804250415255) (lf 135804250415255)) (lf 3195139)) (node (node (lf 5972893717) (lf 138546787581980) (lf 5972893717) (lf 5972893717)) (node (lf 68723570745373) (lf 846753702403866636) (lf 68723570745373) (lf 68723570745373)) (node (lf 123160269373654) (lf 999917874599100438) (lf 123160269373654) (lf 123160269373654)) (lf 3162431)) (node (node (lf 12148121765) (lf 117661971955796) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 6936669403027247153164) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 7010591498306157215776) (lf 15638257833) (lf 15638257833)) (lf 3473779))) (node (node (node (lf 1384583) (lf 95665565057029) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 95665565319214) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 990895281644470286) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 990910677089189936) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 94563234840604) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 1144037459110920246) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882133) (lf 999903580813508628) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 32437539397643) (lf 102266258800686) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216705583) (lf 972874283179769904) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321425) (lf 990882088310046746) (lf 15101321425) (lf 15101321425)) (lf 3440975)) (node (node (lf 1035923583082487942) (lf 139652607492186) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 990879888347234316) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 7969930276531855818784) (lf 2056363) (lf 2056363)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 116553869918215) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 9297969755648862617644) (lf 12416589993) (lf 12416589993)) (node (lf 14832771275) (lf 7674692288364302270476) (lf 14832771275) (lf 14832771275)) (node (lf 139654017630382) (lf 8560136017098110894116) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11476770955) (lf 123154228576334) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1144013269854765108) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 7674539170375017906196) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089211) (lf 7969876248729490063420) (lf 2089211) (lf 2089211))) (node (node (lf 83417800140907063963435012) (lf 981886979388424220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 1135030259721961550) (lf 101716906541208) (lf 101716906541208)) (node (lf 50033349713947) (lf 6125039690877872898070) (lf 50033349713947) (lf 50033349713947)) (lf 3195173)) (node (node (lf 18143888187405) (lf 139650057355316) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515681) (lf 6936615359831718608908) (lf 1515681) (lf 1515681)) (node (lf 16376463556) (lf 7674728324857902694426) (lf 16376463556) (lf 16376463556)) (lf 3318163))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 8486466138791496826924) (lf 11745452171) (lf 11745452171)) (node (lf 100949364581849158054887438) (lf 7010429358823966933006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111830139851395718072385586) (lf 990895283255083046) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 1135026961187028997) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 9371900851529957670964) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 6493992585651732906004) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141374) (lf 122060556255302) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 118207768879251) (lf 1008923970718318620) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224218816401005428890) (lf 9372081014206750490710) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 999900282412793878) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 999880490532110348) (lf 14295802051) (lf 14295802051)) (node (lf 135805189808295) (lf 6789149504627947126816) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 1237127) (lf 837764097616855084) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 810743598491795502) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 6936696425724523053070) (lf 5704933443) (lf 5704933443)) (node (lf 7852433461) (lf 7231970450385677025328) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957261) (lf 442396) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 981901273039798326) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 7969822183543728963604) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 10268893333) (lf 98967589650476) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 120956211978260) (lf 16980091067) (lf 16980091067)) (node (lf 139652943790294) (lf 6493974574551758274586) (lf 139652943790294) (lf 139652943790294)) (lf 3195205)) (node (node (lf 56628540153895) (lf 14228062292) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 7969687071156861091852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 999900283083882528) (lf 893003) (lf 893003)) (lf 3375481))) (node (node (node (lf 1384581) (lf 1144009971790233646) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 8265096203806836424750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 990910674807488526) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 7674692312553558081592) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 1144008871808172060) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 1008908577555464250) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426865689) (lf 7969930269934786052116) (lf 66526426865689) (lf 66526426865689)) (lf 3277077)) (node (node (lf 10404224881745549475850) (lf 119858445107246) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325179) (lf 855787289937690684) (lf 17114325179) (lf 17114325179)) (node (lf 15101305049) (lf 8560036932408750424090) (lf 15101305049) (lf 15101305049)) (lf 3391829)) (node (node (lf 3288670247) (lf 139653010145376) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 999889286625263628) (lf 15638012103) (lf 15638012103)) (node (lf 892973) (lf 990910676015448096) (lf 892973) (lf 892973)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 138547391594524) (lf 548899) (lf 548899)) (node (lf 3154485291) (lf 1008900880973873196) (lf 3154485291) (lf 3154485291)) (node (lf 14832722061) (lf 8560136003903971360780) (lf 14832722061) (lf 14832722061)) (node (lf 1657385143260479568) (lf 999913477492047908) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13624270987) (lf 139646903238734) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9297996781644673400884) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 6125039689778361270292) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065756268) (lf 999913479102660668) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117110136316053) (lf 119852807864348) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550600218) (lf 9298140914424935563348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 7674566193072293806102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211559)) (node (node (lf 1318945) (lf 14362001462) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (node (lf 16376168612) (lf 7969930273233320935450) (lf 16376168612) (lf 16376168612)) (lf 3473761))) (node (node (node (lf 172037) (lf 15435874309) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 981879284820557868) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 6124994650483552600078) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 990896382766727206) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863934074886) (lf 1144034161046044762) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286613) (lf 9371909858729212428340) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 7674584206371291693076) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718399) (lf 122060556337232) (lf 17114718399) (lf 17114718399))) (node (node (lf 117657878806662) (lf 1008926169741606940) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064504349) (lf 1035947769116541018) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305045) (lf 8560136009401529499670) (lf 15101305045) (lf 15101305045)) (lf 3309881)) (node (node (lf 29140078338083) (lf 14227767374) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 6936651388628737638412) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 8560036935707285307424) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408241))) (node (node (node (lf 335889) (lf 94566926450732) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 1035923578652377134) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 990883187016384526) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 990895283926171696) (lf 2007253) (lf 2007253))) (node (node (lf 9731956877) (lf 14362001436) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 117655797940278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 7010609506107596963860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 10805780629) (lf 119858310889516) (lf 10805780629) (lf 10805780629)) (node (lf 12685058221) (lf 846764697520144416) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769312) (lf 7231844337501482516506) (lf 193520556769312) (lf 193520556769312)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 126458199326806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 6493974566855176880140) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 990895282852429856) (lf 909355) (lf 909355)) (lf 3473785))) (node (node (node (lf 1646737) (lf 102263507337270) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 963865985822670894) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486623764) (lf 5903633724897170210836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 990896383974686776) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 954862082686615580) (lf 10403094675) (lf 10403094675)) (node (lf 93696104703966975552176150) (lf 9371909862027747311674) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297584074776) (lf 990910675210141716) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211543)) (node (node (lf 102264984453258) (lf 138550143057966) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341497) (lf 972880880249536572) (lf 12819341497) (lf 12819341497)) (node (lf 15101304993) (lf 990888685379911706) (lf 15101304993) (lf 15101304993)) (lf 3178841)) (node (node (lf 3825541157) (lf 16912449656) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 6789194529629104635916) (lf 14564335817) (lf 14564335817)) (node (lf 1040495) (lf 1044957170078908448) (lf 1040495) (lf 1040495)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 11678048302) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 94566053691436) (lf 3959808043) (lf 3959808043)) (node (lf 14832672909) (lf 990906276626694156) (lf 14832672909) (lf 14832672909)) (node (lf 958547) (lf 990888686185218086) (lf 958547) (lf 958547))) (node (node (lf 24740957921293) (lf 1008922873824018516) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 1008905279020580916) (lf 3959857203) (lf 3959857203)) (node (lf 8117540287063797563540) (lf 7010483405318030360596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347516) (lf 990906279982137406) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 954862087049461892) (lf 139646433083420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648939) (lf 8265123247394833252438) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066907) (lf 6936723451720333836310) (lf 122610245066907) (lf 122610245066907)) (lf 3457325)) (node (node (lf 10625756950164750401552) (lf 983094) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 945866985711370435) (lf 6789068428839538032652) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 108203214782563847118798886) (lf 990910675612794906) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231))) (node (node (node (lf 1220741) (lf 16912539772) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 9298167914032467279916) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223377) (lf 5903651735997144842254) (lf 6510223377) (lf 6510223377)) (node (lf 1728691) (lf 990910676418101286) (lf 1728691) (lf 1728691))) (node (node (lf 95667109314694) (lf 1144037459580928096) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 8486511179185817124916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 8560036929110215540756) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089185) (lf 1044957173837004888) (lf 2089185) (lf 2089185))) (node (node (lf 3825410071) (lf 1035951066443415580) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 9372081016405773746266) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862875) (lf 7969930271034297679894) (lf 140202833862875) (lf 140202833862875)) (lf 3473723)) (node (node (lf 11611185315) (lf 15435874382) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 5903651734897633214476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 7969786161343779700768) (lf 8121032777) (lf 8121032777)) (lf 3539313))) (node (node (node (lf 598057) (lf 95666437537838) (lf 598057) (lf 598057)) (node (lf 846771849111306380) (lf 9297996778346138517550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 7969786151448175050766) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 999903582692556848) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 983068) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 119854821228598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 999902481301864468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 14563942553) (lf 138550008840236) (lf 14563942553) (lf 14563942553)) (node (lf 1135011022429913260) (lf 846767996055027750) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123710025212065) (lf 990879889286758426) (lf 123710025212065) (lf 123710025212065)) (lf 3260743)) (node (node (lf 127005338427555) (lf 123159932829786) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 7231844329804901122060) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 990899680899006496) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3219847))) (node (node (node (lf 7379454317793767374980) (lf 138547391594550) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 9298140893534214635566) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237843) (lf 5903651739295679725588) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466164312) (lf 990910677626060856) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 1135006070465789980) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 9371927876426256826426) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622493337) (lf 1044957169273602068) (lf 123709622493337) (lf 123709622493337)) (lf 3326231)) (node (node (lf 981886983751221386) (lf 12080234548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564849) (lf 972881979761164350) (lf 1564849) (lf 1564849)) (node (lf 15101206689) (lf 7010609509406131847194) (lf 15101206689) (lf 15101206689)) (lf 3293529)) (node (node (lf 7046897705) (lf 7822203208151649861676) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 990888684440387596) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 999895885305741348) (lf 7449927759) (lf 7449927759)) (lf 229381))))) (node (node (node (node (node (lf 90119) (lf 95666571690012) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 7896017206044386557996) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 990893082486964236) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 7674692301558441803812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 1135009369605242938) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 98961281433652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510599237829) (lf 7010456383720266088468) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 990896384243122236) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 8053506076) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 9372080998813587701818) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 7969687076654419230742) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244321)) (node (node (lf 15944730714125) (lf 126455917625396) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 5903597691702104670220) (lf 1548449) (lf 1548449)) (node (lf 16443580581) (lf 8560136011600552755226) (lf 16443580581) (lf 16443580581)) (lf 3473755))) (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 954857687056285740) (lf 11611234443) (lf 11611234443)) (node (lf 120960239304844) (lf 5903624714399380570126) (lf 120960239304844) (lf 120960239304844)) (node (lf 811091) (lf 990893084231794726) (lf 811091) (lf 811091))) (node (node (lf 9731940491) (lf 1008923970718318599) (lf 9731940491) (lf 9731940491)) (node (lf 12550824099) (lf 8486457135990288580660) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 990879888884105236) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 990906280519008326) (lf 2089087) (lf 2089087))) (node (node (lf 10256777027746147745798) (lf 116556286296092) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 9298167937122211463254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 6936804516513626652694) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375413)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 7674512144379207122956) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 6789140497428692369440) (lf 135805324288167) (lf 135805324288167)) (lf 3309929))) (node (node (node (lf 319495) (lf 783720902088310828) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 7822230230848925761582) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 8559982882616152113166) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 999900284157624368) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957263) (lf 11543085084) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 116553870327862) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631495) (lf 999895884231999508) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 3825475609) (lf 139646433427484) (lf 3825475609) (lf 3825475609)) (node (lf 11658900734476825231388) (lf 846754801915494414) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1144037465621479638) (lf 8560262110191096102934) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 119860995244116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 7010456379322219577356) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108541313192) (lf 7674674284960909033504) (lf 128108541313192) (lf 128108541313192)) (lf 3506547))) (node (node (node (lf 1646727) (lf 95666438078510) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 1135002771931119662) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 990896381156114446) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 999917876343930928) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 954857684640038940) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 139646433427510) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 8560145015501272629268) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 50031738724379) (lf 11677581358) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 846777891659677752) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 7010510430214329516058) (lf 123710025113761) (lf 123710025113761)) (lf 3457359)) (node (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 999887087601975308) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 990906277968871456) (lf 1663147) (lf 1663147)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 116557292929052) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 94563234922540) (lf 15637815465) (lf 15637815465)) (node (lf 14027415693) (lf 7969840193544191967244) (lf 14027415693) (lf 14027415693)) (node (lf 7315726417) (lf 999903581887250468) (lf 7315726417) (lf 7315726417))) (node (node (lf 13624254603) (lf 126452897726542) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 837768491972378676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 7969687075554907602964) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 999907981544439868) (lf 2056411) (lf 2056411))) (node (node (lf 83418980732527781374738436) (lf 1008908577555300380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 1144052852273938510) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064394) (lf 6493974572352735019030) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3260709)) (node (node (lf 33537319477269) (lf 12482723894) (lf 33537319477269) (lf 33537319477269)) (node (lf 1450145) (lf 7010402336126691033100) (lf 1450145) (lf 1450145)) (node (lf 16376463524) (lf 7674737332057157451802) (lf 16376463524) (lf 16376463524)) (lf 3375457))) (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 963864886311043116) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551566) (lf 7674512145478718750734) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 999902482509824038) (lf 2023669) (lf 2023669))) (node (node (lf 9961448974183116652550) (lf 1135026961791287386) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 8265105214304626065460) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 6789140490831622602772) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832075838) (lf 1044957172629045318) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 83573018345606) (lf 1035945568885194780) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227823600260169882) (lf 8486511200076538052698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 7010609507207108591638) (lf 14832853205) (lf 14832853205)) (lf 3424567)) (node (node (lf 11476983971) (lf 12483231802) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 8559955859918876213260) (lf 1646789) (lf 1646789)) (node (lf 1108016365787996358) (lf 7010510433512864399392) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3457387))) (node (node (node (lf 1368199) (lf 954857687928700972) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 9297969756748374245422) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933395) (lf 7969714093854136991758) (lf 5704933395) (lf 5704933395)) (node (lf 2072821) (lf 7305757426680649449520) (lf 2072821) (lf 2072821))) (node (node (lf 3288604689) (lf 12482723868) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 116556286296118) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 990893083023835156) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 10805780631) (lf 11543167020) (lf 10805780631) (lf 10805780631)) (node (lf 103916399665325) (lf 846759199962005526) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 6789122479731647971354) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 30239724199971) (lf 138552693194836) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575462789254) (lf 990876589812301836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 7010609512704666730528) (lf 892971) (lf 892971)) (lf 3408249))) (node (node (node (lf 1646725) (lf 954862085975212084) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 954858786567913518) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 999917874062229518) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 990895284463042616) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1008901980485435420) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1135009369000886330) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 990906277163565076) (lf 66526963769417) (lf 66526963769417)) (lf 3293461)) (node (node (lf 10404368996933625331722) (lf 123156980039726) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325167) (lf 882808887701962812) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961569) (lf 6789194537325686030362) (lf 123709890961569) (lf 123709890961569)) (lf 3424597)) (node (node (lf 3825541159) (lf 15436021862) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 7010510422517748121612) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 999917875270189088) (lf 8389500973) (lf 8389500973)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546786828295) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 9297996777246626889772) (lf 3020251171) (lf 3020251171)) (node (lf 14832771269) (lf 990896381021896716) (lf 14832771269) (lf 14832771269)) (node (lf 1657385143260479536) (lf 990910676283883556) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 11476885643) (lf 981901275925528660) (lf 11476885643) (lf 11476885643)) (node (lf 797232803100295312) (lf 9371783757939645825076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134705007206549) (lf 6493974571253223391252) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050675347516) (lf 990910677894496316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 810731505810817156) (lf 123151745400860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 9371954912317672259668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350227) (lf 7969714098252183502870) (lf 122610379350227) (lf 122610379350227)) (lf 3227943)) (node (node (lf 53328528777241) (lf 14630469686) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 6051198665889813790732) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 990906277566218266) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 303109) (lf 15436144742) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 9298140892434703007788) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 6936651389728249266190) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 999903582021468198) (lf 2023603) (lf 2023603))) (node (node (lf 783705509597364358) (lf 1144034161180262490) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 8265123228703135580212) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 990882087907393556) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114587327) (lf 1044956073788506192) (lf 17114587327) (lf 17114587327))) (node (node (lf 1253401) (lf 119854821228572) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 9298194960918998990938) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353237) (lf 7674701301061115166742) (lf 16980353237) (lf 16980353237)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 14362001486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 7010438364923710062604) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 6789194540624220913696) (lf 1908841) (lf 1908841)) (lf 3441009))) (node (node (node (lf 598033) (lf 1135001673023848492) (lf 598033) (lf 598033)) (node (lf 846773498580123812) (lf 95665565122606) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430150867) (lf 999890386271125518) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 999902483180912688) (lf 2007221) (lf 2007221))) (node (node (lf 10805715087) (lf 14630469660) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1135024762163740726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 7674692292762348781588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 12416393365) (lf 123156845821996) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 972865487086747680) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 7305631313796454940698) (lf 193520556703776) (lf 193520556703776)) (lf 3162439)) (node (node (lf 88859811084653856798556166) (lf 14362280022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 6789122472035066576908) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 999902482107170848) (lf 811083) (lf 811083)) (lf 3506553))) (node (node (node (lf 1384601) (lf 8926117942) (lf 1384601) (lf 1384601)) (node (lf 105015105904807) (lf 9298122879135705120814) (lf 105015105904807) (lf 105015105904807)) (node (lf 102762974708232082422267924) (lf 6789077440436839301140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139654554501334) (lf 999907981276004408) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12013707411) (lf 963869282075574300) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 8265123232001670463546) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 999917874464882708) (lf 123709622509781) (lf 123709622509781)) (lf 3227927)) (node (node (lf 119857170497674) (lf 139649654702126) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564861) (lf 120958896332860) (lf 1564861) (lf 1564861)) (node (lf 15101272273) (lf 6936804518712649908250) (lf 15101272273) (lf 15101272273)) (lf 3211609)) (node (node (lf 7046766629) (lf 17046683768) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 6936768482219049484300) (lf 15638077641) (lf 15638077641)) (node (lf 909391) (lf 6789194542823244169252) (lf 909391) (lf 909391)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 12080685108) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 1135001672419491884) (lf 3959775243) (lf 3959775243)) (node (lf 120960239354052) (lf 999913475881435148) (lf 120960239354052) (lf 120960239354052)) (node (lf 958515) (lf 999895885439959078) (lf 958515) (lf 958515))) (node (node (lf 80999653353768227677749252) (lf 116557159006292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1135006070466002996) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 7231844334202947633172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549853) (lf 999913479236878398) (lf 16980549853) (lf 16980549853))) (node (node (lf 954862087250813060) (lf 963886874261880860) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399648923) (lf 981902374564741206) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 7674593214670058078230) (lf 122610245001371) (lf 122610245001371)) (lf 3522861)) (node (node (lf 1297089471455658008) (lf 16912449590) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1613893) (lf 6936642381429482881036) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 999917874867535898) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424615))) (node (node (node (lf 1351813) (lf 17046683653) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 9298194935630231552044) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396644407632502259728) (lf 6125012664882062114830) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1126035163149123762) (lf 999917875672842278) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 1187857) (lf 138547391594616) (lf 1187857) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 9298167918430513791028) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 6789194534027151147028) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072801) (lf 127558248792168) (lf 2072801) (lf 2072801))) (node (node (lf 5972893719) (lf 1135030259721961500) (lf 5972893719) (lf 5972893719)) (node (lf 33538661785629) (lf 9298194964217533874272) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862871) (lf 990906277297782806) (lf 140202833862871) (lf 140202833862871)) (lf 3506491)) (node (node (lf 12148056227) (lf 983118) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 6125012663782550487052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032745) (lf 990888685782564896) (lf 8121032745) (lf 8121032745)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 837765197128482862) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498580074636) (lf 963865983540903982) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698602707) (lf 990888684574605326) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 7969876242132420296752) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 16912449564) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1144034160575987766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 8560136008302017871892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 14564139161) (lf 139649520484396) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 846773493613166640) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 8560009910810986151962) (lf 123710025179345) (lf 123710025179345)) (lf 3293511)) (node (node (lf 783718705347707014) (lf 126458467762266) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 7305631306099873546252) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 7674737335355692335136) (lf 2056431) (lf 2056431)) (lf 3375485))) (node (node (node (lf 1138699) (lf 139646903238710) (lf 1138699) (lf 1138699)) (node (lf 7010555477762724118670) (lf 8486511175887282241582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530437) (lf 6125012668180596998164) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164280) (lf 999917876880801848) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161207443) (lf 5234933788) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 8486511182484352008250) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008925627905638600) (lf 5903651740395191353366) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244315)) (node (node (lf 981886983751221386) (lf 116560312827956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564833) (lf 120959030550590) (lf 1564833) (lf 1564833)) (node (lf 843875) (lf 7674692296060883664922) (lf 843875) (lf 843875)) (lf 3342681)) (node (node (lf 11342766245) (lf 7895990184446622285868) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 999895883695128588) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 6936804524210208047140) (lf 7449927727) (lf 7449927727)) (lf 229383))))) (node (node (node (node (node (lf 155655) (lf 8925921308) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 8043591158634331406380) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 999900281741705228) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 990895283120865316) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 1144016568860000314) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1008905279020384308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 7231817312605183361044) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007675) (lf 999903583497863228) (lf 1007675) (lf 1007675))) (node (node (lf 46731190542357) (lf 139646432886812) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511308765289750364184) (lf 1135026961187029070) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1008925627771322520) (lf 990876590483390486) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3277089)) (node (node (lf 33537051025429) (lf 12080578612) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416589985) (lf 6124958620587021942796) (lf 12416589985) (lf 12416589985)) (node (lf 15637979301) (lf 7969849208440028119066) (lf 15637979301) (lf 15637979301)) (lf 3490139))) (node (node (node (lf 1597579) (lf 1105998) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 9298113870836938735660) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 6124985643284297842702) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 8560118003799113007142) (lf 811059) (lf 811059))) (node (node (lf 11610988683) (lf 1035945571099918422) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 954862085102796852) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 999887088138846228) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884832141422) (lf 999913479773749318) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 84023517546404981246148614) (lf 1135023662652096540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029082) (lf 9298194958719975735382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 7674674279463350894614) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391797)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 7969660049559096819724) (lf 14295802051) (lf 14295802051)) (node (lf 128108608413863) (lf 990882088712699936) (lf 128108608413863) (lf 128108608413863)) (lf 3342697))) (node (node (node (lf 581639) (lf 810742499852582956) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8043591159733843034158) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 6125039686479826386958) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8560118009296671146032) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214731789) (lf 11677319196) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 119852807864374) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 6936804515414115024916) (lf 122609976631447) (lf 122609976631447)) (lf 3416479)) (node (node (lf 5972959257) (lf 1144052852273938460) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 846758100450377748) (lf 12685107381) (lf 12685107381)) (node (lf 139653010940122) (lf 122060555862038) (lf 139653010940122) (lf 139653010940122)) (lf 3547567)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 7231817308207136849932) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 7969822190140798730272) (lf 909421) (lf 909421)) (lf 3539315))) (node (node (node (lf 1187973) (lf 95665565057031) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 7896161322331974303790) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043744303020015894674) (lf 999903580410855438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 122060556075056) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252850316) (lf 1008900880973791260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 954865381221711930) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 990900779605344276) (lf 66526963769429) (lf 66526963769429)) (lf 3178773)) (node (node (lf 50031738707987) (lf 116559910174766) (lf 50031738707987) (lf 50031738707987)) (node (lf 1432213954964668462) (lf 120958627897400) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101321377) (lf 7969741122048971030554) (lf 15101321377) (lf 15101321377)) (lf 3244369)) (node (node (lf 1384489) (lf 15033368672) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8560009903114404757516) (lf 14027399367) (lf 14027399367)) (node (lf 137454927036586) (lf 999913477223612448) (lf 137454927036586) (lf 137454927036586)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 8926461980) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 954857684640120876) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 990895281510252556) (lf 14832722117) (lf 14832722117)) (node (lf 7315529777) (lf 7969930278730879074340) (lf 7315529777) (lf 7315529777))) (node (node (lf 10403045515) (lf 8926462030) (lf 10403045515) (lf 10403045515)) (node (lf 11879702701) (lf 7822257255745224917044) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771093) (lf 990876590349172756) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 7969930291925018607676) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840614172431630340) (lf 1144016568389681180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 8486484175180238897236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064346) (lf 6789122477532624715798) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3309861)) (node (node (lf 33537319477261) (lf 639030) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295642878112) (lf 990869992742436876) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15570862244) (lf 999907979262738458) (lf 15570862244) (lf 15570862244)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 14630838362) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 9298122878036193493036) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 990873291411587086) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007251) (lf 8560136018197622521894) (lf 2007251) (lf 2007251))) (node (node (lf 9961593089371192508422) (lf 1135026961187028999) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 29140480991253) (lf 963869284357554228) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 6936714443421567451156) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783967) (lf 990910679236673616) (lf 17114783967) (lf 17114783967))) (node (node (lf 963853893275631750) (lf 1135024762163740700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 9298167939321234718810) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 990895282181341206) (lf 139103053766869) (lf 139103053766869)) (lf 3178809)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (node (lf 14295834821) (lf 5903633720499123699724) (lf 14295834821) (lf 14295834821)) (node (lf 1108016365787996326) (lf 7969741125347505913888) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3285391))) (node (node (node (lf 1630343) (lf 981879282806915077) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 95662746550318) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 990879888481452046) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 7674692308155511570480) (lf 16980549845) (lf 16980549845))) (node (node (lf 5436088337) (lf 639004) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 981902372551442486) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 999900282278576148) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 12416393367) (lf 102266124582956) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 846761398985261082) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 6936696432321592819738) (lf 53332287299617) (lf 53332287299617)) (lf 3260741)) (node (node (lf 56628540137507) (lf 139652204838996) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 8559982881516640485388) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 7674692299359418548256) (lf 909411) (lf 909411)) (lf 3424633))) (node (node (node (lf 1253521) (lf 1135006071070359604) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 9298113871936450363438) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327403610133) (lf 122060555796494) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783975) (lf 8560136028093227171896) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 1035923578652311580) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 1144016568389845050) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 999913476418306068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326229)) (node (node (lf 120409073868947) (lf 126455514972206) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 891816086956720188) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305041) (lf 6936768489915630878746) (lf 15101305041) (lf 15101305041)) (lf 3424599)) (node (node (lf 7046766631) (lf 138553901154406) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 7969741114352389636108) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 122060555943968) (lf 1957999) (lf 1957999)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 139646903238684) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 981879282807193644) (lf 3959791659) (lf 3959791659)) (node (lf 14027366541) (lf 999903580276637708) (lf 14027366541) (lf 14027366541)) (node (lf 1657385143260282928) (lf 6789194543922755797030) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13624369291) (lf 981901276059746388) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 954862082686828596) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 6789122476433113088020) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756220) (lf 999917877149237308) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 954846693886673028) (lf 8053702684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 1035944470581657684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350219) (lf 990879889018322966) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 53328528777233) (lf 15033172022) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 999913476820959258) (lf 57731273252903) (lf 57731273252903)) (lf 3514795))) (node (node (node (lf 565253) (lf 1089656) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 9371927868729675431980) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223439) (lf 7305586271203111387150) (lf 6510223439) (lf 6510223439)) (node (lf 2056403) (lf 990906278371524646) (lf 2056403) (lf 2056403))) (node (node (lf 79174434898054) (lf 123154228772960) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538661720085) (lf 9298140896832749518900) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 7010510426915794632724) (lf 119311441748119) (lf 119311441748119)) (node (lf 9408965512754617893054) (lf 1044957173300133968) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1677910037) (lf 1135026961187029020) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 1135026961187274842) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520916) (lf 990896381692985366) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3391803)) (node (node (lf 10773096719422698307588) (lf 14630469710) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 7969669056758351577100) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032807) (lf 6936768493214165762080) (lf 8121032807) (lf 8121032807)) (lf 3457393))) (node (node (node (lf 335897) (lf 1144008872278605868) (lf 335897) (lf 335897)) (node (lf 792728653582860428) (lf 1135002771930923054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 8560036925811680657422) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 8560136023695180660784) (lf 16443416757) (lf 16443416757))) (node (node (lf 11879456911) (lf 15033171996) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 1008926169741606966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 7969840197942238478356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 14563877013) (lf 126455380754476) (lf 14563877013) (lf 14563877013)) (node (lf 16980091053) (lf 846766896543399972) (lf 16980091053) (lf 16980091053)) (node (lf 123710025212121) (lf 7674566195271317061658) (lf 123710025212121) (lf 123710025212121)) (lf 3211591)) (node (node (lf 88859811120682653817520134) (lf 138552827412566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 6936696424625011425292) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 990896382364074016) (lf 811051) (lf 811051)) (lf 3539321))) (node (node (node (lf 1646745) (lf 116557158711350) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 8265123225404600696878) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308434414017740820) (lf 6936651393026784149524) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440164409) (lf 990906279579484216) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14161191059) (lf 1008905279020367900) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 981886981401952314) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 122060555845652) (lf 119311441764553) (lf 119311441764553)) (lf 3277079)) (node (node (lf 119859250946194) (lf 12080037940) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819308705) (lf 122058407960636) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 7969822186842263846938) (lf 123709622460577) (lf 123709622460577)) (lf 3227993)) (node (node (lf 3825606697) (lf 139654889193596) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 7674638245168773726220) (lf 15638143177) (lf 15638143177)) (node (lf 909359) (lf 6936768495413189017636) (lf 909359) (lf 909359)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 12080701492) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 7896161321232462676012) (lf 11745468587) (lf 11745468587)) (node (lf 114362766885004) (lf 990910674673270796) (lf 114362766885004) (lf 114362766885004)) (node (lf 974947) (lf 8560081975002093977638) (lf 974947) (lf 974947))) (node (node (lf 9887580933094851559428) (lf 1135023663256404052) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550840499) (lf 7896161325630509187124) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 7305631310497920057364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549821) (lf 990910678028714046) (lf 16980549821) (lf 16980549821))) (node (node (lf 1237015) (lf 981901273039798300) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 9298140915524447191126) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 990883187553255446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457327)) (node (node (lf 1297089471455625232) (lf 17046683702) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1459205866317692932) (lf 7010429357724455305228) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777095) (lf 122060555894810) (lf 131407277777095) (lf 131407277777095)) (lf 3457383))) (node (node (node (lf 1613957) (lf 17046741118) (lf 1613957) (lf 1613957)) (node (lf 59926403915789) (lf 9372080991117006307372) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 6936669404126758780942) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 122060555993126) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 139646903238776) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 9372080995515052818484) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 6936768486617095995412) (lf 135804250415303) (lf 135804250415303)) (lf 17047716064)) (node (node (lf 2214797333) (lf 1144037459110920220) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 138001326563388) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 999913476552523798) (lf 140202699612375) (lf 140202699612375)) (lf 3522875)) (node (node (lf 11611218085) (lf 16912449614) (lf 11611218085) (lf 11611218085)) (node (lf 98531217821735768226848774) (lf 6493947545257412608012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757367775272) (lf 999895885037305888) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391859))) (node (node (node (lf 1187975) (lf 954858787440328750) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1008901980485697582) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 999895883829346318) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 990906279042613296) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 17046683676) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930803) (lf 1035951066443415606) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 7674701299961603538964) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 7969822190145161576596) (lf 98967723868206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576148527) (lf 846773495223779376) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321433) (lf 6789140494130157486106) (lf 15101321433) (lf 15101321433)) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 14630715482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 7674566187574735667212) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 990900780410650656) (lf 1958091) (lf 1958091)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 102263507501114) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 9298167915131978907694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 6493947549655459119124) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466033208) (lf 122060556140600) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013756563) (lf 119852807667740) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 9298167921729048674362) (lf 66524279136281) (lf 66524279136281)) (node (lf 8265118743802991411352) (lf 6125012669280108625942) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3277083)) (node (node (lf 18143888236565) (lf 117659824472116) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685090977) (lf 972891875365814352) (lf 12685090977) (lf 12685090977)) (node (lf 811075) (lf 7969840201240773361690) (lf 811075) (lf 811075)) (lf 3359067)) (node (node (lf 11879653543) (lf 6862999537914772619308) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 6936804511016068513804) (lf 1663171) (lf 1663171)) (node (lf 8523735119) (lf 7674674287159932289060) (lf 8523735119) (lf 8523735119)) (lf 1105948))))) (node (node (node (node (node (lf 548871) (lf 116557158711324) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 8264952087519248678956) (lf 15637749925) (lf 15637749925)) (node (lf 14027415749) (lf 7010609501709550452748) (lf 14027415749) (lf 14027415749)) (node (lf 17114718383) (lf 999902482375606308) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403029131) (lf 117656804573262) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1135006070465806388) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 7305604288900155785236) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072827) (lf 8560145037491505184828) (lf 2072827) (lf 2072827))) (node (node (lf 46732801187861) (lf 102259816349724) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308765289616048152) (lf 1035951066443415630) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794139) (lf 8559982887014198624278) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 33537051025421) (lf 138550545711156) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 6493893502061884063756) (lf 1515697) (lf 1515697)) (node (lf 16443285669) (lf 990896381961420826) (lf 16443285669) (lf 16443285669)) (lf 3539291))) (node (node (node (lf 1335443) (lf 14228168788) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 8265105209906579554348) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758551622) (lf 6936642382528994508814) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 7010609516003201613862) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 1008926172358901850) (lf 11611021453) (lf 11611021453)) (node (lf 837768498751226002) (lf 9298113875234985246772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587159) (lf 8560009907512451268628) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544902529086) (lf 999917877820325958) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777044238889312262) (lf 1144030862041055260) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150619963546) (lf 1135024762164019286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 990893083158052886) (lf 123709890978005) (lf 123709890978005)) (lf 3424565)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 1614019) (lf 990873291277369356) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 6494001599448057430048) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 1171591) (lf 94566925910060) (lf 1171591) (lf 1171591)) (node (lf 103915460059301) (lf 8264952088618760306734) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 6493974567954688507918) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 7010609521500759752752) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 12080021532) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 123151745400886) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 7674674278363839266836) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 5973155865) (lf 95669054717996) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 1130511268542185492) (lf 12685107373) (lf 12685107373)) (node (lf 139653010940118) (lf 6125039693076896153626) (lf 139653010940118) (lf 139653010940118)) (lf 3178821)) (node (node (lf 30239724216359) (lf 126458065109076) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 7674539165976971395084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 990893083829141536) (lf 893027) (lf 893027)) (lf 3252619))) (node (node (node (lf 1253509) (lf 1135002772535476270) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 8043735274921919152174) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 990906276760911886) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7010609525898806263864) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1135001672419213340) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 981886979388588090) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 999907978860085268) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 50031738707979) (lf 117659421818926) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325103) (lf 120958628094008) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 990883187821690906) (lf 123709890961617) (lf 123709890961617)) (lf 3375445)) (node (node (lf 2751782949) (lf 138553498501216) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 6936714439023520940044) (lf 14564270279) (lf 14564270279)) (node (lf 1024109) (lf 8560226086891635212320) (lf 1024109) (lf 1024109)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 138546786828293) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 981879282806997036) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 999902480764993548) (lf 13624713357) (lf 13624713357)) (node (lf 7047094321) (lf 990906278237306916) (lf 7047094321) (lf 7047094321))) (node (node (lf 11476787339) (lf 138547391594574) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 8264979113515059462196) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206597) (lf 8559982885914686996500) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 990906279847919676) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283283) (lf 116553870327836) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665754) (lf 981901275053113428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547386998810) (lf 7010483406417541988374) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3162407)) (node (node (lf 33537050976269) (lf 14227767350) (lf 33537050976269) (lf 33537050976269)) (node (lf 4765294659) (lf 5682263784414951669772) (lf 4765294659) (lf 4765294659)) (node (lf 134155989450916) (lf 8560181047596826542106) (lf 134155989450916) (lf 134155989450916)) (lf 3440993))) (node (node (node (lf 106501) (lf 15033491552) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 8265123224305089069100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 999880490666328078) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7674701309857208188966) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 1135026961925505114) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 9298122882434240004148) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 7231862348601457147924) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718431) (lf 999917878491414608) (lf 17114718431) (lf 17114718431))) (node (node (lf 117657945956486) (lf 1144031961552699420) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504365) (lf 9371954915616207143002) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353243) (lf 999902481436082198) (lf 16980353243) (lf 16980353243)) (lf 3211577)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 1745093) (lf 6124994649384040972300) (lf 1745093) (lf 1745093)) (node (lf 1108013067185733798) (lf 990883188224344096) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3375473))) (node (node (node (lf 335877) (lf 981879282806915079) (lf 335877) (lf 335877)) (node (lf 103915728511117) (lf 1008901980485500974) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 6936723447322287325198) (lf 6107586627) (lf 6107586627)) (node (lf 16980549813) (lf 7969840213335401267248) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436219409) (lf 14227767324) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 1008923970718318646) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 8560117993903508357140) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 14563877015) (lf 116559775957036) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 120956614631450) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769360) (lf 7010483408616565243930) (lf 193520556769360) (lf 193520556769360)) (lf 3293509)) (node (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 6125039685380314759180) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 7969840204539308245024) (lf 909387) (lf 909387)) (lf 3449251))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 8265105211006091182126) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623812) (lf 1044957168870948878) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 7674701319752812838968) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 1135002771930857500) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8265105217603160948794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048106303450790821912) (lf 8560226080294565445652) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162391)) (node (node (lf 120409073868939) (lf 11677925422) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650796044462) (lf 936852083230507068) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890896033) (lf 7969786158045244817434) (lf 123709890896033) (lf 123709890896033)) (lf 3490135)) (node (node (lf 3288670245) (lf 139653412798566) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 990883186882166796) (lf 15638012101) (lf 15638012101)) (node (lf 909415) (lf 1044956070567280672) (lf 909415) (lf 909415)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (node (lf 3020251147) (lf 1008900880974069804) (lf 3020251147) (lf 3020251147)) (node (lf 14832771213) (lf 990900779068473356) (lf 14832771213) (lf 14832771213)) (node (lf 974965) (lf 6936768496512700645414) (lf 974965) (lf 974965))) (node (node (lf 7453250302387237781643) (lf 1008922873689800788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 981883680853704756) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 6936696429023057936404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065690684) (lf 1044956072446328892) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7822230218758660702340) (lf 138546787237916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 1144030862041350228) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 8560009908611962896406) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 1297054836503805968) (lf 15435874358) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14161600707) (lf 6493920523659648335884) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 8560226083593100328986) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079))) (node (node (node (lf 1155205) (lf 1106040) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 8486511174787770613804) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465169) (lf 999881590177972238) (lf 5436465169) (lf 5436465169)) (node (lf 2056371) (lf 8560226090190170095654) (lf 2056371) (lf 2056371))) (node (node (lf 95667176464518) (lf 1135030260326170720) (lf 95667176464518) (lf 95667176464518)) (node (lf 93091568025198314593337380) (lf 9371927873127721943092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 990883187419037716) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089213) (lf 122060556402776) (lf 2089213) (lf 2089213))) (node (node (lf 2214797335) (lf 1144034160575987740) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 1144034160576233562) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 999907978994302998) (lf 123710025195735) (lf 123710025195735)) (lf 3440955)) (node (node (lf 10773132748219717271556) (lf 15033172046) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98530627489893313900199942) (lf 990874390789013516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274537) (lf 7674638256163890004000) (lf 7047274537) (lf 7047274537)) (lf 3482023))) (node (node (node (lf 598041) (lf 810743599364210734) (lf 598041) (lf 598041)) (node (lf 846773498580123788) (lf 8264979110216524578862) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916739) (lf 6936768483318561112078) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 990896383437815856) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 15435874332) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1035947767908483126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 990895282047123476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 12416458905) (lf 11543707692) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971885) (lf 972867686110003236) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 7969714100451206758426) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 88859811120685952419553286) (lf 139652339056726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 7010483400919983849484) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 999903581618815008) (lf 614443) (lf 614443)) (lf 3187075))) (node (node (node (lf 1646761) (lf 8926462006) (lf 1646761) (lf 1646761)) (node (lf 105015105872015) (lf 981880384332185646) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486509076) (lf 8559964871516177481748) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 66527500640313) (lf 999913478834225208) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111059) (lf 1035926877187244060) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813353) (lf 9298140900131284402234) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764505) (lf 1044956069761974292) (lf 119311441764505) (lf 119311441764505)) (lf 3293463)) (node (node (lf 119859250946186) (lf 102266661453876) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564857) (lf 1044938474623098940) (lf 1564857) (lf 1564857)) (node (lf 15101272225) (lf 990893083426488346) (lf 15101272225) (lf 15101272225)) (lf 3277145)) (node (node (lf 7046832169) (lf 6641611587432091074604) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 7969786150348663422988) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 990888686051000356) (lf 8523735143) (lf 8523735143)) (lf 1105925)))) (node (node (node (node (lf 1597575) (lf 442373) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 8043735273822407524396) (lf 11611234467) (lf 11611234467)) (node (lf 120960239353996) (lf 999917873928011788) (lf 120960239353996) (lf 120960239353996)) (node (lf 974931) (lf 6936804525309719674918) (lf 974931) (lf 974931))) (node (node (lf 9887652990688889487364) (lf 1144030862511161428) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 8043735278220454035508) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 7674566191972782178324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980353213) (lf 999917877283455038) (lf 16980353213) (lf 16980353213))) (node (node (lf 47832446984211) (lf 1008922871206674460) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276699) (lf 9371927891819419615318) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 8560036930209727168534) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244337)) (node (node (lf 10625756950164750401552) (lf 12482887738) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953868501719538221060) (lf 7231790286609372577804) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 1044956070164627482) (lf 131407277777063) (lf 131407277777063)) (lf 3178857))) (node (node (node (lf 122887) (lf 17046683655) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 6862999539014284247086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206673) (lf 7010456380421731205134) (lf 15101206673) (lf 15101206673)) (node (lf 8389599349) (lf 6936804530807277813808) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731791) (lf 1144052852743716988) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 1008908577555300406) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 7674638249566820237332) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 3825410069) (lf 1135033558256893980) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 138003205611608) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621479638) (lf 990910675344359446) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277117)) (node (node (lf 12148088997) (lf 17046683726) (lf 12148088997) (lf 12148088997)) (node (lf 118210990497987) (lf 6789095450437302304780) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257865) (lf 8560081971703559094304) (lf 15638257865) (lf 15638257865)) (lf 3424627))) (node (node (node (lf 1253511) (lf 1008901983103090734) (lf 1253511) (lf 1253511)) (node (lf 26941189349391) (lf 1035923578652573742) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 7674692289463813898254) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 999913478297354288) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 810742494416699420) (lf 11879587985) (lf 11879587985)) (node (lf 31339772796967) (lf 1135030259721961526) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 990896381558767636) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 1269787) (lf 11677384750) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1130506872374657072) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 6936714446720102334490) (lf 123710025179297) (lf 123710025179297)) (lf 3359055)) (node (node (lf 1035920284480454790) (lf 138553095848026) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 7969714092754625363980) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 8560181050895361425440) (lf 1958059) (lf 1958059)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 954865384510095418) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 1135002771931463726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330785941) (lf 6789095454835348815892) (lf 121510330785941) (lf 121510330785941)) (node (lf 1024123) (lf 1044957171689521208) (lf 1024123) (lf 1024123))) (node (node (lf 14161240211) (lf 123151745204252) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 9371954898024021098554) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905638552) (lf 6936669408524805292054) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178785)) (node (node (lf 18143888236557) (lf 119858847760436) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548473) (lf 120960775381080) (lf 1548473) (lf 1548473)) (node (lf 811043) (lf 990895282449776666) (lf 811043) (lf 811043)) (lf 3391835)) (node (node (lf 12416524455) (lf 810742496161595436) (lf 12416524455) (lf 12416524455)) (node (lf 1794251) (lf 7674674273965792755724) (lf 1794251) (lf 1794251)) (node (lf 8523735087) (lf 990893084097576996) (lf 8523735087) (lf 8523735087)) (lf 94566925828124))))))
set_option maxRecDepth 524288 in
private def p27261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12409740b7808e02da059c047016502d602380b4822f00e408b412b809204aa08dc0390235070e01d81c286471a3419143258d1a0c92193c68d064d0ca634683289dab19fc76a46a18d0e1a827e3c67f1f8d3f1633f8fc49f231a2c7c846bf8d7e004a048c0910bc933ee28b8174975b2eb4638818319f53f3e116822b0c76117622e845f00593f3670b8e3f05ce34827e5c09101693f26023804b04fd3f1e341868515ed3f16341868116713f0e02684d29f33114c24e4f359826337c0c48dd499cf0f9c1f68398987305f40c48bca985f33b4617842519cd308e61c8b830306308a767c01b003a05ca34cc67f0d31000e001827c9d8f15ec2fd86691d8d1f767cc87dc9d8f073c2cc46218cfe1882349c67f0d251c663db87189a9b0fe47634d479a92324c0c18bd08d2b19fc34a4c9184323b3a5e7cd47179e060c6484bd5889a1432310c6931e6a18823b1c7b70ec52f063998bd503063532399c17d03122f0234cc6990e653f06153863a9f7f1a1410c835d06193ef638e87389df33be43144fb39f66016a7ddc05b1f6602822fbc5f70b2d1b3e3e386cf00b509b613681dc8ee31dc4377c7d70ddd3ee635387828f7b1f7c3de86289f6f06647d4cfa90de53ed63b986e78fb21b9a7d9c6d70d991dd63ba87c71f631c0c0cf4faf81d2048a7d6c29905362a1a395c7cf0e551efe3e787bf0c511c963ef87248dbb1f5c36e4fab8eea3ea63e387029f4f1a9c39c46d78fb21b5a7d2c15901be01e27d1c0e100f11b463b384708d23016c368877682ef056c03c417582ee00840ba44a19d8e19142e486908933126431684a09f430a941518f628f171cf43a287868d531a141af86a88efb1e2c3be476d8f9e1db27cfc0e300f13e763a2873c8fd30a3413e479d851a0a02353c7b70f3910ae342835f085518863f487330d021a9c310830c9f373bcc3ed4f998fbe1e323afc7db0fd61d7a7a2c57b1e893e5e06a80b49f2b0ed42cb4f9387de01e27c8c3ff08aa14ac2914ec18d1a3afc1948ec105460a947b44f8f889a142a7c6c7051f171b4402d4ebf8d1a178c115822d1d7d3e2610385c28e631e243984f65889a12b23d5c5f10d4917663d585d89e871a3431c82a3054a3d94292477f88c200b2362c6c50fb91b2634187e90fda1b2436287db0efe3d0c2e486969f0f1a341138367064d3e1611385e49f070ebc20d4f818d1a089c1b68607064618cc35a4f7f8fd61df2355c6810d553df6346822d02de0ca23c9c07100ea0682354c6650d511b1e36387929ef703dc0984f798be219943524f738d461af2326c64d093513fe17a8287071913ee2f58f730d49136627d807509fd115e22b84590059134e26c863109a53dde2ff86810cca0d8c3534f758d0219842fb86a68b3715ec2cd4f739e921a5a7b8c20103f6162a3d3c6c90f4e17623c2c6c70f093dbe3408f6d0d223b863ed86c90efa1fa47704f6d87f217f434086170c321a94776850a9ed71f7c3bf4f69880a3d927b3c09502da3d96201802c9ec710041fe802c9ddb3bb43bf4f61805205ca7afc79b0fdd3d761ff85e49eb7198c3524f598c263d5e3ee87df0f613d5676287ae9ea717c47a8c6810d4d3d3e0d681e29e9b089c1404f4b851218527a4cf350fd11e6e3e7879a9e8f084414482688bb7177c2ed834906453d161da859a9e871a0c28586190d2910ae14d830c84bf172c2eb861504be10aa7a0c21905360c5279fc14f02553cf62f38f3b8cfe1a42352c6810d493b362c58ecd0b213ce6325858a9e6f1df479ac7eb0fb51c763db871c9e67076c30281de9e63012c0ed860500311b463d686d085b70e441e342d185a218bc16d424f809607f413681da815300dc12780a8833704f4075810903363cbe37387d90e013cb622d851e9e5703140cb4f2981ea03cc31d4f27853a0c8a792c6330c721342791c4b1097218ea790c03902a601e22d3c5a70bc93c7e32982d4872b01341ca4f1d9e321794345817a872b0e541e24f1b835608ba78cc68d0442179278bc15b07ea3c5602581ff00f13c4e07881129e2307d41814f0f81e2054c0894f0d8992130c31d4f0b87ca1102784c04d07d201e2783c6890cda18ea782c2510e113c0e07882c902253c061298709806e02a21c2c7d90e11000e0258002803307ec00c437d86ea0e141be8e468033012c0d281de8007077c00c807880030034001800100b60edc36587538fae1d4a21ec43d00f11a6636487db0d313bfe33f87330e761b2436387db0f0a143428786190b921a6277ec3f300f13bee77d86990fb61b2439987bb061a17543144efb8b8e172c314830d1df31efc3e787369def01b427e4ef5888a137c2554ef38fd61cca778c6810536199418a8ed30d4d3bbe76e854e8f171fac3c54eed8d8a1fb275ecebd0a493bae3468221068e0c9a39ac6810e6a1cec36286c70fda1e1435285cf0a1d3ba61aa82569dcf0a7416c4ee589be153a771c68b07fe148a770c6810bfa0fe4352861f0a153b7e34383ff0d4218b42914edd9d8a1e2a76dc3a700593b660e08ed7875e164276ac6470bd60cf43494ed38fda3b463ef87349d9f0a641864ecd87de170a765c6810efa1dfc36486c50fb61fb434885c50d491ea62ec87ed0fbe1ea2764c29b06253b1e34184470a153b163f587e89d8719343504ec18a4618e41944ebf8a463af623084630059) (q (ReplayFast.packedGroup 6 0x435622d84d48ed31da43e550d38ed619ea868c5c51ea1433e36987c8a19b0a6c3eb50cb81da04827bac0830159396e1ee83d71cb539866dd8e610a9a39727afcfff0d29198622e84d48bef19847ba8f5f0bed43263b587eea18f068c0d950c58d563b742a950c3868217ac34b50c182aa046a85fc071034142f67a48696a1770a9419450b989be041c85bc44508e142d60a5812ea167034c05b50b18dce1bc2857c08d02e542b62ff8f50a1571c9c15c50a9852e429e08382b8a14b0d04851c6451fc5428604d909f8db61ba284ec2270655425e7c59096a13719647a9509981fe11940128172a12f1ddc277509581ee04b2849c6550c75424614b87be8f8b0ccc3e2508f868e40d2846c6450d29422e32d87bea11308741405087843a1792842c4470a19420e303836d0d6942060e082d89f9f0a747e78f26a0ff0c6c31d4fe78ca63f9a83ec25920f710642c850798ed21fb283bcfcf065141d6338863aa0e7194c2c450718ba6142a81fc607207d41be2f58f3aa0bb0d9c82e506d8c7e3cea835c4e1095941a60a4812aa0cf07042c550659ebe3b1a831c6710b59418614e83248feb18043fa505f845a0c9a76cc6511db14176113902aa0b70cfc82cc6470d29415e0988f7b01f20c9282ac6d30fb53e367c68196a0a71b3c370505180ee01cc2824ff78cbe3fda827c5e304ad413614d830ea097053c097504980de01cc0d050478b66162a822c6510935410e14e82d4a083052c095503f86d61ad2804c445201140f60e08590a07701b4282503986d240c281bc5c91e7540d61108322a0670a7431d42ab8ea21dac3df8471055619f2765c6590c7e3b2a818c221205540be115822d08ad40b60448708a04f111c8134f4187fe3d02815c3451e4d407e1b38ff09d973b2c28585c90b9e407a813c64509423b2c28587ed204d40a6762850b204f173c3525025876212aa811c5b3076216aa810c7850a19407e352901d8fda406e3628f3aa0330ffc1d78fe10ab6106a80bc4dd0cf140567a48692a02706a40e1501187220f127e9c52b08aa3f847e983af07ea140c0aa849e9e8f3d1c3f2500f8c0619b41f383f50b55403610081daa0170e7c3a1805aa013138425550078f9a19e4802c7590f91400e1d58588a00302340594fff8d8a1f2a7fec0f71ff705340954ff980520f1a7fbc63f09ca12843e5867c9feb0a04141822503bd1c8639086cc9fe7054c0894ff1844e0c8a7f7c2a7004605c27f6c08d01713fae1d7849d1fd33ca40894fe783820b4a7f2cf370d253f8e2f586929fc3115429583af092d12867b586c509413f7e32885889fbb192c2c44fdb8a620ebc22984f30ca2125a7ecc08d01693f5e29584550a393f563288fd3875e16227d7c2191f5d3eee79b8f3a9f5f0ce43498f9b06213e56272854e9f1f12dc2814f478d8e153a7a0c5290a393af62828ebc9e070fe42854efb85220a3c03c4ef181ee04aa764c64109ca19e275ec4d309a2117c0954c9189c619e25eac20b0b851d863b0876d09551fd610885d88fd71afc36147df89c219e23ecc02f1f75097e300825e89f719fc27d47d78cfe3bea250c67f0941066e0be819a8f9f1a2c75e47cd8cce3e523e3c35f1de11cce0c587328f8b1a1464847c380823eba2fbc57b0bed09b6025826c8f831a045ea47b78d063e3a3dac5f51e8d1eb61ae8f408f2f054c78143118d0a0c42084c0310211165e2bd8596836b00cc0da41b7806606da0d9c03303650e7601a839c873f00d41cf409f805e027a04dc02f01350276017809c814300bc050412580820492091c0410245049e020812682430104090410d80620432055c03f015502be01f80ae815b00fc05640b1807e02c20e9c04303a5075602181d483a3010c0e843a1806a0e820ebc04303ad042e018810a8f2b1a1476443b9808a0ee21ddc04507750ede02283b6877b01141de45998af616623b4c7df0ed11b4e3f586d28eb31fac3cb40138f5a004a3a6c7ad0e991c563d687148e171eb438546db8f5a1b6a3abc7ad0eb11d2e3e3874a8e271f1c38946f38f8e1bca3a2c7c70ead1ca63a287288e371d1438d476f8f2a1dba2ecc7b70bb11e963db87b48ed71f3c3e647278f9e1c9a3a8c7cf0ed51d0e3a187508f471d0c3d2477b8e861dea3aec7430eb91e263c487a28e431e2439047178f121c5a386c7890e191b063ec86c08e931f643a446bf8fae1afa3a0c7d70e811c3e3eb870e8c531f1431447bb8f8618a236ac7c10c511b4e3dd862880b71b5402d46cd8da6016a365c6cd00b51b0e365805a80271b0c00946c18d82004a39ec73d0e8a1fd47a8430d8d0a0c3218ac68506290c3e342830e86271a1418946978cfe1a5a287c6830a1d142e341850a8a1b1a0c28645118d0614427e5c0471f953cfe0248f3e9f2f011c7cb4f4f80963d3a798c1fb1e613cce0258f328153036c0544ec38d0e3b0a16dc04d05b53dee0248f7a9fa317f47ad4f2d8d163cb2793c68d1e4d3c3e01c8f0e9e2700e478941db8096076a0eec04b03b9077e02581de83c7012c0f143c9809a0f221e3c04d078d0f1602683c4879701341e546b58d121ad20f0c04b03c1148634585208a3f1a2c28f432b8d1a0caa292c68b0a491476345851c8a471a2c2914edf8a5e3b7a08cc0390231045601c8114822700e408940b9808e02e2096c049025904c60248130825f) (ReplayFast.packedGroup 6 0x3ea48e1524982b60f9c2809247896e394a7d4cfa9033949160ad83f52487485428152419ca6157c6da523f830610645f9523982b60fd428051c7a38e065a917c1e5247238fc0a6922ea47b007400b83eb1f4548ee251812ea47307c46fa81f91caa2d7c0f2802703d6385c0ef85a3245948be9178308a433486462b523781a602d291ac0d90e1148be5af922f0ca6451a919c0b518ad48be15480ef197a03dc6b680f901ce18ac16a922f24630e246da522f80aa01440be81090dce1c040cb522d8b06451a915c1df1c2d48a6064809ca44f19dc911522580fe0272911c3891c7d48861e883b69f6f04dc7db8122a43f083403c521d88aa148a90dc7310ded486613b8e46a42f0f9c1e252158aba394a909d0df18ad48461038f088a3f115428f483d908220f403c520f801a0272906c1eb03ce38fc1648df4a41703c4871510b808a442a904c017003a01e2903c1a9054d481600a801b00f1480e794811485970b2c15e863a8f3301047c6459b8f7a1e642cd520187e247fe25b83c4a01701141c7900aa253045c15f82cd0c75022e09e91288113022404585e489fb0fc40a784bb09f90016018819f0e021c0c37386cf000a042a8d2c1fb234947f63818196a3f7109405651d98062476204fc07d013d47e60a79094a3ef034438451f5806e036403c51f38e921d521abc357221144861e68747224147c6254812281d703ac1598108a1e301cc03a90f0a3b707ac8ed4fab9f5613b28f7c559034147b60a784bb025947ae3668731060547a609b80ed1f6e04828f3c1f105ca0c0a871c15521c53bde0388ef6a3cb079c86b51e3841a08142c5501187c6404277ec0e31df9478601a83d91f15477e04180aa971f0b3424991ba8e671ccc5c7818117350c160a183049eeb02fc7ba51dd826a03a409051db85c60c0a007c00f036547667c591d78dd2042a8eac0d1239d474e0aa84870a0947460a480ef0229473e04280b2a39b056c1f38504a397054408d477182461dc427651c981e204628d5c1492355471e37f91c58dde04828e1c137024547063a686f4a37f008408951bd8bae1442401c44d0a192006400880300f143861f890e0a377054c08d51b980b61d0c1d051b78fda3b4418747218e420a2a8dac487218146ce1fc850ea3630fcc8d7c0e30881419e32990668d231a44276475787a60e3c23583bb09de1d5c3bb51ad835a0a9a87bc14f21ed46ae0778112899f16a40ef44c7898e133c31d51a983fe077a8d3c0ef029204b28d2c1a50385468e06d8708a3430a8c1158322a33f16c480685aa9abf16441038588995b357c5f38183195946761d38590a0bf05bc82f519b82aa3c4a703cc0f1c0e08dc7294edd89ca196476e8550a333034c800477f8bc608ac3bf851ca32f0ffc29485209e8718e47a147cf8bc608ac11687cea32b19947a8519387fe14728c8c6712125463e24e84190935424e22990928f931f2433e518da02a1a927cac44d1e6d1f362bd87cc9d7f18e428985191d7e0caa79bcf3b1e6e3c0a3bec77d1f29462e79d91899ffe19e28c3c02703b5461629e86b4a00f17cc2bd85b5200d460e3ac87daa3031f8c3d286109e8714942028f42a2ff116c2684fb18d9e3ec28bec5331d8545ee2968ec29daf194476b51798a6e3cb28bbc5371e8145d6762915ea2e7192c35051718cf245be1cd85b30b111c9639287caa2db3d442e8830ca2d71c9c3b587bf057211a433e51698cf61dac3d946d58bb21b528b3c2970da5459678187850fca1a5a8b1c215061945862d98fd4a2bf17c48aec6590d49456e31982d2a2b3179c34b5157853a455a7bec3ff1efa108420d80dd0e11455e77382d302a604528aac5850939454e0e08252a1a7434c3f747b99d8a3d4238dc71b0f71454619c8696a29f191c19986929dbb3b74352514d9eaa1a928a5c3af093d3f3e3468fcea293191479d4661804e00840948660a28f03ec07c863a8e8b030c04e86d90e8a10941db514588d6450e074810ca283177420e513f8822179289ec2a304560ca289dc3cf071e042c889d113073d44e60a88114a26f16540e95135829a07fc1845133805e032436151318b3a0f1a897c5a1097a0f22895c0c5005e010407486cb0dce44aa896c15701a63e4a895c189021544a6075817d0215449e1fa85c2a24b194c2c851238eba1be2890c46b223f0e3c1cf51058c061ad2383d1050e0d44762e1911b80e6140a88cc0dd0881445e090800f03a144561f483ca9faf0ffc7eb4a1da22a13942718a1ca22b288c26f8a2aa2271d0c376511182b2140a887c07700de1102886c0f71e7d3d662f38f58a2170f5436751098c9e1a82205c40b0bc912260a080e90952049223dc47b091218ea883c2a10611441638781d2a20703f431d510180520f1287fc0e902150b161628112a1fb160c79450fb83f6076a87cc5670a0943de25f812ca1eb128c27e50f381e20452878c5a50b8543be0758183021543b626583c4a1d7024c0b950e98e1a1baa873c2e70346075236fc07d015a027436b86dea13f427c04e50e580be019c039821d0452070c150802c815f01f405750e3890e0452870c4410df701b4281416b81da05ac09186f30df5437e04280d10169437630e862521b73d4486cced306193d667ac8f3a9eeb04dc7ba80ed0dc21bcc09150d7834606da7c9c03d1f252d1e0188035168d))) (q (q (ReplayFast.packedGroup 6 0x4f42cf800d01ce4904233921523b2140c02284bf1c95490602a8d21245f1404891c4bb1ca543e62358e4f21f239422cfc0551a4200a41e6859f1c96161472483d91c9e12fc1e240558052015472585851c92448c1ec83d71c9e3934900d2011ca5486603e818900a6483636b809ca3ff05640709208a2470154725912323d30fa4898c02923fe394a891c0551c9616147248cbd1c9e11ac89191311c7e11ac1f4813501ce00a41d087470e921d0c37787730dda45141e284a3024a0be42775131804e070c09a80410062003489891b8a38301b4184513187d2005c0148b5f01763c240ab8db5018a03345f98e4d049244c42055123997a1614724846b026a0aa48a286e90e9a0e8202accbd0b3e01547279123033545560648e4ca24704d4073838f08d60e7c92d8746a227039c92d86e480ab167c02a8cbd07ea161472491132243047400e8017004e02ec03c815b02b238fc7e68db505ca076c05f9218a2270e3c09a80410062003402d87430739167e1e7819a80ab32f409a80410062003402a8e4f07ea1614724838f0b3e394c889805b0e860e7c2338e510aaa1362889c01d002e02ec03c815921fb36d47d5c0c5019a2fcc7268757882e39422cfc38f01ce128c09286f10e920e7217bd1230775015602a819b8b0a3922027c3ef22423922006c059245e34840068e3f03f2395402783e907ea0fbc7258e4f1c92066c65e911305ee01520cdc00d1c7e07e472a81f11bea07ac70b81e5004e2d7c0cd404f801a38fc0fc8e5503e237d40f58e1703ca009c5af804f0337490487e404f801a38fc0f58e1703ca009c02781de80ab11ac1c7848923820e7a027c00d1c7e07c46fa81f91caa16147248cbd03d6385c9178d2100aa164c2d28e4b009e393c88984a905fe1d5a027c00d1c7e07c46fa81f91caa167c2c28e4903d6385c2d28e4b071e168c2c98583197a48bc6908051009e2d7c7d5850109b205642a58db522aa18ec07f819aa2ab003471f922f1a42014402780fd033735b40be91e905ee066a7d5d22f1a42016402a80e709460eec3ae86f9024519560ac91f48b3f007400b80270042115c65e800d1c7e07e472a81f11bea07ac70b81e50b06161424e81df242a003471f81f11bea07e472a85851c92007400b80270042115c23381eb1c2e01645af85930b4a168c725863b071e03f41cf8d6d0e8e1d0c3a986ed0776022c25191111b690b362cf85c2801b0b347ea800c859b007400b80270042003422b81e500522d7c7d58cbd059a392c1f48fa91c2e079c6fa920d0caa0b2c8979154a41b494c2c191549f57043c92e42cd803a005c0138021001a115c9178d2103ca040c16682a924a6393c2548fab223f194424e4fab83ca0034233805900aa01449298e4f0612055c6da8fab0a9a441e72684cf88263942166c103001a119c9178d2100aa0794073810d0dca1bbc1668e49099e47c472744cf82b6160492991070b0a0b62166c0e700aa0034233810d0dd21d3402c911e801b48bc6908b5f099e392c92882a9054200341668cbd241a0b642c28e492226393c9228f231ca5444e1c7805900aa45142359112a41b194c92842cd801a494415081e5004e2d7c07a82cd241a18ec930ce172483168c0ef437586ea483e86f9088a1cb15ac728400d804e133c87281e51caa07b470b81df0ce2164c928922f03e637d41648cbd1c96348402c805500a20034724838f241e393c26c854b073a1d24380819d2481483e02a84a90b761d5a006c3ab004e133c87281e51caa07b470b81df03e637d492881c1241e19c42c982c9197a0aa4725922f1a42016402a805101ce140472783891b6a003492bcbf3213f1064728400d8952495c0c483bb0212003484f520f804e133c0f28e5503da385c0ef859324a248bc0f98df5059232f41548e4b1a42016402a805101ce01b40ad81571c9e36d4254925917e6062408486e50dd21d4c36d920f077549660108708a4a307940138b5f24a2496472a81f303da37d470b81c30b12076c799821d04ae497e20785e4a4b3133c725922f1a4201640f2802724a6393c254925903be385c0f38df50b0a39241c7925d197a11ac1cf87470ea61bbc1dd81c9091149760a98308a4b348bc6908e4b03ca494c727805500a2039c2df830900da055c6da9259033a1bfc92dc6ef23e149662a5854d0882393292bc75d0df247c292ac3771c8d494e0ad8308a4a3133c725922f1a4201640f280270c564394184815b02a6393c65e84a90b0637d40f38e1703be164c2c08e49071e11ac924c3bb23e60e7a872c1e51caa07b470b81df1e6616aa7d4c5a503bd169e25183c4899f3ea42678cbd0b4e48c2267c1e5004e2d7c0a98f29061248342678e168b4f3ea49248e4f03ca008400e8017004e00a45af925108ba494c70b81df03b616943388e550c7607cc88382a11bea070c2c490e504ae103c2d35253a492393c92884a31f52016402a805103ca2d7c0f681e71caa37d42c28e4908d63eac2a5854d1c9a394c7868f0b00da441a7d5cfab033949469178d2100aa01440f28029249e067438086e7220201d41f183091c920aa48a2524f8a9a39341f283c49f53492491781e50c5a18bc329830900ea054c0ab81011b6a3ea4880524d83b6385a7d4c62d0c5648bc26a8fa91ca21a6c925c5170a693ea6251922f1a42015402880e70a96) (ReplayFast.packedGroup 6 0x3f402a80e7004e394467d901f03b6048408e8e171f9a0bac92a408180aa013c72a800d003a005c0ac80811c9a0f7c0688d21008204147258e530abe08cc8fa807917e602ec069913318ae1b74212807d015908ce0ac90be820b394c1f38159096e157c28140d182b2034472583e7097e439428140d1809e39540408e4d00aa32f4058c04501ee35b41ef8031001a02c45f9818300fe03247d992288163056406c8e510ad60682040c3f123fd015665e813f1c7e04f4918404f997a0074040804f027a05046da86551c9d013e0409215009e01546fa8cbd00620034073801d002e041472783f50caa36d40588079248602ec06880dd0946315c72682330f86348407b84bf1ada392c04183d120a647ea119c6f10dde1b9c37f810b0332119c2a5850481630fd490a8031001a039c013814f02b6348471f82b302121b9437486eb0dba1bbc385873123d2479c7258e47046608f489081db1f16097413b8c5701620ecc3e1423d81ce04248e286e48467435c70b41058102013c65e80e724ba042c374874d213e39241ec83a08133052c0ab8fcc810332f4027921517e6020404c82331c9e050421d80e7001a00a411e82ad020a47641e985a1878a392a21dc00d01ce0f341f9915523b10ab62518bf30102013c0738cbd013208cc727814102161b94377823d241204a40918d20847b039c0a0810b0dd2485400680bb23c216047244233a42a0034073801d002e0fd42c08e490466348409a823d00f2490c05d91d9079e491c725423d826a00340ac91e91b6a392c1e7912a84670fd490a800d01ce007400b814f00f202ec11991d9079e392c25f9242846703dc6b6807f002e0fd400e814f00f2015c09e813f1b6a38fc8ff80d3248a393462b84a3097e392c1c78744813332f45af8099026a050409f8d211c9e38fc928914681332fcc04c80bb020b02f462b8021016902665f98081009e32f490a80e7001a47641e6810b0dd21b6c010802916be027403f807d1ada315c07b80ff01fa348431d80991c9e44bc72583d11c9a035c05a409981ce00348ec83cd021600a48898e4b0b420f1a040d215009e01546fa8cbd00620034073801d16ba2d6c5af80991c9e0504235846d08d2392472885810826393406483dd1f161b2c36787d90dd21b5c3b2823d0466042404e82b3055a01fc03e80811c7e35b462b80ff01fa44b431d8db50cae153436a85f308750266233804f00aa37d465e8e5107ea0264690814f245d026609a83f50062039c9338db5018a041408482b31c7e056c04c4105808200343748f8b23d2392c1e783d12459026628285551ca5013e02a8df5197a02642338105020e3c249328bf3030635b472880f701fe03f4690804f24c2393c933c56b02b21412930c041006200340138b5f08d639242098e4d0b0203241ee863b0d960e148f29260a4cb007432a8e4f24bb11ac84f8e488cab0fd432a4f09820a119c018800d01ce36d40be81891ada2fcc72880f724463484020810d1c9e106472484171c9a0f5c7c587050dea470c25184d90367152c0ce410d88d610647244099997a00c400680e71e1248846908135013236d40c48bf31ca2043472781b31c96488c92e83dd07b248b292ec135008200c400680e700523e2c38286f52386128c927819ca447033420b8e4c836701041e984a923e21bd437c8f8b0ef60654276410d9b6a04d4018800d083239248f48e4b079e105c80580cd1c99026665e8f092442348409a80551bea00c40068b5f036635b407f80fd1ca2026490480bb01c239340868e4f0ad614142818485090618ec72484bd07ae396e8058e4a821b038472680bb026a0104018800d01ce0f747c586e9021a0acc9114099997a015478492211a42396c5f98e51026a01046fa8031001a039c013815902ae393c71f82b3021a1ba43858099218e385c8898fa91c95026600680991f1647841ee922d9c9245162098e4c9cb704d46fa800d01ce008400e802723ea036438481571e0208c471f821d05660434374870b218e49320d9d2211a4204d40068021003a060c5f98e5123ea03643848417247e05640ab82311c9a39247278e3f1cb60acc8a286e90e161d340d98011073d488600e80f71ada05f40c18db517e6052c8fa4f09879a0fa41f983f507de392c7268e4f1c920504027819b1a41013e1fa8e4f07de39241f48e4b071e0fcc7268071004212a402787532442167e2129232833700c400680f71ada060c5f990df24ca315a02accbd0062003400e80551a4203dc6b6859f033636d40a5922d24ba3c240c18bf31ca247d486f8417247e0fa462b8e4d1c92392c932c0c3201549760a584670b0a39242358e4f1ca20fd42b585049e1332f402a8d21245a48540cd8db50296167c00680e7002e16148ec8e4901763c2489d8e4aa45b2d7c0a0813f1c9e38fc91692518982491290ac02724b9066e0cd8cbd00aa348407b8d6d02fa04f42cf800d01ce007400b802724a2485472683f300f2053c727846b24ba3eac8ec5263a4262fca92ec0450086392c7d48e16a42b49442cf80551a4203dc6b68cbd019a4974727814f07ea485292ec0cd02fa04f400680e70042496e23591d9007e48ca928ccbd00aa348407b8d6d02fa04f42cf800d01ce00a4038806d01764854727846b23b20114920ce4b21da394a90accbd00aa348407b8d6d02fa)) (q (ReplayFast.packedGroup 6 0x26c022803f1c96315c1f180d32411026e65e809901ee35b400280811c9e03ec2358e491ca248fc082804f1caa0f8402a8031001a1b2c36b809b01b204269128bf2813732f40738021013203dc6b680050102393c07d846b1c92394491f8055009e39541f0800d020a00c47c586e902120aa436586d70d861c3c36e814b003a005c013807908320f8c5f98e4b00fe026c11881c31bea0acc0d88e3f23f6315c059825d226e44d470b40fb820a026407b8d6d009e39540408e4f07c2015465e8031001a03ec0c18bf31ca2437c20c8c571c9200fc8dc40fb813200140a58105009e39540408e4f07c2015465e800d01ce007400b91d90216011401f80070dd2392c62b874d01a601e41f1839f1c910016082809901ee35b40278e550102393c1f08055197a00346da817d01f639342a6810d1c9211ac002410d81ee35b40be83e1001a039c08691d9008a392c72984cb202104362a680f71ada05f41f08031001a04341f18e4b008a3ec2086ce5101ee35b40be8031001a00a40868bf300fe027436c910b248103ee65e809901ee35b46da817d020a013c72a80811c9e0f8402a8031001a04945f9807f01f60fac094920d0d9504a600e80170052011401f8e4b18ae035c1e2812900f103ee082809901f6013c72a80811c9e0f8402a8cbd001a039c00e80170052392423591d9008a00fc4048e4b18ae12741f280d70c5601e487686610789049665e809901ee35b46da817d020a013c72a80811c9e0f8402a800d01ce008406e841524b63922082c0bb0132007400b810500f2052c87e4105824a01d4010810517e602ec72990df18ae02fc6da819f8ac60682082c0bb017a48ca04cc04f1caa020472783e100aa32f400680e7005234840208099020a392423591d9047a128c2548e4b078a0f94092c2331c99041604c8d21009e39540408e4f00aa32f40738125020a36d40cf823d82160c1c372419f9ca20f840208031001a04342098bf31c9a03142a68fb0824b00a425184a91c960f8c1e24105a4ae067c72583e301323484020804f1caa020472783e100aa32f4018800d024a38fc0ab92090176034c3658c570dae0412092c3e1006200340738b5d16b619dc11e846d08d2441c02080c922661b343778789024a16f417082e705d217bc2cd423d82163ed4277419f9a4201040278e550102393c1f08055197a00340cf84890dde394420c8bf3226645120cfccbd009e395402a80811c9e348402083e100620034013823d055a2fcc0cf8c57082a393421280c3077a09ce3ae805a833f34841398cbd009e395402a8d210132067c01080271e66076c13b8e4705ca38fc1ba8708855b009c0278e551a4202047278055197a0ab40ed83a1019202f47268c57247a09dc0ab8e4705ca38fa1d0c04107c200c4006837d8d860c1e37787c2855b3484139ce171f9a0bac1be423d8b261654915419f8062003405d80d901a6442c5f98c570db2041603e809c81333484020804f1caa020472783e100aa32f4018800d004e041472584a9033e36d411e8e49013202ec06c80d301c2442c3618bf318ae39343708753084a02bc1de825d0b2a493211ec0811c9e12a40278e5507c2015465e846b071e0e7c3a48773244e13ba04cd107009e39540408e4f00aa32f411e9257009e39540408e4f02ae38fc02083e100aa0034073802716be44cc72886ef024a02641728f3303b6391c20682730bc908f602083e100620034728841917e603247c587770342152c91384f0833f395472783e1033d0416690810507ca0f8c7268e49046602047278cbd08d601040278e5507c20154018800d237108ce06480c324c504166908041009e39540408e4f07c2015465e91010946067c0828db4833f00c4006818903ae2fcc7288e4d244604342a68690820b44042518d210082013c72a80811c9e0f8402a8cbd00620034073801d002e048c37b86f50df21cc47c5877b017601e40ab8e3f0cee13bc0838306815b1b0c37780a18b4e048a040c0811c960f9c8984081810236d402a804f1caa32f4018800d01ce01141ea80a11c9a0fc40eb80ad1a42053c90480bb221647643818467020a13f472940ad997a02046da80a11c9a075c1f88055009e395400680e7003a005c0138b5f015a02ec0629121017e01e45f9812118ae056c37b86f11c7e1c5c373810905520acc6fa81c30492473c12e840b04f2067a056c0811b6a02847268cbd015a075e0c481b38eae2fca0cfce170b2a075a056c045001a013c72a83d500aa32f401880811f1a36d2050c045001a013c72a83d500aa32f401880811b6a03347c586e922161b64056815b1c7e067c72480a10312495a050c0811b6a033402a8cbd01ce009c08482a9056637d40e182310142495a0cfccbd006201140278e5507aa003402a80cd0d961d240cf40ad997a00c4022804f1caa0f540068055010236d406686cb0e9202b490483ed1c92067e1c7839c815b00340278e5500aa32f401880811b6a0334885870300e206cc05641058a9602046da8055197a48840cf40ad808a00340278e5507aa015465e80811b6a033407380ad1a4248848ec80d188ce1412056c045001a013c72a83d500aa32f401880811b6a03347c586e90d861bbc0688d6d015a394a068c08b0f86119c87a40ad997a01540408db5009e39541ea80cd008a00c400686c30dde) (ReplayFast.packedGroup 6 0xd361a691088dd7083492946e584023ea236dc5f90f9902be05e80ae8dab19447f04655826a1f0a136c1fd04d9172e34287ac8b8b00e43cb4085810a47da2d3c15121e5168633691048b3f194c81e459b834a3cc216dc3e305b516561af873d0855164e10a835f061915e6336919e8adf40748ca430785420c1a2b5d0152329158e0e0903d083209622adcf9d0fce1a5227ec1630a1d133e2878eed1ea112563538598891317142e590da890f0fd428242098c06441426585b082ef08240bb44818406070a236c3dd019e1b0a234c481092a18ea21dc6710b5d1056020813b0d9d09e683981c2812308a413c8090877b035c7ec4007806a1d2c3678007073d0ede06d80b08767035480043a18bbe094a1bec20b1df90dd604a80930bc90c1e14f802c85d3069487d42ad8a661af2141c16d005909ee0a58fa284ef1a34819423d9eae1852119c0710df507ee14185df04f5075e2fa826a8367181c3018a5e83631fb4768904c833f181c1b5822707160a020cdc0d31fb104a622d853d0a390496012802908c205c4291410d86620c3a084c0d90163021c38440ad8cce138480340a18bce453a04ec63f2319026e1118096813308643e3405598d63abc2128ea6809f1974271863f200d004609a90fe801b04548c88112800b003402a8d21000a01cc91d400d8022003472580551a42132c72940118052001403b85a1001b0154690800500e601dc5af800d07a60f3c1ea8e4f1c9239542c092430982451a006c0ad00aa34840778cbd01ee35b4002804f1c2e080472a800d02fa060c6da8e5117e648fc20b8e491c9a066c23580b11c9d003672980551a4203bc65e8031001a01140568005009e385c0fd8df503fe38fc07b8d6d01d61ba47c5806f00423eac6da80110b3e026c726401180aa34840778cbd001a1ba438586e50ea600140278e1703fe38fc0fd8df505660edc00881b6809f001403780212466015469080ef197a03dc6b6800500de008404c859f1c9a394c027817d0141013e02a8d2101ee35b402280ad01de32f4018800d013636d405f86cf0db21b84027409980aa348402280ad01de32f4018800d013200441db87530d8602fc0618db5013a393204cc045015a015469080ef197a00c407b8d6d000a01bc0068021021a0ef41db8595071e39547248207041a37d471f81091f161b34374870d01d602640c18bf28213030c05e8108821b015469080f71ada020c02280ad01de32f4018800d01ce1d543a986c10d860e3c06180bd1c920426726841517e502b602a8d2101de32f4002807300ee050472791232485015602a800500ee128c03980ad2486393a082c0ff220502b602a84a3000a01dc01484a90b4102866da809d8af24124002409b800a01cc037819e810309242f24055810236d4002807300de015204cc2b3218e08c43844081808200340148137013235b407f80fd01e232f4018809b1c9a0334040837c813702646b680f1197a04dc07381d723861bc4373810b0252119c002807300ee43e204cc09b1c9a026406281b28133026c7268041026e039c8e186f5013200147db854b221d026e020813701ce470c37a80990de21b5c00680cd1ca2026c72484190211026e01a83d71f150266006802902fa05fc65e8bf31ca203cc07a909f1c92105c01a8e4d019a02047c5404f8106026c726809d0365001600680e7000a03bc6908041009e36d409b80991c9a041462b80bf0142393c08680dd17e600bc0568e4b024a470c37a8f8b079e04a62678e48824b128c729855b1dee121c72840ad813239340508e4f00524802050c125009e36d40828c57017e0264726800501de348409b8041001a039c01480ad1c9639442098e4923c21bd405040ad809e36d40828c57017e00140778d21026e010400680e723e21bd48f080ad1c9104960278db5020a315c05f80991c9a00140778d21026e010400680e707ca0fc41f58e4b1c9e39248f891e10de9041604c8e4d01ae06cc00280991c9a043472780ad1c9203bc690804f1b6a04dc0788d6d008200340738029018a05fc082819923c21bd409191f10946493c725410d803a005c0aa83f100f104160568e49006a00140778d21009e36d409b8041001a1c0c38286cf23c20f347278155241102b68838099815a00d4724800d000a03c46b680ef1a42013c6da802901e603d4040809924ad02b6014800501e603d4040804f1b6a03340778d21026e010400680e70d863e2c37787050246128c0568e4b078a0f9c727854d033903ee1f38078815b00140778d21009e36d40788d6d0dba003401480f301ea020404c8bf3019a484c04dc08323f502061e683df07a239540408e4a813305fc01780cd026e1e62040cb5f07ae0f74724809b1c9d013e00280f501e600740148b5f02a2013c7268081241247d45f9809907be0f5c1ee83d11caa39247278e4b01371604897863a813303c46b680ef1a42034c62b807f005e02ec020800d0136392c8fd86e11ca21b3c09d80991c9d026e0778d21005e010400680e70052026c727813b0159026e72880998ad6474a040c071000a054402ace5303421564728404f800a05440708e510ade0682002c00d003a005c65e8031009e395402a80811c9e0f8404c8105000a052c04d8e4d01c248f403c8e4907ca11ac72d409b813200140a580811c9e32f407d846b1c92)))) (q (q (ReplayFast.packedGroup 6 0xb5286ec335042a17a486e50cf8c82111486751b9888a46e28b8c76b0ea219048b8847696a72dc41c18b52a1b70d842ff821921b549a61ba81708da3190422284e10da61b42932c2890c25498e776850ca2df0a244b544758fe21fbc3d287510c2645bc23a52618f7e1e042854ef9a30a1774094460187f2180233ac447020e190414c8163066219d428885d70ba63be41894241835e090292ec5df04ad43468688f3a89d30e9c1cc43018c8213a4180867ca4b73cec34a85eb140e0cfc472520f8bfa1a9281bc28d241e095a3d3c57b0f4d0c4619c8310a0173dac36290371f612aae32085e71e761f848118aab067e402a92bc9131252239447a80ad1daa24e43f086032045495681187e0a39b179c79d87db1efe35344ec47bb89aa473426d4675853219043c087870f0a1d443938f9d08e20ae418986750baa1eea928c3390d29408e32e84e1088a1db43b584ab20461f7a27fc5b50cf613fc30950a3866e428a927c38116c149363208fd30cf62c82583c5e70c823cec3f087db0ed63dfc33d8b2b1a9a2c1a7b4c1c31dfa3da2923cefd23d201e2922c66f0c753cb6345866f0a7a04a47968405225d490e160863aa483116c29e8524a47f05f466a523d807600e416c52338c0e46163379184a46319c43cb43118d2a0c443ed522f9dda3532916ca8f15660a6c915c4470c5148a629786a0a44f1efc7b590708c531a043145131a262148a3dcc7b90fb5488e7768f02a4431cdc91046298e0618a43df8f9d24431fbc8b647038baa1c0a90ac6890c0e3e12909c5b5157148361ba912ea1232aec8488adea413260484889949f773eec6a6520195e6353457451e1863a179254ccaab15322ae422284e10cba478252eca751a9a2972898c46108c644c42f25047835e192c8235019886a17cc80c476986ea1da25dcc18f177147fe1e1919ea3f71a9c8a2477d886a1df46a651f786da3fc28b3c65f22cd16ae30185aaa19f197486787dea25344a409151f58f4a1e428f8c7df155547a601e803b0b21134633784d0a3cf0bd47e95101888a44028f0c3b5095547161ff841ea38715ec2fc83f90bb1422e2bd908aa37313843ef9125a2de11ba889c1c1224a444c84044c7809a117426381009c9b393431d466b8536191433550dda1ba0c4a726c29f1c994656322867f220b1114882466b888a19aa576cd4d15d945fe0c18be08faf041c43746018c021762335c66b0fad45de0b1909c86233bcc7bf844702c60c428b5c17d08e11c56025804d0b611bd62f1825483a3074438a86f4a08b17bc82250cd8cbe43328b4c7e10d2943f632f829721f9458e8aa89eaa2b7194c13b4b3194622cc48aac1cf0f6945162f785b50cb6166289bc66f22fd2d9614b8b648cf716d432d867aa20b15ec88251359e5204627e0c02900563f02898c229044a00b2897c10502e144b60818470a25711ac6f4512980261bd25b2cb6521f9449e2bd85f90bb11e9e2fc87a6a24700ac1d38e5a8fbf19043ef51219ed63b44188c5110bae0c427e9c6411fa54476043817888e744941cd8472a2270e6c081847488e719042c582d70b66040c23947df8cba1f7a3b4c10502f111ce3b48472a21705f46bb51078e6e14442e987bea20b199c3df51038c0619b42d6510189c211c287fc6850f021e1c3df8f9d0baa0c5287ec64122d543ee2f18258a1f300ec01b825aa1eb07142d650ed804a00a40b8506b8cba41aa872c02902f542063299080a1bb18942ec50918cbe424286bccd7181a06246e850c9831e3742863c15321e542fe110829d06960ca284fc9410b6a24fa84ec44720ef0fe42885069839e3bda822c5b50c2540f61b68f43844e0c9a3e7c7cf1e860ca2753c6531d4d40ce6608d7103062fe280ec36d213940663d28614a02b06bc15d500b820e335a803cd771b8e05fc6014ea78b123a9c2c54fe19fc236d27b0c0251ec13fae6a4818717a13f865f9817f1ad93f4e32e84e10cf93f362d981af0b153ede6dd8cc102fa35c21e1c04d078600b23d7c0dd01611d663ac87ae9f6b3f640fd4b6796ce2d943694fb3812a021c20f4fb1888e14427d5c3e91e611da63b486789e4b3c9479f84da9e73192c77e8bd509023ce27d4c2a310120caa7d1c08d03f53da62e1858a9e63357c2e18588859b46941668f389dfb396c03b83ef1df93c267b881dc9dfb070c2c54ef78cb617bc2da8599200a19ea76dc683088e1ef2056c64101593abe3e78f4306553a9e0dd8eda9cb716446af81c29ca718ac8ad4e4f844e3c9a290c3ff0a41393631c82a11ed21492725c46108061472724c3ff1e31385e016804d0af110fe01583970af110f621f843c98af0ce419b88e296bf202489e4b5da1a6426a52fc45b22ed2026011802702e51f668b486128f9b0d8c3cc90c921351f1680a8f508f87453c7cd87c48f5b0a6419791628f330be432f867a8f2f1a3483b477f8ca23faa2b7c5e70add15ae2f3856a8adb18bc84742ad8ada0ab23bdc45320891d961e7900a8ebb054c8944757845a1dfa3aac667200d165633285948ac7194c2b1474d826e479a04ec6590139198603386608e8b03bc834473d841a449a382c3f522391c0e2e690dc8df714c480c46f98ca23f4a2c9c29b0b2515e63018578841319bc104427b809209ea075c13f01d50b3610082cc813f030c04f41258806049236fc0bd0dbd) (q (ReplayFast.packedGroup 6 0x19fc2f38f3b0fc21f6c7bf9085156628bc17c9113067a188c87e47b5a3420c9c19285df045a18bc3da44658ba63dfc7d8401f88ca007c1d3843f1d4e106c1f98f3085bb1f8456e82dd13c5217e16a85db8d6e279a16ac2d513d1171607885a70b8a04541c6856d80da0a4a1a6c29d05b203c48ab42d585aa058435e8349069a423c775856d052a1a840af8221245241f40d7915f0cbe19043f787ed0e4e176c559893105f2041c15d434d82c21af416a83492342192c1a68327064a177c11687b58c660a948f49123219d176e7b584470a22174c76d434d8d7a0b540b0834908ce49d41a6864b2452217c3da85db145d1ed622387b490bf41ac84d47b582be498a2edcab3126229d419d810706c633421a6c349234245cc34682271f0e407c152834c859b181479c82cd1ed201bc7da434d8c96396c77e840d0bca181479c82cd1f4642aa16ac16120ba41ac35e8161069241741a69031053a193c19285db1e4e08b416a844702be197c32090cd053a0c940af923d0d02197c42f85f121361f043f887ef0fda29bc353876b1ed63f3c28886710ba629ec3df914505be19ea16ac64f247a197c29788a714ea28bc1b185ff158e17a414487f10fde1c743d2876b0f6a184c0e281cf0b662cac75385ad01e219c416a8b1896cf459c5b391bb1691444e19e8ed516e649aa86dc2f9052e0cfc85350cfa1561c5401650cda4c62b1a856c2a502da0c92855d1e91ed2448c030802ca0d70d8c4b54faf82ae0682591cfd316452de685587e095ab19fc17c833f21f92b1e1b190ac91ff0a3450b416182c21adc47f4a1185f241a247fc9e9134e1a140b0865916f23ebc56a88ff0cea2a141a9917320d60d845278ac7142208742b14ac79f5e269c5bc8ad511fe1a140b185f1219a1e0c3c38f9d21ba0fe456350cd9a9a2b1a835c6850cb219d45428163088e190484d87ef0fda1d447b58ed12242428c19a8295222628427d7cb790cb2269c0b0864106be3ebc19683530e0648b27d7c161134e0d7c84d87ed16f245cc8358ed11ed60d7c14d8659219a3ebc1af829b145e24c453a90db0b960cc40c081871566167c0e0841904b60e2c5eb50cd86be0a6c8668faf888e428c7d750cd945e24c410e8563156641d61988702a0d73b447b58afb12623ebe6a689129f4f111c14d868524f52de65bc89949da7116c83a4ec787fe14bc914862d0a392de64d3816116f21c0c1968b7b8c9648a2381c2f906be0a6c32c868524421c0c87e4b7993020584590c64b06a648a257dc3350b252bce1af829b0a46057c7698f5295d317c42ca46d1820e1b42567c2150b2926de0e787370e560bb2451c447088a2c62450c02702e11256917915e862311148af88a30fdd05864f38161134e0c4432089d90bce3cec3ed8f7f136d0c4632083110d7a228456f8acf0cba2de424a48a1862222844f34ae1a2d61e5256ec7e10ed61f8c3538b21228a0b8c92648a1939e111445087e111471db43b58fd305ca41aa450c64124a2235224ad25111fd0c464f38641092a48cc8c285ed0c060c445278add0bce16d479d8f590fc609848fd431186ba29ec2f38f3b0fc61f84353876b06211256320849515c21eae32c866b8bce3cec3ed8ec50f5512561af89e88897451c09843118cf60b8c8a2430f88b60bf61ff852482c31254188864115d21af457d8af302c22b7c47f8acf15ba4944270865d0b6a46220b0c68505363b1c0b08b2316f62cea0b0c29b0cbe190419c92510cd643343f187e10fb6228c4508b210896112435387a50ed63bcc2f385b50bde45143098611249a19e418781c9039a0bf40b086bf08d93b1e494893916f716d48674afb88b648cc8c2853d0bba14940af8afb15be23fc52785e71f5d2bee4758b3b14fa16d4577c5cb1f4e3b1a475c29b1e7a1f6c779830f0b960ce44754ae98d7a279c2d0853d0c822ba447f8b7b0fc24942574c8d5157f0ce433589ce892b2bf424a9273092a2bbc57e8641157e180c33692551e792afe233849509b22bf45778abf0cfe2bfc9388ae8892b2afc32f8afd0622190493b8afb0d7a48cc8c28f3d14ae17b43f185b5039e125293bc6bd0a7a1682939c5e715de190457d85b50fbe406e80d87caa4e31384222865f1fa21fbc3b6876b1f8e49cc25651bd867a1f128a9c5f10add3f1e3209270946f006413e4a17843a454a094ca37142e0ffc0568129144d2de63f187e10d4e1dac5bc8add16f71684301866d0a7a408c5674b798c8216d42f787df0b2e19e456783b109ba14f489b4af388ce13642bd8b7909c22c82188cfc70c82119c29a8b7b24ee2bcc22383110cbe1efc39b87810fc246f48518f3d15f9428e0b190a2a37b3cf449d50a3a37a0c52579d27708ce14d45968af312622b548518339145e3a0c1a8837f15660be473852778c8249f493b831195be23fc1888abea4fb2bcc14d8ad4a4f71aa48f387ef0b9a1efa93ccf3b20e31f843ed87bf1efe41c2851c215066e428c7cd830ca4ef190414d8afd2403179c79d87db1efe48024dbc4471e0626da93ad1c902320a94192527385c23f4a938c44509c22de43df4ed39da60c52937d10d09b549b610081e0a32b073c8a250d18cfe1ef43df87ed0fc2434216ec76b232a0b747e9526ba2ce1f6a7adc5b50b2d1f063e08eed1eb5489e2f88f5aa3cf1a0c35287ef244e1fb216ac64f23ce) (ReplayFast.packedGroup 6 0x2baa453c65f204e2692358caf9160619042f38f3b0fb63dfc57643119ec61ac401641bf837e244c4988939114e0c444ea49138ad6244c498893993ea19042f38f3b0fc21c9c50b893911b9285e2f386411e761f843b58751053a275c49ec0ad1fa60bd40818f1e92731a644c4493194be15aa494c22104ad244e320909b0fde1d443b58a5f04f2275422284e11fa611c417a82f90206261c475c653208509e63209152837f15ac32088eb160624342f38f3b0fc21d44393876b0d322a4c3208a5f15e2111427080ad0fbe3f4c23781030b660bd41cd82d10b3e06fc0dd827891d726b4453c6410f55228e8ba87da9113194c31246b1874e106a312c641237115ae00f89948a1712243e2442b888e142a15dc7db0ba23bcc215401f8ad60aec358801e8ad7189415d865f003e0d6c32088890d6e190400f835b0cbe189415d888911aa0dac4ec856b02c623ac4f3456b8c4a15ac57e488995fe24f459786850536111c0b1885fa1fe441c85146b186d227a2312c6b10d6e18923ead26f226d1ac600f86b106d21af2358c01f0c4a0dac1ad86b10d6623544d387d5157e279a3eac29b003e0d6c320830f02be23ac53e85cb0e721cdc3538727232a2cec3dc86d115751ee6315830e8d33190486d462b8ca61a62312c2bb13d111d610c862a86df1f8479e42bb8f723dcc1b78349003e0d9c32f835b0c82192c1bb909b0fde1c9c3b584750faa189415d47d5926223d422385f1052e479a23ac01f06b6426c14e8fe72086040c4a985f10c8217a44ec844722de11d2312c7ef0d021904313862524111ee67b9836f0f6b0d245bd42bb9302190417c81070f323f3415d436f934e1ed400f837306f20dba391c1c10b3e106412d436f8d46007c1ad836f0e46235450b909b0fda3b4457d89528f6b3dcc00f837316f51c8e00f835b0c82269c14d88d513020be4198810705721c8c779904d0f3b058c4ec472985f23f4a368c2f9020e0cc415c46998d163b4c1ba82a102e10d3600e834c8c571a64186456b8c824802285d0d10b8e17343dc8f3a89ff057c2e542d58be215aa13bc6030cda43d20b0c5e71f75007e00f8994815b1904880401f82c21904233865f05aa1adc00f832d068a02b455d893b05f20a5c08382b90e4609dc29a8b2d0d06111c5b3427782c20b5435b80ad04ee2cec00f834515760be43208297065a24ec08382b90e521f5433d427782c2007c1a282d50d6e02b455d82f90c820a5c196893b020e0ae439487d50b4214f459140ad88ce0b5435b80ad0a6a09da056c2d5015a16840b0867f003e0d1c1a2832d0c82496c3f187e10d4e1dac27f8ab90a1616d491991f089ff1c9c32082f9052e43f415c857b020e24e213bc641003e05841a2834724b61f8c35387e105aa02b42d0867f09fe0cb41bf82770a172ae48ca8a4689ff0b543038161044e007c1a2832d07020dfc13e8277038a451455c40ad82c2007c16a86b7015a119c29a867f068e0d14196864106fe496c3f087db1efe09dc55984470a16174c90442778cbe0be45b240ad82c2007c1a38345065a0b5429e827709fe1f8433f865f0c821a4c05685c7140e239451382970da113fe32087270eda2a6446a82f9215109de0b0801f068e0d1416a86410c0619b492d87e12046273a00fc16105aa1adc3208467003e3bac818815f04ee13fc5968abb0d06111c93a85351276041c5a490910f02427458444ff84ee0b540b0801f211e18cc15290311dd6088431585a10d6a17b40b984ff010e095a315c27702c20b5400f908f054a3bac0b980950d5e058478c801e8b8b181c3ce44ff8c820a1c5838f5905f2484a1a6c05f022d0b7617c8ef684ef0b5435b89e705aa058400f908f0c6618e414a862f206209dc2d090830d6a177428e82210c82179c79d87e30fc21a9c39382dd069a41f40d7919515720be419f82b6869b291c53d857b15a90b7646288f5142224e213bc16105aa007c775851b0d5e3c62056ced5214a23d200fc16105aa1adc32f864108ce007c93a80ad0a6a0b7433f925b0fb609dc451834d0b8a057c192829520e109de320801f02c20b5435b80ad08ce49d429a82dd24b61f6c7bf87e10ed61f8c3d291a10bce18ac13b815f064e0c942ef822d0c5e0a9452e85f50f6a3da4583904905f213fc55c47b58cde47fc8e6888884ef0b54320801f02c21adc056846724ea14d416e925b0fb63dfc13b462b82c20b5435b801f08ce49d4056853505ba3e1c0af88a68b8b3dfc842434d8cfe2acc8898a2e85bb28e455d893b020e0cec66b4277a10a2762056c161003e1ed4056827710be007c16a864124b61f8c3f0871d0ed60d3492682f9148e281c55c82dd22a90d360b0846724ea1684301866d0a2e2aac92b427782c242b482f801f23420b548c285df0c060c8c31790aa815b0ffc0b0921505a9007e0b0829d064a057c793822d0bc6417416a86b70c82119c05685350ca648f41a681bf0b8a410c17a8129003e19b492687cb04ee2cec8348a7c84ef1b14805906f145d007e3468277020a007a094c68d0cde041487540ad90be0b540b08f270bbe461414e832520ba190423380ad0b421ad4315834d037e171482182f50bce406c92640ad82c20a7419282d51e4e177c8c28f7b20ba468428b8f7d202215e40f18129015a0d047418e2905d634b2056c929127202b448948a78c82))) (q (q (ReplayFast.packedGroup 6 0x9e621a86148397152c35e40998132152c1ab8f7282d719447ea83af0b66405c24b416782b60e320b2c35f22a502661ab86a301321af2086c437084d02661af873502ca043404c83570e46059c76c88f882cf0d7c84d87ef0ed6190c8b0879882cb0d7c39a810d06ae236c1af909b0fda3b441ab8afb21361fb42838f6b0b2904361af873502ca026476c810c82cb02641ab865f02ca24d447384550a4e08541ff8af282cb0d7c84d87ed1da20d5c57d8958821b0d7c84d87ed1da20d5c453810d0c860d7c84d87ef0e560a6c32f82f905da0bbc3b587270f3219f42d985bb09ba059449a84550a4e194424d858b020640520b2c7ef0ed619f43938331056e18a415c88a9094e1bda086c357130d02661af842b02d61cd41ab83fb021a0594320809882cb0d5c08682a904620fec0b28099924a058c04c86fa82cb0d7c84d87ed0be20d5c32f829b088e217c76d86291026203c1a185d50afa15fc39f87c702ce0594009410d86be197c14d864f0c860a6c1af909b0fda3b4432f864f021a249417c87ef0ed61e642d981cb04f104360b1810c84f30d7c84d87ef0e560a6c32f82ed038a1dac42f8fd3122623bc13c892c8c9f2a9c42f88f88397141c3f7876b0e561fb41af865f053602640b1893102ce05944928813101e0be476d8fd30afa072a0b5c35f06ae0fec185816b0c9e1cd631f91528df723fc536464f86ae272a215c35f06ae0fec32f829b0616193c320816b10be10ac46d464f86be426c3f68ed10c9e18fc62b82d48c9f289457d89248ac7478c18445098df63f5a267c6430f310d5e1fd917d06ad072e32f82ed05de19f40e5813b22510d5e1fd835f0cbe0a6c35d85630be2426c3f887ed1da20d5c39188071016247c39a88f10c9e45cc267822311c614242e8890e8a13188c28485d98d0a08542f485d88e6b0d7c84d87ed1da21fbc3b5872b0fe21d8c2f8865f05361a1417c86430f3219ec176867d0b6624840e284e3123610ec267927b121e0ec42848435084d1c8e1af865f0d610d5e1af909b0fda3b442b189ff07f62474449889515f6287c391864f04460d5a391c771153d1ac614d81630e6a133a2b1c6bb13fe0d7c32f86410ad613947d3909b0fe61b1c2b1850b1221158e2b584e50c82197c1af909b0fde1dac33e82f90cf216cc3f986c70fda3b447d38afb0a162a5c8338a148447158c0e08723044646741c386b090bf058c42f477186be197c14d82f90c860cc491087270ed61dc24ffc3fb16f522be3f986c70a1522ae2fe8edc90bf1a14320844710bd1b461f6849e8ba3488c23644cf862a17442eb84ce8b2b286c519859387f213f21fdc8ab065a0d7c14d865f0da248843b5872b0e4e22bc2ca83fb0b260be4321879905720adc17782ed0cfa07b427188a90def1bdc32a48a9834622a21fdc32d0cbe22bc2ca83fb139626f41af85fd1ea21fb4768904d02be3e4249cc2db09ad1c0e271854e8b270cb41af87030bfa3d443f68ed1209a164c49848ab865a22aa381ca9b06a2286a368c32d0b2a1c0c45788ab1272261a2c9c32d0b260d4436888e692730d444ac4931956a058c47c48af8cbe18fc15d47038c861c0a456c5b50db51c1e0d18707036d147e296851e91531c340da4595865a0fec1aa83531152190c2ca893108aa22ba454c35306aa0cb41af829b0cbe48843b58727115a22a4498c35f053622ac50288df02c646dc84d48ad865a197c1af829b0c52110c45688af8a5a0cb41af865f15d217447a887ed1da241340af8ee2915b0cb41a9835507f61654196835f0536197c910876b0e4e22a617c87718f32411c15b4703865a197c1af829b0c5248843b5872b0e4e0fec17c8799057219f417780e9026a0f8425387708b2b2a542ca8a0087f71a8c38183fb0d79165610a85fd0b291c0e1fd801f065a0d541a9870309ca0d7c84d87ed0fe63b44363859313fe142e21a854e87f70cb4320850b06be197c14d83fb0d7622a41a8922b146622ae10a8ae891531aec1fd832d0c820d7c32f829b24561904285870315691b461af904d0b26058c519450b8cbe0aea236c5fd1ea110a6320829b0da10fee320832d06be197c14d86bb0c521c0c22282bb14be2abc2f883510b2a085451642bb85360d7c24486930576142a180c331149509e633886050b59090e03791c0837f090c2f2416b8d4615ac32081bf06be24c40b5909b04f21fbc3b59153163a1ca455a427986be19048a9835f21361fb476887ef0ed62c743ef85b320ce28cc57d893482d709e41af864122a60d7c84d87ed1da21fbc3b5872b0fe21d8c38e85f109460a6c32f8641115a22a455a82f90e060cc43cc830105de19ec33e82ed0b6616ec59981c50ce210ec2d68b050762181453c82190b9603b40b5812301060fec37781d708da10a213cc35f0cbe1904233909b0fde1fb43b58ed104f222ac457893515f628cc83381c10b3e16cc5ae867905ea13747f38e5305a218e414f82a123a2135c26a83910aae15847b18307014a107a496caaf20ea24b2498c56b0d4606fc52f835f05361a0432f864104f217c484d87ef12621dac320855d0ac227547e3844509c21f7c1bc87bf16fa183c5b0493185361a047a091970886057c3df85d50f8d244e47c909f0f31229e1af8afb0f5a23e213cc35f04f11ac61838fe6813317fc04c41bf837e1ac44538af7092a) (ReplayFast.packedGroup 6 0x186c189426986ba10ac0e78fbd04d11f0e2f387c28fd308743f44a1b841a0c22169c65305d2076c0ff82d2872344f419283270c5e18cc15285df045a396c8cf83910059285e151822b065502a604480a8940317e47a249ff8cc646324dbc119239242ea3f4c6070fd10d2e1a590bf053a42047f38ed9218d24c64988692927f268c00f899092633e6c189492f8c0626a2496c9a5003e264a48ecf570e7d246e313850c922717d493249118cba3242484c1a7045d23fe00f8ada91fb178c20d48f98cba4022479cac501322b9a478cf7f205123b66a68eed241d239e57280991585238e272856a91830d8c46448b38132266a454c9ad20ba25c2453c4df216d2226332899890bf086430048139fca3532355c5f10d55202e4ab903913551f5621a91490fba3b9215dc66505751f4e1b191528f8f0da481585df0d691ef61a283248f7314a477147b78cb6179c2da918a8ee3179c8a291831e751c964b8828912b11c4e32c90d322bd1c1e484801f11f91bf61f9921e8df710d42f3854f0fba3cea37cc6510b151bce3798713222d1bde03e80aa8da70544789469b854a0caa330cfd7086e3c8c36a462b804201b4089416980261bf40b445d5889a3c0a2e9c0e923b116ae22786c08a13079c38344ff8c8a4942253c3db073911ce0c490c888df08ac7d4446580be198221bc6f90853194428443fb86a223fa1e0c68b1da50dbe34390868557190c155430f853626dc21542238cda16aa08ec5c7229d007e11186b9003e0dbc320811d061e111427288d1102626ca1cdc1ab03c50dbe1878445023a10a4111430f8446047432084670cbe0a6c1fd839b06de007c26c84e5086e11942ea857b0b8e3cec3f087db0ea21db43b58ef31d9216cc187833907822d4a187c8f3061e23da1cdc6410cbe0a6c1fd836f003e139423285c71e761f843a8876b08de3b241cd85b320e5119632086850ded0fee11183fb06de007c27286b7130e1c9446d43fb87f6088c08e84670cbe0dbc00f84d909ca2dfc35b84651d921f4c363850b1379119632986b70af616cc833858908ca28ec209893f066a2df45b8860f249d119633685ab202216221fdc2230c82197c14d86850f7a1f2c1b7801f09ca19f417c83fb0d6e261a214c6b713a90fee32f829b06de007c34283fa86df1ae4111430f8cda40942d542f38c0619b417485ac8447088c222811d01320c3c00f84e5125e1c9455882f316421af2111c6410cbe0a6c34282230f7e0dbc2324223823a119c18784d9003e139435e8b7f0d3e2dc434d85d30852026432f852f0e4647a43c087b7116624dc3928335156e088c51a4465861e007c27286410132197c14d86850f7a1f2c33e82f908ca2af41fdc65307f51196187801f0cbe1a1414d864b07f7139432087bd07f50c3e08e8099061e11144eb43c186722b82187c30f0c82197c14d868507fe14a41e0842909c23cf43f087510f7e11bc5bf839b0ae6106a214c11d0132275a1e0c30f0a52047423380990cbe0f04270842916fe1aec2ae8573117e23044a28f41232e1c94316863908c62af47d983111d4e06ec91c847288530f0432080990cbe0a6c34287bd0da61f2c3b38fd305f21aec4448abc8783047404c86bb16510c3e18786410132047437d8b1f126e138492887250fc22adc32987510ed61892187c0990cbe0a6c35d8b39128a217c1ae877085e7111c2228b1e823b18ac23284a70a7a19bc320830b207e047419c92510fc21f6c3938ef3085210ac17986030f722572179c11d0c560ce432092510fb63bcc21587e10ed6129c232853d0cde40fc32f86b9003e3b242da896c823b129c232853d0cde40fc315845b0d16119c32f829b0f8e007c18786030b420d6c2f391490fc21cac3b58ec90b6616b42d581c507820bcc08e84d50a0a01cc0ed81ab1eb90c3e31587c7003e129c232853d0cde40fc32f85e722921f843ed876b1de63b242da830f09fe23b2315c4a708ca14f4405830b114e1f5430186b9003e0c3c27287250c56261a3eac8a7094e119429e866f08b6197c3e3801f061e27b42f785b51d921f44353859707621f52453c6b7094d225635c856a9017202c253c4a70d7a1f1e52f8464894f129c23286bb003e139439287c6912701c481d47c7813214bc4c485bb86a64422253c09911b9119623286410b761f1c00f84e5094e277c4da8813a4a210d47a3480f9f3610aa253c6b7094d16ee4698465894e1904233865f05361a1418587c7101e058c23286b70a6a05d45a785ba901f1bec253880b8d6e236a3e3c6b9094f129c04c89e08e4b190432f82f908521c9433e473f8be610d430844a78df61cfc35e801f0cbe026414d86850f8e058c22387230f02144432585d3094d1f1e22387230f021e666a689188e7f1cfc1ae865f01320a6c35d89450ee32a043428675157a058c2238641161617cc1fc91770f061e043c387bf1f3a175486e8313147a0cb447f473f8132197c14d885f0d762512232c163088e1a1492887e10fb611943df4735a28e04aa391c64b09ca19043a8876b06ad1bee320865f088e1a1414d86fb0b8e49e237dc4470def1efc1b7464f8b6a27b22ddc4470c821efc3c085959a9a26f2253c4e5088e190476d83fa886f197c17c83331ebe19f2215c29b1f7d0fee36987cb0ece0d5e8928ec88687086418642ef843e076a15cc4351e95)) (q (ReplayFast.packedGroup 6 0x1a640d82b5056601a4734803717fe2c7c1c188110312370a034c03700760dfc1c3825a807b206c58f806900ca01ac45f88910c8e1f4c45c8441086a2c7c03488bf0bce000c43485f5006e00ec01e8f3d0fc61e9430a82870512059442a47ff8bc610723e9c7ff0fc61e9440d87db1de60d8458f8069117e179c00188690bea00dc01e86110fa610bc21147d3963e01a445f8647000621a42fa8f590fa6221414c833304320c4c294881502c622c23ffc069163e22fc40d864714ea20523e9c069000621a4143828910aa00dc01d886e8f9b3ffc26747c5912e22d231ec18902fa2ef2134c21904d117fe08384e519e115be2b78e6d056a333a034cb1f00d217fc3ff863c8bff01a443680691176190c2ff803b007a16342d987cd10f10d862d983608d1f0ad41598bfc8c7b21e44418099117517fe0018069163e219a2b7c2af16050d8601d803d0b19059637a841c80d301a42b7800306c2216c0b2885886c301a41b0456f8c7a47a2034c56f00061ffc2ff868f10ae0cf4034468f8ade1ffc2ff868f0bce17c43e2887510d619941b188488f8b15bc3ff85ff051217c401d803d0c8a1f4a2ffc68f0bce17c40018843108e212c422866506c6191440687c480d31a3c001806910ba212c4358647100901a6001806700ca01a403586450d2a1f843ed87271d8a17fc402885910ae200434c8862900b17c401d803d05121f4e7ac85b30b1917fe0018851108515be01b803b04420d1c12c43618d1e0d8443f88710c8a1f4a1b0c5e706c217fc19c868f100e17c4322856f100921ee322915290ef041c05645ff86c217fa437c34704b51a3e599868f1ee521467bb88468bff08642ff48498c8e46f23ffc0390076194c1a28ee68bfb3d2479e45d3994a33b42a68cf28b1f17c430940178082174a001c0170bfa228c00140178b1e005c2f5906d0bf9005e2fe8b2d0006005c4258a3310fe026443a40178b1e17f400b905d146621143ff905b0fc21c9c34c8846901b0cfc3ff4017806e00ec40680171091203600185fd006e00ec04c8017108d17f62c78b2d0006226c32285fd10a22c8c519832d11021a543ed8ec50d5221da2fec58f0bd621dc2fe8341101917f600186650b1e2cb444d8645231a17f4446458f963e22ec001858f0fde2d3a2c7cb1f11762ce4436858f052e21e22c7cb2d163e227445d8b3910da1dac2c78811065a1c9c320887b214d163e58f8b2d113a22ec4378883167221b401d803d203e18bc43c84cf0b66163a437c30b10dd2d3e53d888e96732ce40014b2d96662cb25a4c2f9052e0ada59cc879013241744414b2d80061a8c58f86bc80072cb40014b33807200dc01e8531093215cc2114b2f847237e2596c03b1dad247648e8f3a9657138c32e867c965318fc37d4a4b99422f7c0c18d5694670d1c59148bd8c72127a44fc6390939058632281608fab179c3ea4895994645fc6ac47d79bb244ac651400380061f5c594487d9736325c0bf8c80906b050c66448278cde43523ebc835104e225400187d690df21e400f88828faf209c3eb886f003e2c7c441486f963e21e23ebc4e50c821bec439801f10f9005e10e8a4a80071f5c001860706da089c00b8327070221bc14040038c0e0db4113806700ca01a403585a11466000a00bc2270d1a005c00a81730c0e146c2f2487b90f221b417c88ba90df019400a80b48faf21ec45e889f20ba21bc17c829700d2019c1848641007220543eb8ccd165a2cac01c80371732019c0328cc523de2cba595c32d06920d1c59588be965f063464a4b2d80721f5c6654b2b90aa17ac5554b2990f6227c45e801f11092c8e14690f8963f192c8f44b198096011c2f185dd05092c4e0378073237e1c22585cf332112076a584d0c10ca6480a583c137238d11f623e848d0c75247e559891e960b09148164b038566336a57fc2f91fed0bf617e853485ef05440d041d585ee19520d1c1a300a6014438b870d0f1207548f282f90b7907460e8812095f70f447c5427181aa09c236bc6cb0dae2be60bf922495ef08347c94af3841a3c82578c0e10881174e09a85d28dc71c5c37145a78922169a576c3370d252ba6359854495cf05640d04ae581b20682570c52d0d792b761f9844089e313b447184f084e309c48004adb808607b436544778c263d5c34a4471a40a1c220eec20103b9112615882b31c090bfe3b5875108e211dc30f8449073a19f43a482ff0d952b564498ac787e2110255ecabd13c91f5e3eb8814958b194c91e8fce958716d44f74abf818a04f40c48196957b15ac5894ab78bce3dba559c56b13c9225e2b588968f93196432088e311e21f22558c8e30cf91936229864c95572de43494a9f889a3b2a54cc569152f3ac463684251d512a562978a8188b6464a3dbc63f0f6d29b6337845b14d922be4578a7b8bfa457253cc6030cda1c5253ac33f0d2929be01d921094db012402684da94bb18cc7924a4b851a095251ec2e703a903ee02680fa947726641b1896e8f7b0a743de4a019d06304c0c78cde8c2f49042ee91848bf73ee450042698bf609a22ffc5ff0c2d28d619f918c94670e047c04a2f8312301a513c44d20ed28063338a008c43194c345845b0a7a19bc726430f8cd20c3a30dc7db0d2d185e31086170c36436230bcf510c2e1882512c66522d91cee19b85eb042a1cec3f281630d26) (ReplayFast.packedGroup 6 0x29ac8aa8b148f0f111c3c34b3195b22cc453b473390fa0634399471394762af4321871296cb19c426b46ab8d56457c51d436fa3c60e34240820b0b150b361a4836723423d0c11391730c961a341b78e5b1dfa1034166436f8692407c152863906ce46847a191730c960a340b28afb008e023420c8411005a3f741b78b4f09d10b3616685e496c30d248be4715864a0c9c5b086330bbe1c525b0cf871dd6000a5aec185030e2e4243ecbc110f9002e131800a8b9f111c2e791e6874b0e940164b53839e1dc23afc4350be60fe4213875f1e792d3e1f482db1e6124762f3891c8f5718fc3d542bf857e3c3a59cc68b0cda44ba599c8791e311bf60ab80e10df928967798ec505360d7c5124a158ca6490a1b7c60506dd22ae8328f7684930924427c1a70385125e3178639092d21360a08145028e3252218c47f0a69024e046809305010d5e223864106ad0bfe2728641109e21340838a15115629ec0ca81930fde1fcc17f86c70862153a2b6c0730ad92cbe9139079114d2cb66418d4f03122f0a591cdd519be05f46c34ac980462b2258fce11056639da586c18302fe3262576c0d500f11e7646a879d134d2b2601082a68403012c1008078958b3bbc35548df831e0634652423b99c23a1460a818f11bd08d67038ac5046a08ec5fd4ac5965e2fa246fcce11d0a382c56288de8b2f165c5eb8dcb031e32622cbc59703162bb2533cac9161a287c8aa8a66961f366c74a8187183d2c2619d8b07981e33640c48dd291bf0ad446f4b0380e201dc1494abd92ea0d8c4ae4a2f84c2257a45cc13f028e33ca3eed17d144113f67688f6b02c613f428685d711711e6e323833305751aa67008e67056633422cbca2f19a1154e2a987dd0d2d06c60d886a8894b19743cd876b2116165c25286788e471c8c35b899c8e471aec3914ab181e205ca3dac64115611c8e3da834922fa1adc4f9865f13e627342238abd0e461e046a689be8f6b1adc3da89e095f708847744aed993206345ce467d85f2197c33e4a758d6e27ca368cf7103b5045e368849a81eb487429180f5022d0bbe10e82ee900f201c8fe48518be610d453a45cf8b9e17349304787a0422bb2379c34510c507463c187871f3a2142005c1e90de61b8405580090016074257cc4bb234d1986319868b0cc12bb63f986aa862b0a6c0b18314958b305411d8e0a8b47051c8f5435789ca0d5a00cc5a3003129d62a791f50c2129b607191b12006110252ec68d0bca3c641169123005928ce0178033006a00c46598b93083232ba45fc5e7217a489a45dc08702e122e63138312916f04e4172886b24363c423b0c1e103c601dc01583c68723199c1da85f907f211343b084268007000c1c846218006188207dc00301f522d60018eae8623000c18847cf80061f3a458c003246122760019130898f000c26343c380060f0a44dc0031d4d10f6001843c912f000c70b427b800609ea183c003060d05de00181768eaf000c3ab437d80060df2448c0031d7d223e001902e8f2f000c3cb445d80061172446c0031df522160018fa49107000c7d0488180063b0243fc0031ecd21e60018f6288af000c22b487580063c52439c0031e2d00b6001802c80f3000c03c48718d1a1a2c0ba486f8d124912225c6310c6a18b4225486d80060fc47cf486b827204823e4c54b0f91210e0228842900f0bac403486981da2c1a433c1551611218e14e8ac490bf18e452e46618ca2198242ec68310bd216e3228fba90271914409422b812608aa42cc5eb15d9215e0a581a08ee318fc3b8430f86ba0c3a413c53d104d1fa61b587e88def02f437b45c586d6171242ac53d14d9214e10e903690a31a1486e484b8d0641c2086c5f30219212632490a68ceb1a0c33a46018d0618023b2c0350ec9171610e85c4908f000c1fa820b1f49211612683b69087033457d484180060ebc22c84571ec60294210481b8c9242e240ac6710e290a0e4208825105e2054141805f003a0ffc7c18117105210d440e8ceb020e1ff240ac8151046208404c8836902b0a0c02e801b238a0d2c38448118132208202ac4a900a90a0e2a28282901b34dc2128d3c850720940268047152d08ae001822b0505201e13081e90de50b5e32982d681d705f407548058976412a400c80111c6279426f89d2900327144e084e313911bf600186fc88fb055423e8b088daf00bc36b47d3805e032436646c3805e02f436147c5810e145c0b947b380e201bc2e1459b8c7e19145874361818a2be213bc76b0e56197c17c84cf05da16cc13b42d984ca098c718423f98b631441308c6282cb0a3484481fb0b360e8209dc5e904220a2411f406b800618dc7d08f8480d304ec09c8e7880cf27a44ca835f134d019632982a105b100f6113827c8077060c075403985ca477201bc5df04b1005631f8f588007000c32991e8800700dc01e86b910362c7c00188bb0c8e179c1b08038800700f435c803700060d84034400380ca01ac2208b1f0006019c01d85e70bd2219c45b88531dae10d400a889d0a0a238c70640699036190c01b803d0d722c7c01c88b70e7e1ecc3b584cf10f100e601d8f3b0fc61e9439f8ed70f8900de40d8b1f111e223432385e71e761f843b58361099e21ca00ac01500ca000c059881b007200dc01d80691856059412d8cd3070e0abc663416586e60e0466e8265197d))))) (q (q (q (ReplayFast.packedGroup 6 0x37f466382b51cd127e61fa8f88936f19442d0849f08a61c142c440c98ca23cc40dc849f14f2115a00bc017018f0324063444b808a112a490c1f503de32aa339c67318e204e464a48e18a823f2c90e48df83ca078411c40c981960322063c0c9019e031c5ee48bd806200cc0178b9291730094872473784ee1cda45bc205061122661f38f8e912f225c7378d3305ce38ba44bc8971a4a0b8c68d489785ca0bac710483585ca0bac711480785ca0bac6d447dd8c5e22f23ddc2af001d1b9e0cb87010dce00440458d068e5f0104397432185c6342200bc321002d0eae33785a1075517de09e85f687570b6c26d43218642376c6888c9f0756379a3a6c1ef03ea368a190c60f06411b0e10584bc86430c841e88dde815f1b0c36e80ae8e5f010c01f8c308e27012c0fe807885a30ddc1b582e905a11b5e2a68e628da3213441a40179926369c6df81ed002d19ce09f813d026a34322cbc04715d9032606480c5019a2fd2064cbd1019236da05ec597188e02f45e840179b6e36fc68583df002d17de0a1813718e5165e06280bf170d158e1fa850288ef179c31f84768a1701fc85044cd87860e62262c6890c060dd444b44bd8b8629e403c4197827a065a259ccef194e31dc65c8ce3019e201a225c03f1869103606080c717050eae1ea8016872f40441e28397093d0dbe130826518490d5e2658130869b03b445b4321994e005c68b431f8caa42c400842ff8d121a2c2a142cd97be061c6ab424f808600fc622423b847639040f78dfe847707c40fa8df6847308e411d81f703d2389211dc2391c2a07b4722423983d607e40fa8e1c846b069412741bd898a112a0aec26f024307f40ed400f83e20b943a6872d0e5e1bbc1c2800f0241053609a82e50072486c18140a786921c8c8b98b61059a14bc0ae89b70d561fb47b5814d014e0e2c1c38379064e0c8c0af82a502e6021c11a88d3210a06f211acb070b2e237c55e8ba9056230120dec90f2366234a0a6c3490d6e1aec8b9852f0a89029e5b086bb138a1c8c1a482cd014e1aac3f986c70fda3dac3f7876b0fe21c748b98b6102ba26dc29786bb037a0ec40a686330cae19c425e832306520d6c1bd815f0476106457d8239046a17dc84285b5159508ee3258fab1fb908e61a48afb046a42143ee892116122a8a11aca6716623b2447183ab0a9d05360de864b069a029c1a491730a5e2d7c0a687970c720a944418a5d047213540958075046908e61a68883069245cc2978b5f0c960a9452e80a716c21aec1f38505046b01cc11a8afb083202941e18f30846b3da40e1859d0b1505360de872306920b3432580a70d561fb47b5917316c205744db852f16be1aec346815f020a05cc0438afb1cb63bf420982350c720c7c0a687bb09aa499c1c6414d825605340a5838c846b0d2434683230c760dec22184b30a1a234c58388df183e2f8c2a68c1a837b05740538b610d760d240de8b67065208d403b80731d7908d60de872306920b3432580a70d561fb47b591730a5e2d7c5b0868d02be04140b9885f010e18ec57d84430386143411a8a1f1462281417f88d2837b0574053834922e614bc5af82cd0c961adc3468671037a3da457d8609227d06f66af840d16290576325834d014e0d248b9852f16be0b345b086bb0e461a342ef85e3045a088452e845d1cb63bf4152863b0826106432b86711ed201cc824850502360dbc1ad83790642040426384cd138a478c0f2815d040e06f445c82391d72158c75a42398be20eac56290c51836365475283e1018a011436b415d9ea61fb47b587ef0ed61fc4353871d0b1608d42d9815d047227e45119195144108e67648b311a9a28620aeca0b141a353450740a7869245cc5b08357239214bc35b86bb0a8613641a68b5f059a192c39186ab0fde1fcc3b586c7138a142c0538e5b0832057411c84810b1608ec2d98a3b157a196476484cf131d08e61c68191209215440e18235143905761a491730a5e2d7c325834d16c21aec26c83572392142c0538e5b0832104c2068723059a1adc4e28f7b0a861a341ad837b06f20c840ae85e50c123fb407292470b8208e41d58eb90ac715346f84239958a306c7488e5f047228721d5c60f1cc615346de41bd9c8639dc3078e7e814f3dec1a491730a5e3d845af864b0d6e1a34110907d037a0eac847837b06f2057457d8419014e02947ee8079005a16fc339810487570d248b9852f0c960a944418173010e2bec1c5815d111a0eac801837d0839142e1a4917316c20d5c8e4852f0d6e1aec2a18b5f059a192c39182f5070e0ddc8f182430a16423c57d82a5014a05ca285c1c30162162c11d85b30e250d5e1a491730a5e1adc35d854316be0b345b0864b0e4627141ab837723c61c547758f6886af1aac3f986c70fde1dac3a886d109b20d5c098812f00420a94039806d065208840e187090a1615b411a450b943a142c58788e086af158c44c89990cb218941ab8acc8ac713642b1898e913313642b1c8011a8238ec1738e7a869b1c8c2f8834922e614bc5b086bb0c961adc0318049009a017c1a68ecf0a0a158c5be8b7b156622625bdc06300be141441b804b008e01245bd882896fb15142694b7b91c6150c76e8d4118d638ec6798e951cf6366c05f82e7031621a23e4c4470f912d9e152885e938b2acc4e24b158c121792565ca231596) (q (ReplayFast.packedGroup 6 0x233446d88d50dce231a5fac63b020a0c6a5f4cbdb02e92f360448bcc97cb07d45764be38b4a1d825efc4db17bb0f9c1e34bdb8d1a41fa5ecc2e505c634725e8c26317d52f365c187088c6f18dc5024bc58ca2452a3a6c74d1b4207c46d9427584ea3c6a2fbc5f719c9163e7a98f550b1d28365e08bcd178a3aec732860f14192ee65dc8d92979b2f3406680cb1cbd2f366de80cf1bc9042e09e810a941b37945068d94978f33043078cf6962b2f1c58a8ca30302323258acbc703162c525e3ccd71ba205f46bf4bc5998633e43078cec9787050c09b8d269783367467a817d1bd90cae775902d06552ee66b8860f1b3d28c609e8cca90fb1a7435e476996ba2cc4307887d0ed10c1e1838359142e28c25d6d14d0c292ea601181ab1e010c9e775902d064d2e9e1fa8f30974722348d14b8d87ea2f52292c4550a492dee57e833115752cc65c68dee881b26f44dd87b7137102f620680bc85170a2c0bf817d17312b165628c8916f63552562cac516f605fc5d14ac59662327a157c2af15892e86151802c8637021c18d8170973f365c62184251b1d2e5e46c88cf1192007c465416191b6234c467816111992e4e0d581da97230ffc2a04b838496179231ec98712920cdc4bb42b58c7a351a157c2b519760abc6544b398bde17d44b6440d8196103212acc8f031e2f3210fc21f04a92bb6159814c88f3397423c80c118cd22560f58e2c8d87036c361447988f23972246c48d14090b66123901282cf059c44a423f85b208fc59c8e5693f30b04809490b9bc621f66758189183119ce7258f608ae70ba416b44799a7639d471a8c67001704e400540978802025a00bc87d0d72005a20ec9f91dad005e20e801704661c240128023242e11e42bc8aec88f31a243038088883b15cc3398653121611e42418b8314f23c1c150829f10f210725c1c90b0ad22bb22b9c57321c1242e5c1857315992386470890b181a05fc6bf490b8302242a5c6ccf7031230825aecb5d1b752e1e57d9252970708cc5638acd875e108a339c6b904662b1c00b8afb0ce60ebc211848508f23c1c8098ed68e3f2b345c18c8e8c7b1c7c31e817f172d2e0e0c48bcc96ff360c66d818318212df64a5828912bd2dee0be8189178d2b2e5658c2c96bb2fe40c48cc0874b21e41d28a0e9673099c70c4b15830a356243ec6b909b10ad656282b5056237ca382c63f0ea9002e173800a8ac71e746bf40178d72005a225c04108950e5614f82d6802f005c26c4167987232340bf8ba6802f005c2b4848302ce180c3824167802e059c208848509061a24040859082cf158c0b385a1162a005c2b4823309060de48278b0682cf005c2b18b1502ce403c23c84851e0e180c2418689051a0e540dfc1bf0b210e5687d8395035215e20b3c6b3162a005c2b481670ac51cce399887d16ba2ee463c4b15802e15a42b186030906121434483730b42164412385150a81001e58a828b0e3e07d40038d8b0eca362238fc63d18f90a2e5df818918fd001e0038c870eca3212003c63d03120a2c5e2871f07ae001a58ac17d02fe2e7c5d08b99162a2e5a285cb3916f62df40c1850b21dd2df66a48d511a962c546a94b7b9926327464a8b1519352ce65ec8bdb17a62f4458ac1f50ec92c3e7e083c495830cc419f8ac0960f2b1c20e4afb80ee446a566c17d02fe2eaa382c7051fbd158e00b8569159a01d42b14acd802e120c2428f30940b11f41618b14936f082c2cb490b831a2f2a470cdd117c2061c6ac489791ea24ec199890a8ed337bc6dd860f1bc50b6616c823e8d9f1b3c38f828b04c2099462246e78c8e1bea2fbc189182d0e5e50282ef912e25d2162c65109160b142c84017802e157421b854082cf403c88881670a05091612285e4802f1a2400b848d09163f7c6af859107ea170c33682c582aa3ca4162847c802f005c35c86510bee19cc807866d0c06140c1cb903f00e616c417782e904a519ce35c8aec8bef1ae41bc83af136d12ce46b85b511b111ce669817d1af510162398405194511ce86b818d03162e9a202c47317c1005e3448afb0d5a005c246815506a23fa200bc0170797094476b42239f6e088c30782699bc62c1c6c942239bde367c0be8cf6822f17dc33940c98d124832063cca717ca060c6ad401795f61abc356855d07020d1c3b48017201e1504092921d078a1bd420282230b0a032200bcafb0aba1acc35686af07060dfc1c08b7b0ed208cc56380c7068e0cb423387050796150447084550b8a1be432881b9022e3c242818133002e09a45878acd0dce12ca587c60f112e2c3c4cc42699f6e231446588d704d2232200bc239002e2eb47db8f351846201c132895e87970f9c1e54769868e1a245be87690ca20dd459c47698d1219443b44b7d8d121c140ba851b0df2091e12385e496f72bec2ae814f0ac7158c28183ed1fbd2cc60c18bdc962b05547f44b0f8b6a265a51bc5a10c0e28da584c48b1fbd2c1e0be8cea95f71ae41b985a115db1c147ea4acd987233da565c18917192a8e5518222958b37d471f82b319792af63078e96954712dc2d04a67950610d45424a31854a00b2511cd231cce0bac70f4a21948210d45234a1f929a0ccc4ac4a1d8b42170a50cc13d1f19283e0168457073128360cb8f2f011528165068a0519a60acc7014a0d940a0ac41578cb09417179c8c09058940b) (ReplayFast.packedGroup 6 0x8c0108ab90231187e6dd8d7102fe2fe230ecdc72216332a305cccb1b8e062460146059fd606040c68bbc8bf72fc46b5817f1b6517e62da87588bab190c50845d1964e0be456945b78cc610b2236c21107f21a0c2db861f0c461ea423645b787f21a0c78185d10f0618743fa44af8c0a0a02255c76722d510ce47f8b36885b19643328ad0884f0cc419a8a08882b3b5c0b581b91081086e2ea81cf0bf504361da85f90cce15ec22683f9144e1e0c3c087630d4e1db42168427021a1b6c25584af0c1610cc2db841510ba2ffc370821b015512261af86650911076630281d90b61122614d8339144a122230dc63f1e791226244861a92630cfc19c8a8a84ef0a5c13b45c982c614342e4850e8eb346543ac8912894b19ec16f84a4911f16d426745d7a056223c8ad450d8d261f6c7bf81630a1e14342eb862712611cde3ac861088132acc550430f95fa2aec53e8adf08120c3c7d6835d0e6e10aa542ca85151d0c3e57e8a7d16760c3c56f4ab9875e194472d4aad814e1af2553c649020e2d143df4a2782c6289a54ec3551d852a165428a47061e2ae2350c5b508ed13fe33f8645088a415427f403d8c0e00f2145c28b153917de2fb8ddc869f0d3c35047e79f3a1f9c8ac4aa5965a2c345eb817d173914862978520953b32545e981831a950dbe1b781890909002e060800a84cf09941338e1a8adf15bc7434a719af233440c18c068adf15bc6c14a6b9c7e183c734456f9cda39546988e090ade0d32532cbfd198a060c6b943e987d243c41004a1f9b8e328c1598da4940f00c40178b9a8d1f2e6c3478be689cb281c27284df1559281e54e84e315491b9e32881048c7b1b9c4b7432f865e18f213fd1a504fd24ee13081e90e4121ae172886a865f287c197833d1359239649d8a0711c92966346828d209e49748434a3982c635fa503c93b067e0d045034897912e2dec44b8339067e2a3a47ac56d0719239647a833d11c924ee51c893b06762aea50ec647053224c2506c0dd141902fe05f8db918963714689800b1b5927f64fe8c68941b40b42054869819a21a24fecc670a9a313249fc075127d250e8b986bc9183231446088dc927f01b4220491f86622baa48cc3f3223109fe427827e922b30045da82e717d902fe48a80cb017e316248acdb90182312a486cd4505d638f2484c9c1127e274a483c90709ca137c538490794d6138c53249058bca022448448fb868227f2477ce9d1d3215346ea430191de0c0452c46878d0e27c23e0c5f10f8101a65e180691a2922ce7498dd10a9a3a3a450cded1d62153475b484981e249a23c6c9f3135e267400f89cc854f0a9c4a146e792ca257c00f89608d0f22cc4d645c19e6a193c13385c08c9f2b2c62645c197de32dc0c48dae8a17123486044878132265220ec41d090b12141308265170912165e88b8a883b0dbc0c1840d881a09841328c3a881b30fc1318d6286df0dbc65a826318510a9e153892688132b7c17c8aba854f243400f8904843f0a9c3c6821e880317ac10a89308687190c3208aa686330c6431d430d86860c3410a894687a33db4770869485b3008c450423d852e21220eac5e7047a4562003c381000d056e2f885ef13dd001e1c1800681cb0f440ea4007881a056c003869f0d7a0dcc072848508a61074337864f0b4103961fa8487249601cc50e4007881a056c34f86bd06e6185c0038535090a114c76b868710dd001e0ad869f0d7a0dcc206868906fe0fd48e984dd11f6119c242845309ee120c437841d1dae170430185a113f2070416c84bd097612dc1188409080202ec07281170a1602e412e80070dcd23ee0ad869f0d7a0dcc30b853490fb246448a8907013223ea3c7c38f079e0eea3c6ca15240d1a1e103825113f1193e5ed8cfa881b056c34f86bd06e62a8c19684dd081a3f544e284350a9e1e3c3c6876b0d8a45644f889cb13da12cc32d8ec88967193c4f8415b82b60dcc77c86bd10fa0d4c1a481610d162a0425c8f23020a3fba0b0c45b1dc5056e34386890cde056c22986511829056e343866f0d1212cc1fa8383181e121c449886700e6056c0a785c30c060dcc35b85a10962058448f86530b0627145068e991cea397469d8ceb17ca383a506c435136226ec4de89b512f22bfc4c6491f97d2059c0448bcd1e0a103c2c8468789660e0c60786bd10fa1a1c1a9834906fe05d448f8453141a122c5028671174d28362a2849f178216142a288d5119a231c21a8b1f19d5247e0ba84dd218215145e0891f11b2237445788cc89670e0c60784dd0966114c50686890cde0dcc35b8aa316121234344865117e92c2660288d8941b12cc1c18c0f0d7a0d240ba84670a8a2c24506476991b223744658099119112ce6078c110d1219bc433889307060dcc55184b30ed2088c0ba8347016112ce46a88cd096610d47594c1187061af41a98349218205d411188d911a6231c46788dd1196190414c84470be219648f34c0f981e2b54229841d0ce2304420e867108a61af443e8687182b28145e24c118d120b161628bc4981f3f5456a4c0591b61edc46b46378c5e18da368c13d0da12ffe34191c2922717a44894bfb8bce1cfa0f3c1e721cd09d60478274826b04d48a1431b81fa0c6a274c15115c90ff61fe84e88c43215431044c7804e131a555c64715552276345889c97eb1da45fa82228dcf))) (q (q (ReplayFast.packedGroup 6 0x5060ba827e81231a240a090b3246e08a4048827c828309443c98af10cde1a240a08249050909fe29a8aed1411092653c879315e241240ba85c5095e07ec114822504fe109c22e8b6507d20f0c002830114c2183c12443018df2472a142c17505de0c0414282e90b4a096c26b842708a60f2e29a8a088603418c174825b0492109c3d3860f14c10bbe8e581510ca23fa20a0c66f20921e4c2e18af1094605d47fa88df03c21cbc1258a2314220c040d080bb0796050450387a715362984582846705dd0f2e26481131ff2135a180c72f0f262bc40ba813302a2050450387a71536298423380cf05df10741ee8a490d21094612890df04aa036482482ef148a076a177d0df04aa13a433782858b62130c51f8535047e18f212cca45161509562e28281045248d2128d0490f26170c86f84e915e23fd446f8fd50281092e44b891f060210d4177414182ea14d45768140830f061c532424984aa15ba034c069043f1adc2a2420d938a23bc124826880d305d4106853500d22c34470816715a20cb41bf91ab200e2c7c172898f131625d44cd89930c921ea2034c20d0a6a01a41b9837f07020d6412582510d7a1a2435790df043e2e0c003840f02ea437c11dcb2314623edc11d840b04d20924265876515962712124c929157615344e2421fa356046408d90c1004e01cc49f8b0b0d8501a6106853502ea2c548d591bb0236430435e86b3127e01a41c6420d82ea114c106821f06fe23843998ff3171e03cc43786bc843f08342298175043e0de41c088e10e66124424986bd0d1219bc3578fe910de3ca4039806d127e1ffc124829304b22b247cb4259a35a0a12124c4910ffe124c7948258843f08342298175043e23840b386bd0d1219bc2468acd127e1dfa10fc3cb000e114c124820d07960d6435e866f0d12114c26b8a3f08a6124c10f43cb95d20e32106c3cb06fe05d435e86890cde1abc1068b151fe619447944249a35628fa106cfd5041a44fc1248ed687970f2c2b146c382ea11e43ce87d687970f2c1ac45638ac613dc27a85450d660e343618fd48ac705d42a286890cde1abc359838d0ac646ac5058b148ac7036c22984d71e16282c034c17500d222cc2b14069884e225c48f8231049a23bc21a8e751c1e378c69d80690f75291e110902c94472cec5118d2b05ce389a51fc3af223d1c7e21a891e8c6b291c52540c78e3e031a264c62d0c6a18c42299134843f13247868f29043d22560fc889488cb119451f4187968e061c0c78c7e968f2e640c28bbe84ab09540c2818717552cee51182e505c634620eec5a503b92cb62028f0f0719127e229849e943f046c08c806d24b111e623c8b2d143d20d641a8bd91a4d2cde1bf8389080928c659b814314612cde6e3813f19452cb673089fd0a9a34fc71c800b1cf107fe0ff8b0a8faf1f5c6bb4b1f9a2a2edc0bf8d04961b0dec1b988e088cb114c2324b099b8a35d40be8cc894d309845344b05828e04fc66a4b018182033c62f414d829a391a519cd6f02fe2fda0cac1951d29284e5198b47010124c634691e0829b34841578cbd029a38fa48fc931123e284a430cba307191b3e4308bce849f093c367414199ae39447418c611d263a5c6bf8031028200fc060826523be0f848294afd847e1d62576cbb9030a2f1c6754aeb8706250a504cc0d141235fa3ebcd05188235c40058d668ecb31346ee8dd90fae03043b24adf927e3c4a568cd871baa05fc6094acb8a9a2b06678817d1b312aee6788e791c262bb469f4a1f989a36bc68a8dc7001636ea494cd15143e371c651814d1ba908161bf820516be24a40e14a8997aa162a1f4c3e90b4a1eca523ca47174a05fc6454a47831205f45e4486190c22e540bf8c7a90c306240be8bba909b291c6a4447390c211ca3facdb90cee36fa368c6d1109a2aea370ca891b9d109e21386e10fe929ae6e78a6b1af92aee6e2813f02863282432c8651b9d2aa6020803f18652a866e58d7902fa334254dcd7d1816060c66a4a8f87ba0f5c744447388e63732544d23f1af929fe48a817f1b0a35941758d0286430c846864a7d94ca29c45308a6705ca31d467f8183176129de06b8f0a861324fc887830894d705fc605493b8e4224ec534c265189d29866bd8cd303063022524c435149906a60d48e5a8d1f1a3c11b8cac948f06146494a45834a2ea2432ccd50312302a430c8610302062c64448619aaa061464f456b93ca15ac534419390c229fc5308865032629da521ca47148a2904524877d148528fe8d591b509a92896613817d1879119608d811921821192509c931153528465358e6c8937115424d4a0f9d2a12a4697491d8926247212cd20704b1282e06d8b05227d28260c18cd6923b05447f447a7997a2fcc0c18d6c8f171e2c2c944fd89fa1fb2342c2150d0a1e9a47fc4350e05216e75184a91a75154e6788de903123072231d1c90232118c77141d58b6a24720cace910a9a374a0c9c33f0c8e17cc2f384350df6216c0ea8a0b0aa60f840fb81950326425a47dc15f2365026e04d8a0e90bb0a240ea42b98be60ae22eac44d10950c0619f833106022b0458085d513512106271867d8c8619f23f3c7e708551fd619c88fa8f53179c28647819552007c544475986020cfc19c8a3e884f1b842138a908dc30cec198833f14251b6e6308d2d1cd639440058e288ccf) (ReplayFast.packedGroup 6 0x2ba05ec77b0a8102be01f855307ba02bc5f0854d12d502765ae8005062e3cd435e831d077a193c1408265059a027424c856b0aa6241c2518a43032617fc4b2409d800a101c4984081800a0d2428d86bd0d5e24c2034cdc105ce36aa011cfb7091a0832002c069004602fc76f8069000a020401180bf013a0a1418080bd031a1af429e836e813b02fc002808100d203d41e5809d0d7903d600280690102008c14280bf017a46ac0c680f51002209c26b40f5850a238428a868b22f6124424986bd0d5e06fa05fc02319f645cc034868b010203c435e86af24d102f60aa91b507fe03d205cc52f08c50206002838b00d21a2c0028023017202f40408b150d5e282a05ec0690046135c05cc00500d2008c0408517076e250c04ec53d0d5e0402040c7330a2e1012011c381000b01a40118081048a00147878f9123750016040802300d21a2c0028243017240b47c8837f162a3b7c213913f0bda1abc128878d0d0e17ac27d809d111102e60118005010201a40c5853d170e437c2e2837f06ee1adc58a8181082e11cc7c880bd154202e43708265120e15aa05ec71f112d02e65128c48816f18bc2c440058102008c17a80690d16057c28d851705b222ec1bf8377096214f435b86ad0d5e437c1218b87061202c420d85c503fe40442d8925f041e2bf40028e8311662a1453489e5061e295c2f38a1c813708cc23d88928103008c034868b07120dfc0408f0f02a623845c7809b0d5a3fa204dc02301023c3c1c4837f11c246ec570806881030dfc1c48b3719f61cca011c069081614f405e809b20921e4c8888af1016e13a406c90df10ae0e0c1bd86b70d5a1abc12a8081246a109c01280231f220f140e1919f0b860462040c0d910ae437c274879315e214f488890490d1609640928515017208e42d6824b01021be408b40b981b2412486f82590462068409984e90f262bc4888808120f619442c08a130172225c48f8435072d02e63978a23017202fc5478a67055e103c580893a824b437c12c868b024a0f141ff80810b6248742e1824b0233237c08bc56f017e183c0a640bf90023a3205cc6a91d02139420440b780d2102c04d80bd0a7a1a2c05b85150a260e0c1bd86b70d5a1abc08b8427017e1e4c57891112092061c5388a9b0f4e298458283dd019e132485a8a7d0232097409591a5017104ae0c381f5140e32b434782b30e42010463a4119819e061c0fa8a07209242cc23e8aa904ca1c840a0868e822f02fc12d90870f262bc482490b505d202e42d6824b0992298205fc91d239502e62e18583161e16c205bc0690816026c05e868b07060dec35b86ad0d5e02dc21382ef141102de345904f04b604ac8438a09216640cc3ac82e90839026e034840b0d16026c28a80b70172045c1c640b98d66102a05bc0690136145405e840b0a7a1a2c35b86af0d660e341ac80b9210e46d48d58359016e3e4408d8119100201cc0138b0b0c7a11e405f840d02fe121205cc069081602f405c43658e820d9205cc53d017218d41b7cf91100102e629e8016816f02e431580b6813702f4034840b0a7a1adc35686af0d660e341ac809b02ce0ffc095424f85d20f0a095c68b243a148c3169134817b01a4205853d21da146c28b82d9017a41243c9819b078a093c578837b0d6e1abc1b7825503b615e42e1823f0eb204ac728436f8f262bc420f424f870602f620580bd0d660e3205ec0690a36102c34580bd022f1adc3578b8306b102f605e80690a2e146c20f40bd85b201a428b851b081614f4345910f127e3c4c84a80bd0d6e0d6205ecb5d0c1607d408b83bd017a08c42e2842107d6404422585f706e61abc79a8247117a2c2c2bc85c316620f54390836f049d102e03484b10816135e76f86bc89931e9c3078b7e89872d942a344b98f262bc2258c0690a2e2bac0c544af867e0ce44bb447d984e2e240c18c3c88170e0c0c5c0690a8e116c205868b0316146c28b86bd08fa10141b983550d3a12bc20f8ad5221e24fc1de84b11de212e2258d1a503f612c225ccecd0b162d94338859d241912c6345814113f20f0430444af880a001c326447d80d2062c28b8547117603f401386bd12860d5434e80b1078201bc7b4447b897211ea0c5c0690a8e1af476f869f02c1060623e884d0302062c63e448d8e9a07d449081ef02fa357223ecdb5197a05f46b64479900228cc05f440f83ea07bc6fd440b881601a435e852f238a118c56f8f90881701a417f86bd07970c041aa8ede878708fc23c896a86033e4450f42ff81e222ea124c24913550b360038016850b037c17b427f94fe37120c6ca6b059a06340c08bc884a325344ad894b0132255a124c16313b9091606c8fae835b1cf451f406980d215020a0c84f0bc904ae55e8e8e82030bfc5c8824481e7183c562409b85fe2e445c1409188ae00b48c7862f020101a60ba8069070641241c5837b0712024425884b9096e12ec573815900ba0364070889301a6151435b86af01e62a8c2d8865110de06b455c85c504b6413c8c38585013503ce34484dd01e605d47fa81e104961e9c5308a23083a18343078a4f10a22932079c11301e611f2048c06907120dec1c583830a8a1a2433786b70d5e0944048885701a60504104814b235641240ba812b004e451c5858651084e0f2a0a0d1ab02961e4c57890490b8605040958651228d)) (q (ReplayFast.packedGroup 6 0x8c00183530bc2177c0068089205a01bc50685e308360204038807300ba0dfc356808f053e0a84188408f8bbe178450682690bc6106c816805d0112194c31d82d70726069c048845d138a20045658de880e701744498129013501c62ef85e10112178c1a2837106d62414079406f80460034816806f0bbe17845068085015202242f18003068a194c67d82d902e20c6c0ba8519083608bc07b810501361ab42ef837303f63fd42d484c2801b0e0400183450192046c08b806b0bc21d1416182c706a6008c32982a90d5a281431d8005200e187c0fa80bf001a023c13a8071017a0c0c3988b1f15a201041a689951332207c36684eb1b3100362f087450236000c329863b000a187c00681fb017a2df2006c5e10006194c31d80050236178c2ef804b0356003444e822908ba1502006c1ab0bc2000c329863b1e522e4c1cd807700e615e421f800d0789046e2ef85e1109103261c08003068a008c03580c919f6045c55286a305520ad41bf828b023609d4367826105c60b3436891db06ca1cb208dc003068a0d4c03580c919f61ab42f086530236451c0de8131142a188476b85348237000c1a2802306a601ac0648cfb022e0dfc14586ad056a1784329811b044a08a40fd804b059a18d40928457093a18ec094c3a9060d046e5528b7d018e06ac05e41178d6601aa079c395045d03262ef80030ca6059c35680c8817f050c05f4071817602d2035c00306a61af2011c35100050016289843080070014053802300d6000c00280710d79028e19d898680471af40118003000a1a341a380a3143e11fc24986af0d5a0c6489f40a380d6001435e8369142e000c01183470d1a437c1c1837f07021abc7a6841908222f3403781c30b1a00141a38369142e01bc0e1806d0006105c3d985791dae226409289c51612046c6f08d9102fa33a2011c02300d6000c00280f300e30da4193807100ba01b405180d904862182079c06b0101008e0358003000a1a3486f83470d7a0da450b838306fe1abc3568381141a3d3401191ab01e601bc03681db025e08243d9822281e70014001806b0d7a0e0c1bf86af0d5a0e0401191ab06d20d1c34690df0e1240b4195802124be18bc8f681310fba06a411d40238d1a437c1b48f4d068e283450b802300de076c07940238d1a0da41a38a0d205a0cac92f862f0352008c50f8637092d008e3ee82cd004502062a281610a8d01ae00280a7000a000c0358109068e03645238ae500be021c35e8369206a03f444186af1e3901ae03580a7000901ae00180050d1a437c35e83690d5e01ac1db80b10f5e3d34037806d04863bc41c6831d227e0204079c2cd078502060ed8027012a24c2035c347206a03f404a8f188007020400281171dd601ac3c9904901e63e1c55683250c5e285c0e1800281e70e0c035c081000a045c775868d00d63e1c39983250c5e18cc1528fe91fe623d2035c081000a045c34683490d7a1ab41c086af00d603cc80e8f4d0c5e3fa40368fcb2429046e21a898d12f20be44dd40f38102001408b8eeb065a0d2403586bd06fe1ab4346850b0702285c07985fb000a0d2435e837f00d646ac0408117142e1a343568eeb065a0e04285810301e6401c08d807303b61c945be85e704fe049423f84930c760a54555894905122572079d1ab01e6046c03981db017a257c4cc899b16fa17d423b85b30cee28cc3fa40bd817a0b941718baf19fa05fc68440bd817a0b9c5f58dab02fe358a092c8010a7a14d208dc11b09263fa2079c61f15a22c7c1728b7c80d700141a486bd0d5e0dfc1c08081022e285c14582b5154a031c113901d1f9201aa063c0c70d9e0b8c51740c783c640340ed8579018e01bc78580f2823318147f04117800a0da455640038b16170c53c8002820326642718990817f04e40a38d12817b343c5d9817f1a0102be057865f0cca27ca057c9990cb2267204ac0950a3605ca040c0bd0a2e087c0028081017a145c08b80bf020241243c986d31d9e492c05780df110a068408c856d033e151208cd08f0c7228fa080c119233102be05e85171012001404086bd0d5e04040574117817a145c10f8116823342bc1528ff0822f02fc0408005017a1af43578517022e3b3c08c806b1fe1046635e86af2496145c4048ecf000a150408c83230c5e03f44418a5c823308840948b03091e46bc3ff4117817a145c10f80bd000a145c05f8081071a081476b924a817f02f428b800506d2151205ec081017a0e2c00280a703364124002837b23421b4c35e86af0202070c1c4819f1402045c47281db017d045e7358e5119ae30346308e05089208dc13289f6817f12e405f4101a09e3c6205fc23f017e288421a833f14c503d619f8341129102fe675818f183102f600280a7000a020420291c9017a46847898073017e070c76b40bf800a020420291c90d7a1abc8d586ad017a2cb48d08f1300e601d48cd80f114b2423c0ed8639092e02fc8818939000a150428d8f18817f2f541d484c4817b0204359894281030e0c040409d8d5a1af2040c09d010203c40b9800506921a3435e86af06e902760408809000a0d241a3809d015f2ae4925409d810200141a4868d0d7a0e041bf86ad0d5e2d7404e890b015e42bc082860f1662160421140af92162d7430581f5000a0c5c79a86bd063a193c1408265059a1b4405e856b086a) (ReplayFast.packedGroup 6 0xf44f289c50bce18fc19c850d13b214f421b403d91aa09a44f3803d134e0ce4033896b0fce2652033c8d504d2279c01e89a70672019c4a9827513d217c4567899484eb09a44f3903f06d616844f289950cde278c08b89ce80cf0fec46a826913ce00f44d383391302191c13a836b00cd09d64c0826913ce191c46a803d134e0ce44ca80670fd216844f281c505ba278a01ec03d068e09d4047896a84eb09a44f3827f13d200f44ca88d51eee1fb4362905b04e909fe01e8995068e09a44f383691f0216844b589e516a6278a01ec26913ce23544a9834104fe27a41b485a113ca278c2f786a10ee20a1c14481c5007a25aa13fcf7304d327145b089e50d6e09a44f4427586962602134c487134d019e4ca806705aa27a2127c0ef049e04b2132c2c9234909661738137219509560d286e4849f130425a875c84970fcc100424581ee4102064c5170191069e0d38e7a8477203461b42398a9a39ea117c5f50b6a1cdc8ca422986be199435842259332073c4b742239052204c416421f93d6007c4e3420f931a08360398996841301247e142058696029a0ffc3f90bd61a143ed885883b70ce436441d58bde1a820b2c1c5050e00f2047c367011e437c0b241c986723bfc10a873b06261e1448d41c38f0a1b1c3b788030aa2153c4348f64837f0b1436a41bd8532191c1998b79014106ae37186f683530ce451c41a7895239ca0cfc5550125064e0818124831f007c4ba418d8bea2172049c6bb0125062e0b189a082cf283c745414d935a27c44e5801f133504be22984d0812f058c4d640938a52025c09789350d7214a449b8531012624ca097c6b9012e14c40978945124a250432c88ed122d04be04b8531029a04bc0b3814c825f04bc81341678c8a3cf43ed8f7f0f31053649385e71ede243a04bc6b9012d046e3b585e70c8a17bc82287710f6e19ec2da908b03d2010c273861105be059a04bc5290236277c08d80970a6204ae0a687ed1ed604aa0a6d15f13e104ae2ca89ca8237025c2948531029a166c2fe811b025629ec479418793ba24b44e1411b8b363cf43f089dd13861c9c84d899302361a6482e897e829b14c40a680968303267c4dd89b1003e26320b3c0cf0b4505360a687ed0d8a128430d89c8829b179c8af81419ede26ea04bc09713e902761c783ba812f14a44f08531029a025c0a08f3d0fb63dfc04e878d0ce2194c14e834522b61e5c221815f0a220fe44df4161867214320a6c5570a523f142988181029a05845888b1d166a1114270866322be2e040b387ee82c327c44e585b713aa111c27086410f8223c42558dea829b05342cd8160830327d40a089f313ae273479e87e10ea21dac43b86250ca626220b3c7510ed60aac31286531569058679e87db1d8a457c9138b1a829b16dc81389c1153e27220a0c63f0c8a2c5a097c6590cca240a095cad909122bd2094c9a301322642051c0f501462562092c34511d5046e4c9836312d1046622885aa822f18fc79e87e10ed619fc2f785b5094a1dc205fc65b017d03ce317863308ca3e62071c2890231032607890ae818f07242cc40bf8bde3d6a04ec78d133a27bc04e905d039e25ca05ec9a10132263a054cfd110f9024e4518092812f26244e6899d13ea025c19f8107052e179c555409d93e627d43b889ee81372b0c4f94097931227cc17c899c81273cf4322863f124502464d5835f1331023e1a38a58811b14bc8e240898c7e0d0a042c37305a1020607183f102ed01c6073812c80df132c097406b81ee22ea011c01d00be0452007c17521d63c9a002c3830009003628c9098800b0014001835300e10016001806b05860d4c00680030ca60012006c38106e601bc001806b059e0b0c163800d068a0d4c01186530d7a1abc3568a050c76003c0428a0d05020224849808081130a042a084550103271431e8e6111de09944fe400f80061d14154800e80e718fc0ea40718d121af2007c61f200e2b4458f8139069a35645e58d61046e003a037c06b00060d14161865302ea21c428c807280d701c4037806b0d120034357913e80e30e04035868900de008c042800d0006194c0388fb706e60dfc357861d24be28340fa82690102127c51889c5059a08ec56582c11e1a1d92040c373001a008c037808500d6000c34480710d5e0a04506837f17221504291921d0c7206f426c824f05ad01c6035868900de000c1a2865311761ab4082406f80060d4c03780810a6a01c4229854080e3000c1a9834500de0dcc1bf8023001a1af41c086af0d5a01c402386890ca618ec14f82a110f21792040c00306a6003403786bd0d5e1a2428a85e480e333ec15a828b0d12194c14080710a6a025c0408049037a451c1ab863b053e0e92040c28b154a031c5be829f0ae602f2038c68919f62a9432985130c760a7c063406f80060d141a9865302ce05d443883731e6a0e045ae86bd0d5e1ab40828171011a024c32782650c7a0b3424d4005800a027431d400d8bbe1784001834506a6008c329800d141a40b4036806f05860bfc038800500e718ec356806a80e3178c2f0841b01021ab4234920280df000c1a9800d0046177c2f0806f00d640b402e808900e60dfc356807080e71064001865305821642038c5e10ca60b5c31d81a70a26115c29a406f80de008c006902d00da17840018653010201c4356873480e3)))) (q (q (ReplayFast.packedGroup 6 0x16d4488404f8d6e236c14988c30bd619fc3fc87fb119a0ad446b818d009e234c8b283f90d2e186422784510fc61f6c0ff91271efe085c10981690a1d013e29e88d1119a1ae401e86b711b6013c46c418d919a1ae401e86b711b60a4c46186b50c0e231421a818c856b233435b88db0526230c2f586030b420ad4467908d10261f84469853d11a2408c46c42b5919a1ae401e86b711b60a4c46185eb11b218fc7f187e30f4a458439f4293852640e415a88c6856f16cc37c42b58d6e236c32386b911b2232482c865f052e0be43f087270ed60adc26787b5035e16cc37c88ce85271adc46d88cb11b2179c31f86930fc21f6c3958ef3037a231421588c8837b1ae401e88d90d6e236c3f481c5119206f41fd88c6837b007c32f829b0bce0be415a81bd05e2138c18f428389b22282003c007058d067e003819e847f001c20a423b800e1bca049c0070125020600380808473001c37e422b800e175a111c0071665086e0038af68413001c11541fb800e21b20e5c007108d06860038af2830b001c45a4179800e1f3a0bbc007116105ce003889a82e3001c21e4115800e05da086c0070ead038e003837c811b001c4484079800e218a034c0071f25019e003845c80c7001c4464061800e221202fc00711010176003887e80ab001c43c404d800e115a016c0070059012e0038078809304140074047808e201c03440478642343a011c6d71cbd007611c8e7680373a7c2a68e9a800f001c415882500361aec003805f00c600f428180488037011c02680e30096001c02f805d00c2018c02a803d003620ac4128839107a3f4454b8ab70fda20b436285271e7a1914414401b800e20944158a790ffa015401e804b01c6013400e801b008e20e441985e7076a2a5c29885290046088c0b98c2f030a363202ac007011a072a024c04b01c601340238049086a015411d404b80ce1adc033804b000e038c141852f0a85019e41c810d00ce1ff4003804b1056017c02e806100c620f42a188bf0a2e0ce419f834105ba208a086c007009600f4046c83914f20b3c41b4067800e012c01e882b01c60a0c00b82ef086a2092025c04b00be017403080631d9e14e441e80671072001c41592270fda1b1430d883680cf012c7678517003a006c0b880e305fe0232025c0070ffa017c02e806100c6012c3fb882b107a29e429c8833105a2094086882305a2086a025c825000e20ac351804d0096152441b915f0fe21fbc353876b115a20cc7c888290fbe1ee42d986310b5d001e02f805d009a007400d804900c2018c0038179107a20940d084d30a6e04540b9882d00ce20a46a687850fe6457c41b41a1904a001c071804d008e068476785371531068600387fd09e6008c2ae85690aee2f020bcc00701c6017c02e806100c629e429d84bd106620dc41285b50599001e07187fd00be0174026801d0036011c0308063000e29e442a84bd034205e441b8833105a208c2da8163173e20920d0c05f00ba01840318007097a215453c81a109460b44071804b003a006c0238049007a20dc4198173103220842da81cf1c6e36c468f8c551ad210d47ba400780be0174026804b00c2018c35e8837107a20444118821000e0d6c1b3909b10321fc435387a5232a20cc21d85b31226081440b4007800e1af441b805f00c20174031883d1022208c41087fd009a00740fd88330b6a22ac40c8e4f1fe2000c42f41fb902a177c79380a6800f1ff400280070411068602f805d0341038e18086bb01c5045641c85e700be017403080630a7614dc41e882d1ede2092071c301022a038c40c8a5f03f5045641c805f00c201740318115107a20b455b882481c7045418080e30096011c2948a5f047e0a1c02f806100ba018c41e882b0cc620e42f3842f05ad07ee02f806100ba018c08a883d1056198c41c85e701c610bc025804703f60a1c16b41158d720c02071c05d00c6110435d805f00c20174031801d01c6006c0b88369107a2084767835b107221ec41485611fad038e1bd805f003a038c089830681c7017c00e829306a20c0c08a80e30a662a72071c0e31046017c00e87fd05260d44181811510720ce41bb837905c612442cf4293860e0dcc02f801d0ffa045402e801b0e12038c47087fd1046205c8be852b107220b40e4c1630391038e3fe805f00ba007400d806106ce20641838113217e0d1438488170526038a183c37306071ff4399841716290c0602e806308810bfe02f805d00c2018c238864b069d0bbe026804910b63ab2171c04b008e012436d42dd902e42fc40e421b904220cc41588251032086c41642d78be22eb216acd451d5212a475b42d186da2c6490a42cf8c7e3cf43f286c7059e22940398886859f138c47f87b71115015602a8ea4859b01340238eab18de109475a42798be609e2163c0fd174205c2162c2891cc50b0e407869485830ce44079150856b453c7ff867c855f23dc480884112550a867508e3d04c23992145c6492209067e2ac819e84ff181c1b5885284eb0f9488c426983ea07e430940678d761adc2a2852d22f2147c29e917b0692147c8bd80050ed100f64ca803d11aa27944e2800300ce27a404c915f134e1fc4346829d20ba1a9c4b5919513c646442a3406791aa00f400189c513ca26544178067134e0da481c905d0bae254c4b5866d0bf2278a033c5db11aa) (q (ReplayFast.packedGroup 6 0xd40098b4b008215fc2be802101ce03c435f8043169901963a3804580262d2c020857f0afa03b435f8043810601fc01dcb4321be2d02010c03502a21d0c0898b750aca004c5a5804100ae0bdc14280bb16b6016c0fa81ef16c60b245aa401396ea00840a5801316d615ec0378745216a20145b68b4509462dc41e9809d23e604f2010cb5101f200843a28b4500262dac02b83d908d604f43a487430ee61bb4276808b09463dec5a640218e8a2d140098b6b0af600ec5b7806100422dc41ec846b027a2dd43a387430ea61bb4045810b169a039c7bd8357094602745b640218e8a2d1401d8b6f00c2152c0098b6b00ae053c1f88f3f209612fc0738b6d01a244ea009c02116de01140098b510077153407c4013808a152c0218b4d0e8a2d140098b5b0296410405a8b7700ca01c45b1870b0b0a1ba45aa803b15ca2d0205ac01316b600843078b6e808b1d140108b6f00262d6c05a814b2082011438580710c1e2dda038cb4500ca2d8c0fa8070808b02d4820814b00862d343a28b450dd201145bb806516c616145aa803b0259019650d858500c901163bb80b5216a128c3a28b450062004c5ad802116de033c02b81f707be01145b884f101d715c45b940b5816a00fa021c745168a00c40098b5b00422dbc0678057048a3ff48868f7b16a22d8c5b884a30a9a07d41ee80eb0ef21ddc386878910863e2c0a2813f16da010c5aa8b7704aa2d62010c02101f32dc405ac80516e900860108b510e8a2d14030804e816701840cb402187d6004c5ad80570afe15f40a5827b048a03840f28b4d216a41043a2802101ce03e45a2803101662d8c10d887516ee2d641f08043016a2d0c06080830fd502ce5a2802103ca15ec0998b77040e092c5aa8b590566142412e826301662d0a099cb450042128c59e857d0af60f8409f879f0f421d4c1c283bb028a2db45aa8587098d004e009813188262dca075c4dd00ae13c40498b7280e30514038406183122d04013c41716e5004e0308b510026009c25180eb0e8a2d140c4812d968210645b940eb96a22dbc5b8854d07ba03345b88b5100ae2dcc049877509e100fe5b98033812600f2013c06116a22dbc0098b710a9a033402b857f0afa469c5a28031004e2d0c01f813101ce03dc5a6817d010600ca038c58516a9009e8d38b4500c22d445b7801316e20f74066838716c604c4018802701ee05745a68b5902fa010c0f58a1880d340445b640338d7e1bfc0cc401380c22d441c38b6316de015c2bf857d029e0fb40198b77041626dc0348b4301b600fc5a0802f00fa01c48fc812d234e039c5a287330026119c280407189762dd2019c14f019a015c2bf857d03f20f7c0198b550406012c2cb80db16862d0401f802f226601f402280710d7d00ce0fc8033008a47e48d38b4d168a051487480ea80c30e1c5b181ed16e20fb40e5806102722ddc44a820316b22d5482580330af604cc02281a30eb507b606f814b070e2d8c5b780570afe15ec1ee81ed0e26012c5ac81e50416080c0218b7716aa04fc019879f0f461e2402d870f0fa6030c0e98b41168609748e741ed87ba052c2be857b07de0f8c5bb8b6d027e1e7c3a9923b077505162bf82b3036d050e1058068827f15ec33b81f907c216f209ec57d08d60e7a09cc1fd00c1011625f8b6d008a015c09983d504e504de06680cb16de2d6c0fe81fa826715f42bd84a3097e2db41ea83ba81df07a40f68b5b03962dda02bc13916a204dc5a5813d168a03bc0a18b63028a2dc402b8133167a15f42bd91a7049e43dc251846709162db49248b6a82730e245b18147027e04e45b88b4516962be45ba408f868e023a09dc13b0e36244a102c6b9007907fe0af85248027004c8eb410396c2040c39180a7040a084c4c7836303fd084e82e896483ff270c2f8894f0bd211b44d8410382061aec5594103814e417432987230a9607fc1bb812502061aac3f782130cb2238c8b84213a0ba1c8c10281ff0d561fc438e835b0426255c4b791631331084e1a4829d0e461adc5b0820503fe0d6c2a5905d06f227743c3815f0ca615140bb84d912ae25bc40082c483ff152c2f887bd03fe057c35287ef0fda3dac84289dd0ed6194c47187b522e2064e17a819283ff195c11d85b6838302bc0c38999131e25d433a898a837b25dc04c8974831b194c83381c11d9a082c12d401d803a37220b4c63f1f2903f680c87e2812b03dc016404f809e025446d404f81fa013c3b440fd814e03f4461804f040a1da207ec6bb0ca6013c46e803d11b217c42f4865911921da482e88c511823ddc14482110fe2163c38c871d0f4a16cc13582790b161b7c1204095809e23743d588d8809f1adc46d88d90bce18fc79d804f0d6e236c3f0872b02d202544658337037a230a04ac1690c0e013c19686b711b61a2481e905d203e3e0407e88c7012a0cf484388c282d323142fa81690fca1b1c3f0876b0fc61e9435386b711b6179c35c803d11b21fe43fd88c90cbe465446b818d119e1ed476488e30a9e15440a182690b7210e47c6418d8cda23241b488d90456231c26785b305e60ada0b4c6b711b6013c4658333066e231c461859f075e2e5a027c169009e1acc1ad86b711b60a4c46185eb06d240fc46c88cb118a232431f829b08e905a635c803d0526230c35b88db0cde19b446c88d111ae18fc7f187e10ed6) (ReplayFast.packedGroup 6 0x11543458661037d01163f0876b0fca1974271867d0385010e7198e5904c63192020c461073100fe1af81b08077418438a40398c862d2201ac669018d00ce19c85c880631a0c2e7402f8032013c2e0895e803320d400c4007a06a3bac82f8006804f18bc44f40218a620ebc7c18d5f02e1006671888351a6a0b9c7384013812e277a005ce3b18d63504731800b1cf5004603681110cce1c22004c011001204c45b5401180122dac59e857b00222dc41f68013006220c45a281550916219c338850080272dd40088b71002615545b94013803200445b8800916d62dcc241920b168a13640088b7116de004c5a584a3096e00845b64019969a010c00c8b5100262d2c076800916d6010402b857f0afa1b04380812d02fe3caa00cc01116e200245b5801909062dca010c57d0af6039200cc00916d600445b8815907da2dd42af8504802300845a8800916d6004c5a5804100ae15fc2be8011168a2dcc2d38491083244e45a68b4101ce00bc03f86c10de20064091401180122dac0098b4b0022004c5a580e9006200245b580410afe15f432a86f10d822dcc20c8b4100fa01fc5a1819b169900865b7854d09ba064401f401980122dac0098b4b0023128c2548068801315f4004801116e20f641ce4011801215f41ce801916de0fc40138b5102b2038402581e500222d141ed83cf00422ddc5b68711047229bc1c28b63028a2d52013c01916de009c2b38b72804f2dcc2be8009004e2d041ce83cf16da00645b78011168a2afc380921914ee2d0a013c019082e2dba00cc0090afa0f5c1ce4011801215f400884a716ed00462be8009073a0fd40aa857f00b2014c1eb83cf16de2db40718b5b00222d4401080e10e22012c537838516aa06dc0da82a9046208dc5898b4080230fd402b80111686035c013870f0dfe06742a58adc802305540718b5b07ea004c5a58011034208045b1800b16b100462bf857b01ba2d041f48b5904c606ac0e940098e9e1d1c3a487170dba1c040088b5100120f3402c805307b20f5c1ed83cf16e22dbc5bb8b6d00322d6c0598b45004e035c06e8b4316821bdc12e826317c62d62013c013169615fc2bd8155034208045b18a3d16b1006600483db16ee0f5c5b783d916e22dcc2b391b0801300445a887470dde1d3c3868013169600245b88019168a055401380bb0196033409b805116b62dbc5ac8b4d010209645b1402780322d1401a874300122dc40098b4b0082015c02d802716b607d40f481f703de2d8c5ac8b7716aa21cc1648242804f004c5a5804100ae1d0c01a805b03ca00245b88019168a05543a481fb16de009c5a1859707ea2ddc56d81f316b22d5413782e8804f00245b88019168a05540088b510e961b643a38753006a009c5b6806f01b62d041b08b4d24162dca013c57d0af600ea00cc0350e8600445a8800916e21d2438087470dde1d4c0098b4b0082015c2bf857d0af603a435f807b0caa128c013805b006600645a18b5b00fa2d0406d803916c6020408a8b6f07ce2db401dc425077100e60098b4b03e207ac01c8b5516b208d45b4402780222d4406280cd1682009c5b7403380262d2c32a84a30082015c02d801916b600cc5b48271169a05f40cb403381aa004c5a591dd01d221ac1758b6316b209bc43982e916ee07cc5aa4019967a07d40f481f703de2d8c5ac8b7716aa1bac0d285832472006415e804d0c7500260088b510e861bb40098b4b09ba00245a280e908d6042c0308b6f16e6153401940098af6004c5a587470ea601945b680350e8600445a88045169a1bbc36e874f0f121c340208057007601b40a98b63027e2ddc028805b03e207ac0fa8b5516b22d6c0d285a503ba09b412e826f16d22d0c435800901550196254878e80a315fc02880cb018a2d6c5a080b1108a08c40da8b54807700d43a38045169a00ec5a08b7301e21f145ba403b806a1d1c022803b169a3c4c154865316e62dd400884dd0126004c5a5804100ae1d0c01a8b51018a016c3a38045169a1b742bf857d01922d0c37b807d0d7e00f40088b510a9a2dbc12e8013169600d43a38045169a145c26e809308fe119c3a487730dde1d4c3a7873100ae15ec032878f09de049c5b681c705f62d645b182ad0ec20afc783406580262d2c59e84a3023e138c29f83050d5a2d8c15f863a807743cc5a640118e9e1c5c01a80210022119c01d8b7108d62d140a890f300ca2d3201dc74f0e2e00843a586d90e861d1c01a80131696010402b857f0afa00ec5b780710176037c06980d900b62d6c5a18b4101de07d40f7809f00fa2d645b18b5504621afc13280e9168901c601d8b6f02b21d3c38b80210022119c3a38753006a15ec0378b6d0f1e2dd4251855f09b101be3a1874f00262d2c02080570af60f9c07d81e500b6030c0678b4316b626dc389811504062ddc5ac8b6303462d5201dc1590e9e1c5c010801108ce0fc42ba85048043004c5a5857b07b20f5c1ed83cf16e22dbc5bb8b6d02b20384125823914de2d645b181e716a900463a186ed0e8e00d40098b4b008215fc2be8021168a03a400886bf00762d340378b4100fa066c5a1406f80421d0c376801316962d14008857d006a1d1c020857f01d21afc09a803b169a015c86f8109168601bc0ab8b6305662d541268b5b03ea030402d406f81d62b9201dcb450306020c01d40218e8e))) (q (q (ReplayFast.packedGroup 6 0xa4191822d064a082405e8ab1001e06b47ea40298c660da4191822d0cde19b4318802902e644541fe40ab8c66029c1b4866d0156181c11391f720ba0e0413e81c5013a034c05680a9228a401426740ab8cda027405680910bf20312053c369211d027e102809f0cda19bc3198369211e029c4a58a2b145218fc2f385b516a627ec8fb905d065a280c3e68692814f19b433789d1014e027c02790c30fc61e9433780ab0b6a01cc4898a5a8157029c04f863306d2181c11391f7070209f40e28770814f19bc4e9409f8cde18cc0608369211e027c07180a70c86036c336866f0156033406086570b6a17bc2f490691dee1f640b280c881c719bc3198369211e027c33680ab019a030482e85f90191028e160804e801f05d400780f1024900262338008806300c405140138062004a070c0310299037e018812a81b700c42e840d980620cba06bc0310d0d0356018872481a700c425940d180620bf2067c031115103360188ad2819700c44ea40c9806229ca063c031137903160188970818700c44cd40c180622c9a05ec0310a6902ee01889de817300c44e540b5806227d2059c03114a902c601889ac815b00c44f640ab80622c92054c031130d029e0188aae813f00c4516409180622562045c2a5005901165c6873d0719002604484450c92011432e8009053219fc3f787ed0f7e1b1408e400980121e3402280890c920ccc14c865d0012022c8a787e10ea221dc054408b8cfe11142e387bf22d1002600480aa808b00244e286b901120a6419984450c9201145718663012218a2022c0890f3627ca004c00d006202243248333211a1f843a888a71036111433f829905161dac251854b09b2137c32e804505563f4c2e385cd167e002415989ff16ae0a9c38382af06b20ffc3018246811300c405389850112027c4e2808b11c600c454886fb1515029e01889850116027c47189c50112007c54386fb1505027e4c280a70d72027a045c08b151902ae35c89c4814f1a8c4c2809f037a261204fc7811525015e02b8996813b00c44f8404d8a56013204ccf3d0fc61e943b185e7086a3cdc12f86230c0100c635d8030812f1df44bc4093839e26a2046cef90505022e4c2818f12f5020e3b58727099e3f3401c4079807e2784006863f0bce3cec3f0876b133a02bc04189cd0f1a01e4027408388aa14ac0b540798c7e179c79d87e10ed61c9c3a887e30d4e1a644c48653053a41744b9919513de0f044eb80ad03263f4a038c33f009d00fe3d5800d8106013c0388003000a023435686b3007e26ac3de807922b608ac006403f8126255c01f89f10106279402780710006023404591590fb63bcc35989990bce0b0410a81c912de1e544ee815f2466274c4dd87d51f222722049c03f13e2020c02780710006023400286b31332179c81889ab058209fc4b7408d810600fc35e4071807e27c402785e700e227cc4cc80af1ef219ac3f686470d8a26148a890c313560d2c4ab4071807e27c4027808313ca02344ab90c30fc61e940388999007e27c4027808d12ae430c3ed8ef30fc60d0481f86570cda19bc4f589d30af617bc049898520ba26ac14d82150392176427f879513ba0fdc0ff89c8812740fc33789d30cae266401f89f1009e020c4f2808d12ae430c3f087510c8e0a5c40d85d513923f5c4ee408d8d12013c01f89f10bce0234303836b051a171410e8a3721be1bd4843408d933225bc16089ab20720da41a39035130a16847a7833f13d60894715408b86820ce4405408381061aec4f840838d7227cc2f3808302822772041c0830c8a10a44e4408381061ae44f989990116417451d915281171ae4057804f0bce27cc2f88a351309020e02786b913e626ac19c82bb133102060168067099901a63298f2c808701a4021407f834e34a203ece491012088a03dc0310d79008e0118dbc8063020c040803d009e000c027803f00fa06f4321865900f6262c17c829700fe02f40838031165e061c54a812880ff45f4299837f1cf901ee027807d0d4600fc04c807b22fa3f5c1aa899300fe094203dc04f00fa1a8c01f80bd00f60702041c0a701030204590810281030d4c8be8b21007e01f402780811386457c3f68f6b11ce062c8d94081807e01f44e2835311c6020432086590062111c3e4829511e20bd478f87672259020645788f280ff0cd427e915e80fb1adc03f87230102020c299917d153a1aec1b983810b760cb403e88e91faa3b5c8b08207035e469442780510276177413e88c480fb45f4299850702c6001403e40838e461e32040c0810a661aec2dd804f00063f5c4f040818e460a9c4e6872300f610ca03fc723135d01f60ba8d9c80f72c8405c83ff0a5e00fc35d88e300063b1c2908a810a3a0e0c26c80ff1176154a038c5e912de0ae44dd403f809e29d401f89851642040c4ee89ab0452266201fc6bb0552000c01f8103049205d46ce869f1b020cc44d5403f8552029c35b807102be26ac4f98331007e2662038c6bb0552000c290406f80e62942034c26718a6098462e40658e4e1a6402740618006013a02dc005009d01668d082d880af087c4d4402f824200ba00dc01b1bad014e046915a80a33f541d78f8312321082008cfd50b663b5c1d785f10cb2457c31f87f10fde1e943b586110cf205ac21784dd08b23e0c211849900aa00440dd8112809b) (ReplayFast.packedGroup 6 0x168435c8689004a006c00e812f04ea0b6c01b803d1e4e0c8c07988a0806f0324344866f0d6a177c00e845300d6135200ec45300ce13dc1c68253059622da00dc0c9004a19bc35a85df0b421ae400d804520a20074793832324a618bc1c688450b15007635c801b11262b1c4e2801d011a0324012866f006e021c2d0817b117203dc5ef401d80360324012866f006e168400e806b21da2f7a00ec025003610642d080450cde1ad42ef80b70645006e06480250cde00dc04386b50bbe135407b88bb23423c9c00d801d071900de31c845f08b640d488e4025804a18e481a845b02ea0322012c5a10cde1ad492e8037004a0a442ee86b901122f7426d814f00da018a044c6b90cde1ad42d084d11e160b6c8a0406789ee13d403140378d721684064866f0d6a497401b85dd0d4606340dc8067003a0114044814f09ee0eac2c4862f206a02d4011800d00ae01cc4e2408980ce0a3c148806301f6339c04a84da803b019c14883870cde03242d086b909aa134407b8f0b05b600b41df8bd500c63cc47ef81490c5e271481a8195003a022415885d281931a8c05a800b0c0e038c06482f50046168400686a3016a1ae401e85e70fc61e9439f87e10ed618fc59585b513a225b430b809913b5038e35180b50bce1ae401e838d050e008c13c87b10d8a032606486a31e7a02d200ac00d009e02d419f8339167200542da8983069626a2067c6a3050e003405a80cf002e059a070c05f033e05e206dc6af0015033e0ea89d0816b004c05a40b1866e1002009c0130d4e02ac06280c301a6036c2d08369016203840678fd70175033e05580c5043216841ad80c3019e008a06dc6b3012e030c00986a701560314069c0ad232a0272009c205002610d401140d180321ad43de80028027152c00980b100320344069804f08aa456c0018fd681a702ec0688013016200643c18369045611bc55c8eeb11f6008a068c54b0f2202e42a788e30139004e068830b0e7202ac062804f0026172c06140d18a961e442a7809d0e06238c06580b90a7a3f5a067c04f0f160c52008cfd5002200340658023016a29ec3f887ed1ed61e94068807b0b66013c2148ed9017602445138913019d034603d8531002202d401180cb0cc6003453d87f10fde1a9c3d2876b115a02b4038c0a90c8619447ea83af047e05ac2d985bf0122396c8918631078a244c0ec80c4802301ec01185f3019a034403892270cc61fbc3b5800d0c7e14c42f3823f002101c62f3897d085a191c038918c81a3033403d85310bce3b64008800c819b275c03d85e7004610a44f081690019032631f800c818f141c03c4023819a03240638f3d0fc61a9c0118369131a02ac04b8963137246544dd40cd8192031c79e87db1d8a26fc7bc898c819303340634023933e031c4c68023137e122402740238156258c4c680c700460324066c63f137503264cf82c3018d008e4cf8023018d02ae1b586070015027e4c789b10cca483c3f686c507a2027c027833f218625ec1a5894e813f26c44c78665241e26840ed804e812f180c005406d87da2c1a023c0190f8d00ce00c90828017013c01986b9007a002c33791850d6a02f400680050006011c11d817501c2061c3be81a91341002e01986b9009e00f4006800b00062004356854100a6060459480e0801700cc35c86b50b4219bc0058028808f0034063898d030226c44da823b15fe025a019c6b9006619b42d0806d001a1ae401e80470c7e3cf43f187a5013e02ac8b08bfa8157179c31f899f136a02860b0804e808f00cc2d086b9008e027e8c28436808f031c023804e80ff190c32f816a808f02ec1fc85f30162000c009859303a23b640484033801a1ae401e80470cde461435a806d009e000c01980b101a6030c05680c70176004c57785ef0b260fe406281d107f60242019c63f1e7a1f6c7bf807f0066276c03989b480ff26a4039899e80ef16d403b809f00fe01cc4bc407f80fe133a04fc073131901fe3e887cb0f4a1b145fd80a1133d01de2da85ef0af602c406180c7017602a41fc82f90c86133c8348ef70fa203140e285d90fd20242036c22b00c1011e35c803d001a011c026802b805601b44c68117137101b627185e70c7e3e543aa89da808f003406580ad018e10d42718391086e02ea015c9d100e626ca014c80100ae24240c080e10e0a0032011c339009d006e7fe869b1ff5006635c800b807a0064005866d1332030c3db89968033002c337810080170da404f866d0cde18c400586ad00363dec339919308de00648d4890d1d41006600c81df00ee2bec1e482d480370da4356800b0c66027c336866f203a0c9450b81e307020e0c1bf801b003203043a2904b158237a200dc2a11189002e3568633014e0da43188029068a002c50b8ab901a1002e014834506d202ac04f866d0cde0c741c1837f0016181c1c08281077a006c1198fd880370074006811705f2260a005c0290cde3dec1c1834506d2027c33683810036011c0608023002e002a011c0c123aa400403682331e2633cc02780c10312245200dcf7b03c2078c936807715f600ac1e4807f221e006c01182e50182350c3078d3880530da431980a70156027c336866f203e0c8c1929057073600a40648389144600c402740c9809e030407a8a23170e090c787902d10c90306271800c805318cc1b486310cda)) (q (ReplayFast.packedGroup 6 0x1c03c80050019000e003800d000601e4002c0070046125404f4003800e031c00382a9139a2784223800d0c361f8c3d2883b0cfe1f8408d89ef0fb63dfc3b587510ca61e3414e8345127a275c0bb815f21090006006807b000a000400180d9000e18fc004897512ee25247f187db1de610ac055895c8013001c31f803d000601ec0028001001e004c4c5894b05323b5405887e102be1dac0058991001224448b0898e8017001400586170c06004403b8ad68027000403d8003000e003c00280d9002a004c4b0800b16a624ba009c013000e007c1ae8965128e3b543f0865101050056055807a802702ac14b80070c7e004c2ad830c80270be414b865f000a001c4b0894d1daa1f84395827701260bb2007c00501b20dac1ad80070c7e001434a87e10fb61dac779800f099e0a5c13b85b5061a26a2007c98b0f5a252a001c07b000a000401e8007001e013c2578003001a186c3f08013015600542d0835b04ee262c3e1895e802b0034003861b0fc21dac393820f001a001401c84cf035e16cc2da858b0ca2015a009c0070c361f8c353800512ea25dc161895d06d61fa42d081c5228a260a000c03d000e0034000800500260054015804d005100560098001000a003401e80070bce025c1b58023009e186c3f286c711fe268c4c882c112cd004e0008005001a00f400385e700260054301800b06d6008c21a85f3002e26944b4804f0582264a00bc66f000a1a242f386530c4201a4082861b0fc61e9430885b3220602143a290e3104d0056002800d000e008c055801500e6005a00ac20d000d004e003800d0c7e3cf43ed8f7f0026005200bc0070bce25b405189a8802700043378007001a18fc329803d088621bc14f80130c06002c1b5919f00460ec43af40138002003401e8011800e18fc01180ab00e602644b64001800e003431f803d0bce004433f899d107e20ec03c80af0c361f8c3f086a70f4a1dac00984a3002e27bc04d815b0ee201cc33d87b7017e00d430881cd028e0b7c27584390002422c08c86ca802f00444ce800700f202bc009800d0c3618fc2f38671002e212c221915b014226ba00bc00700f2003430d87db1efe189c00acf030045004e006803d000e186c3f0876b0eda18fc00889d7018211342ea8b2b05c212b2008c03f000f009406180b50022027400385310026457c05482f90c8602d433287f10fde1e943b5867b00fe02b422980708027004400385310039001e05a800701be02ea008c01300f5001e05a85f101861994352800701860d143f78727009a02a4196804f002e02e2003c0b50be2030c33286a5003205bc3f880070022006c82e901f0c5e448c00a40118026297c0088023016a17c406186650d4a001c3f78a5f019602e422280270a5200640b68021041204342b083a711f9009e05c804f0d1a02d4340862f052a18cc14e9135015200c45534021812217a405a85f10186199435287ef0eda1fc43d2871d203e0c8c06280d506b608440eb8615084a23e404e4007816a17c406186650d4a1fbc3b58013000e297c065801101720d2c05487290139001e05a85f10186199435287f10d4e00640b6816f011e008403e87ef0eda0ffc009803d000e009c016808108c20e64065801107623bd405c402782da01f40138058800f0e9c003802d004f0de40dc83a08043031406980c280331fbc3a887f1009e0ffc0098f91017200647c380e1227a017c01e801b04423c6485f8eeb065202a41bc82a51036095c06580a508320204304401b807a1e9404880d50bd209e401140199f2202e43f78727009e030c19683450152005e11e82f90139003e31f86471309001600b83690d72003c46280050f7a0344301801a800b00641b486b9002e003c46280050d6a1684023801b803600f44b786a3016a18fc79e87e10ed60084520888f03650086039896c8037293c0598a4d00de294a002c68d000a000c32980530091005e01986b920ba018200ac2a30115003e01b8381070e0da48d0838b0d72097400c868d001e0a9485680a7064a0edc1d980f101ee1b9c05e802e801f00dc1c08387001e0e2c1b486b904ba005403a8b030226029c31780210082006c536801700760eb4013403b938a02f44504021814e18bc1b48eeb044246840b7805d000e3c741d186030b122d3c0104015806e0e041b48387001e00ec8d0801502de01740168043014e3c643178603074e3cc2021c369006e0e048d0805d070e0974007868d0ada120402183230c5e17942c8858b0c061ecc0a140438bbe002a01dd1a11dd60c9401d84810c5e2a2200ac369006e0e048d0825d070e003c14386a31ec243ac191862f008216841e38bd516ce162c82b80cf002a1202020c6b900c1003e1b48019008e1ef4029800e806f0da435c80412342016c02082a30b4200dc14486b904ba1a8c053800d007a02d40118b7d12aa179c21a822e808300dc14486b904ba1a8c0208043001a00f405a80231fda18fc0c28eeb01322542021c6af0d7209747f680d1009d010602080db0085010612e80410b42078a020c6b904ba013c0018005053a0b4a01bc0130d7200f42f3800d0c7e3cec07e8022804b035c05a40218806010200eced703763f5410383af003a2f1424c845907ea01547c1842101ba012c27c893e803b3b5c0dd8651021e044402a802100a1006e33786b50bbe) (ReplayFast.packedGroup 1 0x10d7200140018007019a000c7ed8000800b001c0118ab700f1000e0018007001a00144e68989133a186c03287e0800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27261 : (runProg 6 (evenMask 217) (s27261,get4 s27261 0) p27261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u102 Z2785 102) 114) 117)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),Z5078,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6834,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2822 53),Z7522,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4410 u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1179,Z5312,Z1179,Z1179⟩,⟨Z2171,Z7058,Z2171,Z2171⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7736,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z436,(R (R Z4808 u78 78) u91 91),Z436,Z436⟩,⟨Z1410,(R Z5584 u124 124),Z1410,Z1410⟩,⟨(R Z2292 u124 124),Z7179,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3470⟩,⟨⟨Z655,(R (R Z4945 u15 15) u79 79),Z655,Z655⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6677 u47 47),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2600 114),(R Z7359 u47 47),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z5152,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6879 u46 46),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2922 57),Z7582,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z254 u38 38),Z4593,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z7077,Z2188,Z2188⟩,⟨(R Z3209 u118 118),(R (R Z7791 u46 46) u47 47),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4863 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1487,Z5797,Z1487,Z1487⟩,⟨Z2345,Z7228,Z2345,Z2345⟩,Z3550⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4969 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6741,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2647,Z7399,Z2647,Z2647⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4120 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R Z5197 u103 103),Z1099,Z1099⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6928 u46 46),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2949 57),(R Z7639 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4732,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R Z5429 u91 91),Z1319,Z1319⟩,⟨Z2225,(R Z7114 u46 46),Z2225,Z2225⟩,Z3319⟩,⟨⟨(R u4 Z561 4),(R (R Z4901 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1520,Z5989,Z1520,Z1520⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7284 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3606⟩,⟨⟨(R u114 Z908 114),(R (R Z5012 u15 15) u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1799,Z6769,Z1799,Z1799⟩,⟨(R u114 Z2696 114),Z7435,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4241 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,(R (R Z5265 u103 103) u124 124),Z1134,Z1134⟩,⟨(R u121 Z2126 121),(R Z6997 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R Z7678 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4757 u78 78) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1344,(R Z5493 u91 91),Z1344,Z1344⟩,⟨Z2245,(R Z7142 u47 47),Z2245,Z2245⟩,Z3385⟩,⟨⟨Z607,(R (R Z4923 u15 15) u79 79),Z607,Z607⟩,⟨Z1568,Z6473,Z1568,Z1568⟩,⟨(R u128 Z2488 128),(R Z7316 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3683⟩,⟨⟨(R Z968 u91 91),(R (R Z5035 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6789 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7474,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4011 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z5086,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1952 102),Z6842,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7529,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4526 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u56 Z1186 56),(R Z5326 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2176,Z7062,Z2176,Z2176⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7743,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z461,(R Z4818 u78 78),Z461,Z461⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5736 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2313,Z7189,Z2313,Z2313⟩,Z3489⟩,⟨⟨Z663,(R (R Z4951 u15 15) u79 79),Z663,Z663⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6721,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),Z7371,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4084 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z5160,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2000,Z6892,Z2000,Z2000⟩,⟨(R u57 Z2929 57),(R Z7593 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4641,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1288,Z5381,Z1288,Z1288⟩,⟨Z2198,Z7083,Z2198,Z2198⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7827 u46 46) u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z523,(R Z4869 u78 78),Z523,Z523⟩,⟨Z1498,Z5816,Z1498,Z1498⟩,⟨(R u102 Z2376 102),(R Z7245 u47 47),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3570⟩,⟨⟨(R u65 Z845 65),(R (R Z4974 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1746 114),(R Z6745 u47 47),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2659,Z7412,Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4134,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z5205 u124 124),Z1108,Z1108⟩,⟨(R u57 Z2091 57),Z6936,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2956 57),Z7644,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R Z5465 u91 91),Z1328,Z1328⟩,⟨Z2232,Z7123,Z2232,Z2232⟩,Z3341⟩,⟨⟨(R u68 Z574 68),(R (R Z4905 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1530 96),(R Z6153 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7295,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3633⟩,⟨⟨Z926,(R (R (R Z5018 u15 15) u79 79) u124 124),Z926,Z926⟩,⟨Z1815,Z6774,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z7441 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4250,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,Z5270,Z1151,Z1151⟩,⟨Z2140,(R Z7027 u46 46),Z2140,Z2140⟩,⟨(R u57 Z3014 57),Z7691,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4767 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1351,(R Z5535 u103 103),Z1351,Z1351⟩,⟨Z2258,Z7158,Z2258,Z2258⟩,Z3417⟩,⟨⟨(R Z620 u15 15),(R (R Z4929 u15 15) u79 79),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1583 96),Z6533,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2492 128),Z7330,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3708⟩,⟨⟨(R u4 Z976 4),(R (R Z5041 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z6803 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7479 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1027 53),(R Z5095 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1959 102),Z6846,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7554 u47 47),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4550 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),Z5338,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2180,Z7069,Z2180,Z2180⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7756 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z482,(R (R Z4851 u78 78) u103 103),Z482,Z482⟩,⟨Z1471,Z5766,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z7196,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3500⟩,⟨⟨Z758,(R (R (R Z4957 u15 15) u79 79) u91 91),Z758,Z758⟩,⟨(R u65 Z1689 65),Z6733,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z7383,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4101 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z5169 u124 124),Z1076,Z1076⟩,⟨Z2035,Z6904,Z2035,Z2035⟩,⟨(R u121 Z2937 121),(R Z7601 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4646,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1300,Z5389,Z1300,Z1300⟩,⟨Z2216,Z7089,Z2216,Z2216⟩,⟨(R u128 Z3246 128),(R (R Z7837 u46 46) u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4876 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1506,(R Z5829 u124 124),Z1506,Z1506⟩,⟨(R u102 Z2385 102),Z7255,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3586⟩,⟨⟨Z869,(R (R (R Z5002 u15 15) u79 79) u103 103),Z869,Z869⟩,⟨Z1765,Z6754,Z1765,Z1765⟩,⟨(R Z2665 u113 113),Z7421,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4178 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,(R Z5217 u91 91),Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R Z6967 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7648 u46 46),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R (R Z5478 u91 91) u124 124),Z1335,Z1335⟩,⟨Z2236,Z7128,Z2236,Z2236⟩,Z3355⟩,⟨⟨(R u68 Z583 68),(R (R Z4913 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1537 96),Z6309,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7299,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3641⟩,⟨⟨Z938,(R (R Z5024 u15 15) u79 79),Z938,Z938⟩,⟨(R u4 Z1825 4),Z6781,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z7449 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4314 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R Z5282 u124 124),Z1163,Z1163⟩,⟨(R Z2159 u46 46),Z7038,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7701 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4789 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1365,Z5558,Z1365,Z1365⟩,⟨Z2267,(R Z7163 u46 46),Z2267,Z2267⟩,Z3424⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4935 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1633 96),Z6549,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u128 Z2496 128),(R Z7339 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3725⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6818,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7486 u47 47),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4056 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5145 u103 103) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1968 102),(R Z6870 u46 46),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2917 57),(R Z7574 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z242,Z4564,Z242,Z242⟩,⟨(R u57 Z1242 57),(R Z5366 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2184,Z7073,Z2184,Z2184⟩,⟨(R Z3183 u46 46),(R Z7783 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4858 u78 78) u103 103),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1478,Z5789,Z1478,Z1478⟩,⟨Z2334,Z7217,Z2334,Z2334⟩,Z3531⟩,⟨⟨(R Z780 u15 15),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1706 u113 113),Z6737,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2635,(R Z7388 u46 46),Z2635,Z2635⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4116 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z5176,Z1090,Z1090⟩,⟨(R u56 Z2050 56),Z6917,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2944 121),(R Z7623 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4670,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1311,Z5398,Z1311,Z1311⟩,⟨Z2221,Z7105,Z2221,Z2221⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7846 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4884 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z5837,Z1510,Z1510⟩,⟨Z2430,Z7278,Z2430,Z2430⟩,Z3594⟩,⟨⟨(R u114 Z897 114),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1788,Z6764,Z1788,Z1788⟩,⟨(R u56 Z2683 56),Z7429,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4194 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u118 118),Z5233,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2119 121),Z6977,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3000 57),(R Z7657 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,(R (R Z5485 u91 91) u124 124),Z1339,Z1339⟩,⟨Z2240,(R Z7134 u47 47),Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u68 Z590 68),(R (R Z4919 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1551 u78 78),Z6409,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2484,(R Z7303 u46 46),Z2484,Z2484⟩,Z3647⟩,⟨⟨Z956,(R (R Z5029 u15 15) u79 79),Z956,Z956⟩,⟨(R u4 Z1833 4),Z6785,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z7464 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4362 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1174,Z5290,Z1174,Z1174⟩,⟨Z2163,Z7053,Z2163,Z2163⟩,⟨(R Z3073 u64 64),(R Z7723 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4797 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,Z5565,Z1398,Z1398⟩,⟨Z2281,(R Z7170 u47 47),Z2281,Z2281⟩,Z3430⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4941 u15 15) u79 79) u103 103),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6581,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2500 128),Z7353,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3730⟩,⟨⟨(R u4 Z990 4),Z5063,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),(R Z6825 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R Z7509 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R (R Z3973 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3984 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),Z5079,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),(R Z6835 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z7525,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4414,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R (R Z5316 u91 91) u103 103),Z1180,Z1180⟩,⟨Z2173,Z7059,Z2173,Z2173⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7737 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z440,(R (R (R Z4810 u78 78) u91 91) u124 124),Z440,Z440⟩,⟨(R Z1415 u32 32),Z5586,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2293 u124 124),Z7183,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3471⟩,⟨⟨Z657,(R (R Z4947 u15 15) u79 79),Z657,Z657⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6716,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u114 Z2601 114),Z7360,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4068 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5154 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6886,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z2926 57),(R Z7584 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u102 Z258 102),Z4595,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u121 Z1279 121),Z5377,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z7078 u46 46),Z2189,Z2189⟩,⟨Z3211,(R Z7819 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4865 u78 78) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,Z5800,Z1495,Z1495⟩,⟨Z2346,Z7238,Z2346,Z2346⟩,Z3563⟩,⟨⟨(R u1 Z814 1),(R (R Z4970 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1741 114),Z6742,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2648,Z7400,Z2648,Z2648⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4122,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z5198,Z1103,Z1103⟩,⟨Z2083,Z6930,Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R Z7640 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,(R (R Z5454 u91 91) u103 103),Z1320,Z1320⟩,⟨Z2226,(R Z7115 u47 47),Z2226,Z2226⟩,Z3323⟩,⟨⟨(R u4 Z563 4),(R (R Z4902 u78 78) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1526 u32 32),Z6061,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2450 u79 79),Z7285,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3613⟩,⟨⟨Z911,(R (R Z5013 u15 15) u79 79),Z911,Z911⟩,⟨Z1805,Z6770,Z1805,Z1805⟩,⟨(R (R Z2717 u120 120) u124 124),Z7438,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4242 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R Z5266 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R Z7005 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R Z7679 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4758 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R (R Z5507 u91 91) u124 124),Z1346,Z1346⟩,⟨Z2248,Z7143,Z2248,Z2248⟩,Z3388⟩,⟨⟨Z609,(R (R (R Z4926 u15 15) u79 79) u103 103),Z609,Z609⟩,⟨Z1571,Z6493,Z1571,Z1571⟩,⟨Z2489,Z7323,Z2489,Z2489⟩,Z3684⟩,⟨⟨(R Z969 u91 91),(R (R Z5037 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6790 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7475 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4012 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z5091 u91 91) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1954 102),Z6843,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 Z2871 56),(R Z7536 u47 47),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4536 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R Z5329 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2177,Z7063,Z2177,Z2177⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7751 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z462,(R Z4819 u78 78),Z462,Z462⟩,⟨Z1447,(R Z5752 u103 103),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u47 47),Z7190,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3493⟩,⟨⟨Z664,(R (R (R Z4952 u15 15) u79 79) u91 91),Z664,Z664⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6722,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),Z7377,(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4088 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5162 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2001 u47 47),Z6895,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7594 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4642,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1291,Z5383,Z1291,Z1291⟩,⟨(R Z2210 u47 47),Z7084,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7830 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4871 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨(R u102 Z2379 102),Z7248,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 (R u102 Z1750 102) 114),Z6746,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨(R Z2660 u113 113),Z7414,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4150,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,Z5206,Z1110,Z1110⟩,⟨(R u57 Z2093 57),Z6941,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7645,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,(R (R Z5470 u91 91) u124 124),Z1329,Z1329⟩,⟨Z2233,(R Z7124 u46 46),Z2233,Z2233⟩,Z3351⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1531,Z6193,Z1531,Z1531⟩,⟨Z2454,Z7296,Z2454,Z2454⟩,Z3635⟩,⟨⟨Z928,(R (R Z5019 u15 15) u79 79),Z928,Z928⟩,⟨(R Z1816 u103 103),(R Z6775 u46 46),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),Z7444,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4274,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,(R Z5274 u124 124),Z1153,Z1153⟩,⟨Z2151,(R Z7028 u47 47),Z2151,Z2151⟩,⟨(R u57 Z3015 57),(R Z7693 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4777 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5540 u103 103),Z1358,Z1358⟩,⟨Z2259,(R Z7159 u46 46),Z2259,Z2259⟩,Z3418⟩,⟨⟨(R Z621 u15 15),(R (R Z4930 u15 15) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1588 96),Z6537,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2493,Z7332,Z2493,Z2493⟩,Z3710⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6809,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z7480 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4043 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),Z5113,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u102 Z1961 102),(R Z6852 u46 46),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7557 u46 46),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4558,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1231 u120 120),Z5339,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2181,Z7070,Z2181,Z2181⟩,⟨(R Z3180 u64 64),(R Z7759 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4852 u78 78) u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1472,Z5773,Z1472,Z1472⟩,⟨Z2322,Z7197,Z2322,Z2322⟩,Z3501⟩,⟨⟨Z771,(R (R (R Z4958 u15 15) u79 79) u91 91),Z771,Z771⟩,⟨(R u65 Z1694 65),Z6734,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7384 u46 46),Z2613,Z2613⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4104 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,Z5170,Z1082,Z1082⟩,⟨(R u56 Z2036 56),Z6907,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2938 121),(R Z7602 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4648,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1302,Z5390,Z1302,Z1302⟩,⟨Z2217,(R Z7091 u46 46),Z2217,Z2217⟩,⟨(R u128 Z3247 128),(R Z7838 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z546,(R (R Z4880 u78 78) u124 124),Z546,Z546⟩,⟨Z1507,Z5830,Z1507,Z1507⟩,⟨(R u102 Z2391 102),Z7259,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3589⟩,⟨⟨Z885,(R (R (R Z5003 u15 15) u79 79) u103 103),Z885,Z885⟩,⟨Z1770,Z6755,Z1770,Z1770⟩,⟨Z2666,Z7423,Z2666,Z2666⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4182,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u118 118),(R (R Z5219 u91 91) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2112 121),(R Z6968 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7649 u47 47),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z5479 u91 91),Z1336,Z1336⟩,⟨Z2237,Z7131,Z2237,Z2237⟩,Z3357⟩,⟨⟨(R u68 Z586 68),(R (R Z4914 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1539 96),Z6329,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7300,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3642⟩,⟨⟨Z940,(R (R (R Z5026 u15 15) u79 79) u124 124),Z940,Z940⟩,⟨(R u4 Z1827 4),Z6782,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R Z7450 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4326 u91 91) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1166,Z5283,Z1166,Z1166⟩,⟨Z2160,Z7042,Z2160,Z2160⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7715 u47 47),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4790 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,Z5559,Z1367,Z1367⟩,⟨Z2269,(R Z7164 u47 47),Z2269,Z2269⟩,Z3425⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4936 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6553 u46 46),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2497 128),Z7343,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3726⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6819,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7501,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4058 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z5146 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6871 u47 47),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z2918 57),(R Z7575 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z249,(R Z4578 u124 124),Z249,Z249⟩,⟨(R u57 Z1248 57),(R Z5371 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z7074,Z2185,Z2185⟩,⟨(R u128 Z3196 128),(R Z7784 u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4859 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1479,(R Z5793 u124 124),Z1479,Z1479⟩,⟨Z2336,Z7221,Z2336,Z2336⟩,Z3534⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4964 u15 15) u79 79) u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1712,Z6738,Z1712,Z1712⟩,⟨Z2639,(R Z7389 u47 47),Z2639,Z2639⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4117 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,Z5185,Z1093,Z1093⟩,⟨(R Z2052 u38 38),Z6919,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7624 u47 47),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z334,(R Z4722 u124 124),Z334,Z334⟩,⟨Z1312,Z5401,Z1312,Z1312⟩,⟨Z2222,Z7107,Z2222,Z2222⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7849 u46 46) u47 47),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4887 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1517,Z5845,Z1517,Z1517⟩,⟨Z2433,(R Z7279 u46 46),Z2433,Z2433⟩,Z3595⟩,⟨⟨(R u114 Z899 114),(R (R (R (R Z5009 u15 15) u79 79) u103 103) u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1789,Z6766,Z1789,Z1789⟩,⟨(R u56 Z2684 56),(R Z7430 u46 46),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4198,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u118 118),(R Z5259 u103 103),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2121 121),(R Z6978 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),Z7662,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,(R Z5487 u91 91),Z1340,Z1340⟩,⟨Z2241,Z7135,Z2241,Z2241⟩,Z3376⟩,⟨⟨(R u68 Z592 68),(R (R Z4920 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,Z6453,Z1553,Z1553⟩,⟨Z2485,Z7305,Z2485,Z2485⟩,Z3649⟩,⟨⟨(R Z964 u91 91),(R (R Z5031 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z6786,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z7468,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3873⟩⟩,⟨⟨⟨Z175,(R Z4366 u91 91),Z175,Z175⟩,⟨Z1176,Z5293,Z1176,Z1176⟩,⟨Z2164,Z7055,Z2164,Z2164⟩,⟨(R Z3074 u64 64),(R Z7724 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1403,Z5567,Z1403,Z1403⟩,⟨(R Z2289 u124 124),Z7173,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3445⟩,⟨⟨(R Z651 u79 79),(R (R Z4942 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6585 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7356,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3732⟩,⟨⟨(R u68 Z999 68),Z5064,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),(R Z6826 u47 47),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),Z7512,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R (R Z3975 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3990 u78 78) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),Z5080,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),(R Z6836 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R Z7527 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4418,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5320 u91 91),Z1181,Z1181⟩,⟨Z2174,Z7060,Z2174,Z2174⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7738 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z453,(R (R Z4812 u78 78) u91 91),Z453,Z453⟩,⟨(R Z1417 u32 32),(R Z5730 u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2294 u124 124),(R Z7184 u46 46),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3472⟩,⟨⟨Z658,(R (R (R Z4949 u15 15) u79 79) u124 124),Z658,Z658⟩,⟨(R u96 Z1649 96),Z6718,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 Z2602 114),Z7365,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z5155,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z6888,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7586,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u102 Z264 102),Z4604,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u121 Z1280 121),(R Z5379 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,(R Z7079 u47 47),Z2191,Z2191⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7820 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z517,(R Z4866 u78 78),Z517,Z517⟩,⟨Z1496,Z5809,Z1496,Z1496⟩,⟨Z2347,Z7242,Z2347,Z2347⟩,Z3564⟩,⟨⟨(R u65 Z840 65),(R (R Z4971 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1743 102),Z6743,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2649,(R Z7407 u46 46),Z2649,Z2649⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4126,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,Z5200,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6933,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z7641,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R (R Z5456 u91 91) u103 103),Z1322,Z1322⟩,⟨Z2228,Z7118,Z2228,Z2228⟩,Z3331⟩,⟨⟨(R u4 Z564 4),(R Z4903 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1527 96),Z6129,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7287 u46 46) u47 47),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3620⟩,⟨⟨Z917,(R (R Z5014 u15 15) u79 79),Z917,Z917⟩,⟨(R Z1813 u103 103),Z6771,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),Z7439,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4243 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,Z5268,Z1137,Z1137⟩,⟨Z2131,(R Z7006 u47 47),Z2131,Z2131⟩,⟨(R u57 Z3012 57),(R (R Z7682 u46 46) u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z384,(R Z4761 u78 78),Z384,Z384⟩,⟨Z1347,(R Z5532 u103 103),Z1347,Z1347⟩,⟨Z2254,(R Z7154 u46 46),Z2254,Z2254⟩,Z3412⟩,⟨⟨Z618,(R (R Z4927 u15 15) u79 79),Z618,Z618⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6517 u46 46),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u128 Z2490 128),Z7327,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3691⟩,⟨⟨Z970,(R (R (R Z5039 u15 15) u79 79) u124 124),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6791,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u118 118),(R Z7476 u47 47),(R (R u117 (R Z2752 u113 113) 117) u118 118),(R (R u117 (R Z2752 u113 113) 117) u118 118)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4038 u78 78) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z5092 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1955 102),(R Z6844 u46 46),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u56 Z2875 56),Z7552,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4542 u103 103) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1210 96),Z5330,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2178,(R Z7064 u46 46),Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7754,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z464,(R Z4825 u78 78),Z464,Z464⟩,⟨Z1469,Z5763,Z1469,Z1469⟩,⟨(R (R Z2318 u46 46) u47 47),Z7191,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3495⟩,⟨⟨Z666,(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),Z666,Z666⟩,⟨(R u96 Z1653 96),(R Z6727 u46 46),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u118 118),(R Z7380 u47 47),(R (R u114 (R Z2609 u113 113) 114) u118 118),(R (R u114 (R Z2609 u113 113) 114) u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4092 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z5163,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2003 u47 47),(R Z6897 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2933 121),Z7595,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4643,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1296,(R Z5387 u124 124),Z1296,Z1296⟩,⟨(R Z2212 u47 47),Z7085,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 Z3243 128),(R Z7833 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4874 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z5821,Z1500,Z1500⟩,⟨Z2380,(R Z7253 u46 46),Z2380,Z2380⟩,Z3581⟩,⟨⟨(R u65 Z851 65),(R (R Z4977 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1752 114),Z6749,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2661 u113 113),Z7418,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4157,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z5211 u91 91) u103 103),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z6942 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2978 121),Z7646,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z4740 u15 15) u78 78) u79 79) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,(R Z5473 u91 91),Z1330,Z1330⟩,⟨Z2234,(R Z7125 u47 47),Z2234,Z2234⟩,Z3352⟩,⟨⟨(R u68 Z580 68),(R (R Z4907 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z6253,Z1533,Z1533⟩,⟨Z2472,Z7297,Z2472,Z2472⟩,Z3637⟩,⟨⟨Z932,(R (R Z5020 u15 15) u79 79),Z932,Z932⟩,⟨Z1818,Z6777,Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z7447,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4306,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,Z5275,Z1160,Z1160⟩,⟨Z2152,(R (R Z7031 u46 46) u47 47),Z2152,Z2152⟩,⟨(R u121 Z3036 121),Z7695,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4779 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z5541 u103 103),Z1363,Z1363⟩,⟨Z2264,(R Z7160 u47 47),Z2264,Z2264⟩,Z3420⟩,⟨⟨Z644,(R (R Z4932 u15 15) u79 79),Z644,Z644⟩,⟨Z1594,Z6541,Z1594,Z1594⟩,⟨(R u128 Z2494 128),Z7333,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3719⟩,⟨⟨(R u4 Z980 4),(R (R Z5049 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6813,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R (R Z7483 u46 46) u47 47),Z2806,Z2806⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z5140 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1963 102),(R Z6853 u47 47),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u56 Z2883 56) u64 64),Z7567,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4560,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,(R Z5363 u103 103),Z1235,Z1235⟩,⟨Z2182,Z7071,Z2182,Z2182⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7760 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1473,(R Z5780 u124 124),Z1473,Z1473⟩,⟨Z2323,(R Z7198 u46 46),Z2323,Z2323⟩,Z3503⟩,⟨⟨Z773,(R (R (R Z4959 u15 15) u79 79) u91 91),Z773,Z773⟩,⟨(R u65 Z1698 65),Z6735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7385 u47 47),Z2623,Z2623⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z5171,Z1087,Z1087⟩,⟨(R u56 Z2038 56),Z6910,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2940 121),(R Z7619 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4662 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1305,Z5395,Z1305,Z1305⟩,⟨Z2219,Z7098,Z2219,Z2219⟩,⟨Z3263,(R Z7840 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z548 4),(R Z4881 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,(R Z5835 u124 124),Z1508,Z1508⟩,⟨(R Z2397 u78 78),(R Z7261 u46 46),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3591⟩,⟨⟨(R Z887 u50 50),(R (R (R Z5004 u15 15) u79 79) u103 103),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1782,Z6759,Z1782,Z1782⟩,⟨(R u56 Z2671 56),Z7424,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4186,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1125 u118 118),(R Z5220 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2115 121),Z6969,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2982 121),Z7650,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z5481 u91 91),Z1337,Z1337⟩,⟨Z2238,Z7132,Z2238,Z2238⟩,Z3359⟩,⟨⟨(R u68 Z587 68),(R (R Z4916 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1541 96),Z6361,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2481,Z7301,Z2481,Z2481⟩,Z3644⟩,⟨⟨Z941,(R (R Z5027 u15 15) u79 79),Z941,Z941⟩,⟨(R u4 Z1828 4),Z6783,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z7457 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4330 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,Z5285,Z1167,Z1167⟩,⟨(R Z2161 u46 46),Z7043,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3062,(R Z7719 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z422 65),(R Z4792 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z5563 u124 124),Z1394,Z1394⟩,⟨Z2270,(R (R Z7167 u46 46) u47 47),Z2270,Z2270⟩,Z3427⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4937 u15 15) u79 79) u91 91),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z6557 u47 47),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z7348,Z2498,Z2498⟩,Z3727⟩,⟨⟨(R u4 Z987 4),(R (R Z5056 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6823,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7502,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4060 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),Z5148,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6874 u46 46),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2920 57),Z7576,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z250 u38 38),Z4582,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R u121 Z1268 121),Z5373,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z7075,Z2186,Z2186⟩,⟨(R u128 Z3197 128),(R Z7787 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z493,(R Z4860 u78 78),Z493,Z493⟩,⟨Z1481,Z5794,Z1481,Z1481⟩,⟨Z2342,(R Z7223 u46 46),Z2342,Z2342⟩,Z3540⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4965 u15 15) u79 79) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6739,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2645,(R (R Z7392 u46 46) u47 47),Z2645,Z2645⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4118 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,Z5192,Z1095,Z1095⟩,⟨(R u102 Z2067 102),Z6922,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2946,(R (R Z7627 u46 46) u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z335 4),(R Z4726 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,Z5417,Z1316,Z1316⟩,⟨Z2223,Z7108,Z2223,Z2223⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u4 Z557 4),(R Z4888 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,Z5914,Z1518,Z1518⟩,⟨Z2439,(R Z7280 u47 47),Z2439,Z2439⟩,Z3596⟩,⟨⟨(R u114 Z903 114),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1790,Z6767,Z1790,Z1790⟩,⟨(R Z2690 u50 50),(R Z7431 u47 47),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4214,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R Z5261 u103 103),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z6979 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7674 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1342,(R Z5489 u91 91),Z1342,Z1342⟩,⟨Z2242,Z7139,Z2242,Z2242⟩,Z3382⟩,⟨⟨Z595,(R (R Z4921 u15 15) u79 79),Z595,Z595⟩,⟨Z1564,Z6455,Z1564,Z1564⟩,⟨(R u128 Z2486 128),Z7309,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3651⟩,⟨⟨Z966,(R (R (R Z5033 u15 15) u79 79) u124 124),Z966,Z966⟩,⟨(R u4 Z1836 4),Z6787,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7470 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4378 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,Z5296,Z1177,Z1177⟩,⟨Z2166,Z7056,Z2166,Z2166⟩,⟨(R Z3075 u64 64),(R (R Z7727 u46 46) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4805 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1404,Z5570,Z1404,Z1404⟩,⟨Z2290,Z7175,Z2290,Z2290⟩,Z3446⟩,⟨⟨Z653,(R (R Z4943 u15 15) u79 79),Z653,Z653⟩,⟨(R u96 Z1644 96),Z6653,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7357,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3733⟩,⟨⟨(R u68 Z1002 68),Z5074,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6829,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2820 53),Z7516,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4010 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z5081,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1951 102),Z6839,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2847 117),(R Z7528 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4520 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R Z5325 u91 91),Z1182,Z1182⟩,⟨Z2175,Z7061,Z2175,Z2175⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7739,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z459,(R (R Z4815 u78 78) u103 103),Z459,Z459⟩,⟨(R Z1420 u32 32),(R Z5733 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2295,Z7186,Z2295,Z2295⟩,Z3488⟩,⟨⟨Z660,(R (R Z4950 u15 15) u79 79),Z660,Z660⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6719,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 Z2606 114),(R Z7366 u46 46),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4082 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z5158,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1998 u47 47),Z6891,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),Z7588,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u102 Z270 102),Z4624,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1282 u91 91),Z5380,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2193,Z7080,Z2193,Z2193⟩,⟨(R Z3233 u64 64),(R Z7824 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4867 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1497,(R Z5814 u124 124),Z1497,Z1497⟩,⟨Z2375,(R Z7244 u46 46),Z2375,Z2375⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R (R Z4972 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z6744 u46 46),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨Z2658,Z7411,Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,Z5201,Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z6934,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z7643,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z5457 u91 91) u103 103),Z1326,Z1326⟩,⟨Z2230,Z7122,Z2230,Z2230⟩,Z3337⟩,⟨⟨(R u4 Z566 4),(R (R Z4904 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1528 96),Z6140,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7294,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3632⟩,⟨⟨Z922,(R (R Z5016 u15 15) u79 79),Z922,Z922⟩,⟨(R Z1814 u103 103),Z6773,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),(R Z7440 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4246,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,Z5269,Z1146,Z1146⟩,⟨Z2136,(R Z7023 u46 46),Z2136,Z2136⟩,⟨(R u57 Z3013 57),Z7688,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,(R Z4766 u78 78),Z387,Z387⟩,⟨Z1349,(R Z5534 u103 103),Z1349,Z1349⟩,⟨Z2256,(R Z7155 u47 47),Z2256,Z2256⟩,Z3413⟩,⟨⟨Z619,(R (R Z4928 u15 15) u79 79),Z619,Z619⟩,⟨(R u96 Z1581 96),(R Z6519 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2491,(R Z7328 u46 46),Z2491,Z2491⟩,Z3707⟩,⟨⟨(R u4 Z973 4),(R (R Z5040 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6796,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7477,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4041 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5094 u91 91),Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R Z6845 u47 47),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2878 56),(R Z7553 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4546 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),Z5333,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2179,Z7066,Z2179,Z2179⟩,⟨Z3158,(R Z7755 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z476,(R (R Z4849 u78 78) u103 103),Z476,Z476⟩,⟨Z1470,(R Z5765 u124 124),Z1470,Z1470⟩,⟨(R (R Z2319 u46 46) u47 47),Z7193,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3498⟩,⟨⟨Z669,(R (R (R Z4956 u15 15) u79 79) u91 91),Z669,Z669⟩,⟨(R u1 Z1663 1),Z6732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7381,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4096 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,Z5165,Z1070,Z1070⟩,⟨Z2030,(R Z6898 u47 47),Z2030,Z2030⟩,⟨(R u121 Z2934 121),Z7599,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,Z4644,Z304,Z304⟩,⟨Z1299,Z5388,Z1299,Z1299⟩,⟨(R Z2215 u47 47),Z7087,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 Z3245 128),(R Z7834 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4875 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1505,Z5822,Z1505,Z1505⟩,⟨(R u102 Z2382 102),(R Z7254 u47 47),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3582⟩,⟨⟨Z864,(R (R Z4978 u15 15) u79 79),Z864,Z864⟩,⟨(R u114 (R u102 Z1755 102) 114),Z6751,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨(R Z2663 u113 113),(R Z7419 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4159,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1116,(R Z5215 u91 91),Z1116,Z1116⟩,⟨(R u57 Z2100 57),Z6961,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2979 121),Z7647,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4741 u15 15) u78 78) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R Z5474 u91 91),Z1331,Z1331⟩,⟨Z2235,Z7126,Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u68 Z581 68),(R (R Z4911 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,(R Z6277 u46 46),Z1535,Z1535⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7298,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3639⟩,⟨⟨Z935,(R (R Z5022 u15 15) u79 79),Z935,Z935⟩,⟨(R u4 Z1822 4),Z6780,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z7448,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,Z5278,Z1161,Z1161⟩,⟨(R Z2157 u46 46),(R Z7034 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),Z7699,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4782 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,Z5552,Z1364,Z1364⟩,⟨Z2266,Z7161,Z2266,Z2266⟩,Z3422⟩,⟨⟨Z645,(R (R (R Z4934 u15 15) u79 79) u124 124),Z645,Z645⟩,⟨(R (R Z1605 u79 79) u91 91),Z6545,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2495,Z7338,Z2495,Z2495⟩,Z3722⟩,⟨⟨(R u4 Z982 4),(R (R Z5050 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z6814 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7484 u46 46),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4052 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1033 53),(R Z5141 u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u102 Z1965 102),(R Z6865 u46 46),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2914 57),Z7568,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z225,Z4562,Z225,Z225⟩,⟨(R u57 Z1239 57),(R Z5365 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z7072,Z2183,Z2183⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7764 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z490,(R (R Z4857 u78 78) u103 103),Z490,Z490⟩,⟨Z1476,(R Z5787 u124 124),Z1476,Z1476⟩,⟨Z2325,Z7200,Z2325,Z2325⟩,Z3505⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4961 u15 15) u79 79) u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z6736,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z7386,Z2634,Z2634⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5173,Z1088,Z1088⟩,⟨(R u56 Z2040 56),(R Z6914 u47 47),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2941 121),Z7621,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4666,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1310,Z5396,Z1310,Z1310⟩,⟨Z2220,(R Z7103 u46 46),Z2220,Z2220⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z7843 u46 46) u47 47),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4882 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,(R Z5836 u124 124),Z1509,Z1509⟩,⟨Z2428,(R Z7275 u47 47),Z2428,Z2428⟩,Z3593⟩,⟨⟨(R Z888 u50 50),(R (R (R Z5005 u15 15) u79 79) u103 103),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1787,(R Z6760 u46 46),Z1787,Z1787⟩,⟨(R u56 Z2673 56),Z7428,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4190,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u118 118),Z5228,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2117 121),Z6972,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2999,(R Z7656 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R Z5483 u91 91),Z1338,Z1338⟩,⟨Z2239,(R Z7133 u46 46),Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1544,Z6381,Z1544,Z1544⟩,⟨(R u128 Z2483 128),Z7302,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3645⟩,⟨⟨Z942,(R (R Z5028 u15 15) u79 79),Z942,Z942⟩,⟨(R u4 Z1831 4),Z6784,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z7458 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4358 u91 91) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1172,(R Z5289 u124 124),Z1172,Z1172⟩,⟨(R Z2162 u46 46),Z7051,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3072,(R Z7720 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z424 65),(R Z4794 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1396,Z5564,Z1396,Z1396⟩,⟨Z2272,(R Z7168 u46 46),Z2272,Z2272⟩,Z3428⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4938 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6561,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2499 128),(R Z7349 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3729⟩,⟨⟨(R u4 Z989 4),Z5057,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6824,Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R Z7508 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z3898 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z5149,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6875 u47 47),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z2921 57),Z7578,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z251 u38 38),Z4586,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u121 Z1270 121),Z5374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z7076,Z2187,Z2187⟩,⟨(R u128 Z3200 128),(R Z7788 u47 47),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z509,(R Z4861 u78 78),Z509,Z509⟩,⟨Z1485,Z5795,Z1485,Z1485⟩,⟨Z2344,Z7225,Z2344,Z2344⟩,Z3547⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4968 u15 15) u79 79) u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1736 u50 50),Z6740,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2646,(R Z7393 u46 46),Z2646,Z2646⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4119 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z5194,Z1098,Z1098⟩,⟨(R u102 Z2071 102),Z6923,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2947 57),Z7633,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4730,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,(R Z5424 u91 91),Z1317,Z1317⟩,⟨Z2224,Z7112,Z2224,Z2224⟩,Z3317⟩,⟨⟨(R u4 Z560 4),(R Z4896 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,Z5934,Z1519,Z1519⟩,⟨(R Z2448 u103 103),(R Z7283 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3602⟩,⟨⟨(R u114 Z905 114),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1793,Z6768,Z1793,Z1793⟩,⟨(R u114 Z2695 114),Z7432,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4228,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1132,(R Z5263 u103 103),Z1132,Z1132⟩,⟨(R u121 Z2125 121),Z6995,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R Z7675 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4752 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1343,(R Z5492 u91 91),Z1343,Z1343⟩,⟨Z2243,(R Z7141 u46 46),Z2243,Z2243⟩,Z3384⟩,⟨⟨Z599,(R (R (R Z4922 u15 15) u79 79) u91 91),Z599,Z599⟩,⟨Z1566,Z6456,Z1566,Z1566⟩,⟨Z2487,Z7310,Z2487,Z2487⟩,Z3680⟩,⟨⟨(R Z967 u91 91),(R (R Z5034 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6788,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z7472,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4382,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R Z5310 u124 124),Z1178,Z1178⟩,⟨Z2169,Z7057,Z2169,Z2169⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7730 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4806 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1409,Z5571,Z1409,Z1409⟩,⟨(R Z2291 u124 124),Z7178,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3469⟩,⟨⟨Z654,(R (R Z4944 u15 15) u79 79),Z654,Z654⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6673 u46 46),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7358 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3735⟩,⟨⟨(R u68 Z1004 68),(R Z5077 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6833,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2821 53),(R Z7518 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3978 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27261 ok27261)
