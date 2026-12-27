import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s29931 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94560953008135) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 126451891093532) (lf 15503532199) (lf 15503532199)) (node (lf 5302231115) (lf 9298185947122674466894) (lf 5302231115) (lf 5302231115)) (node (lf 1958095) (lf 7969786150348663422988) (lf 1958095) (lf 1958095))) (node (node (lf 9597722763) (lf 963869285364187188) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 8043618181331607306286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 139646433427552) (lf 14027448465) (lf 14027448465)) (node (lf 8523800679) (lf 140747823890458) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1026938371710943318) (lf 14161191059) (lf 14161191059)) (node (lf 16577257623) (lf 7896134304032744914996) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825607806998102042) (lf 1022407285701640218) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 972881979425620030) (lf 3195157) (lf 3195157))) (node (node (lf 2214830107) (lf 981883680853491740) (lf 2214830107) (lf 2214830107)) (node (lf 1441185969377509408) (lf 9298122885732774887482) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273498665) (lf 1044959920871243838) (lf 57731273498665) (lf 57731273498665)) (lf 3424599))) (node (node (node (lf 1335435) (lf 8926167068) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 837764094328520748) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 1144034160575987796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248886993) (lf 140752253468686) (lf 17248886993) (lf 17248886993))) (node (node (lf 81000834017453136398098436) (lf 1035930177802911802) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 9371873826633658515502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 1022407284762116108) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1040507) (lf 7969876233336327274528) (lf 1040507) (lf 1040507))) (node (node (lf 98966248267908) (lf 139647037456480) (lf 98966248267908) (lf 98966248267908)) (node (lf 4228341787) (lf 9298122882434240004148) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701915) (lf 1022421579755667488) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 1153040265822011472) (lf 3326241) (lf 3326241))) (node (node (lf 12819062927) (lf 1135009369000722460) (lf 12819062927) (lf 12819062927)) (node (lf 125907840311491) (lf 9371972912422530613306) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971)) (lf 3440993))) (node (node (node (lf 319495) (lf 138547525812252) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 94564443127852) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 981902374564741206) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 8560009907512451268628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13892706443) (lf 1135019265344110668) (lf 13892706443) (lf 13892706443)) (node (lf 1482931) (lf 9298140893534214635566) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 1022408384407977998) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054703836) (lf 1153018272636338212) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214797335) (lf 1144052852743716988) (lf 2214797335) (lf 2214797335)) (node (lf 434221) (lf 1144013269855305780) (lf 434221) (lf 434221)) (node (lf 12986944728738332016672) (lf 1022431475628900388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473723)) (node (node (lf 2617548835) (lf 1035941170838618140) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 8043744298613848326220) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 5903597691702104670220) (lf 1859787) (lf 1859787)) (lf 3391851))) (node (node (node (lf 1187973) (lf 810743599364210734) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 9371981911925203976236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656526) (lf 1026940568519573594) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389599349) (lf 7969714098252183502870) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715087) (lf 117656670355540) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 7896044232040197341236) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769429) (lf 1022435872601735188) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567))) (node (node (lf 12416458905) (lf 918829986595848220) (lf 12416458905) (lf 12416458905)) (node (lf 1564859) (lf 8486430117691059191866) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229092) (lf 124809335144496) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357)) (node (node (lf 125906229436579) (lf 1144031961552699420) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 113256140800078) (lf 7047028805) (lf 7047028805)) (node (lf 1941677) (lf 5903651734897633214476) (lf 1941677) (lf 1941677)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 95660598853639) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 139646433427484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 9371981930616901648462) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 8560226075896518934540) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 1026919677798285319) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 837765196256067630) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 1135032458745413732) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 6789194540624220913696) (lf 17114783959) (lf 17114783959))) (node (node (lf 7748434236364146507923) (lf 117656670634070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675349635222) (lf 9371873829932193398836) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020867820241050) (lf 1022421579353014298) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227927) (lf 140750239809598) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 98964099989532) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 8486484160886587736122) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 124809335308356) (lf 66527500738601) (lf 66527500738601)) (lf 3227993))) (node (node (node (lf 1597603) (lf 117656804573212) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 8486340038001930223660) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 138546787385428) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153052362330144976) (lf 5903651739295679725588) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 918813498284261508) (lf 102263642062906) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719377) (lf 95665565368366) (lf 3288719377) (lf 3288719377)) (node (lf 12544308434414017740820) (lf 1022421578413490188) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 990906277968871456) (lf 2089211) (lf 2089211))) (node (node (lf 1252047977019793414) (lf 1144039658604183652) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 102816351084699) (lf 8486484157588052852788) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938767) (lf 1022435873407041568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 120960775340120) (lf 3309861) (lf 3309861))) (node (node (lf 104464343318678) (lf 963882476215304220) (lf 104464343318678) (lf 104464343318678)) (node (lf 1026930679425286276) (lf 1135009369001230394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 1044959922616074328) (lf 909355) (lf 909355)) (lf 3375461))) (node (node (node (lf 1368199) (lf 810742499852582956) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 8043744281021662281772) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 1135024762163822678) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 7969876226739257507860) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 963883579015348302) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 8486529190285791756334) (lf 1532083) (lf 1532083)) (node (lf 135804116066455) (lf 124809334865934) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 140748494979108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410069) (lf 837764092583575580) (lf 3825410069) (lf 3825410069)) (node (lf 1024045) (lf 7896125300132025040954) (lf 1024045) (lf 1024045)) (node (lf 843875) (lf 140752723410980) (lf 843875) (lf 843875)) (lf 3522881)) (node (node (lf 11476983971) (lf 119852807913500) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 9371909871923351961676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 5903624713299868942348) (lf 1663147) (lf 1663147)) (lf 3482023))) (node (node (node (lf 1253521) (lf 963865986829303854) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 6862999539014284247086) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 9298185953719744233562) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566565) (lf 972859989193064470) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 8926265428) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 8486340042399976734772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103972048137830297584074776) (lf 140752723279892) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 120958090985520) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 981880382318559260) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 963872580610719802) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 140749300523056) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 6641602578041397330052) (lf 119854821228572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 8043744299713359953998) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 1153006176397639692) (lf 16980484301) (lf 16980484301)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 98959536390151) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 8412499018511429255212) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 117654187327572) (lf 13893198019) (lf 13893198019)) (node (lf 17248936169) (lf 140746884366348) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624369291) (lf 927843786880041018) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 8412634127599762243630) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1144040757646000230) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 1153018272367902752) (lf 2023639) (lf 2023639))) (node (node (lf 83417800140907063963435012) (lf 1144031962022789206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639541) (lf 1026919677798547508) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766861) (lf 1022435873004388378) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162395) (lf 8560262135479863541828) (lf 3162395) (lf 3162395))) (node (node (lf 10805797015) (lf 927843783054671900) (lf 10805797015) (lf 10805797015)) (node (lf 1613893) (lf 1026922976333529146) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1022431477910601798) (lf 15638257893) (lf 15638257893)) (lf 3391835))) (node (node (node (lf 303109) (lf 125353251864604) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 918828887621337132) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 126451891093588) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362061512880) (lf 6125039689778361270292) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1171471) (lf 1135009369739460666) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 8412679163596036030510) (lf 11879702673) (lf 11879702673)) (node (lf 52232775720983) (lf 1022435872064864268) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 972865486751203360) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14429659287) (lf 1135033558256893957) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 1026919677798645812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756520526) (lf 140752723378208) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227943) (lf 17181671518) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 1035940071326973980) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 9298086866831360507980) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 127558584336488) (lf 1958125) (lf 1958125)) (lf 3506533))) (node (node (node (lf 598033) (lf 94566926155820) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 9371909854331165917228) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 9298185951520720978006) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 972858889681436692) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 1026933973664432206) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 9298194936729743179822) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 1022405086275698708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 828759094768107568) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5973155865) (lf 94564442800156) (lf 5973155865) (lf 5973155865)) (node (lf 8389042205) (lf 918836586618650682) (lf 8389042205) (lf 8389042205)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747)) (lf 3342661)) (node (node (lf 55528357437477) (lf 138546787287068) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 1144026463994642508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645)) (lf 3252619))) (node (node (node (lf 1646745) (lf 1135002771930857479) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907596) (lf 8043591159733843034158) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 1135026961187274842) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852433461) (lf 7674566195271317061658) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027202705) (lf 138547391594580) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 918833285667848244) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311374549144) (lf 1022424877619511318) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 1153049059767681072) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 95665565057052) (lf 12550627475) (lf 12550627475)) (node (lf 516129) (lf 102262635135034) (lf 516129) (lf 516129)) (node (lf 135805324288199) (lf 1022431476971077688) (lf 135805324288199) (lf 135805324288199)) (lf 3342673)) (node (node (lf 8412526040113757855876) (lf 126450683084828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 9371909873022863589454) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 7674566187574735667212) (lf 8523735143) (lf 8523735143)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 102258473926663) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 8043591158634331406380) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1144031961552699476) (lf 14698504331) (lf 14698504331)) (node (lf 15906709681) (lf 7969714093854136991758) (lf 15906709681) (lf 15906709681))) (node (node (lf 42334217805837) (lf 963872583899070522) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 8043708253324154880046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1022398488668962828) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466033208) (lf 828750298675085344) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99516071190675) (lf 1144034161180262490) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 1144013269855010868) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 1022407286104293408) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178785) (lf 140750642462788) (lf 3178785) (lf 3178785))) (node (node (lf 12819112087) (lf 102261024309276) (lf 12819112087) (lf 12819112087)) (node (lf 97926090784102505085681668) (lf 1144016568389992506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241449) (lf 1044959921408114758) (lf 15638241449) (lf 15638241449)) (lf 3277151))) (node (node (node (lf 1351813) (lf 8053293061) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 8043708252224643252268) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 139646433427540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 7674566191972782178324) (lf 974931) (lf 974931))) (node (node (lf 9961593105863934074886) (lf 963882479503720524) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466419) (lf 981880382721572910) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 140752723214348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345131228) (lf 140752253616160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 1144040758250029158) (lf 14429642899) (lf 14429642899)) (node (lf 1024059) (lf 1144013269855109172) (lf 1024059) (lf 1024059)) (node (lf 53332287299617) (lf 1022418281489170468) (lf 53332287299617) (lf 53332287299617)) (lf 3440943)) (node (node (lf 6509830169) (lf 963883575726948380) (lf 6509830169) (lf 6509830169)) (node (lf 113812943986883) (lf 1035940071327039564) (lf 113812943986883) (lf 113812943986883)) (node (lf 1958115) (lf 127558583386206) (lf 1958115) (lf 1958115)) (lf 3457383))) (node (node (node (lf 1187975) (lf 94566926450732) (lf 1187975) (lf 1187975)) (node (lf 3020201997) (lf 94566053838892) (lf 3020201997) (lf 3020201997)) (node (lf 131405532684431) (lf 9371981935014948159574) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 6051252714582900473878) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1135020364117164039) (lf 3288604689) (lf 3288604689)) (node (lf 3825639445) (lf 9372080992216517935150) (lf 3825639445) (lf 3825639445)) (node (lf 53332287348821) (lf 1022418280415428628) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 7969876242132420296752) (lf 17249059068) (lf 17249059068))) (node (node (lf 14563877015) (lf 1135001672419213340) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 88255274414891845003001860) (lf 1026938369496236060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1135019264605880396) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 666609716973174796) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 918833285130780679) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 9371756733043346669614) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632368042000) (lf 1144039658134208608) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 138554908639412) (lf 1153009475872096282) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1812127763) (lf 981902375571374166) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 8412634130898297126964) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844703002698) (lf 124809334931478) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 972878680890736696) (lf 3244303) (lf 3244303))) (node (node (lf 14698373275) (lf 918833285130780700) (lf 14698373275) (lf 14698373275)) (node (lf 466993) (lf 963872581281824826) (lf 466993) (lf 466993)) (node (lf 9076870068535266394278) (lf 1044959920468590648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749)) (node (node (lf 88859811084653856798556166) (lf 1035953265466703900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 9371927887421373104206) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 8560009903114404757516) (lf 8523735087) (lf 8523735087)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 94567060045852) (lf 90119) (lf 90119)) (node (lf 11745419427) (lf 1135033558256893980) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 9371972923417646891086) (lf 6107537483) (lf 6107537483)) (node (lf 1958063) (lf 1153018271025725452) (lf 1958063) (lf 1958063))) (node (node (lf 10403029131) (lf 98964972765236) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 837765194645454894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 1144052852273938528) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1026938371845161046) (lf 10403111059) (lf 10403111059)) (node (lf 855785096216887446) (lf 8043708256622689763380) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 121510733439131) (lf 1022408385213284378) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277077) (lf 1153040264614051902) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 98962489376796) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9371909862027747311674) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 1022425980218163268) (lf 66527500755017) (lf 66527500755017)) (lf 3473751))) (node (node (node (lf 1597579) (lf 5637373959) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 8043618180232095678508) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 125351037239380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248886961) (lf 1044913185855619086) (lf 17248886961) (lf 17248886961))) (node (node (lf 112711552835723) (lf 1035930175722176519) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 963865983540953134) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1022408384273760268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007707) (lf 1153029267484344352) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1035953267547095140) (lf 1237015) (lf 1237015)) (node (lf 3959840795) (lf 9371909858729212428340) (lf 3959840795) (lf 3959840795)) (node (lf 53332690001999) (lf 1022424878290599968) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178789) (lf 120960238469200) (lf 3178789) (lf 3178789))) (node (node (lf 12819030159) (lf 1144016568389681180) (lf 12819030159) (lf 12819030159)) (node (lf 125907840344261) (lf 1035930176930496570) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 140752723771472) (lf 909411) (lf 909411)) (lf 3473761))) (node (node (node (lf 581639) (lf 139646903238684) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 94566053740588) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 9298140915524447191126) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 1153009475469443092) (lf 2023669) (lf 2023669))) (node (node (lf 113811198697611) (lf 1144026464464650316) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 95665565466670) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7969876235535350530084) (lf 2089087) (lf 2089087))) (node (node (lf 3825410071) (lf 1144052852877934716) (lf 3825410071) (lf 3825410071)) (node (lf 434205) (lf 9372080995515052818484) (lf 434205) (lf 434205)) (node (lf 1585320401054597152) (lf 1022435873675477028) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506491)) (node (node (lf 3422871587) (lf 113257751363612) (lf 3422871587) (lf 3422871587)) (node (lf 127007486173379) (lf 963882476886474828) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 7674485122781442850828) (lf 1859755) (lf 1859755)) (lf 3457387))) (node (node (node (lf 1253509) (lf 837765192095219717) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 1135001672419835948) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416623758) (lf 119854821277786) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131109) (lf 720658410059857942) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 117656804573268) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 8043618184630142189620) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769369) (lf 124809334915092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 1153035865627951152) (lf 3383707) (lf 3383707))) (node (node (lf 14563942553) (lf 927837185984806940) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 927843785873408058) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490125)) (node (node (lf 99517413531813) (lf 119853210615836) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 113257751412814) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 7674539165976971395084) (lf 16980484325) (lf 16980484325)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 95666571690012) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1144052852273938460) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1135020364117508174) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 990910674673270796) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 98964972961844) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 9297996778346138517550) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 1144039658134372452) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 7969786161343779700768) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 117656804851798) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 963869282075836468) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126020867820175514) (lf 1022424877887946778) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277079) (lf 7969885260326791331908) (lf 3277079) (lf 3277079))) (node (node (lf 2214830101) (lf 1135006070465789980) (lf 2214830101) (lf 2214830101)) (node (lf 13624729795) (lf 981886981401952314) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 124807723860036) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 119855827861532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 837764096744439852) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 139646433230932) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153052362330144944) (lf 7674539170375017906196) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7527046280383705464964) (lf 1135009369000722437) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1135002771931168814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486509076) (lf 1022424876948422668) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056411) (lf 8560226086891635212320) (lf 2056411) (lf 2056411))) (node (node (lf 1252047976952643590) (lf 1144039658134208519) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126004372998078634) (lf 981883682867068980) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451415) (lf 124809335013408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326245) (lf 140752254074968) (lf 3326245) (lf 3326245))) (node (node (lf 104464343318670) (lf 981896874993221660) (lf 104464343318670) (lf 104464343318670)) (node (lf 1026932878448541828) (lf 1144016568390189114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811083) (lf 140752723837016) (lf 811083) (lf 811083)) (lf 3391845))) (node (node (node (lf 1630343) (lf 837764097616855084) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 963864884700430380) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 1144031961552781398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 882786897133862932) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 981897977524863054) (lf 1140973581) (lf 1140973581)) (node (lf 1466531) (lf 9298185929530488422446) (lf 1466531) (lf 1466531)) (node (lf 1108004270019068102) (lf 1044959917650018318) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544365527102) (lf 1153018272770555942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893717) (lf 94563637493788) (lf 5972893717) (lf 5972893717)) (node (lf 1024029) (lf 8043699252721969889338) (lf 1024029) (lf 1024029)) (node (lf 1876195) (lf 1022418281623388198) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 12013887651) (lf 6443139100) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 981896877006602316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 6493920523659648335884) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391859))) (node (node (node (lf 1384593) (lf 95666437881902) (lf 1384593) (lf 1384593)) (node (lf 792728653582860428) (lf 7600869301964008489006) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1035947769116541018) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566549) (lf 140752253534230) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940557) (lf 6443139079) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 837768494790950964) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564376776) (lf 1022405086409916438) (lf 14564376776) (lf 14564376776)) (node (lf 3260681) (lf 140752253747248) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707979) (lf 95663954444316) (lf 50031738707979) (lf 50031738707979)) (node (lf 2089151) (lf 981886979388637242) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798886) (lf 140754334122032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)) (node (node (lf 8412490009117514285188) (lf 1135026961187029020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 963883576398102606) (lf 14027399367) (lf 14027399367)) (node (lf 16980484269) (lf 6493974566855176880140) (lf 16980484269) (lf 16980484269)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 98965106622492) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 6862999537914772619308) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 1035945568885194836) (lf 14698537163) (lf 14698537163)) (node (lf 17248936145) (lf 7969660050658608447502) (lf 17248936145) (lf 17248936145))) (node (node (lf 7453250302387237781643) (lf 102263507550266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 918829989548884014) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 9372081023002843512934) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 7674674284960909033504) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980732527781374738436) (lf 1144031962157006934) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 1035926877187506228) (lf 8120639529) (lf 8120639529)) (node (lf 138553297944780) (lf 124809334964250) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195163) (lf 1153040265016705092) (lf 3195163) (lf 3195163))) (node (node (lf 10805797007) (lf 102260219002908) (lf 10805797007) (lf 10805797007)) (node (lf 55530505150531) (lf 1035930175722487866) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638257865) (lf 1022435875957178438) (lf 15638257865) (lf 15638257865)) (lf 3440987))) (node (node (node (lf 565253) (lf 125351036682247) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 7896125292435443646508) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 1135033558256894036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153051262549885104) (lf 6493974571253223391252) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 43433863553039) (lf 1144016568860000314) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 963865985822670894) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 124809334849548) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719069) (lf 8560262115688654241824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429659287) (lf 1135033558861054054) (lf 14429659287) (lf 14429659287)) (node (lf 483381) (lf 1035926877187604532) (lf 483381) (lf 483381)) (node (lf 53332690018385) (lf 140754333990944) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 140753058463838) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777241) (lf 112158239719452) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 963882476215369804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 17181671523) (lf 1941731) (lf 1941731)) (lf 3359079))) (node (node (node (lf 335897) (lf 963864887183458348) (lf 335897) (lf 335897)) (node (lf 3288703013) (lf 981879283209945132) (lf 3288703013) (lf 3288703013)) (node (lf 114912858267791) (lf 9371972927815693402198) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056419) (lf 120956211937300) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1035941172919189582) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 9371981913024715604014) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1022407285298987028) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153061709118554302) (lf 1153022671488221232) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10268893333) (lf 1026915279751708700) (lf 10268893333) (lf 10268893333)) (node (lf 8388976669) (lf 9298077849736501100602) (lf 8388976669) (lf 8388976669)) (node (lf 57731139018789) (lf 1022435873809694758) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 55528894341157) (lf 139646433132572) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613)) (lf 3375481))) (node (node (node (lf 1646761) (lf 837768495663366196) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 810743596881182766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 1144034160576233562) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 7969714100451206758426) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 138547525812308) (lf 1204243) (lf 1204243)) (node (lf 12819308723) (lf 7896125296833490157620) (lf 12819308723) (lf 12819308723)) (node (lf 119311374549144) (lf 1022425977131155478) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244301) (lf 1153025970560024632) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 1135002771930857500) (lf 14698111123) (lf 14698111123)) (node (lf 4228325425) (lf 1135009369000935482) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 1022435875017654328) (lf 128108608413863) (lf 128108608413863)) (lf 3375445)) (node (node (lf 1368103) (lf 8053850140) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 981897974907617358) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 7969714092754625363980) (lf 7449927759) (lf 7449927759)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 102263641554972) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 810742497369554988) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 119853210615892) (lf 1679437) (lf 1679437)) (node (lf 17248919761) (lf 720654012013346830) (lf 17248919761) (lf 17248919761))) (node (node (lf 80999653353768227677749252) (lf 102263507648570) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 8412643134799017001006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 1022399588180606988) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 1153022670414479392) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 810731505810817156) (lf 126452897726560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 8043744285419708792884) (lf 12416622745) (lf 12416622745)) (node (lf 16913244364) (lf 1022408385615937568) (lf 16913244364) (lf 16913244364)) (node (lf 3211553) (lf 140750776680518) (lf 3211553) (lf 3211553))) (node (node (lf 12819112079) (lf 1026922976333217820) (lf 12819112079) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 8486529196882861523002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 1022435876628267088) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163))) (node (node (node (lf 1613957) (lf 8926461980) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 9371873825534146887724) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1144052852273938516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7969714097152671875092) (lf 974899) (lf 974899))) (node (node (lf 96216999387275) (lf 112159112298572) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959857203) (lf 8412697177994545545262) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1022399588314824718) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153060609606975724) (lf 140748226543648) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1761431) (lf 138546787581957) (lf 1761431) (lf 1761431)) (node (lf 3959857197) (lf 1026919679140855860) (lf 3959857197) (lf 3959857197)) (node (lf 1585320401457315920) (lf 1022421580024102948) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457327)) (node (node (lf 6509830161) (lf 981897974504865820) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 112158239785036) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056431) (lf 17181728862) (lf 2056431) (lf 2056431)) (lf 3309929))) (node (node (node (lf 1253511) (lf 1135001673023848492) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 1135001672419639340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071971074416656582) (lf 1135024762164019286) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1728691) (lf 6125039690877872898070) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1135020364855738446) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 7527109350565335220276) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 1022424877485293588) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 1153029268558086192) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 1144008871808172060) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 1022424879364341808) (lf 134705812644037) (lf 134705812644037)) (lf 3342663)) (node (node (lf 88255274414894044227608580) (lf 1035945568885194780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 1144026463994839116) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 8559955859918876213260) (lf 1941733) (lf 1941733)) (lf 3473785))) (node (node (node (lf 1812045835) (lf 927840488210939956) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 7600896323561772761134) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 126451891093600) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 1153018271965249562) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 117654187327493) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 918833288083767348) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844703002650) (lf 124804636852246) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 140752253812792) (lf 3260687) (lf 3260687))) (node (node (lf 981886983751221386) (lf 927840484519739420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 466977) (lf 8412679170193105797178) (lf 466977) (lf 466977)) (node (lf 9076870067985174806694) (lf 140752723574840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133)) (node (node (lf 10847144904496058220550) (lf 125352379449372) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143177) (lf 1135020364117311566) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 1153009474932572172) (lf 7449731119) (lf 7449731119)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 95660598853637) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 1144040757645852700) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 1035941172046774350) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 7305793435686459179020) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 98965106982964) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8412553062806469427246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432081) (lf 9298194966416557129828) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 7969741125347505913888) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 1035945570965700694) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270054) (lf 927840485727911988) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 121510733373595) (lf 1022413882771505178) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 120959030509630) (lf 3162391) (lf 3162391))) (node (node (lf 1946378261) (lf 1026919677798285340) (lf 1946378261) (lf 1946378261)) (node (lf 13356277955) (lf 981886979791339578) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 1022431477776384068) (lf 66527500754985) (lf 66527500754985)) (lf 3490135))) (node (node (node (lf 1335443) (lf 117653515763717) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 837764095133827116) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 126450683084884) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638077617) (lf 5903633724897170210836) (lf 15638077617) (lf 15638077617))) (node (node (lf 112711552868493) (lf 1035930177937129530) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 95663954755630) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 1022413881831981068) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007675) (lf 7969885240535582031904) (lf 1007675) (lf 1007675))) (node (node (lf 1252013892092182534) (lf 1035953267681312868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 94905178124557991190806554) (lf 981883681256456244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 1022425977802244128) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 140752254009424) (lf 3195173) (lf 3195173))) (node (node (lf 855771900466610318) (lf 927853678659469340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 918844288368394372) (lf 9298194943326812946490) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007727) (lf 124809335472216) (lf 1007727) (lf 1007727)) (lf 3490145))) (node (node (node (lf 1171591) (lf 139647037456412) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 1135001672419541036) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 9371927891819419615318) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056437) (lf 6789194534027151147028) (lf 2056437) (lf 2056437))) (node (node (lf 13892968591) (lf 113258623828046) (lf 13892968591) (lf 13892968591)) (node (lf 12148170915) (lf 1135002771931267118) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1022424877082640398) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902529118) (lf 1153040262869221412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893719) (lf 783720896249823260) (lf 5972893719) (lf 5972893719)) (node (lf 1024053) (lf 7600977394952135344186) (lf 1024053) (lf 1024053)) (node (lf 1859683) (lf 124809335046180) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 11208532131) (lf 1144027563506122780) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 963882478497087564) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 7969633027961332547596) (lf 2056395) (lf 2056395)) (lf 3506539))) (node (node (node (lf 1384581) (lf 837765197128482862) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 1144008871808794668) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071970524325265550) (lf 1135026961187078234) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131093) (lf 1153018271696814102) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940559) (lf 119855693643860) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 837768493180338228) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 124804502634516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 972874282844225584) (lf 3178761) (lf 3178761))) (node (node (lf 14564139161) (lf 95663149137948) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 9298086856935755857978) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 140749300326448) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 125906229469349) (lf 1026940568519524380) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1135020364117213262) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 7969687071156861091852) (lf 15906676941) (lf 15906676941)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 98959536390149) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 7600842279266732589100) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1144027563506466894) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 1153040261258608652) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 1135006071070359604) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 9371783754641110941742) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 9372081021903331885156) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 990888685782564896) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 1135024762768031830) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989973884518550) (lf 981883680853753908) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224362949183415074970) (lf 1022425977399590938) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 1153035866970128452) (lf 3293463) (lf 3293463))) (node (node (lf 2214830093) (lf 1144013269854748700) (lf 2214830093) (lf 2214830093)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757367775272) (lf 1044959921273897028) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342681))) (node (node (node (lf 106501) (lf 8926265372) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 9297996777246626889772) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 125352379449428) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469257216176) (lf 990876590349172756) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 918828891447050372) (lf 1135009369605242938) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 8043744282121173909550) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 1022425976460066828) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 1153035864554209312) (lf 2056379) (lf 2056379))) (node (node (lf 118207768879251) (lf 126452763656294) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998078618) (lf 9298140896832749518900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451407) (lf 124805307940896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 140751984640088) (lf 3162407) (lf 3162407))) (node (node (lf 104464343285902) (lf 112156629106716) (lf 104464343285902) (lf 104464343285902)) (node (lf 1026932878649892996) (lf 9372080998813587701818) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 140754334449752) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 204817) (lf 918828890909671468) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 963864886311043116) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 8486529212276024311894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023651) (lf 936830092662407188) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 113258623926350) (lf 2214731791) (lf 2214731791)) (node (lf 1466515) (lf 9371972905825460846638) (lf 1466515) (lf 1466515)) (node (lf 972895731106496662) (lf 140752723230734) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 115457101795695841518534718) (lf 1044926379995152422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825475609) (lf 963864884028997660) (lf 3825475609) (lf 3825475609)) (node (lf 3557138461) (lf 918836585008037946) (lf 3557138461) (lf 3557138461)) (node (lf 1892579) (lf 1022424878693253158) (lf 1892579) (lf 1892579)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 125351037141020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 9298140910026889052236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 1646737) (lf 95666572099630) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907620) (lf 810743596075876398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395921) (lf 9298194960918998990938) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564565) (lf 1044917583902130198) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879587985) (lf 8053751815) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 9297996781644673400884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1022407285433204758) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293449) (lf 1044931877553291312) (lf 3293449) (lf 3293449))) (node (node (lf 10404224881745549475850) (lf 1026916379263352860) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325167) (lf 102261024522298) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1022424879901212728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 1144034160575987740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 963883578008715342) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 6789122472035066576908) (lf 15906480301) (lf 15906480301)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 102258473926661) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 7527082324569524437036) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 117655797940308) (lf 13893197963) (lf 13893197963)) (node (lf 17248936113) (lf 6124994650483552600078) (lf 17248936113) (lf 17248936113))) (node (node (lf 1155085) (lf 102263641767994) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 9298077843139431333934) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 1144052852273938552) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 7969822190140798730272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 119855693693018) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639513) (lf 98964100251700) (lf 8120639513) (lf 8120639513)) (node (lf 14832845004) (lf 124804905287706) (lf 14832845004) (lf 14832845004)) (node (lf 3244315) (lf 120959433162820) (lf 3244315) (lf 3244315))) (node (node (lf 12819112091) (lf 963872580610506780) (lf 12819112091) (lf 12819112091)) (node (lf 55531042021443) (lf 102262635233338) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257833) (lf 124809335324742) (lf 15638257833) (lf 15638257833)) (lf 3473755))) (node (node (node (lf 1155205) (lf 126450682527751) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 918828888426643500) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1144040757645852756) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 9961448974183116652550) (lf 1144016568994218042) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 9298122879135705120814) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 124803965763596) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224653533) (lf 1153040262600785952) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237139) (lf 1135033558256893959) (lf 1237139) (lf 1237139)) (node (lf 483373) (lf 98964100350004) (lf 483373) (lf 483373)) (node (lf 53332690018337) (lf 1022408385884373028) (lf 53332690018337) (lf 53332690018337)) (lf 3309863)) (node (node (lf 53328528777233) (lf 1144026463994478620) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217785703672605851654) (lf 112156629172300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 17181728988) (lf 1941707) (lf 1941707)) (lf 3408231))) (node (node (node (lf 598057) (lf 981879285692973100) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 981879284820557868) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 1035945570093285462) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 140752253517844) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 113258624122958) (lf 3288473613) (lf 3288473613)) (node (lf 3557187605) (lf 1135002771931463726) (lf 3557187605) (lf 3557187605)) (node (lf 1108003719927611542) (lf 1022408384810631188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1148555360443678910) (lf 7969849220534656024624) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805780631) (lf 1035922479140667420) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 9371864826031473524794) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 124809335062566) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 981902372551442460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 9298194953222417596492) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 7969660049559096819724) (lf 8389501005) (lf 8389501005)) (lf 3408249))) (node (node (node (lf 7379454317793767374980) (lf 918833285130780677) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 8486313017503677579310) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292496) (lf 9372081016405773746266) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980549813) (lf 990879889286758426) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 139646903238740) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 8043699249423435006004) (lf 12819308711) (lf 12819308711)) (node (lf 14564262040) (lf 1022431474689376278) (lf 14564262040) (lf 14564262040)) (node (lf 3162383) (lf 7969930289725995352120) (lf 3162383) (lf 3162383))) (node (node (lf 12550627467) (lf 1144009971319816220) (lf 12550627467) (lf 12550627467)) (node (lf 4228325409) (lf 1144016568389894202) (lf 4228325409) (lf 4228325409)) (node (lf 131407143297191) (lf 124809335210040) (lf 131407143297191) (lf 131407143297191)) (lf 3391829)) (node (node (lf 56628003282983) (lf 138546787385372) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 981897976518230094) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 990879888347234316) (lf 7449927727) (lf 7449927727)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 113258757996572) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 8412526040109193527340) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 119854821228628) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919729) (lf 7969786151448175050766) (lf 17248919729) (lf 17248919729))) (node (node (lf 81000833945388945089052676) (lf 102263641866298) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 927837188803641390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380672499858) (lf 1022401787203895308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872496542763149099064) (lf 1153025968949411872) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83572884127876) (lf 138547391594592) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716906541208) (lf 963869282746941492) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034775) (lf 1022413883174158368) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 990910679236673616) (lf 3244321) (lf 3244321))) (node (node (lf 10403111055) (lf 1035930175722176540) (lf 10403111055) (lf 10403111055)) (node (lf 97926681115943860034904068) (lf 1026922977675739194) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421)) (lf 3375457))) (node (node (node (lf 122887) (lf 8053293063) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 963864884029325356) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 981902372954128470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 990879888884105236) (lf 811091) (lf 811091))) (node (node (lf 13892722831) (lf 112159112495180) (lf 13892722831) (lf 13892722831)) (node (lf 3959840803) (lf 8486484154289517969454) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 1022405085873045518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609606975708) (lf 1153049058693939232) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1253401) (lf 138547391594616) (lf 1253401) (lf 1253401)) (node (lf 3959857181) (lf 9298185932829023305780) (lf 3959857181) (lf 3959857181)) (node (lf 1585320401457315872) (lf 1022424878559035428) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309873)) (node (node (lf 10625756950164750401552) (lf 113256140750876) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127007486189767) (lf 1135019264605585484) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958091) (lf 17181925470) (lf 1958091) (lf 1958091)) (lf 3342697))) (node (node (node (lf 1384583) (lf 1135001673158066220) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 1144008871808598060) (lf 97318390292645) (lf 97318390292645)) (node (lf 936862535504150670) (lf 1144031961552978006) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9224480056518695862450) (lf 6789122477532624715798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 1144027563976278094) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 7600896326860307644468) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1022425976996937748) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 7969885249331675054128) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 810743593928343580) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 927843784262795322) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 1022431476434206768) (lf 128108474179749) (lf 128108474179749)) (lf 3375437)) (node (node (lf 99517413499043) (lf 117655797940252) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 9372081008709192351820) (lf 5436416069) (lf 5436416069)) (node (lf 2072813) (lf 1153002877862707212) (lf 2072813) (lf 2072813)) (lf 3506553))) (node (node (node (lf 1812062219) (lf 98964972666932) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 837765193840148526) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1144040757645852768) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147495) (lf 936833391197290522) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 117656670437462) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 9371864822732938641460) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844702937114) (lf 1044959918186889238) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 1044936275599802424) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 98961684070428) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 8486466146488078221370) (lf 401441) (lf 401441)) (node (lf 1908841) (lf 1022424880303865918) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 11342766243) (lf 1135032458745249820) (lf 11342766243) (lf 11342766243)) (node (lf 8560262142083443769540) (lf 1144027563506270286) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958119) (lf 7969732107153134878732) (lf 1958119) (lf 1958119)) (lf 94560953008133))))) (node (node (node (node (node (lf 155659) (lf 95666437472284) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 138546787581980) (lf 15503581351) (lf 15503581351)) (node (lf 6107521035) (lf 9298194954321929224270) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 7969876222341210996748) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 1026919680013271092) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 8486340039101441851438) (lf 97318524510375) (lf 97318524510375)) (node (lf 941365585509941392) (lf 9371981942711529554020) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 747685505382268960) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270038) (lf 927840487338524724) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1126020867820241098) (lf 1022418280818081818) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211543) (lf 140752253861950) (lf 3211543) (lf 3211543))) (node (node (lf 1946378253) (lf 1035926877187244060) (lf 1946378253) (lf 1946378253)) (node (lf 13624713411) (lf 8412697184591615311930) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1022435875822960708) (lf 66527500738633) (lf 66527500738633)) (lf 3178841))) (node (node (node (lf 1597587) (lf 117653515763719) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 8412553061706957799468) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 8053850196) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 6789077440436839301140) (lf 17248690353) (lf 17248690353))) (node (node (lf 774698310208405636) (lf 102263507845178) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719401) (lf 1035923578652622894) (lf 3288719401) (lf 3288719401)) (node (lf 102762974708232082422267924) (lf 1022418279878557708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072827) (lf 7969930276531855818784) (lf 2072827) (lf 2072827))) (node (node (lf 10256777027746147745798) (lf 125353252028516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 8412697181293080428596) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 1022431475360464928) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260709) (lf 140751447769168) (lf 3260709) (lf 3260709))) (node (node (lf 87971266216078) (lf 112155823800348) (lf 87971266216078) (lf 87971266216078)) (node (lf 8412634141899923931268) (lf 9371981919621785370682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 124809066037336) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 1237127) (lf 783720902088310828) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1144008871808499756) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 1026938369496318038) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007267) (lf 1153018271562596372) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 963883578881130574) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 1144009971320225838) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1022431474152505358) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529086) (lf 140752253648932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797333) (lf 810742494416699420) (lf 2214797333) (lf 2214797333)) (node (lf 368669) (lf 918836584202731578) (lf 368669) (lf 368669)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (lf 3350935)) (node (node (lf 11476967587) (lf 117653516222492) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9298122895628379537484) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056363) (lf 5682263784414951669772) (lf 2056363) (lf 2056363)) (lf 3285391))) (node (node (node (lf 1646725) (lf 837765192095219719) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 9372080991117006307372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1144034160576036954) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 7969822184643240591382) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715085) (lf 6443139077) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 8412553066105004310580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048106303450790821912) (lf 1044959918052671508) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211529) (lf 1153040263674527792) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 963865983540641820) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 9371873833230728282170) (lf 1564847) (lf 1564847)) (node (lf 57731273252903) (lf 140752723509296) (lf 57731273252903) (lf 57731273252903)) (lf 3440975)) (node (node (lf 125906229502117) (lf 1035947767908483100) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 1144027563506171982) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 990876589812301836) (lf 15906676909) (lf 15906676909)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972404764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 783720899605282860) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 9372081009808703979598) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 140752253452300) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 1144013270325116980) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 7896125293534955274286) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 1135033558257041510) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 792721501656055840) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 1135024762163740679) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 98962489638964) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 1022431474957811738) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 990910678431367236) (lf 3326231) (lf 3326231))) (node (node (lf 1946329101) (lf 918836583665713180) (lf 1946329101) (lf 1946329101)) (node (lf 8338874188302428700867) (lf 9371927876426256826426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757233557544) (lf 140752723673156) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359067))) (node (node (node (lf 172037) (lf 9060483100) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 9371783753541599313964) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 1135032458745249876) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153052362329948336) (lf 1153006176934510612) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 918828891648401540) (lf 1135009369000722439) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702697) (lf 963865984212058158) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 1022431474018287628) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 990910676015448096) (lf 2072701) (lf 2072701))) (node (node (lf 1253527) (lf 126452897874022) (lf 1253527) (lf 1253527)) (node (lf 1126002723126591642) (lf 9371927873127721943092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364418639) (lf 1044959918857977888) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 1153049062452035672) (lf 3211559) (lf 3211559))) (node (node (lf 104463940632718) (lf 1026932871938015260) (lf 104463940632718) (lf 104463940632718)) (node (lf 1630279) (lf 7896134317226884448332) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 15235514462) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381))) (node (node (node (lf 335889) (lf 927836090164428844) (lf 335889) (lf 335889)) (node (lf 6862972516324592599178) (lf 9298122878036193493036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300615) (lf 1026938370838528086) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 990910675210141716) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 113258758144078) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 1035923579860729902) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068054) (lf 1022401787740766228) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619886) (lf 7969822198936891752496) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5972959257) (lf 981879282806915100) (lf 5972959257) (lf 5972959257)) (node (lf 8389042221) (lf 8486421110491804434490) (lf 8389042221) (lf 8389042221)) (node (lf 1859779) (lf 1022425978204897318) (lf 1859779) (lf 1859779)) (lf 3293509)) (node (node (lf 1351717) (lf 8053751836) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1135019264605683788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 7010429357724455305228) (lf 8389501029) (lf 8389501029)) (lf 3473779))) (node (node (node (lf 1384601) (lf 1135002772535476270) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 7896017207143898185774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292552) (lf 9371981937213971415130) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852564533) (lf 140747555454998) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027071633) (lf 9060679764) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 9371783757939645825076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564376728) (lf 1022413882503069718) (lf 14564376728) (lf 14564376728)) (node (lf 3326217) (lf 140749300285488) (lf 3326217) (lf 3326217))) (node (node (lf 10404368996933625331722) (lf 1035923578652311580) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 516145) (lf 1035930175722389562) (lf 516145) (lf 516145)) (node (lf 131407277777095) (lf 1022425979412856888) (lf 131407277777095) (lf 131407277777095)) (lf 3260753)) (node (node (lf 8412526040113556504708) (lf 125351037239324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 9298122896727891165262) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 7010483400919983849484) (lf 1957999) (lf 1957999)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 102263507337244) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 7896017206044386557996) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1135024762163740756) (lf 14698504387) (lf 14698504387)) (node (lf 16040730801) (lf 7674566188674247294990) (lf 16040730801) (lf 16040730801))) (node (node (lf 24740957921293) (lf 963872583764852794) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1022395190134030348) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 990893083829141536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83418980840616371656237060) (lf 1144034161046044762) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 1135006070466052148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913244378) (lf 1044959918455324698) (lf 16913244378) (lf 16913244378)) (node (lf 3277083) (lf 140752253911108) (lf 3277083) (lf 3277083))) (node (node (lf 10805764239) (lf 981886979388424220) (lf 10805764239) (lf 10805764239)) (node (lf 55531042086981) (lf 1135009369001033786) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241481) (lf 124807858077766) (lf 15638241481) (lf 15638241481)) (lf 3490139))) (node (node (node (lf 1220741) (lf 126452897726492) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 9371864818334892130348) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 138546787582036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 7010483405318030360596) (lf 958547) (lf 958547))) (node (node (lf 9961593089371192508422) (lf 963882479369502796) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 797232803100295312) (lf 9371909855430677545006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151174) (lf 1044959917515800588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664527069) (lf 120957017243680) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 1144040758115811430) (lf 14429642899) (lf 14429642899)) (node (lf 483357) (lf 1135006070466150452) (lf 483357) (lf 483357)) (node (lf 53332689952801) (lf 1022413883442593828) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 6509830173) (lf 113255335444508) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 1026932871938080844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 17181925596) (lf 1941675) (lf 1941675)) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 1026915281966759980) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288702989) (lf 9371927868729675431980) (lf 3288702989) (lf 3288702989)) (node (lf 113813078204559) (lf 9298194958719975735382) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 140747421237268) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1135020364721520718) (lf 5435957261) (lf 5435957261)) (node (lf 3825639461) (lf 1144009971320422446) (lf 3825639461) (lf 3825639461)) (node (lf 1777753) (lf 1022413882368851988) (lf 1777753) (lf 1777753)) (node (lf 17249067261) (lf 1153025970023153712) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416393367) (lf 94566053412892) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 927843783457488954) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 117654187327516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 9371981929517390020684) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 990873291277369356) (lf 8389500973) (lf 8389500973)) (lf 3424633))) (node (node (node (lf 1138699) (lf 918833288956182580) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 810743598491795502) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 125352379449440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443547829) (lf 720660609083113498) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 981902375437156438) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 918833286473154612) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 1022435872735952918) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 936849883871707192) (lf 3211535) (lf 3211535))) (node (node (lf 14698111115) (lf 837768490630152220) (lf 14698111115) (lf 14698111115)) (node (lf 4228259873) (lf 8043744288718243676218) (lf 4228259873) (lf 4228259873)) (node (lf 9076870068535266394310) (lf 124806918553656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597)) (node (node (lf 10846892702916925472774) (lf 139646433230876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564335817) (lf 9298140911126400680014) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 720652912501719052) (lf 8523735119) (lf 8523735119)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 5637373957) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 7600896322462261133356) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 1135026961187029076) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906513073) (lf 1153018271159943182) (lf 15906513073) (lf 15906513073))) (node (node (lf 81000834017446539126980612) (lf 1035930175722176517) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 9298086850338686091310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1022405085738827788) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 7674728328156437577760) (lf 1024123) (lf 1024123))) (node (node (lf 98966046916740) (lf 139646903238752) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 963869284357554228) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1022418281220735008) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 972891875030270032) (lf 3277089) (lf 3277089))) (node (node (lf 12819062935) (lf 102262634922012) (lf 12819062935) (lf 12819062935)) (node (lf 125907571876035) (lf 9298185936127558189114) (lf 125907571876035) (lf 125907571876035)) (node (lf 893003) (lf 124808529166416) (lf 893003) (lf 893003)) (lf 3408225))) (node (node (node (lf 188423) (lf 138547391594524) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 981879282807242796) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 8412697199984778100822) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 720657310548230164) (lf 679987) (lf 679987))) (node (node (lf 11745222795) (lf 1135019265209892940) (lf 11745222795) (lf 11745222795)) (node (lf 3959840787) (lf 981880384332185646) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 1022407284896333838) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910172) (lf 7969786163542802956324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1677910037) (lf 138546787581959) (lf 1677910037) (lf 1677910037)) (node (lf 8389091357) (lf 9371972909123995729972) (lf 8389091357) (lf 8389091357)) (node (lf 1585320401457250336) (lf 1022425978070679588) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277113)) (node (node (lf 10805772432) (lf 1026933971449659420) (lf 10805772432) (lf 10805772432)) (node (lf 127008023060679) (lf 1144026463994544204) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 140753059471464) (lf 1958059) (lf 1958059)) (lf 3359083))) (node (node (node (lf 1646727) (lf 1144008872278605868) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 9372081014206750490710) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 7231844335302459260950) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 1144027564110495822) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 837768492375031860) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 1022431474555158548) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 1153030368069730352) (lf 3514795) (lf 3514795))) (node (node (lf 14563877013) (lf 837765192095219740) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 8412643141396086767674) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 1022435874480783408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440973)) (node (node (lf 125905692565667) (lf 1135024762163740700) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 963883575726997582) (lf 5973286981) (lf 5973286981)) (node (lf 1941709) (lf 7969669056758351577100) (lf 1941709) (lf 1941709)) (lf 3187075))) (node (node (node (lf 5033385995) (lf 963869285229969460) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169894) (lf 7896044228741662457902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 138546787582048) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 140752253567002) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 117656804655190) (lf 12013707411) (lf 12013707411)) (node (lf 12819161239) (lf 927840484922605620) (lf 12819161239) (lf 12819161239)) (node (lf 12765696388194831515674) (lf 1022405086678351898) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 140749837156408) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 963869282075574300) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825606689) (lf 963872582892437562) (lf 3825606689) (lf 3825606689)) (node (lf 66527500755045) (lf 1022431477373730878) (lf 66527500755045) (lf 66527500755045)) (lf 3408215)) (node (node (lf 11745435815) (lf 1144039658134208540) (lf 11745435815) (lf 11745435815)) (node (lf 1663051) (lf 8486529207877977800782) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 7969741114352389636108) (lf 2089199) (lf 2089199)) (lf 94566925828124))))))
set_option maxRecDepth 524288 in
private def p29931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197283ec03500720ab411e826ea0e30a94838507b8b7e18ba83cc20d1aad30f661e8056a0ef015c61e80a0a0eb091c1af82a0a0e717f42bc5071846e09fa3c7c78f0fe21e7429d47af8f921eba832c5f10ad11ba63e886e900ad1c863b881bd0e8e1c82829d05300ad415602b905503a941760ab8074851b0a341044fa18f0e1c163ef87049897058482e47cb8fce1f2c3204c45837a419438447018fc21c0261ed0630dcd2ff607a812697e32ff428e851f0a422fc25fecc3d17fa14a46254c3d8a5614b45f54bf397e614bc61e4bf9988a148c5fc4be98a4a149c5f446f19f421bc2837c3cd08c941b60238049061941ae33787cd8fb21f3432047898fa21e22834c7190deb1f7c37a5067837a1e24832c7d10e394126832904918854196295852f17ed1e0e34284b70f0615a2831c7e10de1418609d8308a0bf058c82ec0ed00e9416e023804906112b9e1a2833915cd30fe2908c3ea0b3144c6db50578722128282ac0030dcd1bae02b86eb0f15414e37487d10ed9414615a8074a09f0114150504d81ca01d2825c16500e941262968beea08f0ab4301829ca08b050c0a884b8a0873d0c335859f0d61410611f802aa07f0b441678fd89eef3ddc3c746cb8d46148436547818fb21e023dcc7c90f7140f615282808d970d64365503b8922147427c50398fce1e7a81bc6810be21b1281ac5c10cae1432819c3b10ad13f4e3718fd2a06308bc18e502f81320e5c211502d87ea01d279fc4670afa18a279ec6ad1e7a0cbc79f82cf05a23f7a388c7df0e2140ae37580569e7b1ab42e4824b049a3cf2814c4910971409e2b9859aa04b177c31447c38c0618ba2d7c7c30b5d408e2ff86cea04317842098ff6a03f180c14c501d8d121b3a7eec6ad0cb60b3c1688fdd0a1d1b7636e87e4a0370b247e0501982ce18f27e4c6a3080617547e45017848e172a80acfd90b95404e0628460a0231fc43c74fd38d4613f427d85a71fa5403e35086caa01b0f1c79c47ef8bee1b2a3d2c6011f211b8e34f87ef0fe61b8c36e87e30f22403236fc6df0f493d4e3568f52a01b13f427d859f0c6e1ac2805c24d02ea40261b08fcea00f06dc29f500589b212e231ec6ad05920d8419644ef86b618f2275c4eb00e213ba7f5c6ad1fd5400e05e82b6a0031ab41b18f369fff1ab41b186d49ffb1ab40bc8f4c9ff71a4409d830c9ff31a4418644d382761336269864f09993fde30085ca9feb1054208802a9fe71a843588fa90d8f1a8434085f10d8d3fc6118859a8adb15242b64fef8a9a181c1e3868d0af53fb62048fca9fd705e479d4fe98dae1b427f3c54d0aa208223dfc6e30f7e16ba7f2c5e11f2609b415682088f2f1b7c3cb4fe38baa3d8629686a11fc61ac43f186e30f1e1fbc7b04fe38a5a10142fb86a10c6a18dc3628f7509f13f863f387909fbf10647eec41700553f6e1208fb78d5a0b247db4fd9881e102c0154fd78d8a3dd67ba87909fab1edc3fa4fd38c721b127e8c54f0aa200aa7e7c6ad05920cc27e6c6830a5e1b123b0c7c90ec13f2e2f68f909f931fcc36e87910fde1b8c3f186b10c6e13e27e3c6a10d8d3f162a586730bc615827e1c0c5048e0d9414e4fc18d2204ec1834fa99f521fba7dfc65b09a93eee3508fba8f6f1f643db4fbd847609fa3e0c7c10b5d1e0e3dc87c90f053eee11b835b054a1b347d3827e9f7316bc3ca87c90f853ede1b0832a9f6b122c25b4fb389261a4409d84d48d8b1a843624faf9f5e1e3a7d8c7ef1f5f1fc43ae4fad82ca0c727d5c78f1f531fc43f1473b8f921cea7d3c73b0f921fda375c7c70dd53e961c283ca85e300e411081c503d90b9e173864b05e13e8e07681be9f431f8438d41018926142207fc10101fe19727cfc2c306553e7616083069e731a3c79c4eb39f3a3acc1f28ea69f3b0f9c1f18eaa9f3700dc0ae80748aeb15342ba85ca9f3307140f54f9780960e2c20483c89f2b012411e823f04113e4e111822104d90a4e14983270392093a744c3e907d610da741c21d04323a241318e829f231ab412085ca9f1f01241128074823703f408d4f8d847a17b47c5c40d0b953e2602583ef00e91c9605380a90bda09b2053c035014d000e3f087248003002c001800100ae0ecc37287538fbe1d4a7c3c24104e609b4197808301d202a27c2c6a70bc619cc35d4f8381f6047a7acc6ab1eb13e0603484ec8f8b1d8c2d786df0f893dfe24584d9096d3df630784649ef705cc0bb802a9e9f124c3558f4f0a1e105c1e54f799ebe14ea7bbc7f10f393dd636e87f29ee704ec0d74f3b9e76143a7b8c3c100553dbe234853e9edb04ec2674f6b85860bba7b4c4d90a75157e2a5855e9ecf1c243e886f89ecb1a4432e4f638d5610342864f618d4217dc20286c50c7213e23a4c6a70bd2103436086490a191b8637087489ebf3d043ce4f5d874200aa7adc6ab09263d6620985069eaf1aac7a74f558d5a0b241954f538592091c1954f5188d214ea7a5c6a10f1e1e4437186dd0fc61fcc358859d0d891dae37a87df0ed518f635086c90fe61b743c884030bb23d2c31e84f89e9f104c7a6c4930a1d3d2e35085f9046e1b1c7a4c5af0fe61f063f387c09e8f137433f8f458cce0c4434c4f438d46123427c4f418fe21fba79fc50d0cb60cba79ec50d1e77126424d802a9e73153430482070af53cde34586d49e6b148c20083b10895) (ReplayFast.packedGroup 6 0x122c80251318cc242ea897c5c904e144b60738438a25701b41d3512985860baa86ec48b21b9449e38086e4a24b079c2f38562a24719ac85d8fab1e8544862cf86b0a23f183c2e5511d89ae0c3c34c511b8d06136436491199ebe14f288bc241065544561f2821f20a7414c23951138f2e1fe436451038cf6198488151118b9e19a4358510f84823e7a886c085014d442e24690f6a2130f1c22d51078cd61a0c26c9105a1fa14f2881cf4b09f2167c2d386b11f521b1287bc66b18963d2c27c87f321ed440626e853ca1ff1d5c3b650fd8f3e1e7436e8f4121f71ac42ce86c4a1f33d0427c90f78b4e1b1287ac3970ba21de6336848b09421de43b987af0efa155425b90f38afa0ebc2bb50f18f2e13ea877c57d21db135c34a458b8dce1cd42c550eb870a0f22874c5d109b219b424583970942107c3b08778a1cf198c24884db214d02ee12480bb0539439624f8e56a1c71e5c3fc9036a1c33f8427c50df8cd642ea1ccc3990e8e015a86ec4db096d3c3623483971e191e9e3d387d2874717941d1855ea1b71f2c3f950d9861e0ba2860c5e32181429e1cb90a6a1af1b743ea50d582ca13d2869c6630afe1a5a868c79b0f25433e373872903ed4336123832aa19715fc837c5d120dd429e8538f42a193079c17450c78fe63f847a14fe59fca3cca625cfe10dba312a862c39709b2122c33684a0a187049c38286daa18319cc2af50bf88061eca7bbcf770a7942f62aa84a10ef61ec285dc5d50d611f5e23487d6a1731984857c5d5215e42de7d586b0a16b17a435d50b389ba3cb2858c4e10a7542be24890ad880613e2855c22903e142a620284f8a14f12843bb8792a14b199484cc4e10d2942060708074a0ef124c283506f872e1552832c4dd0d29410e11d8324a077182c36747678ece40ce3c084b69fd308dc2d7445d8b7a11727f2ceff0d263cb27ddc38507993e1e2bf86949e9f136c34a4f4388063d0a79dc02d20ed3cd63568f869d07005c83747838a921e0a625c69f20852ff60248fe48fe31aac79d4725806a1c923f3c68520651f862fc8fba8fbf087c74147d980963d3a3ebc5f31e691f462a490988f9f1a447b647c9807e2ff23e3c54920c90a36024828c8f7b08bc62547bb8d4242023d9c6a320751eb63548fe88aab151c2aa4111805e04422b4c5490ad1075e01881d683b300c40ec41d5806207521cdc03307350e660198398813f00b404f409b805a026a04ec02d0139028601680a0824f00fc093412b807e04aa094c03f0251049601f8124822b00bc08a40b5807a02d205bc03d016d02e601e80b883f301040fc41fb808207ea0fbc04103ed045e0178116873b00cc1ce41db8062076a089c02f02250ed602183b4876f010c1db43b380860eca364c6a10d9115ae2a4856a8eeb1f9c3ba47ab8fce1eaa3d3c7f10f651df63f8877c8e671f1c39947278f8e1c9a37dc7c70df51dbe3e3876e8eb31f1c3ac47318fa21cc2384c7d10e111d5e3e887568f0b1e9c3c2477b8f4e1dea3b1c7a70ec516be3e485ae8f371f643eb47778fb21dda3a8c7d90f591d1e3a387508f1b1d1c3de47718e8e1e323adc7470ee11cf63a3875a8e6b1e6c3dd472d8f361cf2394c79b0e691c4e3cd8728801f1f8400746ef8fc21c4a376c7df0e5919063e7864080af1bbc02b46e78dda015a372c6e700ad1b6e3728056801f1b6c007474b872e17443368423012a09cc0e785588e8b1d143a587fb0d991e463f987e70f2214023f7c6a10fdd0c9635283248d631a7c35846cd8d421b3227ec6a309f91406351850089f31a8c27c44fb8d4613ea27fc6a309fd155e2a385568ab3151c2ac444f8096113a839c54d20e5423623d908ca117177c8455047847a411a811c6a920454076354901c9f4b012c7d24fc38c1e3f0a7e6c5f71f993d363558f4c82031aac0804f9f8d5a3e7a7ccc2211f310a4e0478292823700dc08d4209809208221e6c04b07990f4602583d08797012c1e543c980960f221e7c04b079d1b4635486d08da71aa436946cf8d521b3a36ac6a90da93cde3548f3683d700e40f5450b8d56142a284c6ab0a110cc635683308a1f1aac28745078d56141a286c6ab0a191d2628887488d7b1a9c35e40ad806a02b2054c035015107362a881cc871f153c1c7411f806e047a08ec0370239031e02280c68af715342bd4f83806e3e0a055c035015502be01a80ae824300dc09045618a9615822bcc54d0af115de2a6857683d300e40f441f1807207c20f6c03903d907be01c81ee874f00ec1d343a580760e921d5c03b07550ea601d83a8875b00ec1d6432b8d5a0caa196c6ad06590cbe356832e8ac7152c2b146c18d4e1b0235fc6a70d7d1aee35386ba8d731a9c35c507d8bc241f281ac6ab20693f9e0248fe6811b02342e550a380ae044438086e6a1430f342a7838d0cb9427e2e1824d0496197484ec495092e00aa84dc5c30b82024c7e850998be215aa227c44f07160f2a84bc04500920a6a84ac2c906c23fea849c04b09992fee5fd85270a4a2fba5fdcbfb0a5e3122848c5f90be22b42837c023082a41ba847c163037d379e0be81891bcd4236300840908c1422e300847b0c5d40e67a087a88fcb40e43f247378f921cda844c4051e85421e1d88d96a10b07cc151827ea107390c6fd81831cf14206248852b09f51da63e48768a0ff14ac36244bf897e)) (q (ReplayFast.packedGroup 6 0x70c0fd87290e1a049425e85250a56318a8e3c683238e1fd43cd8697139e0cdc5b8466f8cda19bc3318b14a38f1a0c3648fc70a4a17e455245a58a8e47248e385a4a39719fc26e851d096d1696187831b0b4a1ce48e5867f0d2e1f548e789a306862bba8e7c6a50f960aec8e6c3371319472e5a08343141147268e191c78dae145a8e1cb83234b0cdc4f04c618a4a14ac63045558cc619ec34b87db0fa61ebc7a0855515af16747e34ac38a8e2b0c5598a8915ae2afc53b86830a420aec33790db0d910d46300847b0812118461f85df0c461aa42e583510872180423d840908c2038c22d85df05f246bc8d28fba8d531a9c35451af85f20bd483951a981f204928d0c07d016d11d6384812488df11bc0288474a3331a3c2bd4c3f881211ec300854d0a9630fc119859b07de116a61fc5c30a9a0a247db8c3f14020cdc5d14c3f887e106c23d854d0c02177c31682f5051242340cd81a30812116c8cd80450aa2193406091c11f7646641e991a1045e038c1b58071034230fc18e51a19b36354c6d48d2919ee361c020821301b605048d74c3f8812195c287847b0c02116c23d86010bbe18b432c854d0c8e30fc26d84dd184929e61f18da08ff707040fd46e18a96153c21c83e907510a2623d84090c020a2422d45699b26354c2b38da887031c4c37342898bbe11ec2048565051212b47dd84390c02118453c856907021b82354c6a90db11b861b586d88703177c2b284ad1f7610e421b83af06aa0c3c35386d70a22172c2a785510a960f34038807307de06fc31682a3236606847db91a123521b1c3fd86e1070234a46888da71b0e350c0c0852b0aa627921c0c381238647164f983371729470e2bf84db18450e0626c84dd139e06dc1c051a98a96469c8d48a09066e2eaa8d4c54b09ba15fc69481b713fd469e640857f18f146866d48d2f237e368468b8539030227da53cc40908f6180406f84608ad311ec20486010ad211822fac06b00d20c722e3c6b30db115a62ef847b0812159414484ad1f7610e404285c30b8e012c1d7919b0c020d5418780df052a06841b583510c5a15f411983ef1f1246fc1e68029071a0be4179836106361fc48d0865d0cbe16942b48c9506722eaa2d2c491091630821a8c22f234d0a261b58355075e11ec30085df051218b42be91bf081215941f782330b3611842a5804b23360c3c17c82f306a21a9c33991a10b96197484f808b052a122484e823f017a3e2418d87390ad229941a08b408ad3152433e86970fb61f543dc85690b4a17d43e58a8d057629e239cc739168219c461c47398cca199c58c43518812466c2be856504660fbc2cd854b08c20be417b873906aa0ebc8df83510b961ab432a84cf23510d4617b82f9046610248cd808b06c202f47c4831b06a208fc8ce4351809647044f083511645470684e84ce8e730d541d791bf0162012c62f84cf0caa172c11a808b052a427456c823f0e720a9453351bf8d021b1c7ea87c68e7317d414087390e761edc3fb85690d8e19f464a51bd8cb6133a144c47b0812180414480e308c10a261b58288a37708ec14051a993c20cfc5c14fbb87d23eea8d2c22f009610248cd83c1077601d40ab84cf0c92196c32b91a5235246e61d48438a36b1a0436390d323631e6c3fa42898db21a9c17a822f0c46012c23d85df0812466c30082f305ee46c418d867500ea0fa474484390a2230fc2e5828904be0ada61fc1bf0bbe11ec204919b009601d41f4843907760e8c1e982d3083615448d982ef023a007c07980fd014e094461f8d0f1a4e36146a08da10302154c4ec4c3f887e46d461f81270e1a1c2c389876f08e6013c06d8d1b1a3246de0e081d4987f33b46788cfd19f6154c61f51b5809a11cc3b68709025633dc0a78ceaa367098c0f551b185e60be436c86a70aca08bc311847b0bbe10248cd8601063a01c48d083c1234646941d48439233246a28d7c03320a546b667382dd1a8d46ae1998341068625228d4c5cb08c2469e12f919ea34b012c2a585610b9619740e38461011642728d1c6b30ce60ea421b51a18d4e012c8508fbb0d6610da61fcc53187e311a8cfc29101c60ada8cec34906720d14509519b807600d421c51998a9e195c1e684610346133a8cbd00f1ebe14fa8cac3af0979464e0af8120a323192c1974fe988023fa28c7c2c922f146361bc8e9aa3171364087918989161292840d0810539461e07380aea30b181c102857aa3071c04383518181be02ba8bfc6df0a7945f61648363065945ee2e88558a2f30d7c1238330a2ef100c21144e7a056139a8bac67b0d9145ce0b3832e89cf1e2c2735171a13e0caa8b7c207061945b631c85a709f145ae3fc87ed201e1b242ce86350d611b4634583630da145a6161810b061e0baa8b3c6070c771a341e385768b531b242d4863b06494596246867b21ed458e2e786b0a2c317e4807515f8cea1aea8aec2cb0411456e11e8270a2b308f414e51578cee19728aac23d0b95454e24684fa8ab30e5c2ac515183ce0bba8a7c2c3213e3e7a8a6cf7509f9452e7fa85caa19319dc86451498d623ea43645147a13e0cba884c6072211451633b855ea28716ac27c514189b612e289fc677227b079c2b0513b87ca414a89cc2c306591b8e37186c89fd317ec7f44fcf849a3f3a89bc6e90df144d6039806f09e944ce0f9857aa00b) (ReplayFast.packedGroup 6 0x20244b9920f0cf6426436e913112c2177c89f857d24423ffc4ba90e521321b7433d880912e6483c87d513fa1321b744b2920f23ee458c2eb896d227e251284cc67b241e1f543f986c5206e17dc4b7896322ce25942be90989fff17fc3448ffe901320244ba880b8dae4072404c9711012257433d896b21ca1774907880b206e1b144b785f712c6459c2be85910b2625b492386bb0c7648044a25247878e1a34324923b09aa48260ac84f490171fd43cd880912ba19ec4b583112411202633d896b21ca19d44b284e110161fd43fc879b0dbe20241bd853c9017201c405903722ea25bc1aa868d229d201633d896b241e1fd43fc879b0dbe202434a853d06ea2012904d20910111c5e37d8716a48b1f4c34c524389221a0c27c87930f2e40443cd87f90f3a1b2426e91010c670dd434c46318c6616c431847e78a921f9a920c24106c63e7a7d5c6b11f5642a291fc6b121ae1a52305c60b1e6d48f616481790a1e17241974fdd8a1e10647ee523b878e1a34265507f8d0641fa91ccffd02f2172419850e58a4a43944b3523786c61cb2872c5210a4e25a44b1849324653c6678c90e51e5948d62068f4ca46705e42e3522f8826116a916c6d70d7548ae34592298bfe0dac3d652018ba60c440e99200a4431fd43cd92289013483c34c463b92d6483c36b89750cf648b431d87f50f3648847b88808a44325ac36b89750cf648b431d87f50f36483c35992212453482434a463b9f8e1b1c36485ef0bee25bc292896312ce48ac310863aa44325d4916867b12d6483c2be8805244216742e88fc712da1fd42b0879b03ce20264ae831124121a62402c67b12d6483c404880512c214444b2896909c2123429091750fea1fcc3fc87770f363f8436f84a10d3242a4858853d07c20c5418981bb20a54886916867b12d6483c914846708d2258c300922b0fea1fe43cd86df245e48844b384dd220248c61bd8698a443106c28a857d0826442422d896f07820eec2bf83a5244148be233867b241e1494290853312ce25a434c8f5708260c3c188846112ba06740d082c10d220c1a915c6c70d9225bc292852112ce25a42099108a45315f433d896b2452169c2f785f10bee25bc4b1922b0d92149431d8966a45b0d644af8241243d48ae2be87f70ec2107c1c8855f12da0e5c4b25229883619ec4b5920f12ca145427092251f8e1fd43fc879b0dbe1a64913c37b0a8548961ac895f244705e431e52218abe25b290fc3551ea948761888696a43716442fe8628a03b17fc80e52198d261282320c5af0c81485e8d88fc6a42b1ebc3ca5213884648463b187b083e308b40f8520f92e219944b2520d8c0a482e1b58f36a41313844b250d98fee1fd43d7879b0aae1a5c0e790d8a40f1944174520585863dac174920382ba0472900c5570d2e47fe3d587d4a3fb09d413881dd048600aa8fdc34b12c947e67af86c4a27b179c89e514f8d5a453a8fbc66b0d6147d61b98f08825b009400f812d238147ce204860f239147c639e86fca3df182414c51eda3c61b6a21ac4350852172a390c0db0e4211c28f5c2cf04960cba8f4c15b0239479e389874e83f3159c0fc51e581b61c740de51e38e0a04928f0c0f702fa044a8efc3fb23bb166c2b185db0b35476e33b856288c71cf4387445d88ba118a396c6050da90aae373872d0555476629c8f2ca3af049400681f6a3ab05840df50238d16408a8e9c2131e75474603681bea39f473c27084dd1479473e52184d9149947262f69154a38f058c27951b981f604728c1c0e7211d440e1ed86e89f7f1a4409d8fbf1ff540b63478609040e15e27ddc5b50b9209b27b8c5eb086319d4360430b884e10c42e54303861619441814c77918a14b44724c6388a6031a082c1050cb93186160865c989f114c1e74c3f8222001c04d4c2d81fa04723ccc6fb0f312cfe04180a88def01e405b809d20c61bda561c1112306049a371c2cd005511d623a86f88d53196432683088b8f104c2874571a13a470426581371ee1127611481ec86a308ac0f542958a421b8a144c03b2059070e354847b0c02177c17b840908b6012c2308c3f2336172c04581c305f20a2421d843701be3eec14a91c08513180423d84090bbe30fc22d83510c5a0fbc0e182f905120f341b5838d05e6171c32e42898c0211ec2ef840908b6118461f85cb03860d8404582f700960a248cd91c1047e12742b88a29066e25522b8d1ab066a2ba224ec60108f6177c204845b08c20d44316823323360c6c05e8f888387180423d840908c2177c61f85cb0116116c1a8862d07de08cc2be804b075e0a248cd83c7078615c42c891b901be3e240d083a9086e12741b081c28e1b2ea42d2c337140d12f62959102893b1fc414ac23f014d070e14a8355061e070c24e84bd0d86318434185c70d920bcc3fa865d0f021e6c24484b70b4a137461186650d2d169663b84d9185912f61b5831b167e0ccc5d0449d989e12741b58c52893b0d5418784bd0cca199c18d8b0a83870a5409e823501620d5418785a50d86171c179831b0cba122424e80f30cde070c25e8b7f066e277225ec67b0d2e1f4c7a086c91f8e17e455785211559070e33786a10a8e1a0c8e381c30d2e136c3ea87d30eea1f2c7a084a50d920b54292852b1649070e34186c30d42151c56185f91f8e1fdc3fa873b0f021f341408285041e))) (q (q (ReplayFast.packedGroup 6 0x1b94236839c822f04f40ae816519a24a2c0c282dd022d06ce0fa85eb0c8e1aec2e186c125b616e42a6855104a21b844d7862d045e098c5fe81b31aae06e40dd871305a60c740b292c48e273414323865906e21c4c69a82ef063630b269ac54b0a9a4a8c4c44d058a96153c96b4713906606d438948338432084c69a4713966a152c3898d4d1a6a154c41983818702076a59ac033006234f2389c0410db61b9c3828713236e340469d82f7235233b20dac3e507c236120d9c54b0a9e2cd40ae92d7063a0b4c6168d05036606d40c08d011a1e340c018821907ca010482ac1c120a934162e18659065e152c0c083371a02342c2a98b90966b196432382ef063a059496283430a96153459a8b310afe2cca4d7c5c30c4e10bc075826d167e49ac16f82d3135e333e0c58181199d26be0758b3f06fa335c6828147005e355c07580a9010203dc08886ff0e061c0437a81bb06fa4a9c66191a107a610fc93646e18bd6191c35d86e10c4e4b1a370c5eb0c8e1aec36b86e1031606046738d17106b057461646e19b420c3c2a5854d0ad214dc6dc456993e627c44f789f706e246d20fac5eb0c8e1aec2e192db04a209cc138822b24d60b7c31382ad05a607d42a885eb0b8609cc115854d0c8e1aec96d8271055a082493582d30c4e0b7c36b830f0b82152c2a7825107224b9420d86e107520f4c1f98c3d25924b8c4d78d572582051c97085690a7213846578d51107a474a2b4c54d0ad2354c658883523a530f66978c9f19a2349c68d8d29005a063c06b80a10082084c0a58c3ca5cb152c2a783aaa5c74b244d78d57258200bc0a381170e061c0495392e181a6036c65752a78a96153495389fb106627e42c2902aa54f4a9c500883d0b0240aa953c57f0b1220d43724d57a54e27ca4d7c54b259e27cc4f789f706e215520fac5510a9a08242e0843925be4b244d78ce7196e36346d08d57028e034c20e83dd00823cec4d881f512c126be96489af25aa337c6c28caf1aa2051c1f080d325c126be96492d501b60f944d78cdb195635340a392e18082084c37486e50de630fe3808c3e935f4b242a592e113de26bc29b841d19694b861f280db0a9a4b8c4f98a01107a26cc2c092e0a5c70f9406d854d254e15fc2c4883513624b860dc841d072e1b9464c8701022d4b7e2a5854d1a5e327c6688d271a46063c20e89b325bb26c42bf89aea5b705840df80ed01ce09c296cc01f02394b5e21983aaa5ab00bc0198cdaa593062c96452d38b7215342a8820905ea456295bc18b022134b63268657099616e42e0845b19a2349c6928d2925164adc69652d185be49aa967cda10a7236a2966c081018d4b2e1b382a0a593063464c52c786fa358a962d2c31a5234b42998d26a5874b0c6cd85351b3d4b0e29c85371b4d4b06670853919bd4afe0b283ed09e94af6815871f03794aee3858126a57301c4039831ca56f11042578bdea56b273c60e816916e14ace0ca8191060d2ee60ad8120976f2eec5dc857f176d4ac60938fa109c943fe25790fea55f03f408f52ad8aa62cea378c6f103794aae1f89286a553152c2a682330b3601c418e526b8a96154493552a78a9615344f8857f13dd4a9600f80a8a547261c2bf8984a5430504093529f808600fc679529d8c9a195c267529b9b4a1a4c6ba4d7b9b7e36ac3498d7aa5330fec2cd5297836e27e294ac0bd08c14a4e69592919b3a14e46d2528f8a96154411681eca17b17441cb90bca51b363c24f8daaa517348c24f8d28a513147424884faa50f152c2a783a88e6b1cd437342ab84f60aaa942c80f102601d2941cdab1b4614e46985281885649fe1f883a6a4fb0acc119862aa0b7193432c905aa4cb00dc932527b837e01bc0aa92798c9a19642a68551060e0c241b38208a4ef018403181bea4eb057409052739966062467152718a96153c937c3f3075149b60758486a10f0824184491b82ee05cc7e848cf8c9a16e42e086570a9a011c022804b1236135423288ff210e233a935c22b03d92fce3618bf117e549a668f8d1905b633426b3cd311af60dfc6b34cfb9b2e369c2598cfaa4cf0ab4315526581fa020c7e8526380d606fa930c40509f9421e2979086a4bf19cc360513d8cee44f292ec52b0a422de292dcb770a4a2e12813c3ef204d1bae37584e4a1ff0f8c2998441076643fc23852598b6216dc14e52578eb21e2a92ac5e70abd409e1139026a4a70e141d4525182b2130c1f684f08993104c23044c7898e132432e524f838a07a2926c0e9014d472e24891caa4970b24347830686570b3c125832aa493158c116855ea48f17b4139411b82be046a921c0e901e210e2896c0ef22594896270867b23f347e429e5221808e01140d7520182f23f7487251f589ba13ac758513f90120cba402c80512e143960bc880906613f7632d8fdc90131724125824d0fe12016800897512d643944048967241e13741648361227e0c444ae91f50db2177433a832d0d8205e44b492430b4e100c402907ea3eb3cb478491f506ea3bbc75d916381da423a89fd20f200225d440489670d0625ac87284dd05921a644048967200225d434187d31e821b142d386c90faa3f84912832d12d2059c2488500a00317fc80050f78466058418e4809901225aa84cc48d0a5a43da7ffc40908f64422404cfff12ba20241a289729fff25c47ff897521ca) (ReplayFast.packedGroup 6 0x2a2934c4b507650bce17c82f30cb9493e119831ca3cf020c3924d3b81fa34ea881c0432205004e009801900e90046008801700e9478607f811ca3a70f5c2208470987f418c61f51d180d201b427a439980860e0c1cc51b98466166a8dbc6070af146d60a391e0810b021404385caa1ff111405b50798442493a7f8c443016d3e4e13d80b4876b0e0c2b383b49f03037c0534455806a039c03a445188a211542e54eb38cfe122c33286990fa61df425d438987120eaa22cc45708b2172a6e3c0f705b604426dcc06900e2177c2434d77828203e462281249a77057c08e4d3580da3e02696c20d03820762145c08b0516031a683c07d01690b8e171927499b3062c0c08dc699af09b413980e901511ed62598cfc8f571eac3da4c7b9f260a341834c3d9b5214d46dc4c3181123f4259dc5150d8115a62b48d3905ba33624d7c0cd198d24867a086c8919f054c675483385b20524088472b827e03d4092446d8c9a19640cd8197061906d60da8d8d07ba36821c0c83320f2351a0fdc2dd236d045e0a7814719c1043608b810d03b62cec2e185eb070207ec139822904e107ee2f5838100d6191c36081fb0b722cfc217846d045218b2236c5c3056609b21c0c5eb0c8e1b04236810d0362045c35d838100b2016c4678b3f085e13d436b872a919f016c00c85eb0c8e170c32c854b0aa209cc3c681ec8e574b1446789208703152c2f58647022e170c32c85510e560e0403480e918790e062f581170e56153c2a586470d8211b41d481fb021a170c444807518622cfc2178381135e06d41bd8d7887032cfc217926503160e0467383e519bd30c62f581170e56152c32381fb021a170c35d86590aa209cc0f682eb02be30c41bd818d194d30c61bd8c30911300e401a827288db07ec08681170bd6191c36085c30cb2152c2a8805f00da01c403983d308da1cac44489af187b09cc0f68c2d05d530c66bc8d731aae189c29c8d70935f1964323826305d20e041bd8d791a720b7469a48898e56062c1c08c2d25910e0632c854b0c8e09441318b3f24ca0ba46698433085e4b546738cd919be336c10b82d70aa6053406d888907011cae2e186590a961544323827104da4994395446d821a045c236837b135d2cee086846d03f6045c2f586470d8226bc66786590a96153c323818d0302327468b826325ae0ba46808d0b23260b5c2a98d110d262cea4d7c1811a0d11b60fd810d022e17ac32386bb08da26bc6bc86271aae35c429b8d76935f0dec08647df81a61bb603d809a88db043408b81da83f7043408b85eb0c8e1aec31181db86f60df46ac410d8a96153437681fb1fe2045c2f5864708da07ec2e186590dda1d1c175849d04e603a48478d1f19a205249348d190a9e152c9378d2304a234bc3ef85531a6a076c58884eb09ea1c8c08684ad02b21c140938cea893b152c2a8849c8e8f057c27a46ed8a9e152c2f5864708da49bc08b85c30cb21544036807100e61bb43a3827104da02a40f6801f0f1b0474175474787ee0fb41fd83d300e601c4036854b0aa209443898d1f1a4634bc6938d25043e010c3a391b325be327c06b841d02a6047467580fd028633fc0c38f3a8e8f347c2e186590c8e09cc1748d19167e464c16b8cff19a2061469a46ed88da0fdc1f683fb07a601cc2a7854b0bd6191c93781170b8219642a8841b08721bb417581ed0e26348c69292691a320e0c69782510fbe154c0ed91e707351c4e03891d08ddb11b427583ed02a6193432b84d488db045c2f586470d82193432b854b0a9a15442a7825108da1c4c1d4806d00e201cc1e983f107ea0fa4376828d0756106c21981bf1a3e34a46978d1b1a4a30f4349856702a630c463d84d109b23152376c54f0a9611b41d5854f0a9617ac32386c108da0ea403981170c9a170c32c8551086609cc0f686ed05d51cae17581ec8e27170c2a5854f25ae09c2376c30702a7054c8dc463b81da163e0ad81be86db0db436a446d83f6045c2f586470d7615342a886230566189c15a82ad041211b40df81550d5115a616c82d719a511b62a8854d0412152c68f8d291a4634bc6938eb31a360544019821f0d26010423691b303da327c16980d720561cfc18b446d9a3e19642a586471a320ba416b92ac83f7045c2f585c304e207ec0fa815b073b039c0df41fb8bd6170c13681170c8e19642a5855105d607b4035806f037e07d668f83791a39045e2f586470d76170c2a5854d25b6045c31082330b36188c1fd83ef07ea4ae413682df1a5a045c2a6854b0466166c1fa83fb0c8e17ac35d92b90b86188c13682df04e20fbc03686d70c424b6c0fa830f0a961534962856883eb333c59f841b0316335c66f8cdd19b6338467280d9070643fa08bc5eb0b86191c36085b90a9615342a881f5022e2ff47c991b325a618b40728081036710bc05441178bd6170c32386c10d764b6c0d981f50b72346c08b8627085e03ac1368d1d167e02a493582df19fe02046688cbd0536061413d863b12e1045e2f585c30c8e1b0496d81b31a5e084c02081f5006a16e4128862d1a4e08bc13182b507ca346468281c11a46154c0eb87230e56000c39386ed0f1a1d1c38181fb0b1e159c692804b022e2cfc932841b19a20e7495f928a822f012c69180310b8619642a5832f19fe045c03a83ed1a5211b4370c9ef066e2e42236c4e309c2)) (q (ReplayFast.packedGroup 6 0x2a1a9eac34b131d0d8e120836281ff03fc08f450b8826142a9e9c249048a00aa9e8c41320254f3e1b3916ea79b0bac9e5c10b09494f262d384fea69b19dc9a653c78fce324a908d21122ed4f1626b87cea787124c32e53c18be61efa7a7c6651e9d4efe26b9358a6eb19949ba53a78cca4e9a9dec60f0826172a9dbc335276d4eee041817aa773081c18253b7866e256a9dac391021612a29d9c60f08b53d3e33f8f4ea763036c62253af820a05ea9d6c2f905c5473619991cca757060c25453a983e60c3c18253a78a9219f49b341cd858a07329d2c4db09494e8e11a85aea743123420284fe9f73100c7dc41cd847e07329cdc5b50b9209ca1c3c54b0bce44941c3939c9e6f00e401a826a86d318341b48f368ac3476c9cd8560a73f0cdc19a8958a28319fc8a0539da24a44f49cdc3f507494e66204843aa2a319dc8a84f8b8bbe3e2a9cbc68d20e54e561b0832ca72701bc03482b6a7230d848874fb99f724e029c7c5d90b5d4e3611782b6a717089418e538984820b0c19753878cee3d729c2c15303594e0e327850ea70312349c04ddb831606346ed5381880613fa9bfc085015137360c5818d1b990e1e1c385caa6fb0e1c1d55317a62e0cba7aec5e50abe3d742b0537b83c200aa7a9c35f1ea54de61b29360a6ef0d044ad53758cfe136c34c537380960f140155371844a08228f7c20723dd45be347916ea6df123427f515984e249bc8ac536d808e01140d6536b94a20d1c4f04c7380d2031a606cc73181a14a462e536989e205640b28302a607009c98153678d4612343e54f5d83c23d7260ac67b0d063052902c5df0c021024846845b1f02494c21c50138c1e404a870c4090bbe42347c0843a9ed741fc248852b21c21fca3c6c2c30f1a03f47b5835105d51e36161920503d601bc115878ca6cb178431750858bfa18b48429072a40f190c9035363840e1a3c81683050afa0c3c34b5361848e3e7a89fc179227d19a62e786690aad3f7e32d82c71fbe143a284c5090a16126c20c802a8a0f126420b8506a6bf10347e541cd83ba07328c2c68f02760f1c88484d5230a125c7fa535d8bc2090413647ad8bba1eb432186ba8da31b442df8362a6b7180c11e82ad0bc20a64178826ca6b3124c3e7535784823d529aac23d0bc2172a99ecf39205a28c61f783c88f4b178420987a48e8317442e98a30864b1a842fc823b06ba16bc3a08795064a18fc27f4cd7804208fc66b51478d5a451a8b8c6ad22e10e661ea8398a34717a48d1511b8a4a446a84fc6ad213d428602590a0a6770f8c99e52f787ce4cea622c0f918894bd607c92f69f2701f47c94eb389b63aca92ec14125e9496e92e925a825b018c09651df8466477a853c66d214d4c6e288931a9b8f05246e34ff181a23fc287fc0d121fd0ed61f083b4a2af152c8ab41fb841a07ea93ec5e124f91bde06586f683f3084c0fc50d38cfa434a2aec22d0ab94c4620793108fbf05fc3ef47e78be61f9a90dc5db243546163479184a36708a48d947d18d021f423e4c13f0f911f1e34087c6851b088c14647ad8bfe1eb24afc80512bd3e060408f80a6a7056c616428b81c60a2a929c3e924a54b3606f92cc8c170dac305472d8d0e1cb2892c677224943ae1f490ea889f0fac2274fa587d23e927ccc0391f314d3e30780c505410d8e1b18f54a6530b1c994515b855a456a9a6c597074523a64748c2b243f17fc90548e993964d342cf859d066e0d2c1a18b6d18522c3c3568241021a487c613867b1f8e1fcc7f088e9264a4d3c5f048e9858617344748bb51e6a17440f38c22a6a34b6c2bb534f84823dc41618511065e306c0b3852d09f94d36520834713954d2e288850aa6930d54369534787f613d2825c22f20950b8e0ae82e2a6070e9498183a8a68b03ac057455d87ea1572171c2e323c1495e2578533268a495c2725345895e11041d9514583d245140f5534380e601b430182b6a683084c2a981c103ad023607180c70516023299fc6010c5a16d4230533d8a661114238533b843e4ce60a886e8a66f1784316533581d24c52999c5bf0b921192998c0ef037d4cbe075842f167d4cb6077908ea657039406340918122023c2e55329858a00aa993c0e5090d4c9630084090bbe172a991c5d50806107a990c401083d4c7e2a7854d0cae1934265931d87d60f2a14fd1a101f211d214bc29f0b7e0a5a98dc40d0bd2141c32486c0a4bf178c92f53199f3e19d498bc5b70d814c5604180a6a627177c1188625051210da988c0a30486024a987c5fd0aed4c367a08fcca4d30f741c1844124d14c2e815878b09d14c261d292db070e116a983c5db0ac146de1e491b7079904160838104a60b01e4982526380de498a982c0cb01394c0e2f28560a60309842e552ff861602a297ec03307ba40aa97dc3ed00e93fc603e8ff0a5ef00b406d814125ed1bc6378809ca5f31c6c0de52f7807e47b20d9c0eb03654bd60be81bca5cb4b94088427582c613d2135c26b0b6e09d2979c4ad024d4bc623183b6a5df058c22a455d8aba166a976c18325594bae1fa83a8a5d30fbc1e6525583d249540f652e7886602a2972d1e30dfd4b8e07380a8a5bf039c05351578582455a96dc38507d20e9296ac42d090d4b4e1f984eca55b01ec04e4c458282311409352a7846601d2951c0792517032c05b52758bb618aa937c08101be) (ReplayFast.packedGroup 6 0x19ec1608691061207cc1d1854d0a962e4c5c8857f0ad50e8e2fc86750d4e19741d182350b5a4c9430b84f8874707cc44d889d0cea09fc14282a501622894988909d038a0ba21ceca830bf23f1c3f98fe10fee1cec24682c10d4e1a447fd8fc103e6089418d8fe705c60e749d084ff16ba16b484680b105090e764cc8185030e060471b839d1b9d02ee04f813b123a0e8c19b808d123a19ec33a82c10d4e1a44332896b13c617e42468fc70fee1fd43f9873b0f363f8405d9417021a509c9d084ff13de26f42cf90d91ffe15fc4f840bb847619940b380bb061e1a5c2be91af06464e9c4f840bb905e20b433a82c10d4e1a4418481f304fe0a1415280b112a24c4408682e9017619721d1c67b011a19d416086a70d2241b47fd8fc103e608947f382e30cba0cdc24a84970cea17a4416896b047617e47e387f70e7609fc15182a512a247f417780a30177077484e409f858202343538691243e04ec1b3916f1f3a0c3418781f30746027c5cc889b172602ec5c8857f21a61e9c3e8409f85821a4418681f31f3a0c3c04686a7243e0d6404f891f18ce27dc33e848d02d202ec63c91a721a61f6c3ea87b91fc24f242b540bb8c06080c18d8691058241b49a680bb22ad0e8e1608691011a0d9c09d830d040607cc7ce831b061e41b48b786750d4e487c33283a317322e4c33d86c70be21fdc3fa87b90f3615b434c83af09ae13321d1c91d066e07cc187882d13e2180c36387f70fea1ee43cd87d121a615f46ab89ef0746197405dcf8f213a0ac405d491da43e2472563cac717320d6c5414fcba43e31f65cc891d866e27da237c3451671027e1aa8359158e45bc63e408d811a487c36c8691123a04ec23782c9212a0d847e08049044a17d495c8f8f02c219e47f3901508f618042048fcb013d40561b08e6b835a06a404480c6966f145c783467980921ab42ef8603231e091c101817128064052237d21f0cf2102423746798bbe487c36c8b3708f6180480986292212116c2be83af0cf22e645418b9306b646fa59bd21f08df11bc33cc3392879156e2ad8b370682296a2adc3450692286a04fc6ad0bbe172c314862f213e08c415b86790ab6490a046d21f011a027c2e484091f6e11ba04fd21f0db2145c046813b1cd636dc6da891d0bbe0b0434884ad013e38841b08fc1221e0c6c18c82e31caa1f24385876f1e62510c870944c9c432e5c1a589989c1f180c80b446f970a2e6423786178a5a2d7204fc13b05821a441b38ffb1f8241b40ff831b2886027a237cb85172e45945cc409f8c06177c314862f268e0ac4143943f2625023616082d3243e1b6434884ad0276185c2e285c10a2e39aca22921f0db2145ca0b8251027639ac20784090b8216f42e285df0d2212b420d83071df60d9c18a8f3102521c1c38590630ede02342428427018e383c71080790196027a046c62f1e4a0234237461782760b4c90f86d90d2212b428b8db51b6e39ac30b944585c6395409f80f50f921c1c380833702214d5630193548c2f487c36c8517282e04ec7358db71b6a24742ef82c10d2212b418483071df60d9c18a81290e161dbc798944b0bfa1804a268483090a185ca23908f2889513620d843b1e4a4b34237c46f088a3882a25c0490bbe1a442e58243047e427426a915724a6409c21e825f0c5551261f984f4a88f133c26684950795511675c8efb06fe3baaa21c483090a13d48498074a8834b340d34ac786b20d5c56353d384460ada099c133268d24762ef803b006a50cc48e5099899e133432a8657092e125402593d2923b247c48e8915119a19ec84c543f8bbe466c3148f890512132c21c86550cae10d2a1ec333166d50ee23d90e0a873164431653e596f24f9457254378932126c9e9d3d30b954e662ef847b273150d60b39152a86711ec2048438a857048ca155121891a3f8436e938109fe44845e7543186822542a17c3470686286aa16c34306c62b92a15c30f1f393dde28f8f770c194b9607a813f25c950a617482e305dd509e8a882e321914ebe04893aea84b0d1c5294de1831e3782a11c23d086a09c2a10c3370666260aa0fd1d1211d50767bb9152a8372664a0cc3471449505e19b833512a150561e584cca6f743447a751558bd604348aa47c58f8a4c821b6c68906d9158e01d80390ac515869bd85608c1b147c844436d8c1a0db282bc6650eee1e6c34e86990afa18e482b855ea14f123485350d5a5724352a09c34b14114e9624593a4a283122c8a05411881a10eaa07c7770941503612093f0a8171e6c9ba41398272125c084540986ce411a90cd06f072e4862a03c5912059501626d8f4f27df4fbc25053b58d2241825ebc57f17ad476e0f391db276a4542a01c64d05920d84804817520da05c47e854018d22427a9ffcf8108bd4eae323854b0f1945de3f19011270212343f487770fd61d849d59176a7fb170432e53fb86c248029fcc17927113f7e1628fdea7ef181c2bb45e58bca10e29fac1831be94fce12393f182f240229f7c57d0722157a9f6c5fb0b5d4fae0be84a48af70124025857aa7d31724137473383ee1ccc38553e780e60822377c7070dde05b29f2c31126e910862018420a7c7059c9d053e1838a0c229efc1c5041145f60bc917ca7bb0d2c4cb53db8696266a378d069037901ee03d80d302fe1bc29ecc0f702214f5e53d8a7f22ce)))) (q (q (q (ReplayFast.packedGroup 6 0x286c19b8b9916f226b45414a1b8cca27dc4b589d7135b19ec2fc848b09b63f1ca0787f4930726b419b8b4c92a30b049ce90c922a2009c18d811c924313fc05d940d0c2d247633a85eb245922162be84672109220e2e885e690db172420b8419111200aa2b0c5630ac11d761f8845a89ff1d7405d86651ea61b4427f8883141e2544525942f0916136c33f8675200221b452e48839ea619941a0834713ae260c4b5848b09b619fc33a900113ee21b62fc835b1f8e1fd43bb879b094a45a49ba44ff89fe0b243a885510b864eac197475da82e506a3a8c6ab09261a44320474b807200dc17746418cea31822f3c30f072e19943a887770ab241bc0e7869305ce042c25543638bfe1b5205dc0bb1fb60d8a2afc5151ee1156e1ad90e086c70d8c27f4513a18e1b221b1d0e501760d8c7ed855a86c719042f3808d0a260d8c36186d91b6619ec05d86650da2090488793890abe0d540b390bb22421fcc7e385f926f22b12368c9f50da11906632834b13c5179e0468bcf069626b2237c75d08450e8e2fe935086c711bc1d183630bce02ea237d0e506c50e1e2ee86c086c70e1c1b1846f19050d8e1b180ba8abf123435187e90fc61f3480882b922e64e021b1c3630ab50e1e1c380bb0cca157c3208c830baa0d243588a5d0fc64e24808816727011b4652d834b12a1190680080ba8abf02ec6338c6506c624821c3c08d17a202ec1c3855f0bcf1b5c368455f95ee0d145e74387811a2f441c386d70cea405a1c3c0bb011a2f3c1a48363146902ee2f380bb18fa220c512838706b6190454186750ce6455a1c3c0bb110628942f3808d169a2e1463e8665070e2b9443683110abe17e42f885f715062e4c5ae91a722ce16445c8455f8bd62d34201867b0d4219947e387f70fea1d2c3cd8b910d2e1a64339857d09ae157c96d84d2870f17ac353808d169a19ec33286750d7622142f785f9150608f48d38387172122165a684030d423f1c44287f70a5a2d74300874b17220e7e9ce9125227a0e7c31093088e971d843d785470ba24e8c3a546418c82179a442cfd71e85220e05d888306822b92441d0e50bcd19060468b3a8bcf02ec71043258bce476a05dcc7d1e0e4594199867b0cca4d2c2468403066a02ec7c285dd0d7619d450d8b310a8e174419291a714e50c96350823b0bf20c941918640817731f419a8f0726964594201833306b219ec8728883110a286c9d08fc71ed61fcc48e8fe115724e0458283230176461459953a18bf217c45398b33280e455a8c2d1670c4246129bdc59122cd3dce1b38f72a6b714ac87353518b224d442af534d818a0a5a9a5c08d06663f2c59251a78ba20e5c2ee86a70c060ab48aa823d07fe3eec13881cf012a484c2ac51778bba1aea8b2c08d06662bdc7e5c6751677177459d4f0798fa02342898fcb0cca023433d86c30db20d647838db30d420ce48b28fc70bf20d9c5625165891a1fd43f987cd064644827e5c33918c931f67e58c7ca2af0d9c9ad50e58bba023433a8b3a9f973f2c87291438c8648a2889c7971e8543967e586d7011a405e28a86bca02b0e5c8bb4fcba43e2e6419c8c829ebb508457249f586920d1c4fa4b3782f245e255cc52d211124861a48a52913b1f347f091428ad7180423d862c873b10340bc934a811b0e74046856a91370ebc79c486d8cf64f9492d886b92421f4a1cec08d073920b6a10834315c91436295910a811b02347e5850d06c2443c44d835b105a19d498c8f531f6e18f4195851110da21ac557824d02ce05c43c68ab91eba1eec2be937a905b3f2c44d835b0a1a0d84160808d09d6487c36c882d09b6405c9f8824710da21ac872482d8a1a0d84887808d1059226e28692230a1a0d848878fcb0cf60234275921f113617a433a915f1ea63edc31e832b049a059c0b8878d0ac6227426d8b37068e294c76ac52b22261eea59bc82f12d625447ae82a50c463b5244ec9d7068e292a44dc6d9166d14367e586170d4e17a48ab835906b6227444d8a83202a103428886030a1a05cc0bb891b1f1609148d350159f96455c1ac835b202a136c04684eb24b62a0c4cc836f068e28941568ee4a2af185c33a85e9202a3f2c046915713324594989c5110d81469e283802aa2cb136c245867b0cca2e1492d86c90fea1fcc3bb8fe1094a06143dd51578c2e455c2888f71282d455e30b901509b63f2c160808d09d6455c19b867509b6122c33d866512d617e47e387f50eee1e6c9ba830f2799455e1b38f0117e64426062908ca1c317e47e350178a2e3caa80ac08d16f20cdc4eb450da06a50dc2864fff86ce4d8a7e5d21f1f9627dc1b0910f1f1b0d1c52e4d578d1e41ca624c37b281527c623d93ff273127be1108208923b2c741998b78905b31241a48a4a811b023420690770a223ff430bc6170f4f0cdc710461793320ce44fa459f86ce3e7204fc6ab0c063e32046c09f011a15ae1b0935709ff13fc1a1943089ff50bc4c1408d813e02342f4867505921a4484a83611f6e18f4024910f0656427c2b1878c87472ce41a189f6813f027c1ced42115ca0d0c4cc40bb8d8e4e9c3f9409fa43e027c563921f011a027c09d866501762e145cc89991506123433d85f91f8e1fdc3fa87f30e761ee43cd8fe1073a13fc1d1816703424e848468b5c89ff19ec18786970afa46bc5c9857f172244f4a0c43a38bf2) (ReplayFast.packedGroup 6 0x1484a0e8b6e89a719ec29091f88777229445081ff0c162e9c14d8fe70412008401282cb03920eec7d98b8916de134c0d88b931746148491244d382760094010817b03510eee348813b060e229445083bb09a606b405e807502ca0c6c2678ae90caa0d0422c85e11451134e348813b060e058403a80e1035e05ec22ec4f526b107fe09d86910c1e03141b38f73035a2bdc84c820303fe11748e084d3099e023c1dd865b053a1ef4183445d82c601d41f683f708b942661b38fbf1ff64d3c1e082490dc52bde062860f01de03b457b505f974a17be1a5899c884318345b7429b8bde0a6c54385f924162e9a14dc36d174e17dc5b0829b171210849e8429ba89a13dc14d844f804200940bd429b85360db45d385f716c203142f788a1114a1a441b3813b035a512c1dd842108c2172420a829d20be4702210c36d174e17dc5b088a51142031414d813b06ce06b4a2583bb0d2251348468b4f0bde119c240844f172601d42108163053a187c84c429ba89a0db45d385f716c203148468b4f0bde0abc99f8467172610840ff829aa89f03142098f7b07823df2210c16706da2e9c2fb8b61018a169c2ce88a1114a08f4122933314520f047bd8b89133a148404c84fd1f5e1082a26c36d174e17dc5b080c51ee54cfe15780c508c24cfc2e482270535512e266845d07ee058c2408074a88717c42fb8b610bf22a1c2909443169e42fc808879d220251160db899ca88717bc2d3840908f6510c1d791cb27fe1dfaa21c0c508bd475e31686310bba1b6282ac20d20a91cc6384873123ad50fe03c80b4a87b1974082850302f550e61f9803b008a038c8255069819a49748348d06a86f3b9c723849f1db53a8e7518eb5093e390a779c3771de550ce2ef94318db218aaa16c40908f610daa13c6150109495e1ec9256a07f177c8bc8659207e383a812c47b0c02409288fc247223d508e248852921514b6696c924c9e7f1374291853b1e7e1a52930c51f24c1508619a895aa837100c2d74e0f8d5a383a320c6a70c8115663368558a73f0ce49cf53bd8d564ef27c5c6ab1f154cee068933a9f27033c7c9412d80b604b29cec5db2739476e34191daa2f719b48bd456d8d0215b2a0cc5df286545563539154a807170ca01506f8cda41ba3d6c6d70f59505e02091eca1b3198c86c540f8afa15fc2bb8c92a3ff47fc869540d8ba24fbaa05c47b08b55016233847b0a76148c60753ff9fc21eca9fbc7770f362f3a86bd0d72221158e2f18562a7df0e5c990406980d2121a9f6c57f1fae47fc85250d78afe435a9f2c0c51ef91f1620087c4a64311a499053cd8bba180c353810d1ee20ab4a1150d7a1ae42929e4d3ef21492b0e07a8ac2a7830cdc19c8a0aa40b1a3490253bf9852148460f53ab866e0ccc4be53a7866e0ccc4c553a5870a0e9a933c5e10c06499a9d1c60108bd3f762fb8fdca74314948804f6f8a4e3dba9cec5fd28714e3e87e853a8d631f543e986dd1e821ac22f3c79b0bcd452e300914aa563051495853838a8e17449c0c6a50bf208ec2d753518cea1af22f3c4e10bce1a6266bc1dd19ad45963539164a69717dc2939224a2b308f48ac515f8bd6457a14dc60f05354c4e11e8603055a0a62984c5a70a014b8e29090ac8537031414d4f518a4e3d42902c3c709a9476e2fb852f0d99469e2fc91a684cb097413285caa34f17dc54f5185877e15da25dc3af09752f3e3328bcea2e717a428886bea2d3090415b45618bb619dc2b049f1881227c28b2c60f22a944960f39125086609aa8a8c18521e544867d49110a077104c9c1903a958f17f456340bb8bfa02ea879c665274943be1178f9aa1cb0f041c750e38bba19cc1d150cb8926143c080840d0a352b1e2ed8ac6a12f3e7c2db915ea0671a9411c8fdca02f103428890769fbb10049c74fd78cca432a7c2c1791fba48e23ddc52b21c61eea7b6c13b0d2219243258b4c9e0f17e4710c7bb1eea41fa6d9c675229d320e048817a913b1a8c36287f5113a1fca63ec47b24093196288843697a31a3c9fb4bcf891650125ccc08325c52e4684e84d093e3180423d89f124a610da5c2c5e926252de634880fe96bb17f434780ba969b13fc7e04b339eea13ea598c7cd0f2613e2582c0c50c1e2bde80985c905392b9612482a095af423428d4ac78b2218aa3dfc5fb08021efa562c40527d929ce06281ac944b1a3c9874a1ba0661fd24d6c5bf04e11ac656b86b093070e841c7495183e61f462bf87d09243459c877923a90db178413847518a924f022b6c5f10ad91b867a9832b041113fe26792bf09a9077e2069076817719fc26d848b0f021e6c25b90f31e9d023627f808d281a02ea046c6e109fe02ec35581df0ea22de433f808d172e17ac086886d17324f943e98f411f9a2d742ad8a83047a4ef2046c08d0ea22d340ef86e10cca42ec86b93e483bf1b843a88ae5062202ec33281df150621b45cc867b06b617e47e387f50f364efc34c486d8ea21b8427f942d1331077e34886e10ea22b94188808d169a02ec24984ff0cca0da443690bb03be2e5a436cb990cf61a443f4879b0d32135c7b647518dc25082371c2cb0dc5077e2f586ab047a180c1569155212e09b48ab810d0bd61aac33981df0cba0b34436436386d60d8a370c4ff0176503404684ff124202ec4a8921f021a1d4433286e113060e5c8d38ac70cca)) (q (ReplayFast.packedGroup 6 0x3ee45ec44238cea02542b6865f0c96109c2118b3718e1108e61b8bd9127e24ec20f852118fd107e201848d0ba20e5c350854715d23d0c85387950f261ebc3b085af0eee41bc211841f0be212a410c83e501ae052c2c64427848e180c04a86a10cea30dc2b685470c8e19149928f8b181631c429685f7080a0d7c844910f0f2a298c2e985ae813f19e418240958cea0254531823715aa08e47a98ba8812b19d42ac8ad5055a191432393550c06178461b809f18e212342d685a1046a15b432f826d04e2073c04a8abb17b24c942138c0b266e14b42be84f9242a155a55dc397242245ea2acc67504764e445d4409f846a19d404f93f11751027e33a823504762b5411c8a630c8e17843229355186e15b404f8bd9072e0ab42d685a11f7609c40e7809524261562558c6750c922a4254dc3671ed92a4628d8f588a1b1a0c2864a11a7c64e2234fc69f0a8e2b143f591108baf123428f8faa8adb19dc2eb8b9f173a15b41b0910f185d175e2eb86770ada0d2c4e646b18c063e2a2ebc6b1174619ec2b6808d0776175c33b86470bfa2a6c86f834915622aec5488a1126be2e1a558c56d1746023454d91f70b3a19dc33d867515623d4c5654ab18cf6138432f8a8716be1b1254dc65f174619ec2b6808d09c21fa43cd86990fc63d0435885d70cee19246258c4d0a4e149454d81331561313633d8a8706ea1b22625cba30cf602343f4879b214a15f481685d68d6315b45d1808d0bf219ec6258fc70fe61b748fb85cd0b42197c3fc86df0fee1cec27086b10d3242942eb857d0c864214233922698970d6c5d149218cbe19244904c2f86960d244a94c018872146a5d1c5d7241a2e8a099d167247604cc9024bff881a143a4fcc64b0c864ee2492d16f24a23ce22ebc08d243e2e8c33b856d0bae0ce49ed45d78cee15b449289f906b619f42b683bb0cbe138433b86471fe61ac42eb8699069627944a9837b0f4a4d2c4df4bcf805e00cc2554ba7878213525d2c2a31f7927e61a589f8924b24940464ba38cee2b5c2b64acd8bbe383a564cfc1223a1f3a492c56d0cee192490f892515922b3433e83bb15760ce45428ba3150e06dc4af4ba38a4e48cc54d4b87950a0cfc4b64925a43e24945c38677173e3d4c5d04b9f867215b25cdc4eb1e052e1e32f856d09c219f433b86751ea62b2c543903716bf1fd43cd923095970eec293852506722b2a56bc34b13fd2b2e5c38b5f16f63d6c0628ad6924b19dc643856d124a4a5c543492592462494293852517fe07fc626456d8cea19dc2b68c8d0bfe2b2c33b86750ada323432186d4959719d433b856d06d632321b1c64306c515b633b8675191230bc04684e10cbe192c321867b17362b2c2ad87f70fea1ee43cd90a50d3215f41878b9f0a4e14942908c0118a231a48b3813b1f66321418483af03e615b25cfc6770cea3224617808d17362b2c2fc9225036e27f25cdc6770cea192c324864306ce2e6c628813b16992e6e33b8675191219ec617808d09c2197c325848b0a4a2e4c3fa9037190a4d8c8b787d302461df48024b938cbe190c3c0879b097250ac34c4b898bee14b43624b7d9f8204ec84a8319240a1b825b7c4050b152d8698687d2969f2e345b98b9f214e2d4a39ac469080243a22c6c7350b192ba67a1921522f52a1e33584e10cf64412514c4eb1e5126761f683cc8bab175431c8635216e42b2451cfc922d61b243cb863925c522861fc92a68b1717dc7b541fd83fa2e4a210c41327c907f62c58b6120be1a9c0fe8b7d174613744508ba70a4a10845c4841316de13ac6d3899d036e0d1c9128a290bf24d54543442183fa2df44508ba70a4a2e8c33f84dd0b162d8421090bf08061e4c3cb90111ed61e043fc879d0bf240a4364853d150e048c1aa81b114e522860fe8b7d174613742c58b610c02417c21086d70da6228c5c4851d217e40443ce88a09147417c36b81fd16fa2e8c26e858b16c240ec27581951145229626e8f448bc711a42918f688b171084200846903fa2df4291905f16de1364874853b17361e842f186730eee1e6c5e78ba28843162c7a08b4f03fa2df45d1867f114a2e9c2928fcd0d8a156c5b09443150e11ec21048a5a456417a451c99d036e3ad22c5c58b169d22864ce889f836e14f22c5c1fd16fa2dbc26c848b0f3a1dcc2c584a10722511482f85e903fa2df42a1853d08ce148c28e8b611712104c632458b8cca2e8a210d3d117110a6e33d86c483fb2e4c2358ba510162e9c0fe852705362e8c33d86c50fe63f842c584211711162e0fe852705362e8c33d86c50ff21b7c2358ba5202e2d3c4ce8469200d11ae5d1921f174e07f4293829b1146227c33d86610d8a1fd43f987f90f361b7436f8b6f09c2489485286990a76444406d821f029a11ac2c54641848a4ef21ddc521221507f65b0829b0c162e9c0fe835517260eec5a78b6f0c822e2429090c7201d190634888a51142124c7ad8f571236267428d864106862ba21ddcb610c162e9c5c9829b16de17bc5d290171712267429081b707752bde8078c4b0fe50eee9128ba283fb182c5d3813b0d22228445281fd1f7e3fec1e0865b059a0b2c01584cf018206bc0d681671ef606c45c48b9309ae2bda0fec60b174e04ec34888a1114a0eec11281fd1f82196c16684cf09aa135c1e0802b018206bc0d681671ef606c45c48b9315ef) (ReplayFast.packedGroup 6 0x13bc55544a9884e225433a83610a3212a47a98a9506b63c12254c675084e1464047836111b2443c44a867b0ada190c2e883970952144c26d935b18da17f43bc45138ba2310c52789df1e86100c7d7902e895304ec33b85a124a63c52213c895011e15b433b86750c92109c254851316a62e345a7935b0b9b135c3e78b808a2712a4213808f112a19ec2b686750cbe192432183590d921fd43cd893b06ce144c2e68bd50afe3d3c34a93c5178d173633a88950c8615b4047842709520d6433d893b06ce144c54a823b179a1b243fa80bb178e04ec2fc808f0cf61b243fa879b0fee1da439d88950d4215b42a386750cbe192432189210b421f3c5d883af09ae2b14202844b0d2a173444245138cf61b243fb87af0fea3f5c2f380bb0a2524ee047867b0d921fd43cd88950ada19d432f864b0c92236431985e726c6144c5648bc68a271b243fb87af20de144c2be8c431582459c9c1840117ed179e5ea851318d912a6213808f112a19ec2b685470cea197c3258bbd16e6307c2e8840306b21b243fb87f527021e6c2544427884e179a3afc33713a112a6555836711b24d8c6194427811e19ec1ac86c90fea1e6c3fb87b9112a15b42a386750c922a442138bbd17ca17442fb840120664e045228aab06ce12a2213c6490cea2a44047867b06b21b243fc86df011a254429e81b7011e197c33d83590d921fd43cd8699062a15b485285890afe161c2be87f90dbe1fdc39d88950cea0b4c321853b0a7a06ec1bf842717aa2ec4839902d0bee07cc7de8a94884f1fd43bb87f70ec21ebc2e8839727de155c2138c068bcf2254047867b0ada19d45a985d116e6023c32f8649172e2a442f38b650ebe4fba44ac56d22222254911808f067219ec33a86490fd21f8c3cd8f41206e1b1436481fd06aa2a4433d865f0c964d8c3e8489592762254047867b0cbe3d2c80c8fd2927724ec1a589c892772254047867b221624ec1a589aa9277023c33d910b0cbe15b449d85cf21be45243f587e90fc60d541ad87af1e8241bc362857d0bee18cc9bc8abd155a459c54c48958ada023c19c85cf0cf6197c32588951276442c0fe8b4b21be45243f4835506b61e6c9b18a80912b2dac5a3867b1fc642e47e491490ab60d6453e8893112a2d5c0ff8b6892a31384046493ba24240da487c3c108b5236681b88a98f6e1fd23e8c5f70bf229ea3dbc79b0f6e023c2b6864b0c861f449d490d2914f197c32593628c67023c26d848b172514360f982070fa230ca254c08f0cf615b433a865f0c964d8c98989511865123e1a589a6884f2f3c21386e520a61c041cb92190956123c0884427921e459c46c441f8bfa180460340958cf613843198a86811f025420f833f0a1a109c33b86750c92191c32184a90a4e1484292893b1152229c5b18b8b16fe18042c68a910b8e13547c58c7d011e05cc49fc3c1208124ee213850d0952149429085270cea192449d8c4106c23db249dc1792196171c5f644a9927612a404a850d0ada44443f18f41206e4044325893f14c645e459b816722a631aa531d0370f7e2b3a254c0950a1a15b488887e31e8212a43df8aa8895309dc254493f9ea60254213850d0ada107c88887e31e821fb436f90110c921efc0db853d220e135c559923b26b22a743068abe92770254213850d0ada107c88887e31e8240dc3f686df202219245b881fd036e14f488384d716fe48ec5b1860d26b22e2a254c4a916e1156606285588f7f0d6c8b047a58d06277220fc09506921e943df8095084e14342b685cf0cbe191c32289e912ae273c7b0841f0482270c99289b28f7f4fe44ab47a5812a1e5619c899e8e1b146c78b467989b24622237c35d201d109e2b68095224211bc2138b9489533d4c55444278e1a0254286879506b6156c2fc900f0d0614b4213834b1385109e38686790a1a309c32380950c0215b488887e3202212a433b865f0c9619241b08c7d16fa44442e789dd202a109a3cac70d012a14342b685cf1ec21e549bc8a9c8f2b0d84887856d012a173c33b865f18fa44449bc8aa9100a4054549470d8cf227a41a580948cf3025423786790696267a33cc6492479143604a921f282512a62f093891f22059c1ff936e88df0ce404a4427979614345e244238b92115c150441fa2221fa43bb87eb0ec212341cb9123264614cc25040958cea025490f8c94850b171c54881a12119025633a842315aa0d6c33a828518e215b461b809508462b542fc84a9175211bc3238c0b0c0219e42a386a1084e107c33b8c7c884f4e247f68167084d19e62e885d317b23fb4531446f8d42151c202846f0b5e174c9c88a6288df1014296848d0f2a13e2142c67509522ea42118ad5012a1a8461b856d0a8e19241428bd9072e17440bc93890b8e298c6058a07013210043df846e888f166c31842858cea12a45d486770c8e0a143d28c7c850b103433a84a91752108c56a85f9012a1a8461b856d0a8e190c60581791ffa4e2463f8c5b17f6298c26c86830916476c2e987f70fea16bc39d8781096e0ebc1d88447191e0a142fe91328b4b0e442abc48b0aad12a633a85a4883f15b433a8bd90ba230dc1cb8095127e24ec2a3865f0c9231fc2548c710a42107a2d0c6490c8613522c6c5c7033a15668468a908aaf136425044238cea108c38644a997b21a8463f8a91181617dc23487c4884f))) (q (q (ReplayFast.packedGroup 6 0x3c292808c857f192415f8b5324662ec215fc2bf0696269215fc6490b8e05e49ea42bd89521b1a141c57f0f8d05ae20d83970e1902ce047856d0afe19ec32f86490c8605aa04fc0b30672027a13fc367124902ce0478095001e0a0c33a808f013e0254325835901662b041b3827f18da27e479c820722de0c3c1d78ffb02463acc62140b38cea02cc5e6809f06b2023c33d86c30ada190c2fc855b0fee1fd439d879b057e15f42bf82bd18d90afe33a808f012a19ec32f86490d2a3d3c9e28c42857b17f48399433055307cc5d240b3813e0d640478675012a19ec2b685470c8617441cb80b3158217e42ad87f70fea1ebc39d93810f3641bc7eb84010afa31b45fb9073124207cc6218fbd06f24dd2059c09f06b2023c33a856d06ce09fc63689f9205a0c3c2be8554813f19d404f80b305522e349bc8ac085530254007808f0507148404640b3813e0a0c1549379011e15b404a91110fd21e6c007852b0a5a197c2e7867b0cee0d84059910f12ce2a5c80a8c7d151d0aa6047856d22221fa43cd800f0a5614b433d865f0c920aa453d8a7f124207f42bf93c50d290aa62b682a922210a0e14193dc85531fa41b3808f0cf61e6c3db869703f90a0e1b0910f06920d2c4a7409f811e15b42fc828305520d6c04f42a98552003c295808f0cf6156c3fa879b0cea02cc1b0910f0af10aa604a800f011e19ec2b686750c86156c3fa87810f360aa425684db09163d3c9ba90490afa15fc187860118da0d849258577024612ea154c08f0cf6156c3fa879b0cea02cc6214283812a003c047867b0ada19d4324808d24b6149c2908b5b171a04cc86b846a84ff22a43634095812a19d4614834b13950256047867b0ada09fc141827f001e149c04a864b166e0aa419c8b568553025433a86490ab109fe00785250a4e025433a864917ca305c2648a90812b003c33a93bf001e0ce41a5827f012a14844e5427f8696023c33d856d04fe2592141d1110fc63d042ad91fa84ff44842ad416ba37e1b1c1d787f509961e6c876409f8cf644847e34095a6f22daa007c00f06920d2c04a833913264e444a54095811e003c2b685cf0cf6197c04f86c9011a47dc3f4879b012902ce1b08282813f15b4890800f8a1a023c33a809f04fe003c0b584db016505ae3218675011e143404f835922ea1fd433d879b0d2e003c0b585f90fee1cec32f86950d3215f415481f320e505ae05d8ab4801f023c33d809f06b245d43fa879b0d2e1fcc7f087770fee1da439d850d084e15b42a386750cbe192c324864302764f1434a86990afa161c2c4830f062a459c18491a703e6012410282a910e221bc2fe8a9f0aee0ebc1e28395158212349b38405057a0afc2258501089a03440b5800e872b10347bd8f4c85530d641bc8fbc801f003c0178033094d003e372800f072a128213fc58d011e027c1ac91750fea1e6c3fb873b0cf619d432f864b0c92190c1548c5702764f14141869906ce0c3c5689091061208ec0f9837904fd0aa633a858d126224d4047809f06b245d43fa879b0f021fdc39d850d0cf61a842b685470cbe192c321848b1e9e18cc9ba91410f9a41142c3858906ce0c3c09182bf15a242441848125047607cc385827f055240aa2c6c08f013e0d648ba87f50f36143433d856d0cea197c324857f0d2a3d3c9e280b3866e277a04fc50d011e19ec2b686750cbe1924059809f03fa15fc81b87f50f361a547a785cc813f023c21386770cea0d84887809f0fa63d049bc858c813f19d4047836111b224cc887850d084e19ec33b864b0c860a0c62b863326ea1fd4187809f0b1902ce286808f0cf619d42f391750fea1e6c0598361221e18cc1418579949e0d1c4ef42838cbe192c3248ac88167023c33d85e722ea1fd43cd86970fee1da439d850d084e106c361856d0cea197c32486470c8622bc4558a8b0bf217f405d8b81278a1a5434c857d0b0e162418a8579286615dc8b381f305460ebc5b2827f050608d42d680b31f16112c3748b8d0eda144c23c46978cbe192c7ff45e78a1a023c33d86750cbe192c1aa835b0bce2a2c9b182071e721f4c7fd83af0efa43745c045e78c86192c1aa906d06b6143404784270cf619dc33a8f53221e21bc2c687f50fe618cc7f08ab51f0a2b04a1a863c8b1b19ec3628c7d234d1436047867b0cea1434364855b06b22aac7a98b728a1b109c047867b0d8615b433a86430fee1cec286857d0afe30cc2fe9073286607cc151902d155617e41ad87e11f7a29149c88b728a1b1fd43cd87f7011e19ec32f86970cea1ee4187850d1556179c1b0858c8bcf109c2ef867511e623c4047867b0c96191c322864311b20c147ce8c3303e604d42fe82050fc23f6452285cb048216363af8b728a1b023c2b686750c96190c1b3850d060913262068f4d02ee05cc2ef86770cea192432386450c86163423d93250c02132463e84d52336011449f45a1a02243e2289c60d1eea2e22254d0391fad109e44a808f0cf61a842b686750c961924321842709522cdc0bc93890b8e469c36287f70a26179c2d088c1117e4fea2d0c67b234e1b143fb87af0d42151c8378fd70afa168454f93f1046a3f722f3c1792712216c42e93fa8b431a843f0823703e63f748398c068a27151c5de8aab0e8229147f48be48953109c04788950cf619d42548bbd183e0d848878a451ea6) (ReplayFast.packedGroup 6 0x3c175463383ba0d8a2f7c691059619722f3c4af096639ba2ebc0a9015e178404245cd888a1bda2d7c04b25f516b62f586c08b1b17d48ea45799f4a13322bac5eb04824644360456d860a067c184455987d60f322abc6ab27fa143a2aac6810d9914fe20a80c108c914362a6854b0b3512ee25d91c4899308b40f542cf859e092c19844bb93e63f6c1a38a5889533d0480884910a564c2483f44a7882e0e3a252c083005512862fc835b0d9911f635593c288d718fc31c835d0e8a410a22ec9511902136462e444d835202240d64427a782268c1a58bac883f11f494a43bf97e22fe21b1c00f28510cfe1cb855682d71024a05400f86c6003a047c3271011003e047800f0cea05ac61d42e78cfe4192172c3ef07950a4e2f0915a850716c422d427fa0de1ebc3ed84e1214a18e485e409f838e093a047c09f011e15b432f895104fe173c8fb87eb0fd21ebc3bb879b0cd21a5434e81cf0c720c3c252810b05cd09fe0078675011e02341418c75013e15b432f8951091a42f45ee8a0b0a2e0a4c13f8c0e8527177c33b86750c8e1914300847b264a4e644f8825f05c10a0e32486750ada003c04f808f011a0a0c4a8865f0526317c7a787db0faa1f743dc87750dbe155c1c8940505ca18042fe93c7181d0b9620685df0872191c3228f8b010a0b9412f924c85cb19d4170c6d90c5d0a4e04f800f0cee19d432586490c8604ec9ac8fb314161b6427f830923a2423c0db90271d790a0e5ee8a910ba241bc1cb8c0f0f621d8c990409f850615b4047857f001e027c1a58a0482d70d2c4e940b3868e274a04fc67502d61b640478283013e02cc0078c2b22621fb436f86770c8617f42be857724a641cc2b686750a36274c78b85531d8e0b841728f991df639542f086930316107c314423b8c5218ac078848682d719dc32185fd0afa15dc929809f016615b433a83bf02d5027e2b682830b9e023c2bf857d001e19d4149833f013e308463785fd23ee1fb436f86d9084d027e2b6808f001e15f4141833f047615fc61a85fd077e177c812862918562f9c233851f013e14fa11dc56d0506023c2bf800f089a18042fe860318122b4c2e791110d3e1f8c11b823b2022298450881fc889b023c2be833f050615b488887ed0dbe0efc213c5df0c5202344a8841f88ce150a1dfc6750db10e5636c9024867f15f4149856d0506173c047800f0cea197c36c9025072a023419f81b713d90e5661581b713a50cfe04681b70bae271215fcedb0aa63b02149c40d0c92143c047856d001e15fc1498283140a05e419f81fc852715f4321930f0cee494c206857d0c8a190c2ef85fd20e615d4149862d0872081c921825f27a50a4e321857d20e6103432285df0aea07242418293057e018c22e42bf878a012c1ca4293881a192428786490cea15f433b92530bfa190c839840d0c8a177c2ba847b09060f2400a8293085e008c27584850392012c141800f011e3faca1986d9044601d418d812f1fca3e740ca83bf011a254415f8eb5031a38321dfc33916e90afe4f082bd8a462712149c4850bbe10347b1843d262a097ca1942838cea1b64047800f0cea30ec4a8808d0ada15fc64985fd0afa0a0c63a8293181e147c30690a7202202cc3ce85df0c52119c8584293a2ce409462f8bdd0a3a439a141c00f0cea15f43248283181e40945484283811e003c33a8c3b12a2023433b86430ada0a0c929857d0afe324c83985fd05260f141df82bd0c52177c7868bdc857b10fc047800f0cea30ec4a8856d0cee191c15e8c3b0c5617842ef8db914ce3e645ee926d09ea0e5c7038ed904aa3b0a15ec43f1282250c07884871f1607241ca4293875e190c2fe800f0cea30ec047856d0cbe317c33f848b0a4612dc14987810efa02cc3d087d30bbe3cfa149c4db0cfe43d2142c0e3051e4f4a141c57f192617f4a0740b3801e483433a8bdd01660ce45aa427f836e3dda059c6750166190c007923717b902ce1b0800f0166443c51b8353136902ce3219236813f1f9488840959fae1eac141400f811e0254007809f0a4e023204fc09f0cea1924213827f057a0afc0bc8285178e2ec45a9813306b202cc5ea4285813e05e421386c30cea1b64149828506b20d6c5458a9b17010a160478095013e19244a8867509920a145cd4293813e05dc0b98179084e19d432586470c86235c5b28bef06b202cc20f8c0726b23ecc09d8f6d1f164afc9b98309047e0a4a15fc5c70a1e10345d842bd813e19d432482bd063e05e4287840d057d0af6047867b0ada44443f487e30f363d042ad856d011e0254213867b0672023485290d70afa113213fc427011e025433d856d04fe437c3f587e90fc61ebc3b0879b1e823f5c837855b0afa0af47e385a708d60ce4226446b8ada174404f80950c9619240bc8b37100a171c9c4902f14190af604a856d011e09fc86f87eb0f5e41bc2be867b0fc63d042ad8fd70fd21e6c213809f0c960d541ac82bd089a2cdc91c8a96889b07f434b93d6857b027c047867b0c92171c0bc85ef114e4f5a13fc27f013e19d432582bd11ae236c89f8b64857b106c558809e84ff106c04f86750c922a442b6808f012a0d6415e85d1084e027c33d86a10a8e19d4325864911ae236c6038bef1f664d641e2827f153e469c2ad823b0fee16bc3d783ff20de143c2be8f7b040a4e5a213c08f012a)) (q (ReplayFast.packedGroup 6 0x1fb60f9830f0fd927ce0208d3d166a070486749f18afe363224ec8db1b050bae32c864705d612724d5c0f52145250e3118d8e9267020492649318b0a09440c6809a925701e42a6854f21fe4a2c6c2843f08924c746c14925a142360a479c37f1a45230606680d919851d963b280490b72170c1b2904f0ecb19643b248bf806e15442a7808901fa00aa3dbc7b71a4922be45783e707ca366a457ca791b5122ae2a5854f250122a60b08fa28f6f346c2b38d2e8ecb45e41fac17102ea3f42113c64d0cb2152c2a683fb23721434037822720c213ca17fc2ff07ea04344ad8843280619b619a89a28cd30fec44a45458cda09fa271c153114d0fd63b285450b061edc1fa92c71a5d0fd62a285830f6e076c2a285830f6e1f0431082ff021a152c2a884c90a9a191c95483f523720b4c59a91df07a60fbc3e781b71a4e346468e8d251a520374021866914ca0dbc2718d2120aa0bd468d47c18b7216cc315862f1ace08cc1fc47b78eca1edc31386251b7d1ede2a285830eca0bfc08687c10f6e2256118850c8f8315143b285830b7216cc3e0862907f628323e0c2ff021a188c3dbcd2f036e3e323b2c54d0a961edc17f810d068e152c2a688af14bd16162a585511011160e8ea927a8abb095c650454585fe04342dc85450a9616cc2a685510a9e01b40358061019207ac2cd855d112a18b4075848501de12041d38b35115224ac6438a5f191631e45e98c0313e2160c2c281b90bb217cc200902b28061c2c5d086a504721f043b287d718a604a409d8c9b19de095467648a98a96153c03683a70aa2043403581eb0a9a22bc46089251152328404c87b69153154c45f489580da15342a5806b0aa20bfc08681eb0b8216cc07480f1112a22bc9439243118222a42a98259195522a66a08ca1083a34f244ac54b00d603a4076855105fe04340f58a5f112a346412c8c9e912b152c2a68c79036e1eda2aec06d0a9a152c035859b0aa20bfc08681eb1a8e157407680e901e234bc65b889504b2297244ac06d0a9a152c035859b0aa204340f586590c8e06dc967874705de46b44c6455d80da15342a5806b0b360bfc08685b90b6618b46b180ef0aba34bc52e81b712b519a61298d1c8abb152c2a8806b01d607ac44a42ff8db20bfc4548dbe85ff19a42ae82ff0a961534119859b07ea0fec4798623115627e461d48ab928622aa479c23307f216e42d982e08cd31574334834b108a22ae2e1865924ca0cbc21343f58a96153411983f48cd319a42ae85b90cb2152c2d985510c8e0d141a5898d05de46cca18466985fe157411985b90cb2152c2d985510c8e4aa41fc82ef23660b822aec55d05fe26ac49881cf061e22a42a68339115607f43348baa8abb15442a582ff135624cc18c893103d60a4c16f82d3115215345d68ad906ae0cdc4f9855d11e527ce6738d8105ee4b9467e48f3935615442a582ff12660c6449881eb0b66170c138831b128623cc16f83f90c460fec4f94931935609cc4988339069228ba1fac3f50b3527ce2e085b30872368c65c8d8f13f227ca139c5c30b6609ca506d2830f9d27e69468ce892670bfc2e185b324d609cc4994669a3fe19a242fd07d10bd27ce20e8bbe93e3327c68e82551a3126ae2e18fb6934b334449fc18f193d24ee13881ea900b064418642ff85fe20140ed4935844e0822402c805114e191c32c82e91f0615a44c6834b16851f6e1fd850c85ff1f6c3f6854d0aa2088c10482ad114e0bfc40285c30cb2191c1748f5512674674498ca67066a2eb23edc7ed0c9a1964498830702aa49dc0df806d00d61f6a498c2ff24c649e246cc06d00d61432402c0390c9a19642a58551100a08a40f582ad1fce23641824805915224c4116880503b524c66bc83791ac51f6e82d87ed05fe1f6a492cd370aa6356a490c42d074d23ce2a58551007208a482881ea91b715342a784c3079923662a68551051a229c82d864d0cb2152c323849d23660bac07d81a30ada426a460cbd717b522fe12a8caa915f29942bf8a60915322a42a5854d06961eda455c54b15ad22a62a5854d191a324c2bf8c94914f193432c854d0aa20c1c14686a8912b351c12a8cb6910b030423048719b22360c20e8cac90bb089c7f342e58a96153c97541f58a9a153c17241db83b607d2404c22903d520163f68fe70b72170c1b39279032e0a723f6c64d0cb20c140cc83088fcb35142a98d888fc317042a585b30a9e0fc421dc43b07551f760818c308fb716e42e190811fcd1f3e3c784ba8b27164c8c243f987f214323dbca0913fe15fc50247b18b6e16fc315478f811a30aa370c0ed27190cc61fb904c849b42541b0901b044a04ec34882c920da1da43d88165049a05d40b887b70dc109361b0901b02ba05943b49095044a1a44164906d02760cc43c78139049a1eda3e6c08d09751ede348820526e62e423d8c769212a0d8480d82250d220b24836831d001e453a3d5ceb91e4a14dc798478fa2f20b3c1044779805208141e54353869e0d4c942476986c2406c84a82250592018c18e800f0e951d8e33d85210cca25442d092448ebf254434c47458dc63d9225ec49109791d063c790be8e1b017c02d84ec8cfb19f47c3429b8bee0a6a366d01320051a7e809855927c91a5e300922e8a13141c7bd85088cef08dc81e46758cfa4fb2322c0470096135231fc2c10c73) (ReplayFast.packedGroup 6 0x8363268657008e012c26841f5885e146a0eac15f07ee13ca0e8c0fb1fa101de2a5854d25b900362179344800b3624006800519b601dc1fb874680ef01dc0068d8b000a336c6c385351a46025e0ad933080ef362c00680771b0e07540028cdb0c9a195c32c8647012e13dc2ab932f195607640e88cc483b3011445f41d5895a12bc0718d8283a3362c2a6854f03a24c7c5f583d10892360a0e8cd8b087e24ac3cc853081c715342a78558812f01dc6c3800d1b16001466d864d0cae152c2a881530a2e038c6788279099e0434655803f133a051405c88fb13ae311c525878b012e40ac10581d103d634f203bc00d000a336c32686570cb2191c0af8d3b0aae01dc9988d2280ef001466d80e31956057c1fb84ed095a34ec685807701a631140ea40e3885e145203bc17f0a2a10bc655400d9b1636140ec81f51a46036c0068d0b00ee33c44ce8181188901de002815319b500360fa8d2303b236146c5800519b600dc07e8d3b1b0e053c00680e30f0e1bd4382820d008e1f747e88cc500ee43fa106cd87029e04a467841f583b236146c5800519b619342dc85c10cae15342a7815b037e01b407081f5198a11846858445079606446c184d519e212d45f541d99b0a362c0028cdb0c9a195c32c86470a6e14cc6918d871a7607620fac00519b6193432b86590c8e059c0ecc5570b8216cc8f485170a2a007c0868439225a029a0eac15319e1038e6c28d8b000a336c1f180b9133a003407d8cf0817313944a884e8801b362c0028cdb006e16e42e0854d0a9e12b44ce84af19e2360c02383d1110a3f42002c0b91ada038c6ad88f3000a32ac0738582800b02e400680050306342c0c48d230c9a196495940e3801a00140718cab0312348c0dac0ed0b05038e05c8d6d036a1fb40718d4c836b0034002818b1a45038e07480b91ada15342a8828d1afa229c1ba8d2302aa06fa006c0b91ada042c10d82171ab60bac69e400581c6361405c8d6d0292001467880f5036a044400680dd114e356a006c0f5007e361405c8d6d029200bc2a6854f0dfe1c0c382902b07a60f5c6c192f3079900160718d85017235b40a4810b005e19642a68647008e08340fa873f0e0608940028cc5007a1b9400182ab1a7a0bb416d8dc70222342c079800d03aa07642368cab04aa356c4c38317128627c2236c5510a9e00d425242ab81c63614112802f041a02e46b68149000a331401e86e520c607d43818047021616e42a585b30aa2153c01c82eb05560b4c08880f3000e03dc0158d0b010632ac04d8251099218b2155c0b902160bac6ad803d1ada0524017854b0aa20bc40f78d4d04a20aaa002c1f50e06011c05c8d6d0292001469e80390fba342c07b82d9022100160fa870308da356c0718d85044a083402380b91ada052401782db1b8e04446858005001a1f743728035000632ac12a81d488db02e46b6810b05d634f46e3819d1a15089606880db198a065c69141f581c63614393822501ba03440fa8d5b198a35341b7c22306a30a3c7f3422581c6361410680b91ada052401785b90b6640ac0218041007a360c6a68cc5044a01cc1f78fe7051e18b2112c02f01c6361410680b91ada052481580431b061dbc2a6854f0796236c21f8d871b1614cc23b420d87a60f8c1eb849d1b0d06d605c82d91ad9038e0718d2301de160a071c0b906f635b205cc0e31ab606d405c80ef23a9038e07180b883ef058481840e38c4e363a05cc0e31ab602e40dac37d1a4502e68ea80e31ab602e46a681b503ee000c0fa90630c9a196407380e11956331410680790136060c4028d0a836b02e46a680e31ab6083c0fb800303ea01040da802f032a342c0cc819b19e2331409f91371f2508362a5855104a209541a88d3c81c7038c4548d2281c7038c6628225195601e40fb8003017235340fa8041036a3614831802f028e24c40c48d3d260a0834374871d0df202dc23481bc844b15442a591b31a7a038c05c8d4d03ee000c38085b90b860b740fd8251249a020c68580f7030a04440a3813f1a4633c437082f70541038e0fb8003017235340fa8701008a0dbc69e82251a46051c071803501023f4407982dd256d038e05c8d4d03ee000c0fa836f036a089469181470b8216cc21c80e3021a146c6c440e39a7a0834071822f056e09dc4f9436f808a08bc0fb90630a96154401c926b03d646cc16982511956063c61f86ed027e342c3ee8cf0844b02e423641f59b0a152c2a880dd01a2035c6ad8cc5195646cc4998d3d04a207ea05cc1b51b0a08947f380b901ba03446ad828f198906d61e981b4817302e417d8cf1027e27e4017902b0e161caa05cc2251fce09dc2a58551146e1c2c37d836f1ab60a3c662943f017232ac21f84432366360c69e81f5043236321b7c2f506de35f20fbc707146e07da14cc4ad0f9109e61e9864d0cb2194c2a686471b0e0f6494e8924836b152c2a691b9036907de6a6872f0c9a16e42a5855114220bdc36a8d8f04f23634109829903ee070469e822b03d6043436c42999afa19342dc86d506b60bfa13ccd8b1afa19342dc8d8f1a9a170432b85c30a96153431091b90c4636141f783fb1ab60a646c1845b0996361c13c84af08822a5a508c70714212676256854d0a9e12c425a8d87133a360a51bc2fb14231cac6784a0d8082084c37249f9808200fc6a682fb19e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ce00288ab195e32b48e98cb488e309e40c481bc8003138c13c814f061e0014455803b0a96153c94383ab00be01c421992e108761b9402b90630eb611c46c88caf0b021c846878189013a4c140008cc709661f7467a458182fe4ab221dc02f006200b421d8c9889c71fec17d929e843703243cc92e101024b9a10bc0051a0a0b92021c00505ca085c021854b0a9e0eac2198581194d085e32685c30cb2152c2d9854d0aa2082c10b821d043e08641098d591a72352c0f582eb02a631ea10bcd790436085c6b18d4709c60baa021c559000a0b9445588af0dda36a46d08d7904f2034c01680050a96153c1d592530836366402185830eda11e2146c279000a06240bf8ce7051a345a376c00505ca22ac2c08d710ab209e4069802d0f6a22bc3768d6f22061db42a5854f0756106c23c472199be30b4687458186f609e22acc279000a0b9445592c2894b1bb400242e5800a4aac172428984660a2223bd2d1070234fc25982fb19d910ee65092d1194d0b96002854b0a9e16cc17285c108750bd610f82191ae24b446a042e584f2001423b82e501b63672172c2e51b6215642a580050cae0bd49298279022e11dc17288af252219346d28ce31b2a00bc02187211a260b6c26884a50b011c862a5800505ea494c6ca804319c600bc6d284771b3a156413c811725221c848f2910325ee084c6ba82fb1aa916062a5854d13b616044ec472199f21294622455985ea156413c471f9a2605f467145818b0215fc98545598316338a17ac559185a15640908279117e16cc32388a90d820b4c968800508ee0b94457827925220bd438f815310091c7e2dc85b3000a11dc31686590b860cbc32386c105a64b4413c871f11b6233c9378f8108360ab4966843f0e423672467ccbf119e330246dc36f05f635dc65d42f58cb2170c1978d111a02053c4678d0305ea0dc468448cf8062010482a8349066a26820e8c04703a122a617288a9000a11dc2dc86590a9616cc2a886470c5a46cc17448bf8302344a454c1210ab31564002488581b2034c6524805829e050467b47fb808601046a747ed894a36523dac14f029a35ca38fc03d04f200142a687b5037a09dc38c871f0dea468421f8fa50fc240ac0188d411fe234fa3f0c20b1fce0e023dac6f11a0d1e6606d89ae8f1730942bf8c228f0f023458747178b72170422d92cc88bf345c6d08cfd276236a43da8d9884f3001422f827885cb0b94002435181f24ac213cc279000a152c2a78cbd25d64aac37e854f1a4e0d4406b8c9f0a964b5c69546e786b207f21a8c35106de1c5c68d80411a5e349c1f28d19043200c43c386e70e52346c69782190a96494c3db87fa8f0f49c46948145119d1c5e6978d2707ca334438b8c9f01ae1bf43c381490296347ca1c8d288f0f0d4468c836f1a3601046978219006200ec2a5854f0dca418c3c38cff0ed64bb23c3c36f1a3601142a8854f01121f740158ceb01e6505a3b5c41b07551cfe0d0830c8e2f49bc2198d2a86a334bc1a88d1f043e4aac69383e50a9615442a792711a52054437e82eb236616140ec8c9f04a20eac9298cff01ae106c692818700863cea37ec5b90b6618b21a8cd2f2556349c2a58551045649ac96881eb05a633449388d29029634ac1a8843324dd0d46017825107ca170c2d98c9f04e2035c0c78c3f141a0d4468d46e184663e6a298c5510a9e0114040802b0cae19640cb819302110aae2dc85b30c5109e6002854d055610fc7d2928707e209e222fc713250d0e9e09f8ac285570aac1d380052556152c2a7800525d602c42dc85c10dda117c6cc854b0a9a14c21d3c2ab016200142dc85c10a9615341d783a705ca4aac22f8da10a63270429889be8b070f6499c43a7875e0aac05885b90b82119c22f83a7000a152c2a792eb0a9a27042a589bf1a5e14c62bf89c2874f17041d785b90162119c22f82ab000a14c41d392711b5e0ebc32686571b4a132c25789b8874f152c2a784330e260e9a298c2ab000a0ebc2e085b90162119c22f864d0cae152c2a783ab24e226dc20d84cb137214c426d89c28a631bdc65844a59b4a12cc67c42ab800a0aac25285311a0a34aa298ccff030e327a252c2ab000a14c4252928700da163a252c0050162129437685830e2e170445585b908be1b8437e472f80b606fa370c005115649c43978183196232bc3708cb48e5f0014455927119be339467086e188861b8238bc6ed24e2193432b84ca8dfb32b40c18cdc8ddb152c9294583800a12944558d0f0162343422185828dc312bc2998bea8b0734342e08005115616e422f8d0f24e2344432686570b06132c68a84af17d5160e2998d148a6302c400285b90b82153423b853108c23e92298c2ab0a61156603892868a63001423b85310a96153c2ac927125ae344c2c1841b04a9160e3708d911b26160c3b5933a8dc336747f886fd0eb64cec6d2458381a246822acc54b0a9e4b5c6d7453188ee153421f8fa504f111de2a5854f07e22482155c477055513966d78d95096a33e2252c7e1250d12765f48bf284f309e46cf84431b2d11de2a580050a9e1c4c1d4446d99f611b425784b119e511b66c984b519ed0aae155800519a234ac49f83178a96153c041843322564b9a16dc047020611b2155c005051b03f49438071023909e622284491b2109562a780050a960eaa112c71702dd) (ReplayFast.packedGroup 6 0x22d210ac049008a17242de82a08427084c10a83672442085c464852b119605e440e83371121085e297852d11f205e44148337113108560258049008e1a4426a865b06ce0c32109c04b009201143079333259507ee1f493a483b305c4168917883a3464c00791e0822301bc0398121023a003c98140f38f9a272a029c999243e268c088899101e626540e88521132e3d6c029851b03a204444c88999243e268c290899701e626543248f570c96190c846819d03422d320e8c999243e268c4cf80f3132a04444c8800f12ee07444d0805313263d6c4cb81d7891a0c443b141d18222264490f865f0d5e075c3f981d10dba15f485d8395131d075e90f89a3133e19ec07989950222264436290370bf207f4806895e83a3487c4d1899f0cf6003c4bb865f0fea1e6c90e40f3933e266490f89a30a4a003c4bb80f313250446088899e822f097c88641118222266490f89a30a4e003c4bb867b05361fd43cd8f448223267c4a8899281e719ec18893750fa63d043be855b206e43744af889b03f9014e0798053133e264c4a886b30ce6266c00786431e5e15fc0fe85fd20e615dc17892531d8a154c78940f380a61adc359899f132619cc4cd865f0c862664275901d134619ec079857f03fa459c2fe8593132208ec2898511132d03ce08885211e65014e359899f132619cc4cd865f0c92190c2be80f3203a268c33d805309ae0fec4cc934700de056434a827f0b3613543e9898f078e3d0428889911712265a029c6730d6615f4079901d1346267c4c9899b001e197c32486430996133c9298f83011a014c088c27f132e14444c740f38d66267c4c986731336197c4ca848b09b642f44c78511133213ac4cb851d1e59014e2908f1880a3146c5ff8516809f35840678cc8809b00d4298404380a2000406980cd008601349708c970c4a0dbc65b8ca3022e32b41c18567009e326c0298c9d01f203cc1db8463254103ce08b8cad096a32d2029c001022e32b41c181d9193232d425a92f10f91013e069804d00864b843128cb7019a325c1b78ca3022e32b42b38053008a1f7402740538002152c2a6803900a6248a027c04d01a6010c0668c9706de328c9708625196e045c65685670b8619642a68c9d065e07f4190804e80a7154c650404f834632a2026c04301b6014c3cc804506de354402680f3009e068c1b88d7e81e715442a591b31a82499466f81fb04a24cd2027c0db00a6010c00085510a9646cc6a0804f0aa636843cc836f008a00d40408fd10192193432b865902120c3411880350c9a195c2a6854f05221c5c9748f8902be133a026c0db00a61544021854b236635043cc8045006a02047e880f3009a1c8c39387030222478c67a4111806a0442027c0db0aa2010c2a591b300a635043cc836f1aa2011401a80811fa203cc026804f0e461c9c38181d719ea044616d81d1199e337c16e811083af01348f1404f8382013c0eb82512499014e02180cd00a6189c666411788a6045a029c0530c9a0b6c021865906de1cfa08bc54d0a9e4c72029c08100a6084c0d18116842706cc67c41178102011401a8fd1036204d40d440538086020402280351fa215442a591b301e606cc02940c787060eca029c04306de013402780c91a8a35540e08053018e09dc02bc7330249014e091804d00a2000421f845309ca365409383830e161d641d9404381b2036c46088851aba02040d98d60800b082c10e821904a900060029271000a152c2a792eb0a9615342a880010416010c6d48057043a084c6af8d532366085c1044043800a0b942a5854f25ae000410a8213022e010c00282e5115609e410d8d510a72014a10dc1170002085410c80430416087412a804f05f6086a12ac5c30a9616cc2a8893b1a6d086e2a68551041209dc1b7821719a632846768cbf287e3d9c39542178a96154414981ea80a7014c027820b0a96154466a8ca30702062493581eb05a6094410d4215822e0004029804f0416010c00282e5115609e42a58551259e339c10a926b03d60b4c128818b042e32dc10dcc3f25f108560278279000a0e043f08d4704ee085417d8d6319fa0dbc3958ccb0e1641a437d8d17287e0c5c65b41178002010c00282e5115609e42a5854f25ae4b440ae9253070230b417d8057022e4b3c65b828d08bd045e968838105f6013c10c82f5194211dc6768d010a7202860bf8c4480af36a410c8d428003010c00282e5115622bc13c854b0a9e00046cd805725ae05746588c2d1a224bd40a98cf680af00042528d9300ae09e400282e51156366c06d8da90a96153c08b8ce1005e440c38e83ab086611c46584057800a152c9298043061e085c21d8001196209e400282e51156366c06d88af09c6095420d928700ae344497a858119ee1bcc3748153022d015e00282e5115622bc00082171962010c187843b09c6095420d82791b36036c2a5855100e201cc616811725821b940c49063014209440f582591a8500062ac80050a96153c3b5800505ca22ac13c821b05ca001445588af0086129400084e304f2053c18785830dda10ec25986e500ae418c3ad858108f2337441a8d0c88f322ac3da815d08f21c823daccdf08823392259c4e304f2053c187843b00ae1d6c25946ed9a0a00122c1c2e5000a22ac4578043094a138c13c814f0a96153c01780570dd21d6c38e847125ae)) (q (ReplayFast.packedGroup 6 0x1fc220fc0151f1d105600a8f34805700540154075802a01d20ffc01503fd07962fb86830a461b147af85e2824b050c0924111822201bc039811d0242009c0f283a880c30f8c03044018a42228a1f4c65503a10f56356911e879315442f743b78bf211aa1d5c409083d0e8e3078422864303dc19040c787aa031a049c41501250e6624a90e4872b032ca1f4139859a04e21c5c00f22510ba600782e885df003c1774381801e43621b7c00f0f190d7e2ed83a286a700cc1cc434fa1fe14dc378426384c64cd2005c13f01ea12d400592ba80c314cc030434d8ce2462a19ec14f029a1a62190c18510650bb600782ec82df01f406686ff0e021bd4388871b234205bc28f81bc860b419c05c429d802a1b8c7fd421b802a2282005c6fb0eb202dc00583b284330c0c8ae830684270314307907483db034c2c041d182be07420ccc4910a523eaa093c023004e05ea087c10f1d3a0dcc74d410f86fe3bca072c0e518c5030e0a2812681270924061809280cf12ac31b84a280cb17ac1358271038e07b2031c3c9236e0f342b7846080c3052c25880b91f421f2201dc38b25d100de00a804720b9005610c8037002a487c4474037806e005490f8345128100de2ee80370076450c35d403b8dae00da01cc10f09c2393a01bc015006e08644474037802a0d0c4214035830639ea00ac035002a018c030806500ce0d1c10c9284806b0d0400ac29d0642177410c8035002a2224120821310e5005600a82191092216433d855b0fea1e6c7a2895110a100d610c803510920cf43ff4035853a005419085dd111216fc79b82a3006a00e49cd835d0432086c2fc803b0666221c445867b0ab61fdc39d91bb016200dc313843910ee4e0c200846110f500de79b82a3002a0d742fc829d06420864199888b0cf6156c3fb873b1f7a07cc3fa877700c640c42ee80370076019c35d86430c960c24182887d0276066443f84f11d4643cc0c5880e8643216c2f088890432090444683331159005610c829d002a21bc43085dd100e00541a68847002a0cf4444824110c90c5e3418316853b0c8414e88510432018c030806500ce0d4a190c219067217844448241068a21ca18bc5250d890a7614e8219068a0ce4439429d843200d401d829d06b60c5c3f587e30f5e3d0487086c70cf624b4190868311aa2424a0c916726f622f42be906f124d0c867e6876912110c5e01a803921be0d241a2887710920904923429d802a0d1443042179c7e393429c8e5084270d0c40b4099848e0d7c8f74015864241f414e82130132085c33d806300c2019403380150672442c42593f310a90a7683e8850842f026483e834910b1026601a803901320c8410b88bd06de216210bc09906420d3c109867b042e21341908851069e084c01a803b062e2154a0c829d0a261f321b7c23d248d0d3e7a988ad06660864446432186820c8218bc5e9006a00ec18b432184320cd47a98872862f1034288843c81330c5c04c83211ea6224a190c33710410266032806300c2019c00a821b006e00ec27a82190132249c41d888b072e043c7254099843600dc01a803b12a20c841a78e491baa0e5c04c821710ad0d3e10d80350076043c4438397031e381a190c21b00c6018401b8039007601940338831250a0e5c72482dd1d850c5e190907d062e216a190c06300ce24f4478841b006a13d44a8851b1c150c5e04c883e85f700fc86142f585263ea489842e59ea23d7c14d429da0fa213a149c52705350a462a3906a851b0ce49d3427f9c7a4fd473a421386d23d4c10c88b30666223a04ac3b11f6900561b4821300ea025447a827f012a084c03a828d002a239429588e084ab03143078367053a0a5c2e482070d3d00560628367002a4f4421083cd205a081c12a428d84fe03141b3813b037e06b213fc095042601d41488c77042601d400a8367052604ec13f8fb307961534146902c85270a4404a821300ea231429788e085230254109807506d223d2146c23b249d09fe34883070606196c10383cb09a9025604a821300ea04ec1b3827f018a49dc0d6427f812a13d413cc6910276133ca23865b279d02561098075006a00ec1b4809504fe0a44a0c8279006a00eca0c828c8523230c29288ba851b149429788cc84ff0da445b8911006a00eca0c88c70a4e23f213cc8dd0a46247a04ac21300ea00540088013012a09e413f8413280e1a7a13fc21b0836005413f890d20fa1584429834f10fd09fe20d836904fe086c4a0801510be15841a7888e84ff086c20d80150a5e235c83e8561109e0d3c43d427986d209e4148891084f30da4149827f122d0256109807506d209e4146809505220a4e292852b12290a4647b852111f902561b4821300ea09e414686a1002a0f342108095118e240448284010ba241f442982910ea21ea47eb8908852308d411c93f1112d02561b4821300ea09e4146852f11a20e5c469803b012a12bc27888d50b3615fc7884095812a2352146c015079a00d401d8911126e24a41cb827f122e108446e83b11c0a217c04c884284ff147448f427986ce005481686091e72081c99e8423018a404c12ac625052d08ee348800f058211f210dc6730ac5086600782c10e95085e11e85eb1111084e1b480450096084c10b88df1efa0d9c10a421780960da4109804906ce48847df89130a5224640bc8845066e) (ReplayFast.packedGroup 6 0x51c09f8e5c8f7b032406b804500e91ed6024807481af1ed43de80d701a237023decdf10196385a3dac0d301b603346e147af829a050471341eb83d60bb23d4c04501be01d2114c229045e0bb23ccc37d231900de18c80368dc7177ca1646cd8a4a14744f644ed8dc61b3214cc705053213b2261c4c302b213ca3c6c6a70a2d1dae2d985c108711da62218ff123e2031a3b2cdf3030e39ca3b1cfcf0055158e16485628ebf12343b1475d891a0f1a3adc18d19b11d46290914d0a891d2e8d58977066a251a13dc185030e3722003c27b000d1d160bf817d1bb9002e224800a88830f5c220800a8e87387c2218ede806b00d470147338a422752229c4531139129e0bd84a700551556357829287ab17bc1ea4261801e15343478c6084370584077821a802b011400a41e984c2071c0f4435181f20f8c1a889510aa91b8602583ef0dc11cc607583f125a90886246866504411c9e29d833d0a790096012801f049d1bb636187210dda294a391c9d70a56278a390c7210a421494524472194ae14745284717970614745c74703889a05ea0d7d221035e06a40708074875b1e7429e41fb83f61d741d646ffa16a1452378c18f031a38fa376c52b14951b8e37185210a4a2c6a371cb250a562c72366cb39165e147459145a98b5237bc0c78e368b53062c2d446c7a3b23c9a24ec2590aa6187a1dfc5370a6a3c820b4cbf1077d004e0b483c680230044009817a877f12741df8c668d6f13241744695801e0b0c98b461f8d2a289c1b0861e8d5f1fe436f8f6e8c3f187c5138695866e254a338c6831da9187e164832b065a0dbc4a98343143918662758f008bb7003c1c342d185a205c419645c98cca1d7a2d4ce37031a373a2d1c18f1bd90a4615d82908b2b08bc115826a8af703ac130808525fd15560a284e91f42030a2a2c67b0a421b12172c52705c9120619791eb0cb20b442c04133892604ca19ec0db0d321a5419e911488a7169c2d18b30878f088c29090f0816b088c290911280af148411186c9201e1e5c8b6400985820ba2003c20f0e621be405a80070012015a1dec15f25a50b8606586f107290ad611482e8850b0fac229932684471fe429086c9201e17e434187ef044645d4142852122ea0ad46028acf125e07fc62a428585c20ef40b489c313ba40344b84223844614843fc9175050a14848ba87ef0d92403c34185f905c20ef65448b7f201a2d8a170c5f91ea609345594285844614843fc91610a420a1415ac5f10aa90a160fe8f53159d088e29087f90e8616a429087f9201d018e90f8062844313849e440638a42018c28e8c59049a07f419b8a04840308849ef406380c6148428f8bf1049a2d9c19b89c482331a9c2fe85dd0b95018e1e385210a3a0e8c170806302310736240929482330e8c9b540638746018c5e486070bc2317408c862b158e15f42a2411985fe0e8c2f085c90c0e3e445c181350db21a9c2e5823f0486046209ac2010b2a355a08cc68f0c0e15ec2ed83c3005615dc1d183bd00c6046499b939d0afa1ada08cc48100ea19c418d81190c71018e347822305fe0e8c2e485db07860ef43038135040a355c312861900c61b340e68f9116460ccc5c141358d1e088c2e482ff04ee176c1e186070af613dc14281350056030423084810c3e0adc12186c70b9504d6347822305fe09dc1d185c90c0e04d415a82b70bc23e443578b828d8f1a9c82c42b5817a0ad2111c231044641ca357c3a3234915162a28c52850b0bfc1d185c90d1e181c31186270c3a41cc23082851f22470a2e4c3a30d1e181c2bd85c90d5e41cc102845f234a2e0c0b89008856b03b415a81a714a205c419a8b828d6f2f24629854518b91abe1d18bc90b22314c62e857d0a89176e1d1860717a215f42c88c5d18a605ac5e485458a8a30621d1c68f0c0e15ec1d143c78a3e148428e85db0d1e1abc303857b04aa2adc1d1cfef078e04ec102853f08f2135212ac607205a3ce4103900d07860d9c12a80c50746189423046af8a3e14845f888df15420d9c09d8f39040e18248b783c50aee02fc57245db95a6316449c81ff18110b86204847b211a0304300845b0756177c48982ff07860ef4347857705c229447c88b830672317c3539325047e00ac09a85db0ae616541848075063619c61998b228bb71a9c992847b0812177c30086290c5a468c132825f260e0ea4a0c42e188f6423430082510bb631f41708591050a355a2edc251211a03044898601081211ec22d83c30aee1a3c1de901307560bfc35393250bb62e0c127820520e6165403a8333025e2c8c18d83088bb71804204847b08b60f0c84680c10756092c015817105a20d843478135060e47540d442e18bb60b8231bc6a32835183e205838e8a5317c483f444b8fce3f547e6440582ea00aa198c685076217cc294840509221d9c2254015802a0cc22f7c0150ec90fd600a83f48b5f00542d745d1802a1d12284c0150a11023e00a808e8b270054a274583802a40fa2c0c015229515de00a86e28ae300547bd456f802a36ca2b1c0152801158600a93728ab300549c34531802a4802278c0151fbd139600a932889c7005482544db802a246a259c01523f912ae00a8570894b00548a344a3802a470224ac01522e111e600a909c88ef005484f4471802a1ef2235c0151e79117e00a8ff4887700547ec4423802a))) (q (q (ReplayFast.packedGroup 6 0x170c30b83f5065d00e600986470b661b04439401390ea004c0eb8039052217743e68431161e0d045204291a4be16b42ba8f710482192c0b3911709761f3c3e68c1506aa306c6088b0f18461244254852b06221f4c36490d30fe630947f085010231075e235801310ea00e61c384bb001e02345b68333161d004e43a801300721a9c2ee86bf086221f4309862703ae0a4439091cf1d620df47724291868213b443b41d784824d742bd827081770d1c391403988d6004e43a8039002602ec38b8b8316ea136479440bb8bb6004c05d829116d22b840eb8b7e8523004c05d925b0d060a441c3865f05aa1364757886b14560d0457542d594420d0456f429189221a0c350925f0b5a197c14884d908a63abc2d0886b0ee62bac16a867885231a0c56f8b71114a1f4c8ab8f410ab629f205dcb770bb62b8c05d8341144502ee571868324be2e2c45287d322ae3d042ad8a808027176c8e6925f052217a436086430cbe003c05d834d06b21c9c0098389866625fa1a6c35904461e143bd85210d060cdc36487f50f360ccc1a6833f867e40121a6cb11162a472c17383af0afa15fc9878b1281771d241ac86830a4a1b243fa879b069a0ccc5958b2705ce02ec2bf8b28869b2c344528c1c85231a942ed8290867f4b9433c429186b2497c19f852104461e5c14883971e8628f419d8b0a85230d6411187970a421a0c24890bf0d921fd41a68291066a285219fc3890cde0cfa352c35924be16b47b8865f067e148411187970d4a3d0c85f872786662c2a352c39706b20ccc5788afb09b21c9a19fc6a5067e1d261998b1a867f0d6434185250d921fd43bb8333161a0cfc59346a586662bd21cbc33315e50a463528290869b0d3457c4389964e0d3619d861e8073497c444834d17062dd41c48b850e92003c9578aef175600e44d1438996ea13645d08b550e6a0e5c5b38f0f07123d621a6c889276e3dc44458b8316ea2eac577867f114a1f543ba834d1345222e7b891cc91134c6c444925f070e192432f800f1eb22232444d31b24be0e1c324865f001e3d64444888a911b22345ac8b4916f62da45bf82931f625032446c88d15be2b740f28ada911b1494341888f09b222340f28b6310d63aba446c68316a222345a2488f8d062dc45ab888d96c22292445c33315e62c7c58588871601222629283590d061b243fc86df0fee1d847ac8333066e22244bc8985281a25ea444c5250d062bc457f8b1508d213744358540910f1384172445d88ba306426e84d9187121ae1bd837110d61a62442c2450d61211e1569158903b2074423487d910a21f429a85371e3922167578eb70a663aa2034c07100d111ae0bc846a90ff08fc015487d9e4614e4794487b86f63b3a43cc6ab204121d643986d11fb621d243bcf291d6e14e41be8f230c4e3ba2280c3ff0a0121d630b88738db221be75c8f2b0a6a3cc2430c61310c102b62f08ff6810f3e040569345010e1182302c52722320a4a10cd20b0276181410c485f9d0238440c18e56888f17f442f844688a71484246845290cb059481848618c36172a1b9cf0906e63bfa232c60108c9217e1fd83f70c611c9e290848d0cf616843e985130cca088c05a86df10f221d4393459f8d22167a42dc5c109b63d32157c2af056201d2163c2c5058e093c2c048598d421a0486d90368ad7177c2b54857878205aa42ac5a10f39004e246801290a70d6c1ab89a2834b3e040d248518d22135432d856d034d00d601a8e46909b213428d484f897602345da434f80fa0d3a424c8491c8d213691a8516908703e49504831819a06f21a7c0db069d164e2c98f568143034c05041cd8c020732208c0e7106104662a681188817102c4c1416b8c0205aa1f4c64f07d10e6620883988fd7474459f410f821e210c76b47338b8216e423044c5898a06b2141c2830e66271429089ba8e67147c29389ec850727dc4de852d13c509be13787eb05051c8e376872114b914be606852f0a5a14ac5f6452f97ea14bc620426f8fd609bc2df845a8d9b1c8c4fb86cd13c11c8e39186cd0e6520164028e3d030238b2402c18b10091c9601081c90e4920fe07e817a90634a948f440dd90623a42068c0d101ba387a3a2d0830e8a20fc717484b831a062c6ee48498312380a423d39f12920d244d048439d220dd4769483f831237a241dd1ab068e284a003c0cf000d1e6606788208ca31e64748837b1da50426328810884ff0afc778417f82fe09fa419ce551d7205f473f48319c8e05f473d48299052062c0c68dca905337ac0c78e329043050c00340ab810602aa40ec33706960d1c516469b9bb61a6a40bc5b30b8210da407c5b30b8210f23b1c32b05a21d8a403c23f084520160c28e748fff3a341bc8e9686d30da484347fb858a0bb20bfcde71c5a05fc6eb475b9c72063c6f8427b8eb609ec6f08e288fe3062c0c68dd28fc30df43f042679be2061c738425f84be099c2e547af8b6a44ba2d8c5b113591a763d7869d1c791e563ca8a068f5f06340c58dd68d3b063c6fa469b9c82063c6fc41498f5e052231ac69b0c6a1a72134c26926011fae2da93e884330da41b58218805b00bc019802d1ba105260a48e25028638d23f3c00104d632946b1849d1a6d086634582188d8f00fc36347e186f639123d7c1470f5d1b1e020803d1c290efe1df86c68fbb14e46ea41498292) (ReplayFast.packedGroup 6 0x192426744c1849a080a09bc13728290bfe25d808d11ce23ac17f44bf898212fa30cc1871bed162e9b6813b0d22162a2f7d3bb0d2204122d2ce631d1e3a6474387991c35168e72d87c91c6112ae2558ea707be3a7a255c3e307ba3a82084c47909560424015458b889a15520a2c14f0289160e34884ec831337140c48e188aab113c251813702f513f61a183371eba13f457745318aae14dc2998df3031e38ea0c4c1891c25134e09d84d3035113f62908ae289db04ec8de8fc089a704ec1b394408953062c0c687dc89431fc43ad44818b4638d2133c267030206346f1439d838a1c92164c10d05910db61b68181031638aa1b6ce71030a38e21b2c78709750c767c19193099d0bfe1f186ea825b048408f919302590b3e19b883a84330764305836b02760db410c82cf1cd508661b5872d0c1604ec344806d00d6511c7d68218859f498c2c68218859309042f585b10f5e172a08bc0e9022e10d2123c0692661076690f81d90592091c1a181d9059d091e1a5868303b213bc1a1824709da2cb424885a10f3a192c44f42cf86962c82123d22303b2080e1a1833706962bb20ecc1990d4e06dc0ec82ff04060d0c5918247165e13b45a091010f421e7c3bb87811fc2472c85f87b328460ebc57e83ff161211ec99293a304823e04a0c8b190e721692123d2230405085602c872e840707641a1833715dd07662ee81b70d4e0d0c1238215059e13b40ec820311022c6c5798a6f080617e41ad9197044611a43cb8b0109fa0d1c0b38a1704821202101c1d90686085412382cf09da06dc3418fdb0406156c3f983471fc2286485f8a1484071a0c538831d14ed07661a18215048e0d9410181d9068e285a0ecc2470bba08541a182cf09da06dc35381d90d0612a4423831d8922215488042cf8bba06dc35382cf011e0c745798b1f0aaa2c0218ec1b7108e186426e835b0c0a29aa10ac247068606dc10a839d09422c6c5378b1f0bf20c7426944a1836e13b4341831d0a7a1e843ce8f41206e12845368a7716ba29d2254c723165618145814215848e0d0c0db85ef159a1ac41b2888b111a0ffc10a858302ce12a458f8b1b160217dc3a844a98a62137488086050f3a12a458145319656162c58342478686091c3428531036e186634185250d921fe436f911b22022c52123c343048e13b44448684848f091c1a186190a4a1a1230cc6af15c20d641b3831d0c311abe0db86a7068e0cdc5098adb021a4d54357841315b9211e57d86af160d14c61ad835914d1091e1a1931b09da0d0c342834326362222101c6030bba211a0ecc3650bde383c10a824703b2080a047c4132466180429884370cae023c2e542cf82f20b3a357c6af1f9922363588169111717a41ea4685866e2b8204ac685012922260db8683066e2b8c56f849109b20eb62d083ac90ef0314a0444658a421384246915327d6489221bc04500961192053d0eb086e103c7cb806d014d0dce1b98eee8d3b4abc34e487382f2142a42cc35b21c23e9c83840878c023e04846808685930d2c16448218d0a19fc64842c986862d0a091c2c9024520260c58e568f9f007c639452d9a7639ea14dc52d15721e5c3fc829a8f4f152442c45c58c02175c93785c48ddb15c421141fba6fa07ea091cf39024645ba277c0f30333066491584ee833312ec04684ef0f4e45f46088c2911d2306c33081990c162f82277c0f30f9e202443984ef26f21f346088c1b154a17e480c8e2089df13bc439800f170a20244398179271227d41a58a5a89df21cc43b8809058620849bc8fdb0dda50944448a4b178613bc5574889a84a12444448167065a0d5436487f31fc242b41a38a34911338842fc8347141d1bb61a386ec904305e49c4882090ef19ec25d42cf8bde07641b282cf1c1d20fe2f781d906ca2b34195821508750b3e167883e8247048c8ca46b18bde091c3584875a6e20c321eac40907a921cea178fdb101120fe20c8417042a00aa298c179244214c2404c337101120863e68347148120263e68b6c8427091c8b442038b02080c1094807884a2182223c4470c5d1c7e38f8d2a8de3180c1569364835706ac17b81a689b7195c32684da8aaf1bc46fb818b1bb1136e32c84db0aad17162e284608f8749643e1476b805e449c190474980020e443b547278cb2161417747239656137458d45958cbe1652337cb7109ba2da22cacbb309c22f1218ec31d09c2136458f431d9616137458a42df8b2a09ac16f831c877f1c8c1df866e8e470efc75a45998b32165c03a4721838e20222dec5b50b7a18b238bc47b0c0249d493f46a586fa0dec76846798b624cda2dfc5b70b7e18b2337cebb0a663ab232fc4dd09b22eea325cb1709b22c821b8c37d06e23b5a30bc6ab0826201c056457589e218e2280c083107d13a625783d909d10fd626c89dc82a30fd44e74145828a0542235c4e107eb13744e3430b81d60c2c9a2415182a23972067c0cf1d16386474a8e6110423a120a6c14d0282399a185d10d06150a2637182890ad50e5e92d8716870f3adc0c58e52869b3ae40c58e5485ab17a4a084257801e318206cc0d91c02096475f40d984ae094c6fe40cf819e03640668e1c819f3a2c0678e188287050c7304291a84e49320e5c09f049e072c17441e583ca270a0ebc67b09c24e3a01cc5cb010a027a009c0390026191c32c85b30d82)) (q (ReplayFast.packedGroup 6 0x382200fc021002e007c121858082630fac0cd41178262045c721419b885e49b20a6c62f0c6217f42cd41458c9612aa0a1c145029a050c74a418f8eca06340c08de48293145435f41379d120f2a08dc191099d03fe2028762805b03fc2c6802c821319ec90b8698805b076407f802d032a507c2c1402d83b203fc389802d04ea4d62016c02d01fe2ee40ec81370212217c80e824d09f9042609d91830c86042207fc1d902761a440a480ff005a04840a481d9026e00b408d91730fd64d6208dc14903b204ec34880ff005a407412684fd031d03fe07f811b099d05260ec802d049a1a4409d81370d4e069c022819b09a60b3c937810d025a04e44198149085e08fc194419b805a07640968744831f202475d417f81b64bf20a4c1a701020f0209bc4c103b104d699781208263062c0c28e788243212c6fd818f1c85045e0c08e2e821342d435d86bd0a2a16d47a640d781ae3b8a07fc6490caa193c32b80fe820317e414040d79dbe387c76d87691cf501962db907a805b019401681f703b20194016813b10ca187430a810100ca00b406b81d882031a443219359099e195432b853081af08bc09d861d0c4606ac0d4919f20624ae40ae8691235e3eb402284cd099e511c32a8657021100b603281d9024200b48b181950b0500b6090802d0d3a0764126802d0242019410c80e9167e077c28084fd070d00b60ec813b02020484032861d0c46189c30a821903b212b436c86a70d6604c48c98149034a155c250869b07ca087c34888a7022e3ecc23e8137020a0244282804b25b60b2c8e891350b9600b41e09255051606b406b836705fa0adc36382510dca40ac001870b025204d429b826a826b168c72c93411cbd04c608080650c4e076409a8459049a20b2080c12100ca187430a8219266a1b64353810d02010486090813100ca458c0ec813b0c86093430e86c1040504c609081d90d2204b4402412180ca07640bf871301da458c931821500ea04c409084cd0d22160c267819b06ce196c15b90610a2a4c448468779094505fe032861d0c2a076409a827b0276229c26981011eae1e32080c0e9020104d60ec86910259045e45385308203045c9bf406583b20194348817f09264d647d98f5b20ee0404283864507da0f2c20c8509026a15dc1028fad0ad905fe0ec821902fe04ec03286d90bba0c220bfc1d9049a04ec0f4817f26da06a422681270b160a740b2938a82ff07a40ec806502fe068434e824d024e1a4409d93bb0106006424b855509aa3eb41f685f5026a0f2c8468b3e82ff07643488065051204b40bf428983b204ec0d3804503d20194269926f01be20140ae8288865304ec26981a7264a02f42e2431d8ae624d20f4c1d90d22019409681e886131b04a0f864283d31ffc0c587e0823f184c185406583b2019408f813b0d2214542499359063a13fc8e8941f167e06941bc8828838b216c3208592834b3734240411f83b2047c35584931e9a170420b84190d22213432286b30ba1048624984cd099e1a343ec411f80ca145208cd2630e26039c28685d680cb0194310811f0e92046430885df0432076409086d8826f07642ef874902431a9c80b86b30a61047e08c80650432076430885df0d22093436c86a7202e1acc9d7811f021a4c5208fc4330bbe01b403580590a1a10d4090868d06524eba08cc1d90276046438981d900ca09d487b811f0d221334276857303364234a23411fa1ee076434891bd06110466032862102321d240ec884d0d4e1acc5bc827a823301940ec8119027610cc21486110bbe213435386b3023e45541b381a4823f1a44024885d0b96021407f81c9027224d423c802b0ae6183a08cc1d90276046435986a70852019430885df03b21a4408f85cb010a03fc09c81a709a601147c0823f078104860f491dc823f4aa43544119909a0762032c21903b204dc08f8065032a048408c8485265a47542c14119832216f42df857902321b62032c11f0e26498c09b81d902420714215884d2182019423b426b86ca0c4425d41c58bbe18b421c86030bfa082401481c5109a3f141d44121a4c6177c073842f0c5a180c2fe839d0411047e0ec8219026e047c09086d9084a10ac86082f104d611de12682ce86530ca423b4425a02e177c2de85bf0c5a10e433c81190c0641e47e2824d024e113c9f383a88243177c21785bf0c5a180c2fe86d90866405c86082f123ce01ac104824d089d047e090811f1f0609ea08fc121026e076442680490d4e1acc13d9193023e009c00f8497253a1742090c1d9027610bc2ef862d0c06048209bc1d9027604dc2ef86030c5a109410c86d922aa20fc167413783b24e5c2b585bb090604dc99685ee826f16ec0ec93970ad604dc24186130bbe08640ec86d90d4e405c3598691049a511c9d7913521aa49e209bc5bb090610bc0ec93970ad609ec08f9193004e04da2ddc1d9272e15ac2dd86850af315ac21c8fa5099a058c2bc46858e26460c2f7c691288d16ee0ec9397024215ac2dd84391f4a13348e890d51cd6068442845bb83b204842ef862d0d0a405c359824d0b7216ec2f7468584321b62090c56b034e4b3413d811f0f9e04822bcc5df0c5a10e42fe94490af1192e29c83dd07ae3c2a298c691049a4eba21cc5df0b7a10e222cc53109410f060158479174d04261e080c108b208fc08446438c86) (ReplayFast.packedGroup 6 0x1b8c09b8d95036a189c102804d009d00ce000839101d207d2002c0e90086000408c8db1000a10446598077083a025c6ce400581d236c40008da507be010c0198ce3093e052c0ed803d196610746ce80ef036a189c8ea8d61000a4a6c06a88ed139e139c0c184ad1a26038c0c8846c807b03a46d88da50002338c0a583df0086039c5cc926f1a26332401e810d036a189c8ea8d61009e35d410e876a821b010c8c3810d1732039c07485b90b8619642a585b30aa218b48ea91b3065e0b5a08cc0e90086236408c858f19c5046607481191966000408d841d03de367208dc0e91b4a000424f81191966010c3268657176a269c2ca81830236344a08cc653008616e408c407781d2010c9a98d13030e01da021c04300b6017c27a81de808703a46958043035613ac8e89135095a04f403a83f70a9a152c07491350fb636c4194811c827b000407487db1b620f84019813d02be05940ac8ce31aea33e407a821f05f50816074800106a6189c10e8d6080ef01dc4d941ab81d215342a581ab023a34ac6d285351b5d06ae0d580e91b6106ae0748001072206ac0fac81703df18846da41ab835618840da41ab81d24a4c42783790a9a152c000854f1a5636946ce8043029e107465981ef03564ba41f79027095a22548dc8d55041e0bfa0f7c8d905d906ae07484bb011a34ac6d2814f0086193432b81ef182213440d5830483df12ec04680e9185200042a58c23072634ac6d2814f1b2a495c20e8cb30cc61fb416d9035215e306a0efc20d040a012c024804701d215346d88d551b2a1fb413541db8a9615345db41b59b6a03a60da80e900b2475482d41b581d208140258049008e193432b854b0a9a1914386846d121623fc48189070afe30f43db40e983b606d431d81db01d2120c0ed80e9021a16140da86590422076c074810d036a05740f792d90e921452074c1df03b6189c12992c50da2077c0ed8253036a03a436c854b0aa20acc240864d036a19642a6855105d23e0c1b440e9a58a19342dc86d90daa0bdc36892d101d209ca0efc1df04a606d415581f507fa35ec17e84ba83bf094c0ed864d0b72170432b86470c46189444a86cf07de132c22d84db0739076e0da81db012e16cc0ef85b90c59077e21281db83be043412c800d03b606d420c822c84b3076c37e4253836a193432b84eb0e8e0fb40a984d483b706d422681b503be16cc32386bb0c42193446c8657258a076c18486e10909076e95481da83df06d42e0865707a1077e0da81ef012e077c202422d8a960c1a0f7c1df03de10d436c85c30b6609c4800881c83df077c3e086210751077e0da865724ca01420dac1df036a077c2a5822d021a096417581ef0fce094c32c810d04d90bae21281de84b316cc08685b9001a1094316422d8b86152c2d9825904e208b40f787e704a61964136c1ef05de00b41c3422d84b208b43108404845b16cc0ef85b9045a18ba12cc5b90b6607d431681df01ce195c2e18659087218e494791e700a108b693183f883bf08b413683fb03be0bac08685850e4e0d942b4854b0a9a26144c38989128e15fc12c4365821a1c9c2c2854b0a9a120c43292c5023a46b41b242eb845a09b4175862707510bae0ef83fb05560f7423b82eb07950fee00083910c9a16e42e086570a9a19a43128895258a1d241f784bb011a309442784cb08b621c460883b117c10f7607982fd9b7634c429a8daa84db08b42a5855123661964177826d266a0bf42e18659065e1d2a136c22d0a9615448d9826d0b7216cc08681f50c520b7690f86d884db196417786690c46189496282dd06c908b62e1854b0b6608b4136827103de0c1a1c3c54b0c3e15344a3895712aa15fc8d6426d845a16e42d981f50c5908b63e08621045a1d241c383dc845b1f04310864d0cae152c2a6826d045a166c1fd83ef258a121626584ee84db23642e186590b6609b417791e7065e0bf43a544838b66191c31386ba84b3351c12c8cb688ef03c423b4481a3660ea223ec47b0a2911de1fb84e2889b0fec3a344398a9615348ea806d23710c36996862c83df19642a58551061a07ba21ac5b90b6618aa183c7e706fa0c1a212c71324c614321c3c10d070e076a1fed2d107950f46616850e870f19642a5855109920bbc954430d870e18e20e1c359133d03a6074854b0aa246cc2a686230cae193426780010722170c32c854f21de0ff41e88bfd0e660c340e1926e88334b440ed44058e920f7632384db0a310b5e32c82e900020e442a58d751b6235143f282d715ce2cf21e5c2730002152c6df8cb9093a352216ecce905ba3522129c2530ab90ea600083910b8216cc600421185d23e0c453420f8422083c6ac430784e600042a58306873b05a46dd438780020e442d98551045645121bcc00107ba0f7c6cd43299b5e367429b8d2a861319642a58551021a1ada183cd19193e12746974115893e04520fac1f5021a003217ecccf19fe061466842ed821a02ba01cc2690071047625d808d0f15006600c805b02390a764a88a7c851717749164289a6962882140c2c3272909d67ce800906061a3c4f7426b8ace241a10cc9510cdd06ae0d582db02a61c7a0d5c1530355081602f805d0a1907de1608f9d03ee0c0a101c23b0a2907de34793df05d907a604f87fb049d077e96489a483b321d418341aba4e634aa0d2ceab031a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4385803123aa3b4a034c6fb0eb24a8c7f880c71c063b8c0758eda80c30e440c98e1f00c23b8c22280d1001a3b9c01a8e65000604fc07a84411dbe012c1f692ef1c0611d49514061832a3b5c0c98e1f001a3b9c0b180351cca000c07783f70b5e1ed403a8edf1d960a5c25a827d1f7e21a2006c0351cca12c40558e7b0326065470f807702b6058472387c900c21c1c3858ee320c61bec034800d1c0501a6001807901964a8c1ca843f04ee01a420d809d03ee00b203bc0ab1cf64d4c03b40ab806a399425880ab1dc600d473280f901861c1c38080ef23aa025c76983211c8d02ae258853306a101de0ca8ed70326387c01a8e650962135c0018e4701ea018477180ef016e01d43da82bb1d960a5c13e886880e705547714041885e10cc771817f1db5000e001926306f63a42018c035024a3992001c06f00d601cc769841f045608cc7658ec11de207049318e91022601dc0558ee300063b7c018841b1dd610cc76d827f07060e6c3a7874d0e521d4c0fc83b504ee10fc966874280633b8c119807704563b04035807300de107c765820b00d62cfc73d80310282051c1e58e648063036c01880410db61bd47f8838680073b4c9318e9101563b8c06d8233022601dc1158ec1006201ac039806f083e3b2c020820b02961b94001819725b63bc47608edb2682094405741979da608ac11981131dd63bc40cb8433057d065e7698233022601dc1158ec1006201ac039806f083e3b2c02092631d2202ac77180db0416052c37280031a5a0b4c01692bd02ab14dc777414b8282053c0a540ab822601cc055819b1dd502ae769811301d6498c748843f045608cc76d80771d8200c4035807300de107c76580411de2082c845860124fa02ac1d691811cf6387c8d086f90eae1ba41da8141029e3b7c0a5ce6524a23b9a075c7310c0203aa03bcef107ca0f841ed8ee31db63b7c398838500ed044e931811502263bba08ace03031a3a42089ced324c63a4470180d304563b04018806b00e601bc20f8ecb008208cc778820b022644d47734113829e0f9c29a92bc81f704a42588eee81cf1d1c72340b79c8e0f4c1fb83f107d63b9c76d94371dbe052c1c18449095e0ecc3aa870102260ca408a4035832e387c0aa81bf01f6391c0c88e7b01ee3bbc07380ef1c0600d477180b70b9a13dc775841b0a2903ee07d91e8816f065c70f80d100fa111411280b68797054c72343ad81a6033470191811c3d0d3e0a3817d069d0ea60c68e02873b16bc76f43938882474c70f841b24dd0e469a98e46820b04149dd4387a4de387a14cc2990e3109ae06d80cd1dc6005470f40eb9ad603ac216826a801b01c46b58eeb036600340cd83798bc2007a1b4c5391df10d9629b85351de90d8e19b89b2867f003c2b784a5061b0d5419f42bb808e424a079c24d09dd023625d808d09de03cc1268b6c81e70cdc079407f8cfe4014351866509163f843ba807f09f20c3415d85ab0f9501fe2458fe10eea13ec27c90f300fe03e4377872a867f059c3ae432985a600b20eecbc5067e2f241b186ad0cf62f0c4d488b9005a0b0c1949379151e156c3f98fe1068e28cc2f58241271210540b3817902e207745e0822724c22eba1b1cb49066e26a21afc48d06a714841d6433fa0461b5c194cbc7069626a2192c67b22ea46c485242a98bfa41cc154862a8647257c191833912e50c8e19189690652003c1928b8512c10c9619f897512d60c8c4b483290476259c341895f06b2149436487f50eee0b04907835312ca122c862832512d90d4e4af833512890c8e4af833f12ea0d644b582230f0a1dec290920f06a6258c4b2875d091a0ccc19189670d060c32191c33f12ea257c90783a312de0c8c3d34353867e25d44b5895f06b2088c3cb8352867f408c19f86d712e50d4e3068964867f0ce44af432992ba0ccc4af430d8a3a0cfa185c68320fe14ac2488a1a82130c440844309821a278433f8a08860f090c43f43058cc248fa015c45f121e00aa17fc34112fd0bf6339868f06bd04d609a811685f7022499542038a060982000c0010405007e000801e85ef000440342f3800212fa08fc001023d0bb6000861685d7000432042e380022212148c00105210b6e000863284bf000412f42d780020c2a16ac00110c10b3e0008878815b000405642578002095a01cc00100710b1e00082c6856700049bf4269800209a2155c001275d09ce0008c8284e300042bd426580020992136c00107d108ee000823a83a300040e8426b8002175a12cc0010ba1094e0008362845b0004a1e42278002160210fc0011fd908760008e0e81230004048421180024eb2107c00123e508360009354840b000417141f580024c92042c001010907be0008450820b000408241df80020bca0edc001098d06d600091c8835700042e54187800219720c1c3391329051619b8ba8827b4494311913c826f1f4c19e411d804600a420b84228237280422589c281ff0cac07f411981fa155a086c67b0f4903a69d5899281c7119c0a240d58a4a42ca047c5f910b101de38b8630809f1ab4047404d8276167a021c2cf0e9500f628882d4806709743904005829e0c12000c043000216e42d9800522c60c32002c227000303a402180010722001440b8033012e03a46d880010722203c40b841b1b4a010c2e085b30a9a153c671849f0296) (ReplayFast.packedGroup 6 0x2c1e040cd80161bb2065c00b0b31004e00580128193002c16340c780160aba061c00b094d02e60058258816f002c28440af801607fa055c00b0aed02a60058570810b002c2b140758016156202fc00b09e1017600584e480b7002c22a4059801612ca025c00b092901260058478808f002c2384045801610ea00ec00b00e9006e1b283691ded006626f81b90a79005e19b8347143d004609a834c8017002c1a580488017012410a800b26da0d8419b88b08017004400d821501561c340248199003a017c28883a50032005c02c80a900b6012c022804700ba02140d381890a0a10dc24387bd0aae128425480e31c7639840058ea48157016c025804700be13d4266401b80220124016823b009200b400782150bba4db400b8f710d72004405786a700b6006c02f84f3033221f405582d506ce093a008c05900b60174057805f002208540238045034d02be10a836126d902ae02c805f0826103424340a190aa14ea04ec66b03ad026e79685e71e35024e7bc86c4811f003c0ef8008810b021447784dd11c502164a884d91215012602d8059037e0214024836110350126042804910821a9c00b8045008e0c7c19983351026200c00782c10b5a069c11682f9003218fa042c21526d9012610a921f108a20bc02280470092069c9b6883702ce0d543408295105605e40424049809601242fe9198810b0ce440d40358a3e42a2013c79506960512011c01d0046009c014824f0069020638181a880f7003c272818680f303f4139407392a20fd200fc5e10d56007c1764069867225da02ac02d131101060428092806b1a9c2ee8226801b07cc047400583b63fe2001c00d1d2200d470f80791cca000c77380411c06034c02a8ee31dd63bbc29a84b100d20a142158edb07be0454002406980063b9c03c8e651dde12c40068e910a6a010470180d31dbe13341ec8199000901560018ee707c6003474885390082380c06980791cca3bbc25880ab000901060018ee7001a3a4402a8ee30a72010202ac0350102387a020c0af006a387c93780690e1e1dc438580031dce003474880791cca050401f8eeb1dde010429a8055017101a60018ee7001a3a4403c8e65028203ea001c00d1d2201ec039800d006a387c001801502be0594769810f1c8e01e473280351c3e003474881a11cf603747778eeb01360a1420d842f1c0607b403486f2813701e47328edf096a0b641d3407b80f2399401a8e1f000601ec771801502be0594723872b1c8e3b4c01a8e1f001a3a4438287190136034c7018081810206cc775409b80f2399401a8e1f001a3a441ba925d1dae068473d407b801a3a4403c8e65028200d470f800301b601ec7238eef0136068476b83751da6059404e87c90e161c143b78719037a212406f83930739027603c8e6500f6391c0068e9101b600d470f809b03423b5c1ba8ed302ca3bbc0a084ad096a066476f81bd07da0a6204dc0791cca01ec0068e9101b639ec06e8d7680f73bbc296815f001a3a4403c8e650282026c70180a100f612b420e83bd1db5026e03c8e65006a387c0068e910006037c3d485af07e63b7c76d84b524d2118c421407987963bbc0068e9100f2026c77385350119026e0068e9100060564135407980f200d470f819d1cf60034748817d028e3bbc0d18003037a043c29a853702ae3b9c00a8ee280f300347488147021600d470f8eef033a39ec38d871d0e021e248da80791dce50dc29a89511dd613a476f92db083610cc03d8e0280f300d470f819d1cf600347488701236a3bbc0018159002a3b8c29b87cc806b003474880351cf601e4732819f06e101e6777800d1d2200d473d80791a76391c066809b02ca13d41e983ed00163b7a04dc00d0ca101e603c8eee80fb10ac28a4079801a3a44773814f00fa14d4418871d0f1201e41f180b680f30034748807d1dce053c29a88310e3a1e2438d90630e321bd401a8e7b1dd603346b48d651dc64cbc7018079013a026c17092a30bb208dc2fd87c507be02de05c80af895a13ba03ec0351cf601f47328eef001a3a44775815310924cbc77185370276066203ec00d1d223bac01a8e7b00fa34ec77380ab1dc64cbc1d440ab828214e41f18199095a04a47d080b880fb0034748818b1c8d00d6058800d02ce00d40d3407780c21c5201ac15302ce00347488e4701ba051c07b803502de3bba01ac0351cca391c07b800d1d22051c0b380dd019a01dc8d086f50e323bbc0de834f0a6a3b8c77380b7241101de0068e911c8e051c0b380dd006a39940668077037a3bbc1a784490a6a3b8c76f8ee707d6130a03bce47001a3a440a3816701ba4f64006816701ba01f472380f70e321c440b6871b20c610fc7488eef069e11247718edf1dd604c4701833b0fbd00d672380f7001a3a440a3816701ba01f4034871502da00d4383870106664f6201ac00d006a3a42034c00d1d2201863848035828246a2006c00d1ddd00c60168322801b00d47328003001a3b9c0b180611cf603e40188e1f008a038400a85af00ea3b8c76f83f3096a3b6c934873d0e1e04aa018c00d1dce00d47328031095a12d476f83ed238d00c60588061001a3b9c01883f707e60fb406b4031806a39940308e7b001a3b9c0b18003006201d499680c91dc611148d086f90e121f24073403180c200d47328e7b01f2012c02c8edf0892)) (q (ReplayFast.packedGroup 6 0x1b144c385f90646083411e9047055a407c0f7845724de09bc9ce82f082c702340348981243e263429081330c02102410f81b512ee0c8c2fc835d15ee25f2099c08d243e263403489810a4204cc81b898700aa15142fc817c82671fcc7f0921f131a01a44c08521287625e47a1897c80d3023402a81330cc2487c4c6867b03a210fc406881100d225fc26e852521fa14ec29e81d7206e1b142ce83050bf215f40b141d78cc21fd43f9879b0dba44c419e406983a204cc2098ffd00d104ce4c5805503a21aac04681d70a2225f44bc81db09263d5c09989870cea2614339817702e61a441e4813b01a1076e02a921f131a25f4046897f0a4a177427086650cf60744027897706b221ac88d41d783a2487c4c6808d1eb625fc292805509ba28a20e8c055027f04fc4bc897b243e2634046888712f904fe0468055243e263409f897f09ba25ec14987f50a4e07444be413f827e405c4c5413f92f6023490f898d00aa0a4c293813f12f907463c0809516ba261a09fc66b0ff21b7c33d8951027d073e0be898682c7058c191414d8bda1b0435f8f7112fa015402983570dae015c99b808d0cf643847a0857d0fa64292076c5f707620c2a035c06d00d603bc076814c838b070c50441c1801e077c31f41bd89320e3a0d1c61d0521067e057827881570d9c0554109858204220cdc6630cf90106048804083331ab4164419782ba0b7a0c9c6a308a5062613882d68017017400582db0091061e34881d083071bfc28b417f81f200fc06d91ec808b01142f24175836e0d648cb416f81ea0edc5994163a05a261a0b0c0af050502fe1998054815718241038f39021e0a841e280bf0155055681b86e681d70b0c0754135849a267a085d02d0dcd0426130902d1e72043c12a838d146103de033921f13c1019e03381631299019e4ca813500ce10fc0b04067937217dc1c482c106b227740868fc70fea0cd44a6810b021203dc4ca81750d861b344ea86a1080605544dc816f00ce253419185d9047209544ed85490be23d2481b40f793aa03dc0ee89d70cf6271c039875f016a0dd41af40f782ea1b0c36685e902aa26e41ea832300cf019c07b894c82ab27544eb867b02a905f612a832282eb1b0c366867b13aa277c88589c682df26e40b0c87701ee0c8a084c6c30d9a275433d89d7104a209c4e380730a261d7c246835f06ea0c4c18a80a1037644ec19240f7821a1b0c4ee8825104e04244bf82c113ae156c3fa810b13aa1b344e3807301ee05bc4ec410b8f363dc428889c703ba1724187888321922762084c9d70cce17e41ad846b0211019e17f89d700ce05844ea406793ba04342ad87f50f361ddc00785dd00ce276411089c680cf17e408689dd0d8a1fdc17f873b06b619dc15282c1046e1fd43bb87370a8e174c0b089d50c6e1bdc12d81cf05de0e040858553138e01cc0334161937205840b1c335132905862ee804e82ab144c4e340df85a2037a09ac18313bd01fe3ea807f0fa5015e016805702a902ce19989a280af00b44c68fdb26ed00ae152895a800b00ac09a9379001e03ec2ee86c10166059c0b88515000a0d54887832b049a0dbc03a859106b62a8c3dd8aa6800b04d400785dd0d8202cc28a802b01f60d84046800f00ae1fdc3dc8167078e1224338817126f20b0c353910f0656037c1b78075081615f42c883af063a1f1c0028c1281670a0409a402b826a003c145802b271202ca015c135001e1774360828b011a0584808879d01f61a9c0b881750a2a058c28f851d17ce3064300802a82c7274c44f824d08b9058607d8161026900ae0fa847b049600aa0b0c00f049a18f40b3808d25120a2c60c4135805a25f47ed8134816702cc523407582ea01d41b7415fa2fe088a018ca831512487c0188a7f151a29f419181b70a4a489488085f10f4205665ae81fc806b2a04191803114fe2a0c28e84911512137433f81b7113e0d4c3cf8a8d1fc200d40ac403180622a340af880b151500c6544829d02c229ec541816300622a149bd81fd206e05f43fc40318062058453d8f5b1502058c5448a8310ce218c0b78a7c82fb1b7c44f832282df198c33d848d06be429c2d081370141058e0b08a7b00623d6c5408521150500c654180310be207f40b083a314f500c60b08a7b0c020c8c018816f02c60b040008fc1075647520b7ca890cf60d547e3823b0fea1fcc53e8a810eee3f84332846482c7058453d815f151600c400786010bba1a9c348823b02760aac0d4416195122a0c33d81611502144c53e416194fa2a2454182930fea1e6c33d85c9062208ec534415f86960c8a0acc60b14f505461bb800280e713bc039815082af0ccc4cf415593460ccc4c6414f8a2a3dc4016414b8092051200dc01b1d2a3a4c2998e9880ff1df403f41478632078c00441458d22095a09fc86b0a7904d61a0894a82630d1c510412b92960cd44c941299ee20cd452140e985a603a2092c02d0d99044e089848f177a177408a8b47086204769118514822b0cdc4d34113805a269a087c13b279d03ee07d89c881ff019406b87b081f703ec1a38a3e81f70cdc7ed8b6a81ef3dc489e915f0a2a188c89240f58bf211ba03dd0bf21a23d1a005c00b00f5007e005801e81d7002c19f40e780160c1a015c00b0055038e005811c81bf002c07f40dd801615d206bc00b0435034e00581c481a3) (ReplayFast.packedGroup 6 0x1c6a1089a280bf013c0568413039a0b040df91d502b618e2003c04f015a08ec0038601082607342ee86a70356030c02f8173009e02b403891e923aa18fa038c0e9000e180420985dd0d4e06ac061805f0a06013c056807127a211fc045c0c504ae0d9c0d68301025e031c9a640718bba1a9c30080910046027c12780c903920bbc0a98c2d106a0c0c03881a1079a4cca02fc04f015a104c3538f4d0b8e038c02f864f0d3e036c045853f1d060fac23040c38826177435386010356001c0748087039a013c05685110082009406185c700be193c87181250042022c0aa926323d247540f54155834e054c13d41258d4e036e04f825281871a9c10180e8800f013c07480ad0c16144420986a722be17ac66b860106f20b3c00f80cd0a0605cc1cf81fb000e0f0c06140078c0217ac35381cd05660de466b808d03f60e6406184eb07720b040a3803f05d218e47ca859b04ca47a40a991d701b6001c2d2845d066e149410c8b7e81d321cc7ad804f08261a9c0568f590a1602dc27781770a0e4d447b8865b0c9e126c2ee8601039a0bac0d584eb039203a443e847f0c4246dc999819d0e7d03a68f491d503d1013e169802d00f6177402781568167282403dd22b05a600b40ae867b016601ec09187f50f360c442e4824d01d1048e126867b0ab60c8c0b080ab02aa45d203dc2d301660494016808d02ba0c4403d806713aa1d7c002407b85a600b4046815d0cf602cc7a383330fa63d043be855b052645d481b832306aa01ec4dd899113821244091407b85a600b4046815d0cf63d1c3e98f410ab60c8c059825513ce1b9c03d888b136105761698056829b00145ba407f8a3a01fa059d223011a0c44169802d016619ec0ae80f709d611ac2928f4706661f4c7a0855b206e3be401881fd280e05320aec0b30cf6023418882d3005a405c1998993131e172444387d313223d042ad80310bba034a059c2d3005a02ca0a6d0d5005a0234074935901ee3d1c3ea87750666266c862931b131d00d61ac835b0069050e19980ac82234e4c15b80cb249204441144141849a253209cc24d13b903be1a080ac81b70fac627405184da0142019c36d0066062c0c28e730a6639da057c18f01b6099c29980ae81bf00b406f9319032a1a5206fc02d058603bc9118fdb20160d8431e92df06560b44022c0df06de14541d0804482672544087412d8062047608481fc8083181c20982eb084201041e180cc821f199433d8521032612343af82b90b420c3c31c8773279503c60f890ab0c55037694493f70f25036e29a8539030239f2057c6191ced02160a980dc80eb149415e406d8a4614744dd40658cf61484246851312a21d7c33285a106be02841ba812c8067119c10b85370a6638ea00dc01b000e1a4c06d853303490056009801500ca04e200ac0150586043c00780331a760cbc10980851a6900ce00983bf01190056161939505860bbc0878013001e00548878f9f26c20adc019806d243608040429369015d00561938fb680274de403a9001026600547db83610c7a092c0788179023a004c07f819104e9047603a800f030501f629a887a80eb400400a8141026601d4009847b023901d69bc80750716050431e82fb06c24e1203ac2c300ea05743568c2d04220cb203ad001002a050409980130db2186c31086270c260b0c35682ef045606240cc922300fa14540b89001002a050409980130c421ab403a82f680fb47ac03e914482830b0c077c0ef012e475431c4133826604e61b08f9e8267003c04240f1858603c4087821280eb092c12080748097145c437808c802b0d8489c8d3b06c20fdc161800f0c720bbc0b2822b003a005407784f3098a012a087c22f056900fe18c831b003900be01f802f135502ae055810f1e72091412482cd0ac104b605a813681f3122c3eb83b109b21d9a07ac7e90fea43ea079c0c50182093a003c143019e06347008ddf1b8a001c6ff40db9dfa3bb47368ecd0f32388a057c3bf01e502b6016806880ef19ec11187850dbe148424886711ed6137420384b900ee14f2034c069130202b44bd921f131a015414d897c815b01a44c0921f131a04cc0468521015a25fc34184910b421e74057897712fa145c28a84d90bd214f41ea83230bf20d6c7838f6b0446101c3c2900500ef03e403b816c815f02bc4bc8409243e26340348981011a1484056897f09221a0c2d0879d087e20344be84d90a7614f423380db017a0ebc1eb93b3064617e40b7835d01ea088c3fb87850e7640140a0817f053e034615391ba817b136434185211efe0c2c3bf85a727fd02be0348981243e2634056897f08063dac2fc85f1039d02b609d83a3130e487c4c680691302023429080ad036217c44be922500a902b61d18987015a09344bb40ada43e26340348981011a148481b87f70e7617c434880af025a0c8c1ae816f02ce069c09c80b1018202f48dd80d105460a940148339128e262c2f080e70d4e18040fa80ad05661eba099c1330d5a25dc353828c826718040998163131605f423d84092732087c0da825f029a0c8a0bec1631316497c034898112f2023490f898d026605f405a897c82fb487c4c6835502fa0c8c1ae935712ed05f62f0820d047a411c156901f03de115c93782f104dd058e046921f131a01a44c08521026617840b1897908023f242ea8355206e))) (q (q (ReplayFast.packedGroup 6 0x14547b886c100d20ccc029402180f6157c03440198016001c0a7400b8032008406f802d011a00040118337043219bc26c800a80470064010802d00464f3406f81b100020234003802901f60cdc0188b77171e0d6c88d4029803200840168023279a06c4000808d000e0cdc01883970a7a1e843cf879d0eee3f847a087bf17562e0c5ba91512511008e02080188043023400c8001000e008401184dd12a2001419b8b688047023400c81b7000213ac010807b015a023400c80070d4e0cdc7588023248209040fa81688047001c9158396804300640168021000e023400084eb00321a9c0119241048207d429781b71d61008e7b88021000213ac04680190d4e4f34011818f014606cc214803302a600a413482c10d4e00bc3278252805f1a9c04781a880531804a204023a79a3dc400785eb000e1a9c0938023010604149dd8429014a140402e810305de18e401c82f90c0239aa011c007024e48ac8af808d000213ac00c85eb0d4e008c22c80fd04e6185402c4023a2be3dc400c8001000e1a9c17b847b01ce14bc08c4021803202340038343066e015400584d9000a2dc2005c08d0002001c6208b7f24820b0c0058c5c8033006403d80691ee2457c09e801900f601a49e683230002457c36b8309000e1b34046802113da275407d89e50ab60d6c88d87f5064a06e40dd87770f0216242c390f3005e4502010c001003201ec034915f0dae0c2400386cd00e6023420d8021091a043c4f08023138a42a47bb8c490f25008e00c807b00d2457c36b808d000201cc08789e10cca0c2435381f500fe0b9c2e4857d061e15ac12e80088043271c40f882313a627342488b6f01420d4c33185a1026d006600389e90042270c00c8a0900022774046851d139e01cc30687930f02025450086872451008600c860b1411006600089dd011a001c4f4851d107a20e420d86a7021a00844e1820f08120c8c3df835b0bf21fdc3fc873b0dbe008c4cf847b0032273c039815f017a024c0dd83af07ae4e8c82980b101a1008e353824103e90086000800713d22dbc4ee400b800e445c002830d00150006000802d015a01ec19981348017090419740018bd61a9c00580010356090c11f814a8003457c7b886a70002051434880230092028c30a85b080171a447b8800700421a9c005804904ad00862078514801700a4010800a80470b1416d400d801a0c8a003c03700460d64046831f007a017c1698075000e19ec03e80670a4a45d43fa87770f02401497290f280fb0cdc01b400780ea008c02f803d006e0d64046831f000e01f47b8851106c602140db911b17da149c2fb846902e901f603a8023007a00dc1ac808d063e001c03e851106c602140db911b066a2932042c1e500cd01f62ed805e80eb008c02f803706b2023403a85270fde1fe436f807d139e06dc7b781150a2204a203ec03700460d6404680750a4e1fbc3fc86df00be00f403e807309ba06dc7b781dd0a223dc419a91ce80fb017c03e808b1ee202144a5408b80ea0234011851105ca044a042c335006d01f6011808d00ea06dc3024075804600f401b8359011a001c4db8be317be06dc29291750ff21b7c9d0405f806e02fc03d80ac807b00dc003823b005a0ccc0e84037a44600dc0468023000e00f44c8898f133e221c4c9404f95c201ec5bf403da02e00dc0468023000e2644033899f0a4e3f3426e89930fea1e0404a8158806f177401680370a2210c201bc08d036e00b40118007244600dc3fc86df009e00f4292853d09b22d5a027d223006e1fe436f802d011a06dc01185271ede08ec0ee865f0a7900de3538007004600b401b808d062e00f429390370f7e04b201ec23b16b100de2f8811d0fa1008e04680232456001c01b89b513a6271401e823b13c201d439a89ff05fa281441080f8807b008c91580070166074201bc0232456274c80b89e109b2144400384eb141201ec09f8f7112b600dc152832305c602da01bc511004648ac504807b000e04fc9a88f71006e405c2f489c50d4e00f47c0811f014e387477084431db900f628880232456282403d8007027e4d447b88037202e10342f4843d007a43ac3108edd144a007a01bc6a70346189c01e4023806e008a020c91d005900de016800f051500961a38337145d008e1a3802d000e008c28890171ee213ac22e8a3b14a2148c79440238046488c19b8b54804700b411d80070046488c19b8b66804700b422e81b7001e11a42a187a30f421d840118c5d18322944a0685eb18a6079c82b830f0011008e22e81b708d2001c27585231d62091c78f401f938a28141d889e0800f013c056800f22ee488c00381b1009e03a405684130d4e1ad430082c10356007c01193d101a6010423f869f0932022a011d223009e02b401280230042071c0e5920305dd008e911802308260734300804f015a03cc0548461034e11fc01b8084803f104c07486b50d4e180402780ad058207349118007011a003c2888cd706f2007c1cf80a9045a07ec0de8399077213ac01f920704ca0df403e86a4800f013c07480ad001e182c28884130d4e001c02f915f0bd6459466b8601039a0de4167801f01520b041cf8173045a07ec0de839907860ee42758073007e051c90386391f2a166c13291e902a6475c07280ce80bf001c02f804f015a182c11d808d09d603dc0398eb10a4a) (ReplayFast.packedGroup 6 0x45a9400d800227f2005c0010a35001e16593e0800b2074000d22b0bba002c00086a7003200143008087011a00340098017000e02bc0c384ea800f002c016800f0bba1b04003847d0009005e00386a700f1004e006800b0002001404386010bba00b400f8019000e1a9c13d82730206041c01081c10b5100360058001000a021c016800f0bba1b0400c800d04f605c4009400d8c7a002c016808d00020014043800f0bba006c3604005803e0034005802d001602340db8001000e0d1c00b800502664d2c51c401780160d1c19b808d036e0004144801680430d545398034803703f469d85dd001600b400786bb0032003400386a7185a20d40a9806f0026113c139817b0c0617f430a86110c260224104801a8027002c0168001000e0d84009832b0089007e0058001004a093400f8019001a002c0008007036e02ec1a391f514a1007e3c7800c8033007c00580190002009200fc00d003e002c00c800100422544098402180160064046867b0002001c0108347144500860058019036200041af8130803f0cdc005401981be002a006c00b068e002c016800d2456002c0008007003e12b400c800514ca02348e78683036e0d7a00fc00d245600045268a65011a290c00c869101d500660058001066e28aa006c001000e2952005c01910160034005800112990066046801f00320034000895700f601a4099894a803f00340008007129d0066006800112b500360068001000e0014095400d8016023400f802100f601a4011800d137204cc30589e0801b008403d8069011a007c00386a70032018c348824d02760514160800d0aca125c7ce808106360c64389941f035e067c22781d880331a9c010807b00d2051424b813b049a1a444a8800b000e00347ce8081040a507c72883a71cd10036010807b00d20b04126800f12a200642f480010d4e0dac1b3800d081207d4846816b18fa021c0e680c105e6044404f80d8801b008403d80690582008c00689c480470084046801f001618343cb87f90526487c4f0824d0cd9008600f800b13ba0084405808d0c1a1e5c3fc800b13ba28242fb86cb0269008600589dd003e006435389c303ea08d44058a0900420a9488483228043023429089c32212423419180b106b61efc7d38100803f487c00389e913da01ec03482c100162754006c67b00f601a400381230fea1e6c2e4830f009a00349da4019800e00644f4807b003d006600c800b003e01ec09c4019803212340468023004202d497187970ff21484005800706b200d481b804f015607f2010c0230042015a011c00f000e2cea010c00b101603da00cc019003f001c7e58068803301ec4d9400b8bba00a400f8023004200641aa8001000600ac19186030c5e18ac005835501ae0dca015c35b005500a6811801f8dae008400f80230032001c504835b06b21774191899f005e02647e1857d0235008604684ad000e1b34305806c803f177436b801900f601a404684dd00460d5435380290afa188401088530646042458284ad000e00c44f68a05138a007c24885f30f0500c600c800706b21b9c4cb80ed1321008600c807b004201a2014c07b00d2008c00c835500523e7c00985be8053006404684dd0046001c42983230c0640b43168467005227b45028331138a15ac3a089b48053137433f810b0be2024a011c019095a001c01180310d9a1774311802f00f600a4034402f941200bc0e14029811a137400c8031004612b41848623000e1b340198853064640b401b83590dce265c81b85f101da124405087f51c423dac18583530f02100c1eb8029097100de0008070806700c400c85dd00430d540468007063e3d4c195913906460d6c01089ec80631b5c011c019095a000400380230c0617f430085ff26860c8c0b483cf06b6007c78d402380320d5436984ad000e1b340118019011a00c42758f2d09ba0712018c4ad000e1b342ee801906aa425c034807b005f27a4504849106b60c8c816821d231e28041ff81670f2240da011c01906aa008c191835b0da6214c504909700f601a2011c625046200040118043005e023435381090b364a6438983be805f000435386250046010c00c82b10bba0d5425680070196486c2cb802f0d9a00fc0978303051e0a1c0d5803b0136458c0d6402fa6920062011c5dd00320d540468007212e01a410e807b07fe27a428e84910046486c50084f90f2e1fe429486d31411008e000909700d201ec4ab85dd13f603c40e98ec8803312b42758007004600bc4f4808d09ba12b436680191e0100be00c87ac8047023400c84ad005e13745cd802f011a008c00086d7066a4edc40087fd00ca252a017c02300020cd44ab4023811a008c4cf84dd003212b401789a30dae2e6a017c22300ee1e5c2d387b28047008c034807b000203bc4ab40238bba023400c82c1212e433419686d706560c8c0b38f07141200860b3800f0002001c0a680dd06dd0066010808d0032149411187970922508c3388683217e1e1401183532052028425b83d7005302340dd847300c21db2011c08d000e137426c8005256900860008007129e0cd41b0899680330dac00093b706c2268a005cf0902a23aea000c00b0bd6001c00086d70291000600c80070046059c00580210032000400389dd13d22824338835506b24d5c4cf40238c7a006400585eb000e)) (q (ReplayFast.packedGroup 5 0x40038005243e00ac004808c800b00b416080010c721c4c02380051f6e400401580fe800b00b416080010c720c6c177822b0e26016c0238033001a0012004c011077d001e01682c1000218e4a0f82ef0456487c015811702420054008800504c617840f384468003001c016921f000200ac00a4001800e487c004802b011a00640008db68013001c016802b011a002c004826d028a0752004c027005e023401580d5004a08ec0184007800e16dc7db85e10009001e0ad80970012054c003400982b61c4c931805b1f46065c00293530c79001e01680090e26498c00e80e11f46016c009800703c2003c0354013805a004c1b58361005618bc2d8800480273e7413a800f0f85002e1df80010f55000e001800b0026488c0114013801600d4009801706460d6c046852106c2006a00bc00b006a004c01082c30d5a45e40b3824d0212007c3dd80168043002c01480ef004100d6800800280533f6c001401b80563c2200ccdbd1a6614d46d6400f8d1600aa006c0ff10d9002e005834b001a0d240078019129e255c4ad84bd028100667ed800a801f4004005400da446002e1a58003a43e02340078029002619ec00583590056001401a80030ab61fdc3fa873b0f3600dc00d8691002617e489e800d0bc20aa400b819b12a2006201bc00f0052004c33d80030ab61fd43cd87f70e7617e4015803505820014005835901ee178401b857d227a00342bf80170d1e0aa201bc4dd05ce18d4331830f21920032001c0030645006e2be90a50031000e007802b006a0014005801306b200a401b86f1055a15f42338003003603dc11d8161064a006200dc52509ba45d43fa87f90f361b7c31a837f0a81003e19c800b811a002c90f89a28017006c0078993001603dc292803b003619ac07a87811efe0ebc87e8f6908ce0eec4cb85e30d2e2642005c99f0036002c4c882f5001f003c01c83491291002e4c9801b00760eec4cb84930d56014c3008f571eb6002c2ef8857012202e201dc67b133d00e64cf867b0036264c1dd8997081a1aac01d899103ea0de411f803910ae033201dc9510cf61984293886b269500e62ef80f70cf6006c33080530a4a00e42e780f513364fdc4c9403981ee1374292841b0cf6006c3308819102a264c04e8a8723ee03d43f1879b1e820a4c19e4035806a01a201bd2670009003e9ea800e800334ec000403582860d1400d402586960cdc012400180020142019c00105b900c6000804a804f0004013402f8002109a015c0010db100a60008a06804b00045c04023800227aa010c00112b1007e00089de803700044d040198002274200bc0011405004e0008a0a801f) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29931 : (runProg 6 (evenMask 217) (s29931,get4 s29931 0) p29931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29931 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3979 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z952 91),(R (R Z4895 u78 78) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1874 53),Z5741,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6824,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4280,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,Z5227,Z1153,Z1153⟩,⟨(R u120 Z2066 120),(R (R Z5851 u112 112) u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3010 57),(R (R Z7396 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4598,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1387 91),Z5364,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2321,Z6238,Z2321,Z2321⟩,⟨Z3413,(R Z7788 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u30 Z655 30),(R Z4791 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5557,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2670,Z6594,Z2670,Z2670⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u78 78) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z5105 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R Z5767 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2902 120),(R (R Z7033 u46 46) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z254,Z4402,Z254,Z254⟩,⟨Z1181,Z5267,Z1181,Z1181⟩,⟨(R Z2157 u46 46),Z5974,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7463,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4672 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u30 Z1450 30),Z5388,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2404,Z6314,Z2404,Z2404⟩,⟨Z3475,(R Z7836 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u79 Z745 79),(R Z4824 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1744,Z5576,Z1744,Z1744⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5150 u106 106) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,(R Z5793 u124 124),Z1982,Z1982⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4508,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5290,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨(R Z3209 u94 94),(R Z7511 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z551 4),Z4730,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5416 u124 124),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R Z2479 u64 64),Z6378,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3594⟩,⟨⟨(R u1 Z814 1),(R Z4854 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z5672,Z1802,Z1802⟩,⟨(R u117 Z2747 117),Z6716,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4190,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,Z5186,Z1108,Z1108⟩,⟨(R Z2027 u111 111),(R Z5817 u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2947 57),Z7197,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4554 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,Z5331,Z1329,Z1329⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨Z3339,Z7673,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z589 68),(R Z4772 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5537,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2608,(R Z6478 u46 46),Z2608,Z2608⟩,Z3675⟩,⟨⟨Z899,(R Z4875 u78 78),Z899,Z899⟩,⟨(R u4 Z1834 4),(R (R Z5710 u106 106) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6764,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3983 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R (R Z4902 u78 78) u124 124),Z966,Z966⟩,⟨(R u117 Z1900 117),Z5746,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),Z6872,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4291,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R Z5232 u124 124),Z1157,Z1157⟩,⟨Z2083,(R Z5860 u124 124),Z2083,Z2083⟩,⟨(R u121 Z3037 121),Z7423,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z436,(R Z4610 u124 124),Z436,Z436⟩,⟨(R u91 Z1391 91),Z5372,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2344 u111 111),Z6258,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3425,(R (R Z7795 u64 64) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z663,(R (R Z4796 u78 78) u124 124),Z663,Z663⟩,⟨(R u65 Z1694 65),Z5561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,(R Z6614 u46 46),Z2681,Z2681⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4016 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5110,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,(R (R Z5772 u106 106) u112 112),Z1959,Z1959⟩,⟨(R u120 Z2906 120),Z7053,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4412 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1190 32),(R (R Z5274 u106 106) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2161 u46 46),Z5994,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7475 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4690,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1490,Z5392,Z1490,Z1490⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨Z3495,(R (R Z7843 u46 46) u111 111),Z3495,Z3495⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4840 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1762 u106 106),(R Z5584 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),Z6682,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4126,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5157,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,(R Z5800 u112 112),Z1995,Z1995⟩,⟨(R u121 Z2933 121),Z7147,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,Z4520,Z334,Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5298,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2235,(R Z6086 u46 46),Z2235,Z2235⟩,⟨(R Z3234 u64 64),(R (R Z7565 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4754 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5523,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3619⟩,⟨⟨(R u65 Z849 65),(R (R Z4860 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5679,Z1813,Z1813⟩,⟨(R u117 Z2751 117),Z6733,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4220,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,Z5194,Z1121,Z1121⟩,⟨Z2032,Z5826,Z2032,Z2032⟩,⟨(R u57 Z2951 57),(R Z7284 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4562 u106 106) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),Z5335,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2267,(R Z6166 u64 64),Z2267,Z2267⟩,⟨Z3353,(R (R Z7682 u46 46) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4776 u78 78),Z609,Z609⟩,⟨(R u91 Z1597 91),(R Z5542 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,(R Z6491 u64 64),Z2634,Z2634⟩,Z3684⟩,⟨⟨Z911,(R (R Z4880 u78 78) u124 124),Z911,Z911⟩,⟨(R u68 Z1848 68),Z5717,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6778 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3987 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5067,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R (R Z5754 u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2890 120),(R (R Z6882 u64 64) u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4380,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,Z5252,Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R Z5867 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7433 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z461,Z4618,Z461,Z461⟩,⟨(R u32 Z1407 32),(R Z5376 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2382,Z6274,Z2382,Z2382⟩,⟨Z3441,Z7810,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z732 79),(R Z4815 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1712,(R Z5566 u112 112),Z1712,Z1712⟩,⟨(R u120 Z2693 120),Z6630,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5128 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R (R Z5780 u106 106) u124 124),Z1966,Z1966⟩,⟨(R u120 Z2910 120),Z7069,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z281,Z4416,Z281,Z281⟩,⟨(R u120 Z1218 120),Z5279,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2196,Z6010,Z2196,Z2196⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7480 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4701,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1499,(R Z5397 u112 112),Z1499,Z1499⟩,⟨(R Z2423 u15 15),(R Z6346 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3501,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z758,(R Z4844 u78 78),Z758,Z758⟩,⟨Z1782,Z5661,Z1782,Z1782⟩,⟨(R u117 Z2737 117),(R Z6694 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4150 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,Z5164,Z1076,Z1076⟩,⟨Z2007,Z5805,Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R Z7164 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4530,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6110,Z2239,Z2239⟩,⟨Z3259,(R Z7640 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4761 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1519 30),(R Z5529 u124 124),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3641⟩,⟨⟨Z877,(R (R Z4866 u78 78) u106 106),Z877,Z877⟩,⟨Z1817,(R Z5692 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2759 53),Z6740,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4247,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),Z5200,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,(R Z5835 u124 124),Z2052,Z2052⟩,⟨(R u57 Z2956 57),Z7301,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4582 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),(R Z5353 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6202,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3373,(R Z7687 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4781 u78 78) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5548 u106 106) u124 124),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2647,Z6510,Z2647,Z2647⟩,Z3696⟩,⟨⟨Z916,(R (R Z4884 u78 78) u112 112),Z916,Z916⟩,⟨(R u68 Z1857 68),Z5724,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),Z6787,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3995 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z5080,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5760 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2898 120),Z6941,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z248,Z4388,Z248,Z248⟩,⟨Z1177,Z5260,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3075 u64 64),(R Z7441 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z469,Z4648,Z469,Z469⟩,⟨(R u91 Z1422 91),(R Z5381 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6294,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3469,(R (R Z7816 u64 64) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4819 u78 78) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1734,(R Z5571 u112 112),Z1734,Z1734⟩,⟨(R u120 Z2705 120),Z6646,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4037 u78 78) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5140,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R (R Z5787 u106 106) u124 124),Z1973,Z1973⟩,⟨(R u57 Z2921 57),Z7076,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4480,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1235,(R Z5285 u112 112),Z1235,Z1235⟩,⟨Z2212,(R Z6026 u64 64),Z2212,Z2212⟩,⟨Z3205,(R (R Z7485 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z535 91),Z4708,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5402 u112 112),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,Z3539⟩,⟨⟨(R u32 Z777 32),(R Z4850 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1792,(R Z5667 u106 106),Z1792,Z1792⟩,⟨(R u117 Z2742 117),(R Z6702 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4178 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u30 Z1093 30),(R (R Z5175 u112 112) u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2022,Z5810,Z2022,Z2022⟩,⟨(R u121 Z2943 121),Z7188,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4547,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u30 Z1300 30),Z5312,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7662,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4766 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1557 32),Z5533,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩,Z3647⟩,⟨⟨Z888,(R Z4870 u78 78),Z888,Z888⟩,⟨(R u4 Z1827 4),(R Z5705 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z6745 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4267,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨(R Z2056 u56 56),(R Z5842 u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7306 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4592,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),Z5357,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2316 u46 46),(R Z6218 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,(R Z7724 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z641 79),(R Z4787 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5552 u112 112),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2661,Z6526,Z2661,Z2661⟩,Z3712⟩,⟨⟨Z940,(R Z4889 u78 78),Z940,Z940⟩,⟨(R u68 Z1863 68),Z5731,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z6791,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3980 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z954 91),(R Z4896 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1879 53),Z5742,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6828 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4286 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R Z5228 u112 112),Z1154,Z1154⟩,⟨(R u120 Z2068 120),(R Z5852 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3011 57),Z7400,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4600,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1388 91),Z5365,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨Z3417,(R Z7790 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z657,(R (R Z4792 u78 78) u112 112),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5558,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6602,Z2674,Z2674⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4011 u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5107,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R (R Z5768 u106 106) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2903 120),(R Z7034 u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z264,Z4403,Z264,Z264⟩,⟨Z1182,(R Z5268 u106 106),Z1182,Z1182⟩,⟨(R Z2158 u46 46),Z5978,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7467 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z493,Z4674,Z493,Z493⟩,⟨(R u30 Z1453 30),Z5389,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2406,Z6318,Z2406,Z2406⟩,⟨Z3488,(R (R Z7837 u46 46) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R Z4825 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1750,(R Z5578 u124 124),Z1750,Z1750⟩,⟨(R u53 Z2726 53),(R Z6670 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5154 u106 106) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z5794,Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R Z7081 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z323,Z4510,Z323,Z323⟩,⟨(R u121 Z1268 121),(R (R Z5295 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z554 4),Z4732,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5417,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6382,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R u1 Z825 1),(R (R Z4856 u78 78) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1803,(R Z5673 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z6725,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4197,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5190 u124 124),Z1114,Z1114⟩,⟨(R Z2028 u111 111),(R (R Z5820 u112 112) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2948 57),(R Z7199 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4556 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,Z5332,Z1330,Z1330⟩,⟨Z2261,(R Z6154 u46 46),Z2261,Z2261⟩,⟨Z3341,(R Z7677 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z590 68),(R Z4773 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1592 91),(R Z5539 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,Z3677⟩,⟨⟨Z901,(R (R Z4876 u78 78) u112 112),Z901,Z901⟩,⟨(R u4 Z1836 4),(R (R Z5714 u106 106) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),Z6773,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3984 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z4903 u78 78),Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5750 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),(R Z6874 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4302 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,Z5233,Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z5861 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7429,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z440,(R Z4612 u124 124),Z440,Z440⟩,⟨(R u91 Z1392 91),(R Z5373 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2345 u111 111),Z6262,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3427,Z7798,Z3427,Z3427⟩⟩,⟨⟨(R u30 Z664 30),(R Z4797 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1698 65),(R Z5563 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u56 56),(R Z6618 u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4020 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z5112 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R (R Z5773 u106 106) u112 112),Z1961,Z1961⟩,⟨(R u120 Z2907 120),Z7062,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z277,Z4413,Z277,Z277⟩,⟨(R Z1205 u56 56),(R Z5275 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2162 u46 46),Z5998,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7477,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4691,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1495 u94 94),(R Z5394 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2413,(R Z6334 u46 46),Z2413,Z2413⟩,⟨Z3496,(R (R Z7845 u46 46) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4841 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R Z1763 u106 106),(R Z5585 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6686 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4134,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5158 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,(R Z5801 u112 112),Z1998,Z1998⟩,⟨(R u121 Z2934 121),(R Z7149 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4524,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5301,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2236 u111 111),Z6094,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3235 u64 64),(R Z7577 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4758 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5524,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6406,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5684 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2752 117),Z6736,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4226 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1123 u94 94),Z5197,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2035,(R Z5829 u124 124),Z2035,Z2035⟩,⟨(R u57 Z2952 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4563 u106 106) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),(R Z5337 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6174,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3355,(R (R Z7684 u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z619,(R (R Z4777 u78 78) u112 112),Z619,Z619⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5543 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2635,(R Z6492 u64 64),Z2635,Z2635⟩,Z3689⟩,⟨⟨Z913,(R Z4881 u78 78),Z913,Z913⟩,⟨(R u68 Z1851 68),(R Z5718 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2788 117),Z6781,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5074,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),(R Z5756 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2893 120),Z6896,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z225,(R Z4382 u106 106),Z225,Z225⟩,⟨Z1166,(R Z5255 u124 124),Z1166,Z1166⟩,⟨(R u121 Z2121 121),Z5868,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3072,Z7438,Z3072,Z3072⟩⟩,⟨⟨Z462,Z4620,Z462,Z462⟩,⟨(R u32 Z1412 32),(R Z5377 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6278 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3443,(R Z7811 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4816 u78 78) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1718,(R Z5567 u112 112),Z1718,Z1718⟩,⟨(R u120 Z2698 120),Z6634,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4027 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5129,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,(R Z5781 u106 106),Z1968,Z1968⟩,⟨(R u120 Z2911 120),Z7070,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z291,Z4418,Z291,Z291⟩,⟨(R u120 Z1221 120),(R Z5282 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2198,(R Z6014 u46 46),Z2198,Z2198⟩,⟨Z3196,Z7481,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z529 91),Z4702,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5398 u112 112),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2459,(R Z6348 u64 64),Z2459,Z2459⟩,⟨Z3503,(R (R Z7852 u64 64) u111 111),Z3503,Z3503⟩⟩,⟨⟨Z771,(R (R Z4846 u78 78) u124 124),Z771,Z771⟩,⟨Z1787,(R Z5663 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2738 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4154,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u30 Z1087 30),(R Z5165 u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2010,Z5806,Z2010,Z2010⟩,⟨(R u121 Z2939 121),(R (R Z7167 u46 46) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4534,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z5306,Z1288,Z1288⟩,⟨(R Z2240 u111 111),Z6114,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7642 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4762 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1520 30),Z5530,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2576,Z6430,Z2576,Z2576⟩,Z3642⟩,⟨⟨Z882,(R (R Z4867 u78 78) u106 106),Z882,Z882⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z6742,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4258,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),(R Z5201 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u56 56),(R Z5836 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2977 121),Z7302,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z387,(R Z4584 u106 106),Z387,Z387⟩,⟨(R u91 Z1368 91),Z5354,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6206,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3375,(R Z7704 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z638 79),(R Z4782 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1611 32),(R Z5549 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,Z6514,Z2649,Z2649⟩,Z3707⟩,⟨⟨Z917,(R (R (R Z4886 u78 78) u112 112) u124 124),Z917,Z917⟩,⟨(R u68 Z1859 68),(R Z5725 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),Z6788,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3996 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z5081 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R (R Z5761 u106 106) u112 112),Z1924,Z1924⟩,⟨(R u120 Z2899 120),(R Z6943 u111 111),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z249,(R Z4394 u112 112),Z249,Z249⟩,⟨Z1178,Z5262,Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3077 u64 64),(R Z7443 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4656 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1423 91),Z5382,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6298,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3470,(R (R Z7831 u64 64) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u79 Z739 79),(R Z4820 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R Z2716 u124 124),Z6654,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4038 u78 78) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z5147,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z5788 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z7077,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z310,(R Z4486 u112 112),Z310,Z310⟩,⟨(R u57 Z1242 57),Z5286,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6034,Z2213,Z2213⟩,⟨(R Z3206 u94 94),(R (R Z7487 u64 64) u111 111),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4721 u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u30 Z1505 30),(R Z5405 u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6366,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3540⟩,⟨⟨(R u32 Z778 32),(R Z4851 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1796,(R (R Z5669 u106 106) u124 124),Z1796,Z1796⟩,⟨(R u117 Z2743 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4182,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R Z5176 u112 112),Z1099,Z1099⟩,⟨(R Z2024 u111 111),(R Z5814 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2944 121),Z7189,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4548,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z5328,Z1302,Z1302⟩,⟨Z2245,Z6138,Z2245,Z2245⟩,⟨Z3319,(R Z7666 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z583 68),(R Z4767 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1562 32),Z5534,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2600,Z6462,Z2600,Z2600⟩,Z3651⟩,⟨⟨Z890,(R Z4871 u78 78),Z890,Z890⟩,⟨(R u4 Z1828 4),(R Z5706 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6746,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4270,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,Z5224,Z1135,Z1135⟩,⟨(R u120 Z2059 120),(R (R Z5844 u112 112) u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3000 57),(R Z7342 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4593 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),(R Z5360 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2318 u46 46),(R Z6222 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,(R (R Z7729 u46 46) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u78 78),(R Z4788 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5553,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2665,(R Z6530 u64 64),Z2665,Z2665⟩,Z3713⟩,⟨⟨(R Z941 u27 27),(R (R Z4891 u78 78) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1864 68),(R Z5736 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),(R Z6792 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3981 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z4897 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),(R Z5744 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z6856,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4288 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,Z5229,Z1155,Z1155⟩,⟨(R u120 Z2072 120),Z5855,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3013 57),Z7418,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4602,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1389 91),(R Z5366 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2330,Z6246,Z2330,Z2330⟩,⟨Z3422,(R (R Z7791 u46 46) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u30 Z658 30),(R Z4793 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1689 65),(R Z5559 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z6606,Z2675,Z2675⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4013 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z5108 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,(R (R Z5769 u106 106) u112 112),Z1952,Z1952⟩,⟨(R u120 Z2904 120),Z7038,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z270,Z4404,Z270,Z270⟩,⟨(R u32 Z1184 32),(R (R Z5270 u106 106) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2159 u46 46),Z5982,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7469,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4676,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1473,(R Z5390 u112 112),Z1473,Z1473⟩,⟨Z2407,Z6322,Z2407,Z2407⟩,⟨Z3489,(R (R Z7839 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z4838 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1760 u106 106),Z5579,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2727 53),(R Z6674 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5155 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z5795,Z1986,Z1986⟩,⟨(R u121 Z2931 121),Z7107,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4514 u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1270 121),(R Z5296 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z6070,Z2225,Z2225⟩,⟨(R Z3232 u64 64),(R Z7560 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4751 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5521,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2507,(R Z6386 u46 46),Z2507,Z2507⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R Z4858 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5677 u124 124),Z1805,Z1805⟩,⟨(R u117 Z2749 117),Z6726,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4198,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R Z5191 u124 124),Z1115,Z1115⟩,⟨(R Z2029 u111 111),(R Z5821 u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2949 57),(R Z7237 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4558 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,(R Z5333 u112 112),Z1334,Z1334⟩,⟨Z2264,(R Z6158 u111 111),Z2264,Z2264⟩,⟨Z3351,(R Z7679 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4774 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1593 79),Z5540,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2613,(R Z6489 u64 64),Z2613,Z2613⟩,Z3682⟩,⟨⟨Z905,(R Z4877 u78 78),Z905,Z905⟩,⟨(R u4 Z1837 4),(R Z5715 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),Z6774,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3985 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5062,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z5751 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z6877 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4306,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z5862,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3039 121),(R Z7430 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z447,Z4614,Z447,Z447⟩,⟨(R u91 Z1393 91),(R Z5374 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2346,Z6266,Z2346,Z2346⟩,⟨Z3428,(R Z7807 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u30 Z666 30),(R Z4798 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u56 56),Z6622,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4022 u78 78) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z5113,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R (R Z5776 u106 106) u124 124),Z1963,Z1963⟩,⟨(R u120 Z2908 120),(R Z7064 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4414,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u120 Z1212 120),Z5277,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7478 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z523,(R Z4698 u124 124),Z523,Z523⟩,⟨(R Z1496 u94 94),Z5395,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2415,(R Z6338 u111 111),Z2415,Z2415⟩,⟨Z3498,(R (R Z7847 u64 64) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4842 u78 78) u112 112),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R Z1764 u106 106),Z5586,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),(R Z6688 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4142,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5162 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2003,Z5802,Z2003,Z2003⟩,⟨(R u121 Z2936 121),(R Z7160 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4526 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5302,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2237 u111 111),(R Z6098 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3237,(R Z7630 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z563 4),(R Z4759 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1517 30),(R Z5525 u112 112),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6418,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3632⟩,⟨⟨Z859,(R (R Z4862 u78 78) u106 106),Z859,Z859⟩,⟨Z1815,Z5685,Z1815,Z1815⟩,⟨Z2753,Z6737,Z2753,Z2753⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4228 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1124 u94 94),(R Z5198 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2045,Z5830,Z2045,Z2045⟩,⟨(R u57 Z2954 57),(R Z7290 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4579 u106 106) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z5338,Z1338,Z1338⟩,⟨(R (R Z2290 u106 106) u112 112),Z6178,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3357,(R Z7685 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z620 u15 15),(R Z4778 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1599 79),(R (R Z5544 u106 106) u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2639,Z6502,Z2639,Z2639⟩,Z3691⟩,⟨⟨Z914,(R Z4882 u78 78),Z914,Z914⟩,⟨(R u68 Z1853 68),(R Z5722 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),Z6782,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3993 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z5076,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R (R Z5758 u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2894 120),Z6904,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z228,(R Z4384 u106 106),Z228,Z228⟩,⟨Z1169,Z5256,Z1169,Z1169⟩,⟨(R u121 Z2123 121),(R Z5872 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),Z7439,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z464,(R Z4622 u112 112),Z464,Z464⟩,⟨(R u32 Z1413 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6282 u111 111),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3445,(R (R Z7812 u46 46) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z734 79),(R Z4817 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1720,(R (R Z5569 u112 112) u124 124),Z1720,Z1720⟩,⟨(R u120 Z2699 120),(R Z6638 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4031 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5131 u112 112),Z1023,Z1023⟩,⟨Z1970,(R Z5782 u106 106),Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4420,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u120 Z1224 120),Z5283,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2207,(R Z6018 u111 111),Z2207,Z2207⟩,⟨Z3198,(R Z7482 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4703,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5400 u112 112) u124 124),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2461,Z6350,Z2461,Z2461⟩,Z3505⟩,⟨⟨Z773,(R Z4848 u78 78),Z773,Z773⟩,⟨Z1788,(R (R Z5665 u106 106) u112 112),Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4158,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R Z5169 u124 124),Z1088,Z1088⟩,⟨Z2013,(R Z5808 u124 124),Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4542 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u30 Z1294 30),(R Z5310 u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2241 u111 111),Z6118,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3263 u111 111),Z7655,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4763 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨Z2581,(R Z6434 u46 46),Z2581,Z2581⟩,Z3644⟩,⟨⟨Z885,(R Z4868 u78 78),Z885,Z885⟩,⟨(R u4 Z1822 4),Z5700,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z6743,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4265,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),Z5203,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2054 u56 56),Z5837,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2979 121),(R Z7303 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4586 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),Z5355,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6210,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3382,Z7718,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z639 79),(R Z4783 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1612 32),(R Z5550 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2658,(R Z6518 u46 46),Z2658,Z2658⟩,Z3708⟩,⟨⟨Z924,(R (R Z4887 u78 78) u112 112),Z924,Z924⟩,⟨(R u68 Z1860 68),(R Z5729 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R Z6789 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4008 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5082,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R (R Z5765 u106 106) u124 124),Z1937,Z1937⟩,⟨(R u120 Z2900 120),Z6977,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z250,(R Z4396 u112 112),Z250,Z250⟩,⟨Z1179,(R Z5265 u124 124),Z1179,Z1179⟩,⟨(R Z2131 u106 106),Z5966,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3078 u64 64),(R Z7460 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4666 u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5383 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2402,Z6302,Z2402,Z2402⟩,⟨Z3471,(R Z7833 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z742 79),(R Z4821 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1738,(R Z5574 u124 124),Z1738,Z1738⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4039 u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5148 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R Z5789 u112 112),Z1975,Z1975⟩,⟨(R u57 Z2926 57),(R Z7078 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4502 u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1253 57),Z5287,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,Z6042,Z2215,Z2215⟩,⟨(R Z3207 u94 94),(R Z7488 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z546,(R Z4722 u124 124),Z546,Z546⟩,⟨(R u30 Z1506 30),Z5406,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6370,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R Z780 u15 15),(R (R Z4852 u78 78) u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1797,(R Z5670 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2744 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4184,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5177 u112 112),Z1103,Z1103⟩,⟨(R Z2025 u111 111),(R Z5815 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2945 121),Z7191,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4550,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1305 30),Z5329,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,Z6142,Z2248,Z2248⟩,⟨Z3331,Z7668,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z586 68),(R Z4768 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R Z5535 u112 112),Z1568,Z1568⟩,⟨Z2602,Z6470,Z2602,Z2602⟩,Z3671⟩,⟨⟨Z895,(R (R Z4873 u78 78) u124 124),Z895,Z895⟩,⟨(R u4 Z1831 4),Z5707,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6747 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4274 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5225 u106 106),Z1146,Z1146⟩,⟨Z2060,(R Z5846 u112 112),Z2060,Z2060⟩,⟨(R u57 Z3001 57),(R Z7385 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4594 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),Z5362,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2319 u46 46),Z6226,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,(R Z7730 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R Z4789 u78 78) u106 106),Z653,Z653⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5554,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2666,Z6570,Z2666,Z2666⟩,Z3716⟩,⟨⟨(R u91 Z945 91),(R Z4892 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1865,(R Z5737 u112 112),Z1865,Z1865⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6801,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z3977 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R (R Z4901 u78 78) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1891 53),Z5745,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2844 117),Z6858,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4290,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,Z5230,Z1156,Z1156⟩,⟨(R Z2078 u112 112),Z5856,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3036 121),(R Z7420 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1390 91),(R Z5370 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2342 u111 111),Z6250,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3424,(R (R Z7793 u46 46) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u30 Z660 30),(R Z4794 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1692 65),Z5560,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6610,Z2680,Z2680⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4015 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5109,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1954,Z1954⟩,⟨(R u120 Z2905 120),Z7042,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4410 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1187 32),(R Z5272 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7474,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4682 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1487,Z5391,Z1487,Z1487⟩,⟨Z2409,Z6326,Z2409,Z2409⟩,⟨Z3493,(R (R Z7841 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4839 u78 78) u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1761,Z5580,Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z6678 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4122,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5156 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1990,(R Z5796 u112 112),Z1990,Z1990⟩,⟨(R u121 Z2932 121),(R Z7117 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,Z4518,Z330,Z330⟩,⟨(R u121 Z1271 121),(R Z5297 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨(R Z3233 u64 64),(R (R Z7563 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4752 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5522 u106 106),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩,⟨⟨(R u65 Z843 65),(R (R Z4859 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5678,Z1808,Z1808⟩,⟨(R u117 Z2750 117),Z6732,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4199,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,Z5192,Z1118,Z1118⟩,⟨Z2030,(R Z5822 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2950 57),Z7243,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4561 u106 106) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),Z5334,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2266,Z6162,Z2266,Z2266⟩,⟨Z3352,(R Z7681 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4775 u78 78),Z599,Z599⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5541,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2623,(R Z6490 u64 64),Z2623,Z2623⟩,Z3683⟩,⟨⟨Z908,(R Z4878 u78 78),Z908,Z908⟩,⟨(R u4 Z1838 4),(R Z5716 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),(R Z6775 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3986 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5066 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5752,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4310,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,Z5249,Z1161,Z1161⟩,⟨(R u57 Z2093 57),(R Z5866 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7431 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z459,Z4615,Z459,Z459⟩,⟨Z1394,(R (R Z5375 u106 106) u112 112),Z1394,Z1394⟩,⟨(R Z2347 u111 111),Z6270,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3430,(R Z7808 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u30 Z669 30),(R Z4814 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1706,Z5565,Z1706,Z1706⟩,⟨(R Z2692 u56 56),(R Z6626 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4024 u78 78) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5114,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R Z5777 u106 106),Z1965,Z1965⟩,⟨(R u120 Z2909 120),(R Z7067 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4415,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1215 120),(R Z5278 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨Z3158,(R Z7479 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4700 u124 124),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1498 u94 94),Z5396,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2418,Z6342,Z2418,Z2418⟩,⟨Z3500,(R Z7848 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4843 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4146,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1070,Z5163,Z1070,Z1070⟩,⟨Z2004,(R Z5804 u124 124),Z2004,Z2004⟩,⟨(R u121 Z2937 121),(R Z7163 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4528 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5304 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u111 111),Z6106,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3258 u111 111),Z7638,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4760 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1518 30),Z5527,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6422,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3639⟩,⟨⟨Z864,(R (R (R Z4865 u78 78) u106 106) u124 124),Z864,Z864⟩,⟨Z1816,(R Z5691 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2758 53),Z6739,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4246,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z5199,Z1125,Z1125⟩,⟨(R Z2051 u56 56),Z5831,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2955 57),(R (R Z7291 u64 64) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4580 u106 106) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),Z5339,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6186,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3359,(R (R Z7686 u64 64) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R Z621 u15 15),(R Z4779 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5546 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2645,Z6506,Z2645,Z2645⟩,Z3692⟩,⟨⟨Z915,(R (R Z4883 u78 78) u112 112),Z915,Z915⟩,⟨(R u68 Z1854 68),Z5723,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,Z6784,Z2806,Z2806⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5079,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R Z5759 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2895 120),Z6940,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z242,Z4386,Z242,Z242⟩,⟨Z1176,Z5259,Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R Z7440 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z466,Z4646,Z466,Z466⟩,⟨(R Z1418 u27 27),(R Z5380 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6286,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3446,(R (R Z7814 u46 46) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z736 79),(R Z4818 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1729,(R Z5570 u112 112),Z1729,Z1729⟩,⟨(R u120 Z2704 120),(R Z6642 u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z5137,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,(R (R Z5786 u106 106) u124 124),Z1971,Z1971⟩,⟨(R u57 Z2917 57),Z7073,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4478,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1229 u96 96),Z5284,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2210,Z6022,Z2210,Z2210⟩,⟨Z3201,(R (R Z7483 u46 46) u111 111),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z532 79),Z4706,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5401 u112 112),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2463,Z6354,Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u32 Z774 32),(R (R Z4849 u78 78) u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1789,(R Z5666 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2741 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4166,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1090 30),Z5171,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2016,Z5809,Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4546,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u30 Z1299 30),(R Z5311 u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨(R u120 Z3292 120),(R Z7659 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4765 u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),(R Z5532 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,Z3645⟩,⟨⟨Z887,(R (R Z4869 u78 78) u112 112),Z887,Z887⟩,⟨(R u4 Z1825 4),Z5701,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z6744 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3860⟩⟩,⟨⟨⟨Z175,Z4266,Z175,Z175⟩,⟨Z1129,(R Z5205 u124 124),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R (R Z5840 u112 112) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2981 121),(R Z7304 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4590,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),(R Z5356 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,⟨Z3384,(R Z7720 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z640 79),(R Z4785 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1614 32),Z5551,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2660,(R Z6522 u111 111),Z2660,Z2660⟩,Z3710⟩,⟨⟨(R Z938 u27 27),(R (R Z4888 u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1862 68),Z5730,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),(R Z6790 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4009 u78 78) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z5104,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R Z5766 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2901 120),(R Z6981 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z251,Z4401,Z251,Z251⟩,⟨Z1180,Z5266,Z1180,Z1180⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7462,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4670 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1447,(R Z5387 u124 124),Z1447,Z1447⟩,⟨Z2403,Z6306,Z2403,Z2403⟩,⟨Z3472,(R Z7834 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4823 u78 78) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1741,Z5575,Z1741,Z1741⟩,⟨(R u53 Z2724 53),(R Z6662 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5149 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z5790,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R Z7079 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4506,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1254 57),(R Z5289 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z6046,Z2217,Z2217⟩,⟨(R Z3208 u94 94),Z7507,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4723 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1510 30),Z5407,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6374,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3585⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4853 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1799,(R Z5671 u106 106),Z1799,Z1799⟩,⟨(R u117 Z2745 117),(R Z6710 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4186,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,Z5182,Z1105,Z1105⟩,⟨Z2026,Z5816,Z2026,Z2026⟩,⟨Z2946,Z7194,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z4552,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R Z5330 u106 106),Z1328,Z1328⟩,⟨Z2249,Z6146,Z2249,Z2249⟩,⟨Z3337,(R Z7672 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z587 68),(R Z4770 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1590 91),Z5536,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2607,Z6474,Z2607,Z2607⟩,Z3674⟩,⟨⟨Z897,(R Z4874 u78 78),Z897,Z897⟩,⟨(R u4 Z1833 4),(R Z5708 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6759,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4278,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1151,Z5226,Z1151,Z1151⟩,⟨(R u120 Z2062 120),(R (R Z5850 u112 112) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3002 57),(R (R Z7394 u46 46) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4596 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),(R Z5363 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2320 u46 46),Z6234,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,(R (R Z7731 u64 64) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4790 u78 78),Z654,Z654⟩,⟨(R u32 Z1623 32),(R Z5556 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2668,Z6578,Z2668,Z2668⟩,Z3718⟩,⟨⟨(R u91 Z948 91),(R Z4893 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6813,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z3978 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29931 ok29931)
