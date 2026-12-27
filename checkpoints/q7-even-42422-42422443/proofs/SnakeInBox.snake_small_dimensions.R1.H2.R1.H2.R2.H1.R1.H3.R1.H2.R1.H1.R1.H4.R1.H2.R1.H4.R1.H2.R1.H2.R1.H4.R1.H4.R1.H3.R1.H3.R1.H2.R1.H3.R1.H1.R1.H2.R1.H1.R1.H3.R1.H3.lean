import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 112162668904506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 131948912345166) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115))) (node (node (lf 2885787659) (lf 918828890909671468) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 139654083887216) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 1022398488668962828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859795) (lf 990910676015448096) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 102263507681338) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 9371954891426951331886) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 1022418280818081818) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227913)) (node (node (lf 10805797013) (lf 139647037456484) (lf 10805797013) (lf 10805797013)) (node (lf 1531963) (lf 1008906378800791606) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 124809335210040) (lf 53332287299617) (lf 53332287299617)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 13691027532) (lf 1384489) (lf 1384489)) (node (lf 112163609419908) (lf 1144037459110920276) (lf 112163609419908) (lf 112163609419908)) (node (lf 7315693613) (lf 7674539171474529533974) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217707533) (lf 95666437783598) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 918828888695078956) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302181903) (lf 1022398488803180558) (lf 5302181903) (lf 5302181903)) (node (lf 7986667575) (lf 7674701309857208188966) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 136348368306254) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 8265060178308352278580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 1022421579755667488) (lf 66526426865689) (lf 66526426865689)) (lf 3277077)) (node (node (lf 12684796045) (lf 11543363628) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 1144016568389845050) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 972881979761164350) (lf 811075) (lf 811075)) (lf 3293511))) (node (node (node (lf 319495) (lf 638981) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 15033172052) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1035945568885309526) (lf 5973286983) (lf 5973286983)) (node (lf 16175194343) (lf 990900779739562006) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 98965106835508) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 9371954890327439704108) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 124809334865934) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130777) (lf 990910677626060856) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 9371909858729212428340) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 936838889090973732) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 1297089471455625232) (lf 119858445107246) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 1035940071327039564) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121016421) (lf 6493893502061884063756) (lf 8121016421) (lf 8121016421)) (lf 3227993))) (node (node (node (lf 1384583) (lf 15436144742) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 131956025983066) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 9372026973210245202010) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 7010555469509138186272) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 918834388467810358) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 9371783754641110941742) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1022405086409916438) (lf 14430134467) (lf 14430134467)) (lf 2089201)) (node (node (lf 12416458905) (lf 123152013983751) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 9372026952319524274228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305367) (lf 1022420481317765168) (lf 6510305367) (lf 6510305367)) (lf 3178801)) (node (node (lf 55528894308389) (lf 126455917625396) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819308705) (lf 1144026463994675276) (lf 12819308705) (lf 12819308705)) (node (lf 909421) (lf 990906276626694156) (lf 909421) (lf 909421)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 119859250413626) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1117024657037197390) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 6789122476433113088020) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 94566926286892) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 9371729710346070769708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 1022407284762116108) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712114357) (lf 7010591500505180471332) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 1144016568389681157) (lf 12013723795) (lf 12013723795)) (node (lf 11363464596172608782372) (lf 1144009971320258606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804250415255) (lf 1022421579353014298) (lf 135804250415255) (lf 135804250415255)) (lf 3178765)) (node (node (lf 10403094669) (lf 1144040758115811430) (lf 10403094669) (lf 10403094669)) (node (lf 34638576050203) (lf 1035927976699265078) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961569) (lf 1022424880169648188) (lf 123709890961569) (lf 123709890961569)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 335911) (lf 139651667968076) (lf 335911) (lf 335911)) (node (lf 98531217785703672605851654) (lf 139646433263700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 7969714098252183502870) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797121270128132100) (lf 1035923580733145134) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524477583) (lf 1035922479140945964) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1022407284896333838) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130743) (lf 990895283926171696) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777027746147745798) (lf 117656804573268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930803) (lf 981883680853704756) (lf 34638441930803) (lf 34638441930803)) (node (lf 103972048137830297449857048) (lf 1022435873407041568) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3211543)) (node (node (lf 846764701211852940) (lf 11543543852) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094074925) (lf 981886980059775034) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (lf 3490125))) (node (node (node (lf 1368199) (lf 1089620) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 16643981396) (lf 3959791659) (lf 3959791659)) (node (lf 598085) (lf 8855473100950141190230) (lf 598085) (lf 598085)) (node (lf 17114718383) (lf 7674566195271317061658) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 1008905281637974068) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1144008871808630828) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080987069898653896) (lf 1022408384810631188) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2089211) (lf 990906279982137406) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 1144031962022789206) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 9371927873127721943092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1022413883576811558) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309861)) (node (node (lf 1843361) (lf 131953073193006) (lf 1843361) (lf 1843361)) (node (lf 12819325103) (lf 963882477154910284) (lf 12819325103) (lf 12819325103)) (node (lf 7584145449) (lf 7674521151578461880332) (lf 7584145449) (lf 7584145449)) (lf 3359067))) (node (node (node (lf 1384581) (lf 16644087928) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 126458870415456) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 8855473106447699329120) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 7674674284960909033504) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 100064484425782) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 95664223141934) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 846759199962005526) (lf 48933972369429) (lf 48933972369429)) (lf 2040033)) (node (node (lf 50031738707987) (lf 1144037459580928096) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974313) (lf 9371783759039157452854) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620439) (lf 1022431476434206768) (lf 8523620439) (lf 8523620439)) (lf 3309873)) (node (node (lf 88255274414891845003001860) (lf 102266795671606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685090993) (lf 9150666036628746534988) (lf 12685090993) (lf 12685090993)) (node (lf 909411) (lf 7305631307199385174030) (lf 909411) (lf 909411)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 131953878499386) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042054213) (lf 117654455763028) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023323630321834) (lf 7231862348601457147924) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 1144008872278605868) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 810742497637990444) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 846753702403866636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 990895283120865316) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1008918475777507404) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 9372026949020989390894) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022435873004388378) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453)) (node (node (lf 14832328845) (lf 1144046255204073479) (lf 14832328845) (lf 14832328845)) (node (lf 11584825526706189451290) (lf 9371981917422762115126) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272273) (lf 1022431477239513148) (lf 15101272273) (lf 15101272273)) (lf 3227973))) (node (node (node (lf 565253) (lf 11677319175) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 15033172046) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1117024657037197396) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 990883187553255446) (lf 8523751535) (lf 8523751535))) (node (node (lf 11611021453) (lf 1144009971790233646) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651750) (lf 963864884029325356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395921) (lf 846754801915494414) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 7969840217733447778360) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 126452763508820) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 1080962874132250676) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 1022408385884373028) (lf 136903762043081) (lf 136903762043081)) (lf 3244315)) (node (node (lf 990895282450497676) (lf 139649520484396) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 1080966172667314234) (lf 12685107381) (lf 12685107381)) (node (lf 7986798631) (lf 1022435875957178438) (lf 7986798631) (lf 7986798631)) (lf 3244369))) (node (node (node (lf 204817) (lf 14630821978) (lf 204817) (lf 204817)) (node (lf 3959775243) (lf 14362116182) (lf 3959775243) (lf 3959775243)) (node (lf 13490512069) (lf 9372026971011221946454) (lf 13490512069) (lf 13490512069)) (node (lf 7583965233) (lf 6789140497428692369440) (lf 7583965233) (lf 7583965233))) (node (node (lf 5435957263) (lf 1035926877187244039) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 9372026947921477763116) (lf 11879702673) (lf 11879702673)) (node (lf 1080987069898621072) (lf 1022420479438716948) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25502253116) (lf 990906280519008326) (lf 25502253116) (lf 25502253116))) (node (node (lf 5973155865) (lf 119853479051269) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 1035926877187637300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820175514) (lf 1022421580158320678) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3309863)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 981896875664425036) (lf 17114325167) (lf 17114325167)) (node (lf 7584129097) (lf 7674566187574735667212) (lf 7584129097) (lf 7584129097)) (lf 3490139))) (node (node (node (lf 1646737) (lf 17046757502) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 15435874404) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1080990361923141732) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 7969840204539308245024) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 1144014369836744758) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1008901980485746734) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1022425977131155478) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 12550627475) (lf 126452897726564) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 100062269653046) (lf 16711622839) (lf 16711622839)) (node (lf 8523571279) (lf 1022420481854636088) (lf 8523571279) (lf 8523571279)) (lf 3522869)) (node (node (lf 6641602578041397330052) (lf 117659958689846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12416589985) (lf 131948912214094) (lf 12416589985) (lf 12416589985)) (node (lf 811051) (lf 7674638246268285353998) (lf 811051) (lf 811051)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 13690896460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 1117012562409111636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 7969822183543728963604) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 819750798618968110) (lf 13624369291) (lf 13624369291)) (node (lf 61026184060967) (lf 9371765739143089799212) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465223) (lf 1022425976460066828) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 990910676283883556) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 1144026464464650316) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 8264979113515059462196) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 1022413883174158368) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 14832378005) (lf 1144050653250650119) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 102260219166778) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013430876934635680) (lf 124809335242812) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162439))) (node (node (node (lf 1613957) (lf 12482723847) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 16643981390) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 8855419057754612645974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 7969822184643240591382) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 837768490630152197) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 8265105209906579554348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 1022425976594284558) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147481) (lf 7969876246530466807864) (lf 8121147481) (lf 8121147481))) (node (node (lf 963870386017198214) (lf 139646903238740) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730988573316399126) (lf 98962758074420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 1022420480512458788) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244321)) (node (node (lf 1297089471455625232) (lf 112161863598126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548461) (lf 981896874993238092) (lf 1548461) (lf 1548461)) (node (lf 1108016365720846502) (lf 124809335406672) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490133))) (node (node (node (lf 598041) (lf 15033171975) (lf 598041) (lf 598041)) (node (lf 12550774955) (lf 139652339056726) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1035947767908565082) (lf 14564270277) (lf 14564270277)) (node (lf 16175177937) (lf 6789149504627947126816) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288604689) (lf 1144013269854748677) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 9371756733043346669614) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 936830092997951508) (lf 6107603027) (lf 6107603027)) (lf 1720444884563640382)) (node (node (lf 14563877015) (lf 1080983766262743130) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 8855473082258443518004) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 1022431475763118118) (lf 15101305051) (lf 15101305051)) (lf 3440941)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196298414) (lf 9371954907919625748556) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8121098313) (lf 7231952416195958210572) (lf 8121098313) (lf 8121098313)) (lf 3490145))) (node (node (node (lf 7379454317793767374980) (lf 819749699107340332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 131956831289446) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 1144050653250650212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023651) (lf 7305793446681575456800) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 102263507501114) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1008901980754280494) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7986683991) (lf 1022405086678351898) (lf 7986683991) (lf 7986683991)) (lf 3514795)) (node (node (lf 14698373275) (lf 136348368306276) (lf 14698373275) (lf 14698373275)) (node (lf 16711622837) (lf 8265105215404137693238) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1022425979412856888) (lf 1843297) (lf 1843297)) (lf 3227961)) (node (node (lf 810742502202318980) (lf 126456051843126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 855787295642878112) (lf 123152013983822) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1941731) (lf 990899679691046926) (lf 1941731) (lf 1941731)) (lf 3408241))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 12482887738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 136347495727182) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 7674539170375017906196) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 94566926106668) (lf 5033271307) (lf 5033271307)) (node (lf 6936768500368374268044) (lf 139654620758136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531337228) (lf 1022399588180606988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859763) (lf 6789194542823244169252) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 102261292744711) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 1035923578652753966) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 846761398985261082) (lf 119311441748167) (lf 119311441748167)) (lf 3260681)) (node (node (lf 10805797005) (lf 1080990363332509798) (lf 10805797005) (lf 10805797005)) (node (lf 34638710399027) (lf 8486511180285328752694) (lf 34638710399027) (lf 34638710399027)) (node (lf 1585320401054597152) (lf 855787289937690684) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440955))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 126457528238156) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 126450683117652) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 6493974572352735019030) (lf 893005) (lf 893005))) (node (node (lf 9887652990688889487364) (lf 981880385204600878) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 9371864818334892130348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 1022399588314824718) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114800375) (lf 990896382766727206) (lf 17114800375) (lf 17114800375))) (node (node (lf 810731505810817156) (lf 139646903238734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 8855355988668131672116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 1022424878290599968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293461)) (node (node (lf 14832279693) (lf 11543412780) (lf 14832279693) (lf 14832279693)) (node (lf 33539064504365) (lf 981886979388637242) (lf 33539064504365) (lf 33539064504365)) (node (lf 811043) (lf 1022435875420307518) (lf 811043) (lf 811043)) (lf 3342663))) (node (node (node (lf 581639) (lf 1089614) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 819284) (lf 1400875) (lf 1400875)) (node (lf 598087) (lf 1080981565830103126) (lf 598087) (lf 598087)) (node (lf 16175194287) (lf 990906277297782806) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174434898054) (lf 98964972666932) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 1035922479141126188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 1022401787740766228) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114393) (lf 7674701321951836094524) (lf 16712114393) (lf 16712114393))) (node (node (lf 3825410071) (lf 1080981567239487574) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 8265123228703135580212) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586587) (lf 1022431475628900388) (lf 6107586587) (lf 6107586587)) (lf 3195173)) (node (node (lf 15100813465) (lf 123156980039726) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705583) (lf 1080976068271833164) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040457) (lf 6936615359831718608908) (lf 6913040457) (lf 6913040457)) (lf 3277145))) (node (node (node (lf 1646727) (lf 16107217008) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 136354072559706) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1035951066443448416) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 7674638256163890004000) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 100064484245558) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 8265060175009817395246) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1022408384944848918) (lf 14430134419) (lf 14430134419)) (lf 2089185)) (node (node (lf 14563942553) (lf 123154362826848) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750265880) (lf 9372062981116543303732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305359) (lf 1022421580829409328) (lf 6510305359) (lf 6510305359)) (lf 3211569)) (node (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564857) (lf 8855473095452583051340) (lf 1564857) (lf 1564857)) (node (lf 893027) (lf 7305586271203111387150) (lf 893027) (lf 893027)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 55531042021443) (lf 1144046255204073550) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859755) (lf 6936696429023057936404) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 1080958476085460999) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 7527082324569524437036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1022408384273760268) (lf 121509793800333) (lf 121509793800333)) (node (lf 16645005492) (lf 7969822192339821985828) (lf 16645005492) (lf 16645005492))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782356) (lf 8855473078959908634670) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1108004270019068102) (lf 1022424877887946778) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195149)) (node (node (lf 12684845205) (lf 1144040757645852679) (lf 12684845205) (lf 12684845205)) (node (lf 32439015923739) (lf 1080963973644058678) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305041) (lf 891816086956720188) (lf 15101305041) (lf 15101305041)) (lf 3547567))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 688206) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1080990361923141716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 7674584207470803320854) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887797121270329483268) (lf 1080959577006932014) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 1080958476085739564) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523155985) (lf 1022408384407977998) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114783975) (lf 7674701315354766327856) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 123154228576340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 1008905279020580916) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509769) (lf 120957017284640) (lf 123709622509769) (lf 123709622509769)) (lf 3227927)) (node (node (lf 990879889287708812) (lf 126455380754476) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107381) (lf 9150593969139103825978) (lf 12685107381) (lf 12685107381)) (node (lf 7315693605) (lf 1022435875822960708) (lf 7315693605) (lf 7315693605)) (lf 3457359))) (node (node (node (lf 1630343) (lf 1106004) (lf 1630343) (lf 1630343)) (node (lf 3154468899) (lf 17046683732) (lf 3154468899) (lf 3154468899)) (node (lf 5973352521) (lf 9150621006130030886998) (lf 5973352521) (lf 5973352521)) (node (lf 1974385) (lf 990888685379911706) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 98964972798004) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 8855473077860397006892) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229187940496) (lf 1022413882368851988) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 990910678028714046) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 1008905279289163828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1022418281623388198) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 2617548835) (lf 136351119769646) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 8486466156383682871372) (lf 17114325179) (lf 17114325179)) (node (lf 8121016393) (lf 7305604284502109274124) (lf 8121016393) (lf 8121016393)) (lf 3391835))) (node (node (node (lf 1646725) (lf 17046683653) (lf 1646725) (lf 1646725)) (node (lf 33538393350181) (lf 131956428636256) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 9371981940512506298464) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 7969822190140798730272) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1035927978779656246) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1035923578652573742) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1022420479572934678) (lf 48933972254741) (lf 48933972254741)) (lf 1974497)) (node (node (lf 50031738707979) (lf 1144037459110920199) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107974297) (lf 100061195911222) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523620431) (lf 1022435874480783408) (lf 8523620431) (lf 8523620431)) (lf 3375413)) (node (node (lf 95119098552483) (lf 112162400469046) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548473) (lf 9372026965513663807564) (lf 1548473) (lf 1548473)) (node (lf 909387) (lf 7674566188674247294990) (lf 909387) (lf 909387)) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 136351925076026) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 1035945568885194836) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 990882087907393556) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 1144008871808172039) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 8486313016404165951532) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 1022420478901846028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 7674701308757696561188) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 112156897542151) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 9372062977818008420398) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 124809334964250) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326221)) (node (node (lf 14832607387) (lf 1144046255808168048) (lf 14832607387) (lf 14832607387)) (node (lf 11584834533905444192282) (lf 9372026953419035902006) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622460577) (lf 972880880249536572) (lf 123709622460577) (lf 123709622460577)) (lf 3260741))) (node (node (node (lf 1155205) (lf 12080685108) (lf 1155205) (lf 1155205)) (node (lf 401449) (lf 819278) (lf 401449) (lf 401449)) (node (lf 963880284776317062) (lf 1144046255204073556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584211023) (lf 6789194535126662774806) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758734477) (lf 1144009971319816199) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 1008900880974118956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 1022420479036063758) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 990895284463042616) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 131948912214021) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307581975) (lf 1116991671688085556) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 1022413883442593828) (lf 136903762043033) (lf 136903762043033)) (lf 3277083)) (node (node (lf 990895282853150860) (lf 98967723868206) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685107373) (lf 1144016568390025274) (lf 12685107373) (lf 12685107373)) (node (lf 6912794663) (lf 124809335324742) (lf 6912794663) (lf 6912794663)) (lf 3260753))) (node (node (node (lf 335889) (lf 14630469639) (lf 335889) (lf 335889)) (node (lf 90067113590792198824411146) (lf 126458199326806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399367) (lf 1008926170010091610) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510795824) (lf 6936714450018637217824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 1035926879402246196) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 9372062976718496792620) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609772716176) (lf 1022421578950361108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3113020) (lf 990910679236673616) (lf 3113020) (lf 3113020))) (node (node (lf 10268893333) (lf 119855693725786) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1080962874132430900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1022424878693253158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247)) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 1008918473428697164) (lf 105015911309487) (lf 105015911309487)) (node (lf 7584129065) (lf 990879888347234316) (lf 7584129065) (lf 7584129065)) (lf 3162463))) (node (node (node (lf 1384601) (lf 783720902088310828) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 16107044964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1117019159478976612) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 990895282852429856) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 1144014369366392839) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282388627) (lf 1080959575597416494) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 1022431474689376278) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227907)) (node (node (lf 14698111123) (lf 131948912345093) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 1035927976699084854) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523538511) (lf 1022421581366280248) (lf 8523538511) (lf 8523538511)) (lf 3424567)) (node (node (lf 774711505958748292) (lf 119858981978166) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1515697) (lf 139646433132622) (lf 1515697) (lf 1515697)) (node (lf 614443) (lf 7674692289463813898254) (lf 614443) (lf 614443)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 117661435084876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 1144034160575987796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584194605) (lf 990893083023835156) (lf 7584194605) (lf 7584194605))) (node (node (lf 7453250302387237781643) (lf 837765197128482862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 8264979109117012951084) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1022431474018287628) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800631) (lf 6789194543922755797030) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980840614172431630340) (lf 1144026463994478599) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 9371783757939645825076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 1022418281220735008) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 12684894349) (lf 95669054717996) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150619963546) (lf 981886979388588090) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859683) (lf 1022424880303865918) (lf 1859683) (lf 1859683)) (lf 3211591))) (node (node (node (lf 1105927) (lf 13690830853) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 17046683726) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1008923970986836054) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 990893083158052886) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 837768495663366196) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 8855401020266358947884) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 936826794463068174) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147449) (lf 990899682509619256) (lf 8121147449) (lf 8121147449))) (node (node (lf 963870385950048390) (lf 139646433132551) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 8043744285419708792884) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117012018962432152) (lf 1022421580024102948) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3277089)) (node (node (lf 158336117121048) (lf 11677581358) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685058221) (lf 1008918473160114252) (lf 12685058221) (lf 12685058221)) (node (lf 1071983720075411622) (lf 120960775381080) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 15033491552) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 123159932829786) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 1080983764853358682) (lf 14564335817) (lf 14564335817)) (node (lf 16175177905) (lf 7305658338692754096160) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 8855256906177794457646) (lf 16174686377) (lf 16174686377)) (node (lf 5704933443) (lf 1022431474555158548) (lf 5704933443) (lf 5704933443)) (lf 1148555360443678910)) (node (node (lf 10805780629) (lf 1117012563281772634) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136297) (lf 9150620987438333214772) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 124809335062566) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 8338730055520019054755) (lf 119858847760436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819341473) (lf 1035940071327170636) (lf 12819341473) (lf 12819341473)) (node (lf 8121098281) (lf 7674692288364302270476) (lf 8121098281) (lf 8121098281)) (lf 3514795))) (node (node (node (lf 1138699) (lf 837764092583575557) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 136354877866086) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 9372063008604333998182) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023635) (lf 990899680899006496) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 102260219002885) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 8486511175887282241582) (lf 1482805) (lf 1482805)) (node (lf 5973401623) (lf 1022407285701640218) (lf 5973401623) (lf 5973401623)) (lf 3383707)) (node (node (lf 120409073868947) (lf 139646433263621) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 8486466144289054965814) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510288977) (lf 936849884207251512) (lf 6510288977) (lf 6510288977)) (lf 3277113)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 1117015860944044110) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 990900779202691086) (lf 2056429) (lf 2056429)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 12482936890) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 139646433263694) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 6051252713483388846100) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 94566926155820) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 6715398563727063498796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 1022401787203895308) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 6936768495413189017636) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1080966174076698682) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 1080959575597547566) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1022420479841370138) (lf 119311441748119) (lf 119311441748119)) (lf 3293449)) (node (node (lf 12684894363) (lf 1117019160351539302) (lf 12684894363) (lf 12684894363)) (node (lf 34638710399003) (lf 8855446061760190873654) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890961617) (lf 1022421581634715708) (lf 123709890961617) (lf 123709890961617)) (lf 3506491))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 131955086458956) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 131948912345172) (lf 47834058006599) (lf 47834058006599)) (node (lf 892973) (lf 6789122477532624715798) (lf 892973) (lf 892973))) (node (node (lf 9887797105876965343236) (lf 1008901982968873006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 1008900880974069804) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1022405085873045518) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7231952435987167510576) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 139646433083399) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 98961684283444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048106303450790821912) (lf 1022425977802244128) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326229)) (node (node (lf 14832607381) (lf 119858310889516) (lf 14832607381) (lf 14832607381)) (node (lf 4094124085) (lf 1144016568389894202) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 124809335259198) (lf 1892579) (lf 1892579)) (lf 3440973))) (node (node (node (lf 1171591) (lf 638983) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 15435874388) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1117010363385938006) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 990910675344359446) (lf 17114718439) (lf 17114718439))) (node (node (lf 95667176464518) (lf 981883683739484212) (lf 95667176464518) (lf 95667176464518)) (node (lf 91882494582086001678942224) (lf 1080958476085919788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353737) (lf 1022405086275698708) (lf 132506252353737) (lf 132506252353737)) (node (lf 16711884985) (lf 7969930291925018607676) (lf 16711884985) (lf 16711884985))) (node (node (lf 5972893719) (lf 1080981567373705302) (lf 5972893719) (lf 5972893719)) (node (lf 135802505322663) (lf 8855419039062914973748) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107521051) (lf 1022435873675477028) (lf 6107521051) (lf 6107521051)) (lf 3227941)) (node (node (lf 1319057) (lf 11677761582) (lf 1319057) (lf 1319057)) (node (lf 69823216672815) (lf 1117004865827668044) (lf 69823216672815) (lf 69823216672815)) (node (lf 8121098343) (lf 7674485122781442850828) (lf 8121098343) (lf 8121098343)) (lf 3293529))) (node (node (node (lf 1187973) (lf 16107233392) (lf 1187973) (lf 1187973)) (node (lf 6862972516324592599178) (lf 139652607492186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 1080987063388242016) (lf 6107521035) (lf 6107521035)) (node (lf 974899) (lf 990888685782564896) (lf 974899) (lf 974899))) (node (node (lf 14026940559) (lf 100064484294710) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 981880382318821422) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1022413882503069718) (lf 14698569923) (lf 14698569923)) (lf 16712081633)) (node (node (lf 14564139161) (lf 1035951066443415559) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 8264979114614571089974) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620443) (lf 1022424879364341808) (lf 8523620443) (lf 8523620443)) (lf 3244337)) (node (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564849) (lf 9150621000632472748108) (lf 1564849) (lf 1564849)) (node (lf 893003) (lf 6493974567954688507918) (lf 893003) (lf 893003)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 12483067962) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 1144050653250650190) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056395) (lf 7674566191972782178324) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 1116987274514333740) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 810742496161595436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1022413881831981068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 990893084097576996) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1144016568389681159) (lf 12013756563) (lf 12013756563)) (node (lf 11363464594523139899412) (lf 9150620984139798331438) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 972895731106496662) (lf 1022425977399590938) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244301)) (node (node (lf 14832328853) (lf 1144040758250029158) (lf 14832328853) (lf 14832328853)) (node (lf 11584834534455804051498) (lf 1144014369366769718) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709890896033) (lf 1022425979681292348) (lf 123709890896033) (lf 123709890896033)) (lf 3178821))) (node (node (node (lf 172037) (lf 11543814188) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 14362001486) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 1117019159478976596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 7305658333195195957270) (lf 15906480301) (lf 15906480301))) (node (node (lf 11610988683) (lf 1116988374025961518) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 1116987273641574444) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 1022413881966198798) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783959) (lf 990906279042613296) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312262) (lf 123154362794068) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930775) (lf 98962758025268) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930391) (lf 124809335013408) (lf 136904298930391) (lf 136904298930391)) (lf 3277079)) (node (node (lf 990895282853200020) (lf 131952938975276) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107373) (lf 9371954898024021098554) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 124809335308356) (lf 6778560549) (lf 6778560549)) (lf 3178833))) (node (node (node (lf 204807) (lf 14362386518) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 119861129461846) (lf 3959808043) (lf 3959808043)) (node (lf 663625) (lf 9371981935014948159574) (lf 663625) (lf 663625)) (node (lf 7584211025) (lf 990906277566218266) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731791) (lf 98962757812231) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 9150620983040286703660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823225868432) (lf 1022418280415428628) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056379) (lf 7674737355146901635140) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 1008926172224684122) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 8855446060660679245876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241098) (lf 846767996055027750) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211559)) (node (node (lf 2885984291) (lf 139649654702126) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 8855401037858544992332) (lf 12819292335) (lf 12819292335)) (node (lf 8121016361) (lf 7674539165976971395084) (lf 8121016361) (lf 8121016361)) (lf 3440987))) (node (node (node (lf 1253521) (lf 17046741118) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 9150666047623862812768) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 990893083829141536) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 1080963975053443126) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 1080959575597367342) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 1022421579084578838) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 139654621692128)) (node (node (lf 1270046982567772170) (lf 1144037459715145824) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614297269) (lf 981884780365332534) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107619407) (lf 124809335144496) (lf 6107619407) (lf 6107619407)) (lf 3424565)) (node (node (lf 99517413499043) (lf 12214452278) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548465) (lf 117653516222542) (lf 1548465) (lf 1548465)) (node (lf 909355) (lf 6936714440123032567822) (lf 909355) (lf 909355)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 139650460008506) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 1008926169741606996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194661) (lf 6789194534027151147028) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 1144008872412823596) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 9371756731943835041836) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1022421578413490188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 990896382632509476) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 1117004866700378188) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 9371765743541136310324) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1022407286104293408) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 10805747853) (lf 1144050653250650117) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 9372062982216054931510) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 1022435875286089788) (lf 15101272225) (lf 15101272225)) (lf 3293509))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (node (lf 466985) (lf 15435874382) (lf 466985) (lf 466985)) (node (lf 1035937878814244998) (lf 1144050653250650196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584210991) (lf 7674638250666331865110) (lf 7584210991) (lf 7584210991))) (node (node (lf 7527046280383705464964) (lf 1144009971924451374) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 1080958476085788716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 1022421578547707918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 7674701319752812838968) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 131948912214023) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65425170161703) (lf 1144013269854961716) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454570696) (lf 1022418281489170468) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3178785)) (node (node (lf 1318945) (lf 100067235512366) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 9372026955618059157562) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 972891875365814352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342673))) (node (node (node (lf 598033) (lf 14630838362) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 131955757547606) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 8855446081551400173658) (lf 14564270279) (lf 14564270279)) (node (lf 16175194321) (lf 7674584212968361459744) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473613) (lf 1080962875541815348) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 6862999539014284247086) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (lf 25502253116)) (node (node (lf 10805780631) (lf 119853479051271) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 1116991671688265780) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 1022425978204897318) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244331)) (node (node (lf 12013838499) (lf 12080234548) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 8855446073854818779212) (lf 140200551866543) (lf 140200551866543)) (node (lf 8121000009) (lf 7674584201973245181964) (lf 8121000009) (lf 8121000009)) (lf 3277151))) (node (node (node (lf 1646745) (lf 810742494416699397) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 16643981412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1144040757645852772) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 7674701306558673305632) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1144009971320127534) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022435872735952918) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 12550627467) (lf 131950321729636) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 1144014369366589494) (lf 12416622761) (lf 12416622761)) (node (lf 1576312652178309198) (lf 882806688678707256) (lf 1576312652178309198) (lf 1576312652178309198)) (lf 3473719)) (node (node (lf 810740302977712260) (lf 123157516910646) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1515681) (lf 1008923970718318670) (lf 1515681) (lf 1515681)) (node (lf 13355938164704931299370) (lf 7305793436785970806798) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 119860458373196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 109964384813188) (lf 1035951066443415636) (lf 109964384813188) (lf 109964384813188)) (node (lf 893029) (lf 990895282047123476) (lf 893029) (lf 893029))) (node (node (lf 1155085) (lf 918829990421299246) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9371783753541599313964) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747535) (lf 1022435872064864268) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 7674674288259443916838) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645284720644) (lf 119855693643854) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 918833285265195060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 846764697520144416) (lf 66526963769429) (lf 66526963769429)) (lf 3178773)) (node (node (lf 14832377997) (lf 98967589650476) (lf 14832377997) (lf 14832377997)) (node (lf 9224218816401005428890) (lf 1008908577555464250) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 936853182742134846) (lf 827491) (lf 827491)) (lf 3227975))) (node (node (node (lf 122887) (lf 13691297868) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 14362001492) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 8486511197877514797142) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 7674701301061115166742) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 918833288956182580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 8265123224305089069100) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178579145) (lf 1022431474152505358) (lf 132505178579145) (lf 132505178579145)) (node (lf 8120901689) (lf 7674737348549831868472) (lf 8120901689) (lf 8120901689))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 8265105214304626065460) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843141784) (lf 1022424878559035428) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326241)) (node (node (lf 158336117121040) (lf 11677630510) (lf 158336117121040) (lf 158336117121040)) (node (lf 1564735) (lf 1008918473160163404) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 124809335472216) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178841))) (node (node (node (lf 1187975) (lf 1089636) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 14630551642) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1144034160576069722) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 6789194540624220913696) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436219409) (lf 1144013270459334708) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 9371765740242601426990) (lf 16174686353) (lf 16174686353)) (node (lf 5704933395) (lf 1022435872601735188) (lf 5704933395) (lf 5704933395)) (lf 2089209)) (node (node (lf 12416393365) (lf 1144034161046044762) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136281) (lf 9371981916323250487348) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305037) (lf 1022418282294476848) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 1080976068271964236) (lf 1564861) (lf 1564861)) (node (lf 13282160192310947151912) (lf 7674701295563557027852) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3375461))) (node (node (node (lf 1006739467) (lf 837764097616855084) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 138001326563388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023603) (lf 7674737335355692335136) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 102263507550266) (lf 3422773267) (lf 3422773267)) (node (lf 33538661834773) (lf 8855446057362144362542) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 1022408385213284378) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 120409073868939) (lf 139646903238756) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622809) (lf 8265123229802647207990) (lf 16711622809) (lf 16711622809)) (node (lf 6510288929) (lf 1022431476971077688) (lf 6510288929) (lf 6510288929)) (lf 3309881)) (node (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277955) (lf 1144037459110920270) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 990906276760911886) (lf 1941707) (lf 1941707)) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 88859811120685952419553286) (lf 117660227125306) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 1144040757645852750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 6493974571253223391252) (lf 1958059) (lf 1958059))) (node (node (lf 2885902347) (lf 981879285692973100) (lf 2885902347) (lf 2885902347)) (node (lf 8707655931444491223180) (lf 6862972516317008347180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1022405085738827788) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 7674638258362913259556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1116994971095728186) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 1116988373153382446) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1130506870898262042) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 14832378011) (lf 1144040757645852677) (lf 14832378011) (lf 14832378011)) (node (lf 34638576115739) (lf 9371954895824997842998) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305049) (lf 882808887701962812) (lf 15101305049) (lf 15101305049)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 136353133035596) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 136347495727188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 7674566193072293806102) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 1008901983103090734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 94564711514156) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1130491476929937422) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 7674674293757002055728) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632912558071889926) (lf 139647037456462) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 963869282075787316) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1022431475360464928) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162391)) (node (node (lf 14832607373) (lf 123156845821996) (lf 14832607373) (lf 14832607373)) (node (lf 4094124077) (lf 8265123232001670463546) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779)) (lf 3457357))) (node (node (node (lf 1237127) (lf 1105998) (lf 1237127) (lf 1237127)) (node (lf 3020251171) (lf 16107044948) (lf 3020251171) (lf 3020251171)) (node (lf 5973286981) (lf 1144031961552814166) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 6493974574551758274586) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667109314694) (lf 1008905281503756340) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124826914795094032) (lf 1116987273641754668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 1022407285298987028) (lf 132506252353681) (lf 132506252353681)) (node (lf 1121531563521802424) (lf 7674728344649111994430) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214797333) (lf 1117010364392734806) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 124809335046180) (lf 50033349713947) (lf 50033349713947)) (lf 3260709)) (node (node (lf 15100813457) (lf 126455514972206) (lf 15100813457) (lf 15100813457)) (node (lf 12819325111) (lf 8265105227498765598796) (lf 12819325111) (lf 12819325111)) (node (lf 7584145481) (lf 7231790286609372577804) (lf 7584145481) (lf 7584145481)) (lf 3342681))) (node (node (node (lf 1253509) (lf 16643981317) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 15033204832) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1144037459110953056) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 6936804522011184791584) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 981884783251111990) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 1008901980485697582) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1022418280549646358) (lf 14698569875) (lf 14698569875)) (lf 2040049)) (node (node (lf 1269787) (lf 1080987063388209159) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8855274924974350483510) (lf 12416639157) (lf 12416639157)) (node (lf 6510272591) (lf 1022425978875985968) (lf 6510272591) (lf 6510272591)) (lf 3260721)) (node (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564833) (lf 9371981929517390020684) (lf 1564833) (lf 1564833)) (node (lf 892971) (lf 6789122473134578204686) (lf 892971) (lf 892971)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (node (lf 55530505183301) (lf 981902372551442516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 990879888884105236) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 1144008871808172037) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1022418279878557708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 7674692301558441803812) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 963882479503720524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9371981913024715604014) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 1022431474957811738) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260685)) (node (node (lf 12684845197) (lf 1144046255673950320) (lf 12684845197) (lf 12684845197)) (node (lf 11584834534455804051482) (lf 9150620988537844842550) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304993) (lf 936852083230507068) (lf 15101304993) (lf 15101304993)) (lf 3195205))) (node (node (node (lf 303109) (lf 11678031918) (lf 303109) (lf 303109)) (node (lf 335909) (lf 14630469710) (lf 335909) (lf 335909)) (node (lf 127008023060679) (lf 1144040757645852756) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 7674593214670058078230) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 1144009971319816197) (lf 13758472331) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 1144008871808450604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1022418280012775438) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783927) (lf 7231970454783723536440) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782161559) (lf 8926298196) (lf 118209782161559) (lf 118209782161559)) (node (lf 65425170178103) (lf 1035926877187457076) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709622509721) (lf 138003474546720) (lf 123709622509721) (lf 123709622509721)) (lf 3326231)) (node (node (lf 990895282853200012) (lf 136350985551916) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1548475) (lf 1035930175722520634) (lf 1548475) (lf 1548475)) (node (lf 13134568224772871192612) (lf 1022431477910601798) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211601))) (node (node (node (lf 204805) (lf 14362402902) (lf 204805) (lf 204805)) (node (lf 3959775267) (lf 123159664394326) (lf 3959775267) (lf 3959775267)) (node (lf 729161) (lf 9150666042126304673878) (lf 729161) (lf 729161)) (node (lf 7584210993) (lf 6493992592248802672672) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473615) (lf 98965107015732) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 9371981911925203976236) (lf 11879702697) (lf 11879702697)) (node (lf 1080987069898653840) (lf 846758100450377748) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3113068) (lf 990906280384790596) (lf 3113068) (lf 3113068))) (node (node (lf 5972959257) (lf 1008926172358901850) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 9371954894725486215220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020867820241050) (lf 1022420480646676518) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227943)) (node (node (lf 87650737709102135901454371) (lf 100067638165556) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325175) (lf 8265123241897275113548) (lf 17114325175) (lf 17114325175)) (node (lf 8121098341) (lf 6493974566855176880140) (lf 8121098341) (lf 8121098341)) (lf 3473755))) (node (node (node (lf 1384593) (lf 17046683655) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 139653010145376) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 9372026976508780085344) (lf 14698504331) (lf 14698504331)) (node (lf 2023669) (lf 7674692299359418548256) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 1116992772072472630) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 1144009971320078382) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 1022424877619511318) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162371)) (node (node (lf 1270064574753816586) (lf 126452763508836) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416639145) (lf 1008906378532208694) (lf 12416639145) (lf 12416639145)) (node (lf 8523571287) (lf 846777891659677752) (lf 8523571287) (lf 8523571287)) (lf 3473717)) (node (node (lf 99517413531813) (lf 12214501430) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 123151745450062) (lf 1548449) (lf 1548449)) (node (lf 811083) (lf 7674593210272011567118) (lf 811083) (lf 811083)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 13690847308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 1080983764853276756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 925805) (lf 7674674278363839266836) (lf 925805) (lf 925805))) (node (node (lf 11476885643) (lf 810743599364210734) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 6863008545114027376684) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1022424876948422668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 7674728330355460833316) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 1144026463994478597) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 837768491972378676) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1022408385615937568) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 12684894357) (lf 1144050653720461432) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 9371864826031473524794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101206689) (lf 120958896332860) (lf 15101206689) (lf 15101206689)) (lf 3342661))) (node (node (node (lf 1351813) (lf 12483338298) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 16107044942) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 981902373222563926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 7674674279463350894614) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 819754097153851444) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1144008871808499756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461298454544) (lf 1022424877082640398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 990896383974686776) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 136347495596039) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 1008905279020630068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 846766896543399972) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211553)) (node (node (lf 158331889188880) (lf 102266258800686) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548469) (lf 9372062984415078187066) (lf 1548469) (lf 1548469)) (node (lf 1108016365720846534) (lf 1022435876628267088) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424597))) (node (node (node (lf 335897) (lf 15033475168) (lf 335897) (lf 335897)) (node (lf 11611234467) (lf 136353804124246) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 9371954915616207143002) (lf 14027399365) (lf 14027399365)) (node (lf 16175194289) (lf 990882088712699936) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957261) (lf 1116991672560844852) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 810743597149618222) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 1022425976996937748) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 12416393367) (lf 119855827943514) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 1144013269855141940) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977997) (lf 936839988602601510) (lf 123709890977997) (lf 123709890977997)) (lf 3375405)) (node (node (lf 11476983971) (lf 12080283700) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 9150593979034708475980) (lf 140200551833775) (lf 140200551833775)) (node (lf 8120999977) (lf 7674638245168773726220) (lf 8120999977) (lf 8120999977)) (lf 3318163))) (node (node (node (lf 1646761) (lf 810742499852582956) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 17046683748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 1144046255204073572) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 990896382364074016) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 918836587491065914) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8265123225404600696878) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 124809334931478) (lf 5973401671) (lf 5973401671)) (lf 3416479)) (node (node (lf 14698111115) (lf 131948912345095) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 981884780365381686) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255379022) (lf 1022424879901212728) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3211577)) (node (node (lf 810742502000967812) (lf 12214632502) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1450145) (lf 1080983764853276750) (lf 1450145) (lf 1450145)) (node (lf 1958125) (lf 7674728318260832927758) (lf 1958125) (lf 1958125)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 123158993305676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112163408068740) (lf 1080987063388209236) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693645) (lf 990906277163565076) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217674763) (lf 95666437734446) (lf 42334217674763) (lf 42334217674763)) (node (lf 91277957943850287122169894) (lf 8265060173910305767468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465167) (lf 124809334849548) (lf 5436465167) (lf 5436465167)) (node (lf 7986798647) (lf 990893084231794726) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 123154228576334) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 7896125296833490157620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865737) (lf 1022420480244023328) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 14832607393) (lf 102266124582956) (lf 14832607393) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 102261292908602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 1022431477373730878) (lf 843875) (lf 843875)) (lf 3260743))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 14630469716) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 9371954913417183887446) (lf 5436416071) (lf 5436416071)) (node (lf 7449731119) (lf 990896381692985366) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105863934074886) (lf 98964972617780) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695688749) (lf 981879283478380588) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 1022435872199081998) (lf 132506252353741) (lf 132506252353741)) (node (lf 1693419988264353848) (lf 990906279579484216) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1677910037) (lf 117656804687958) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 8855401024664405458996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454455960) (lf 1022425978070679588) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3359011)) (node (node (lf 1297089471455625232) (lf 117659421818926) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 34638576148527) (lf 112156897607756) (lf 34638576148527) (lf 34638576148527)) (node (lf 7584145509) (lf 5903597691702104670220) (lf 7584145509) (lf 7584145509)) (lf 3211609))) (node (node (node (lf 1253511) (lf 1106020) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 126458467762266) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 9371981937213971415130) (lf 5302231115) (lf 5302231115)) (node (lf 1085498367919390896) (lf 6936768493214165762080) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 837769595174993974) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 8855274920576303972398) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 124809334915092) (lf 14698602707) (lf 14698602707)) (lf 17114734817)) (node (node (lf 14563877013) (lf 1144034161180262490) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 9150666023434607001652) (lf 66524279119897) (lf 66524279119897)) (node (lf 123160135155916) (lf 846773493613166640) (lf 123160135155916) (lf 123160135155916)) (lf 3457327)) (node (node (lf 29140078338083) (lf 12080414772) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819308721) (lf 1117004865827799116) (lf 12819308721) (lf 12819308721)) (node (lf 13282196221107966115880) (lf 7969876222341210996748) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3424613))) (node (node (node (lf 1812045835) (lf 837764092583575559) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 136355548954736) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 1022395190134030348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 990906277968871456) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 981886982274367546) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 9150593962542034059310) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 1022413882771505178) (lf 5839052823) (lf 5839052823)) (lf 3211529)) (node (node (lf 981886983751221386) (lf 139646433263623) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9150418326558640242840) (lf 981884781036519478) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510223393) (lf 1022435875017654328) (lf 6510223393) (lf 6510223393)) (lf 3359035)) (node (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 126450683117646) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 5903633724897170210836) (lf 1941675) (lf 1941675)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p26980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c8a78cc2371e31085e02482168433012410c421b8092086a10fc049043d10de02584368873012c21c4435809610d2219c04b08653b5e0258ed68db71b2436d4ed58d923b520f9c03703e5154636585508a9f1b2c2a7439f8d9a0e7a2aac6cb0aa91536365854c8aa71b2c2a941db8b52076a063c045018d04d60238134826f011c09b413b808e04ea09cc0470271031602280c48183011406040c3808a030a05ac0330169048e01a81228267011c09945bd8b4a16f22ddc5a50b7516e62d285b88b6f16942db41f1806e07c20fcc03703f107d601b81f483ef00dc0fb441b8072106a20fc039083d107601c841c884300e421043978d9a0e5a1ccc6cd07310e6e366839a873b1b341ce4fdb808a3f6a00ec03700393f063158fc09ee71b2c7b94f5980923d62377c6ef00213f9602d81170e3e1bfa202c4370b4e10143434fe38c16098c13086871fc3138427180289fbf182c7ef4f07829600c47834fdf8c12026c7a84fdd836606b404580b49fb703947ed4403880610d27edc09501853f66022804905653f5e31081e304e53f56025850c9caf39ec2d68e56880f115422c8406803b018400e81f486a7011c02483529fa709347e6c3c31f993f46019803707423f3c43b88bb075221f27e7c2d905193f3631e87aa9f9705247984f698c3a3da27e4c61d0da13f1e16c8259050d3ce63b7875b8ffa1d6a772c033007212fc24b4823849a3b923d5c6d11e72208a3bfc7fd0f551bee37d877e9e0f13ac7834fc5849a0efc1c64fbf806a00dc7df4fc3806a00dc17483b106453f060198037059a09541434fbf86f23ef61db831a9f77078c69c4fa79f4e016a7dcc05b1f4e02aa7dbc371078e0d2a7dac6410b711f863fe87e08e2b00f4408871501753ece39d81be8e03201c380805a9f17016c7c581e49f631f7c407881a9f5f055c03c42a7854e086240cc7bd0e4f204439348019032200433647038e06016a7d6c1b91f333e643954f078a5204643df871f90261c7a385c70b1e0e0b2254dc3a515353eae54a83a5153914a622385289f53016c0518fa79f2e1bfa7d2c73903813e8e07b81289f4305640994f9f836e3c9e793870a898f131c03c4773901e1dca401c80f100619b27cec7351f37204438a47c183721f047ccc8070e711ebe3d78f9790261c2a7cac3311e613e4e0b180ed00f121de1d383a510ed3e4607780789f1f1c2c40987289f1b159461b4f8b8e861bfa381c70302321fdc3904745900e1d124c0c97d130201e27c4c0e500f13e1e0b280789f0b0b7416d80789f070b3432182b49f033dcc2a9861109ce139412d825700513dfe17b82f508cd1eee40787ba9efb03c403c47878f161e1a3f2c7fd0fc93cfe1e08f3e9047208c3bf86d90cca0e327bdcef710293de61d781791ecd3dde0bc8ef09eeb0ebc7b34f738c121a042a94f7181c6030a76ec6cd05de0f1c1cf4edb8d9a3b6c1ce8edd05ea0bdc7aa4f6f8e763cb6796805a9db71b34307826104c63b6a3fac7390ef3201c3bc460385de180a3bec7d70ef917d63fa85f49ea71b3434282f505ee3d4c2aa48178d9a15640bc85510a9e183c342839e8def1bdc40b4f6d8952194a7b5c6231e951bee37d8f69902a1b427b3c6cd04be0f241cd4f6584be18427b1c6cd04be0f5432483970cfa1b6a3ecc62d0fb13bce12c83b30fb302cc14447c9904a1f220bec6cd02fa11bc77986cd04c605f41ce46f98df21f62797c05b1e5e0d923f9c5e50d9d14e6083813a8a6b18943f945138a6a01d429c450d8a2619ec2864f618c7a1a6c1e286d89ebf1b3c7a28f5d8d2e18dc36c45b58b3e16d27adcf450da93d662d285a904311fc637d87f10be93d5e2fa8815104a1fc23e8c6f90fa11f2e40c87ca9eab11bc7a9c46d0051119e235846700513d462d385a900513d3e40e87a78ffa1e9a7a6c81710321fe2744c235045e3a227a5c8230df620543674f498c621b627a3c2bf0ca53d1679c88228c07181c30183c7072d3d0e1dc82849e8302cc1454f3f85ca0e3279ec24d05ca0e4a79dc7c91e73209440a475f8ffa1d7a79bc2170c8e086a79ac0ff02453cce35483710d8d3cc61b1805b1e5f1dec796c7f70e053cae1fe8434864b00dc11b81d103e90c6e18d867706493ca638f8f2790261cda792c4df0a9d041606981b68207041408186869e470ba41cb4f2182661ad409a4f1f85ce0d3278ec45309993c6e33e86850a153c660e881f29e2f012412a825704313c5611c8237050939e622184491cf13c4e228845309193c4636682590c213c3e024823b00f13c3611883609c1706240c78e0a9e1709543168f0988d21842783c8130ec53c160c0818506453c0e0ca819b06451d0e40987429dfb012477e4f01846e01240e8821a9dff0a9c10e4efd8436005c03c421d809208e410e40018016000c000805b084e1bf43ccc8110f313bee25d80789df3137c365855508da10d277bc8250efd133e172869b07263b9c36c44c9899201c42674ef5894e117c23f4ef38d0a155276cced90aa93bc63668259075a0e6a771c59d0c423b8a777c2e906453bb635a86869dd70de418f4ee98c4a0ea43684ee7904e1e0640c87809dcb0b8c1c64ee383c616ba770c6cd075e0e5a3f9c63d048a1b642fa882710321fca76fc82510453b762a9868507393b6e2a98ed989ca139c0144ed7880610e276ac6af0db5) (q (ReplayFast.packedGroup 6 0x3d4e2aa846f1ea543c626f850aa1df1c047d250ed876a0c72875c0d50586028c7cb8762a1d31b642f6838c89d31db43e98803061613a435f50e78d6216da872c6bd09d9438e3f087cea1c31ea43f150df85ce1a1a86ec2490719436e0e88216a1b33b7c36c50d785da047c18f50d5874a1b42869c17921a3137c80d410b8216042434350cf84ba0844866c6470561432e86086f4a13f056484f50c989d603dc08d44978bee1814248448f892e17f424750c785ea09841ce50c5822e0d843be8722a16310f41fd811921621052861c0d30056051c08e87210e1e3cb400180a4a1831c9c09350bf8056035c37a50bd862a048a85dc78f0e5d1d5632286da858b1bfc3aa82c4a17310543c48712a16f03c426950b5a1620462859c5f70c0a124a858c7890e4942be2df8c4aa15b01dc03784d08e2b021438a50ab88861c021bac6b30c8e08542dc435186ea0fe21a4c3510cfa0d22854c14b01ee13f4095507d81be41f2853c0f7023142960ea81f4a147161429b50a1822e0024051509f8a0e04d284ec5910a7d426e17d812286870d0c34347118e921c4284cc0f90231425e38f8118a12b03dc08c871d0e4e1fea849c1e9212308143838740a11b1d2439150698662072c102472b80fa1caa398c11720d204a2395c0bb211a1c5a0b7c0fb02de04a43958730a11f0ff420e508d9f2e0292845c08901be030a844c6830cf20d3a843c6610cd23b9e36c8ee70719421611e81f4a1070c7c1919081847e07ca83fc6a90695329e06d80d1194d41f604480b4a0f715743d84ec589be143a738cec50afe39c283cc5e10db141de07d8126a0eb033c0668e62a0e7036c0688de49c2300b4018802f1c213ffe7ff86d29fc33f842875071839607927c6c27d03e5311e20e848c9877311c7c68c3aa0c70bbc831506f89ae13ba836c155027141ae08b90698e3e1ca2822c2e12089419e17783c70731419630f8b30a0c70f4c12f839ea0c31184240505f9e5a1f0c29247af81ae12e43d780a6a0bb041c09a505b85de0f1c1cb5059874a208a80ec3ad2039415e3488802a0ab0bc410c505383a21faa828c1e306112b1630e86251589413e32483d50db52cc620985ae96472c8c2538b308ecb1d943bc8364a09b1ac4343504b811200a2815c6492055412631286cea0830f24820504782a604ca822c59f0d3e200a821c2e90731203e31f880ea083097c807503f8fa61afa81ec0b30c5a09541658288a077178c36750398e0a20527b7cf6f036d40de03b80730a7d3bae3448eeaa06b183c144503382b204e2818c2e9063d3fe61d98ff8a05f0f9436d502d82aa04ca815c3d10db540a638f86fca04f01b429f502582f23b6a811c4690f6140860bc901aa03f135c276501d84b20e5a80dc4690ab6154a80cc6f70d9d405e30e86cea02b024c063501384b2403a808c1ed05093be62348ef8a01f0eac791500d87923fca3d8c62d0166124a3c5c78b0f61402e3dc881ea0130ff4219438f8da23dec1c750078c8a1aac2db5005820e3c82801c4150f12016a800c09101813ffe37b880a9ffb041c0ab81329ff7059429f4ff984b20e727fbc3b107393fd63aa86fe9fe7097c1cb4ff18122031a7f7c0d91fdb1bfc3aa82c69fd73cec3684fe98c4a1b427e7c6f10e2d3f1e09587270de93ee60488f709f6f024406142d185a20b3c03c4fa389da3e063dc87e29e83188c3674f3d81ca031277cc5570a993b6611e81f885af0b5c16a80789c17041c09948258dfe1d54164481389be1532408c0e30189203e12285f4901b1bbc37a480780563ee2402c6cb1f011ffe3658ed88ffb012c77c44cf8782133a3fdc03f1f451fde3158fce8fdf18ac7e342a780920a9a3f6c2ef1f6d1fae3168f408fbf0efc79e47db8306382a08bc02d022d079e01781e683d300bc0f441e5805e079220bc031082d10560188414883300c420c40a78056029a054c02b0151028e01580a2814b00ac05240ab805602aa095c03f025504a601f8128825b00fc0964127807e049a08dc02d023502e601e80b8817b00f405e40bb807a02ea05fc03d017d080e0208202840b0104102420180820802104c04104110476016811c840f01041034119805a0462214c043085110ae021842a884f010c213442d808610b2382c8250e09073e41281ce80231fdc00847938fee1e4a3a3c7f70e8d1c3e3fb870e8f671fdc3f547678fee1d9a38dc7f70e351e7e3fb87b28f3b1fdc3cf46f3900e1bca3c8c8070f211d3e403874e8e57201c395478b900e1e723b8c78b0ee11d763c5875c8f731f6c3dc47a98fb61ea22fac7fd0be91f5e3fe87fa8fa7203c406476d901e1db23dbc80f0f6d1e5e40787de8f131e243cb47c78f121fba3dac7890f8d1e8e3c487b48f1f1e243d147698fae1fb23aac7d70ed11d463eb87508e931f5c3a446f190261bc23a5c8130f1d1bbe40886ee8e7f20443e9470790221d2a336c8050cd91c163ff866c84a71d5412941cf8e7e073a02dc70700b51bfe382805a8dfb1bfc02d46f58dfa016a008c6f500211bce37980108de31bc40084fe78826187c240809d051607742d7c59d0b5d100e0258402880f169c2034fa1808e3e827b8c0451ee13ed62d28fb49de718b47794ee58c523b927c1c2551f053c860238f209e6f012479b4f35806a3cd2795c04b1e5514e602385389e4b1b2c7924f238d9a) (ReplayFast.packedGroup 6 0x421e2f49086a1ff18c487f4f91808e3e42876c36721d9469e0a491a6a35703448d551a581aa4692388c1450e21029e06880a6a2ef088c8bb5181828e0462395c0cb0e5543260a290c8839f168c0e7450982b214228a3c1532369400e22c9002a0e3088c83850bd8bf2460283ac15d21793e3611e8f8ca0e7034483a503d81ba41ca562c61715891fee1dc903c8fdb04fc3fd42a784720a9a3b0c6a90fd90b1e06782c7228e1d8286dc23721b5423e228908ea43b116489547558d561d52201c45308053cae2288f2a9e3300dc78c521b9e9643fa901c2ed24053dfe2338f7f02e20e72402c167100948663c388210da5485e234855b0aa148562f085e71dcd3e1e1208f86a42708f40f845098a1204da908c44b01ba1bd22dec6b10b79483e01f81450e0102f60e581e68017002c05e4213809200a41098132a41b03947db520b846a054438052098c56197a903c0e320011d9e3b3873a81331a9c28a40978132025c308520588e2471a901c2eb00510ff61fe9124a403039426551ff8c5218428fec62308c211e27c8c1551f213c467fc8f1123f705d40b88f50a3f3117c23c51f78a3a1afc33184ec9e9b3d3432950ed85ce43b28fac45308690ade52c8a3b0ada2992157c2b70c0e0aba317c59f0c5e1fc28f9c2ef078e40727f9c2ef1fe547c60708fb6a3df0d9c78f51ed87ee197a8f5c61721a947a612684cea3cf19042db51e5888a0fec24c91b6a14f04fc85351e39e5a1f0c29351e181b643ba8efcf97238147762e08364a25344a42ef51db80fa032c05251bf893246fa8ecc031088a3cb2793cf270149475e22a8078a35702148d551d58056036c8d9c1412365474e02190eea3a31e3c02d51cf88e20292360c6c30d82042a8e6c07f23850a360b1853e85070a0c2ff828c881b01f402a8f970e3e02942068118a39704ac84bd0bb0855149629290970f7d0d1e1a38116a393038406151c787fa114420d51c5890e132a8e1c0d708ee02928e0c07f014946fe21f84269f5b05047d68128a37b042c09a51bb836e1fd41b143478e3e1cdc0db434186820d1c34351b98e6e07028dbc4ff084d46d607f813490e321c44368078a157010c855401b8026006c03c50a19f2e42828d9c03f1edd46c61ff841aa007122c20d431780860fec801430f82460c3c18b8686a35f121c210408f828e4262046c08d011e1842884c237221146b639c81b6a357126c05d4703805a1c0a053c07d08ee029a8d4c15920b91c4627e8128815302a43889070a34f03e41828116a34b09b40534bc5844e2f128d1c6ff0efa0d828d0c7510409467e0a080fb1f5a049a8cec1071f41466e11181cb03d1425609f9094a3330364877519789a2132c8cac6290929464e0dc8f29023140262289008a323021405c4f159e2a0a9c1a6821aa31f326c2c08c9c9b47368c2c08d9ea31b02447a8518b9a22160468751818c1646028c4c36d2235461e023804921113e5664a8d731aa233b411a802b01a605347ca5185a2ca34d46b883071999460e0668cbca3030a2c8b48288a2ff1944693517d998a052c6944c238b8a308a8bdc47701ae02aa8bcc13f01ee049a5e2c32b06c12d562d28b55178a104c5f48be58b7e2f925aac5cf0b822f8c2098c2a96a716945a88b550b8a2d4a8bbc30720e145d60a7814719b945ce305916f0d021a0c2d285a90ce6012478a821b064a3d4418f833f021d45c619f821a81bf037c8a9516f806e00cc145516d81a645ae03f80a2a2d316a484250af82be14fa627c0dd019e32f2622c5a5189e42bc6224b5f8b4a1af45af5167860e2ce28b2d16519a20c04663516586060c1469c51639a9e0c0c66451619b2216046ca515f845e08a4698515d889a11246d44f8b83963e2a08ec11d0df9456e06980db1935428638f90a0823b1c7c08e51598916107a8abc31522354556020803d1955454e04480c0a24f19448935151846608a46a4514fa29a34a42bd8d26a29b15fc2be8db6a29733742c08cda9897059422a853e989303e47834c2d9b7219446b64c278b4a310462585cf18912f162d28c311783309c2df8c2c977f2f145e085c1177d206609488190a452d7e5ad8b550b7e2d7a8a4c5c116b1451e7cd80b8a28b034c03f80a31e4f3c9c0dc511b8b52446a8a1cd810d7a36f28a0d14118c6173c63451418b821714632513f9dee1daa89ecd0119f60c14661513b8b5a348a89cc141025144de021803f19e144d606c88249827169460985c1182144ce33c86810b4a169c21a8510a26334b4897cdb90b0236f2896cd2309d634a2895c5a7083944a63b486fea24f0a5c1625125890a115c20d51238662338288ac0352229259e2d28c29186616fc61749658b4a25844b285bf12cd3fd67fa82c2a2430c94158511f81d6132a88ec5731461446e11f81f4a23320a47ae51179a3634541828cc4a22b04040458f50a22705dc0b98028a22318c434786d885f3076417c510f82b2141c22a853a837f06fc39b910d8e3e045a885c23b04350d0e790834302653cd60a98f34a21307440f8510785de1acc1a642f585ea09841cb51058c5a0a2a881c65d07f13b6e0bc855b1db544064dd856b13853d4e3428f528fff183c13082630ffd43fe34d86d8a1fb11a42a650fb847e07e287cc02503e943de354834ca1eb055409a50f39e761522350c2e10d421c120abc1570271))) (q (q (ReplayFast.packedGroup 6 0x1b845b28c550d2a136463286170d9e206c40190570b3a1d546314c6589b2319440d90570eaa31a2632d01718c94c6e28d8da096fb09241d392f31ef60e325b2c2e514150e2e9778b7d16ca0e2c5c3857116dd0e2e26c92ef0dc22e1430b86cf103620543aa8b8320ae4bbc5b786690f92118c319925d07161fc2313c45f0c4d4c6626b851b1b42200a98bd19d0a294c562f68392a62720044018827103641e2194c7d3253e0ca4920531185c60c3289fc2e30492078c1c8913f06193b9e171868f078618f41268ee6a53b187c94e530f85ce0d9c1a5530d8c7e117c3f8530b87723e0a942c46325094c2617783af20193e667cc812ca60f181c14450fd8ab643f2982c20f06954bfe342926908da15525fac63b17e94bf640d87b709dd41e683c86ce8a4314841af86bea45f48b4917854ca5df4bfc97d92ef25fa282a981c17708de1552980ca690b82299a97ec68f14ce405c40a8edf0b8229a41ba92fca5c718ac1444f8385b218ac7c1825525c518de31b85b49f9b0e9c12486251f994bbe9778a6ea5ff4bbc95f52fd93860f0c9624ff39fe60bd410c52fb82f24be61d790669897143c6258514a5ef0b8c12683908417095432482cb056a0ac4845820b041e07d414152f58ab648aa979c3a71fd1208e1d28822a5e30b8c81c90d4a19b095416590cca5df0f3c974c6e125d1315662a85cf18a54bb656286cea5d719cc78c831ca5d31d548a04b2b96562c82464c8c91ea54b9e0bc8ff8a4d30bc493452e5a1160aca971d08b05114b8621084570cbd4b7e30f92cc96572d342548b2aa5bb1ab434352db92da25a401452d98a9a064c2aa52d789be155296ac60f0aa54b4e01b803506454b4632492cf8d5a1b6a966c35508261e5c3db8b3103ba1af418d811109e54b2e31e84c6a593059c92452c788262d2a962c63d0db14b0e3598fb4a58308dc10c511da23a293a573c63d15cd43663188617098d421e86c88148f0f1e0c843466d8be219b44018787210f20a487445f18be2421a573c63b15cd208e90c8822a57f29bc52d857114613d963218f64973b2e9c5d6857117394af622c853ea577143c28684e108694ae605981aea56f25a44a692b58ae2247a04bc09702fd4ace274881a859b0eec16641b1902a1f2440d87b7103a1e9c26c92490826059c0d89060859b0b3412a87d8a5630eec17482591e221fac0f68f7ea55f027414147f38d9e405c3118bd28f9713643e586f70fe61522093c0f7027e049a956d23d0b6d0dae173812106d60c7a955c6450b6d498626b9260a553206c3db84eca54f05e412f8ff6a0f711a483d44e38262138c08750e588264392952c1fb1f69415e2cf905690431edc2ce841310061ae427647718da61dc44104fe38d6a3f8a176c2ed2547182434342ed85d60bb2950d2030d0d4a7e26b869ca53b0774598529b8a5a1a9c76241db85e2076c10781d30c0a48da7aac2111ea94a66354868906da1b1a94bc5ad082d4a56019803503554a4e22690ee9fef0ba47fb5291882647e2947cac90b7e2b3a946c16724b94a2e35285b6a4e3104c93852898cee19f4363528788be17d2942c63f0be94a0e3078286a50349f440d86d2a4bb136492e527d8d2a49f293fc62308c211fa93ec2e109d141ae2ac81791e493e767ce81b89e4f01fc0698f26824f41ac093527b81f206fe0a381bea4f300b401884f0a4ef15dc39f87aca4eb12ec916841c8d3b167c34e5273895247e27c0cf810b5d49c62789061022202740d4526f88de11b4901802903da0c72870d0e120c149b678c831aa4d7137c343526985e600a2933c215069506c6278809d022206c2932c42309451a7634e8802a167157405981c3216548a61759228a4c7191435585b8a4c3146c27741238202048a92fd08b1e6a06aa0e1c3bb03860484927525d88c61522859c62d0c0e42cc882916f03de1302914c2572451496e2fe860f0515496601b803305050f5e32483d71da9495e23986529e1318a478452558d623ed2929c0e90169189e31385f4a4a307b4145524f8aba02cc0d94f6d8c663db2926c25f0735492e3ff8f53073915462a785510d0a183c1ce50e38826438c924c4d908c215223eec7050fb9438e87185aea48f17dc302848c87ff0ffc20f524588b210727eec1b301d23f727f9c3d31fe5490e2ac8f24a4831a4c28d86bea2531134894523f82be048a91ec04b086200a2157cfb7055d04d60ac8134a19b0854866523b8b8a31d275dcec11c3613ac75d523989b2152291bc2b11ee20ae278dcf1b1f421452233c48f092600e423352358ffe3d4c1cf4775849a0b940ff8337053e1d7c3ba501184ae40427aac6470b71076e12e820f03b50bb634282ed1eaa1552919c559246348b4889854f0aa2139c917c46f005148b6272846d0a9948ae23480b30c5a1252914c1ed03b53bee1748ff88983130477d52278c5609641425225848a3f5a911c64304aa0b3431582b1064a0a12812c5592049488626f8ef8a10b18b4882908505113d6e1d48245057e3ba47eb875d8eba2082263cf5b0db1131626284c6a43f43547bd9058a1bb0b8c1d190dc9847173c611521b8c2e486a905c45b235d10360a3840c8a4b052c2924317887a0c5a054c22301510c3e0ae830ea2e717e48b95193828e464a862c14921893f8e3668fe2880b012c20251b5889e482a7d6c0fb1f59) (ReplayFast.packedGroup 6 0x7b636b87cb0dd61fcc0f684cf14c117c60b388c883db1b5c3f987cb0dd607b42f844cf8782139a0f6c7cb0dae1fcc26781ec8ccb0fcc14241ed87821f2c27382e507821bac34a81ed09ae17820f6c2e507822df434a8943128a2aec919922903da095c0fd87eb179a188c7a08c4310364b3433245f1878217c427389e2899f1bac2ac8f25099e18c431d8a36899f059c1e086950db2133c41385e72031232631e91e88fe71fcc50a88c7941215c4501446b815e11ac24947f38f9615443f948a78d62143a2a8c1790ab21542452c153026d1fce3f987ca8fff104487747f38dd628442e78a0c8f974bbc0d889f48f0f4854263469d89b21782334c8150bda3bdc79f4545849a0e3229ac5a50d390b3632390e684b73d1480b41b1859a096c1e58a6f03620b3412d83c90d2a0ef45c084d90bc214d416f8ff88a6b13643e585e10a8a269c3348535138506c60d887f304b60b341e58a6f059a096c1e483cb0d2a0ef42738a9e83630b3412d83c907961a540d887ff18ce1a543c391008fff2de419b8c5715ee2af457386251e950cde0bc92168363096c1f283e3059a0ebc1e483cb0d2a0ef457c87f303621a5412d83bd0ffe2f647a088c716ca206c1ac84d70ee6170461f8337160231aa3ffc1790d2a1ffc1ce8787114e22947a948c782f22b8c17488c711912be612d83e507c60b341d783c907961a541de82df05c21fcc57181b18362315a571c17925ce0e742ff860725c21ffc5ec8b4f1582187480b8413103a206c3f092cd20ca3a941358eae8fff05e434a87ff0f0f1e1c57347ff914e22943ff47f3859a0ebc52d885710b63b6a1c6c6fb07190b3616684d914160b9434a8b9c859b0b3452d45e1a626178c2f490870d9d06c62af87f3102a3b7c57386d915ee2b8c57c85e103612a7e6378afd153e2f52166cb6f059a0ee45c14a9f9e823d1457342cd8dc22e0c16c862b059a096c97783d904aa0a140ee8a0b05ca2e9c54f8b4f10360d641d28bbb8eda0c225d3c9dd0be30e942f84b8384b60ef45058b83134d0ca62ad92b8859b1a5412d83bd25de282c1728b7d134e0b3450f8f41102a3b7c1948a4f09ae2e765b28a6686530ef45ce83290db12e765c386e105b218ac5d683d917b22a7c12a881d050a319c3f0929c970f156c5c242cd859a1b841ec4b8588d2204a5c1c2e516f9096e97789f525d2096a5bcc2d91de5096e12d8a6e96cb167481c901695f73d0479d924884b72d942a092b716f21a5412d83af05ea13642a0856f17060b7c33e82f717020e6c303826315f616742cf8c3b255a318a57dd31310060f1440d8afa97070ebc1cc8b8182ce1f2a5bcc25b075e403416f8b650a822e045b7825b075e403434182f504be0b4c3218fd916f12e0626c87f31036299c4108a1e96f3097c3668629256e3dfc7b247cb8f96270c4138ae682f70bdc0bd839896df29ac2e78a6696cb296c12d8a31875e05e41cc868514612c0635892a495f7405c57c4ae7878a4b12518c3af02f20e6c30785548f0f209c37b87f28d3b137c82645f186b20f04172868f0f0e17c493e46658ee60cda194c63b1461096e12d8329141506f61db831e837706ec02881bc86534bbc4fa869d0cca1b845278ae710360ca43aa8a6895cf29ac55cc6170d9d1a7633292ef0d3a2de45c3857316dd1a7633283c1187e0f041df8b010d3a2a7e9798f4115821fec5ec469d89ae0f04172869510362e744014665a5de199496892cf0dc2191434e8b850b8a2e0a34ec3bf15fa171457d4665a5de27d41e08a6e8b774064405425b84b6282a273c63124350e2e067882484b71adc1c592e90dda2e0434a866516fa096c27385130d3a16ec7a0881b102a3b7c98c8c3f17ea1b622ddc6b70a264bbc54f85bb0ab62f1c26b851b1b424c4a2ddc6b70a264bbc76585bb0a362f1a34ec6b70a262ae498d8ba689cf1adc97486ed0cca2e0412d86410b4a2df434a92ef09ce0ee4315869d1e82207440a87e10f4e3b7c5b286d90bd618ec57382551fce2fe25b2cb810d2a4ba435b86ed0cca2df412d85a50c82139c977869d0c463d0440a930b16ca2e762ce8c6696cb2ff45808aa5849a4c3234eca9f0d3a156c3f988151dbe1b6431d8bba8d3b0ee434e4a9f97b2156c54f44e79582139c7a088151dbe1b6431d8aa489cf137c2734a9f97b216ee3fd85ba8d3b3e0c50f85bb87721904059922b0fee423c86d85ba89cf1b2c5608a9f154a406c784863b02ce090c267425b8d2a139c5b2825b18d62e7461e425b89ce096c2ad869d0c463d047af881b253e30fa12dc69516fa139c5b28ba70d6e144c765825b0a36188c7af8c3e974f2b0455c8b9d89ae4c4a273c4e714d11a765ec8f5f0c3a2f4a273cb9d0c463d7c537425b84b62f645e38f5d09ae1a7212dc2d907721f6487e825b04ae135427384e520ae446496d469d8d3a20a25cec4df21fa287a5c0d2ef13e9199697782e50cca2e745c38b810d9e205476f86d90c762dba5c0c61d17012e7697782e50dc22e142e2875517052d9635b85130b3e368428d8c3c87171adc1c58b650dda2e745d3869509b22f3c2ce85e30bd21b3c40a8edf0db2319a5e7d3131006206c80b8c66974f2e7434a8ba718ae2df455e862b07723154367881d102a1f843d38edf0db217ac31e8af70ff609545e78fe718a5315630e8c52973b0b945ce4b658716)) (q (ReplayFast.packedGroup 6 0xedc1fc4bb986ce0aec58f4ba7971a04945d94aef8c6618d45774b6f984a30c42e08c2a967f308c5e04b1f876e07241fc4af784d21202578c55720f649d497a4ae388aa10da555c6a70d8d201616c92e28f7708d48774773846a05347b7473389b213ba333c2231f1502e603e80b8821704e409986a7021505b622c8039008a038c7c3411b829603e408d401180221ccc0b646379dd20ea40f185ef9776206a2f1cfa722d9178634192ea8a6b112494b45018d963c22258c6cb0a6911761e690cc885f1a5c31b435b8082432a19cc2cb15c506c622d84ca812f07242ae83b9016618b492781af0202025a0b7c3bf139901d61f1831c80db01d4036412583620ce426b812502de27620d8c3390cce0d641d2928082df05bc37181b10dc210bc1ad855b076e0ce426b81250d2a11747a0862310361784528445d979a173c5e4442f82de1b8437181b106b6147435b81250a260ce426a832721fa153c29c84c91c8a3b4c2bf8e8107ce0fd4765832d1d810d6e19c84d709b2049461c85cf186d0ce634a842f0962178c367881b0f760b945b287b724f213bc27685ef06721f4c35f835d0892044440f86f9103a1f5c2f485a10b3e2bc40b786e30dc206c42b3845d0a02105c4f184af0b06194c06c835a8a031e343c487990e4a10a408b80f70a0111761aa859f064e0edc18d845d14e117be34a85e30d9e206c3e986bf06ba112408888150f9216842f78af102de049435b86e30dc206c42898dbb0ee62cfc4028471095e13246da4805882e2c7c3c4855b0e4a2cec08b816924711dce1aa83b70636167c193845d188112c634a82e502de1b8457b445d8c8a1aac2dc902b21b510be0b7851d15e505be0f6812502de07b434a82e516ca29da19cc043007e14020b7c4d714b104965b786e116de05bc356902b09be1b2c34a86b705ca0c9c5d384b10b4a19143aa83dd07c60ef422e86170d9e206c3b985b9255607ec86d842f06720494287853f00e6057c10b831b03b21a2c343445d96de1ab481589c914e60934172816f16de12c43aa83bd16fa0f941ee83270c8a1ab4815859d0c3a405c40a8ef70fbe059c2dc92d721b617f422e860f050a1fc431f8aaa89632e9c0d8851d15e22dbc0b786951772185c2e786cf10361f4c35f85db0bb217141ae86ad2056137c98190fd09620efc4e344b18c2e1b3c40a8ef710361dcc3db82e5100a2c0c12686350fbe059c96b80c7099211743f886670b42168c27784ed24f203e408b871d0e421bbc3c98f2d010a105c2588cba97732e9c5dc81b0977b0efc4e44bb98a3a2bc44f1816f09be43f41db8a730d2a187480b85c1103617845f14ba78dc62dba5c3c41317052dbe5b786eb036214740f68b8715e2279a5c3c1b103da1a541db8b871e82188c40d85e114ed2e1e0f68a29170e05ba5cec071204d2e0e25391f896df07b458e8b298b9e29da592c5c514f901b603684cc963b07b45404abb877e2b620b7cabb0dc22aec58e86ad09ea1a541728b250362147459486170b9e1b3c40e881b102a1d7c3b987d31dee1afc2e2835d16de316432285b903f627041df824d0c6a1f7c1518339010a05ba5b7c6ad20552ca655d8b1d14c12c963718aba963b1b8426c86ad0d2a0b9437181b10a3a2bc457b85e30bde16842d186cf103620543db87730fa61f242b1927909de1afc91c902b06ba05ac0b489bb022e0efc38e88050ddd2bde5b2880310361b3c30b8a7295e71b8c3e54af18d2a0d641d28fff0d7d2b9e5f08ac90ff62c2255dc1ed15762992572c2e51f892af677b839095770b9434a81ed14ee13645b2473181ee1cc255ac6191ed92a7e2868453257523262568f46901312b432945f18c76189a1c9c6cb0b4a191c78541ed87262e0c0f6856b1341139640588090dee3b7c83c439383da2af434a8393119218742728f41103615ac51585e18fa62dba272c69503da23242b284e5202e20542b58edf142e0f042ad87fb0be11396464861d03da0f0434a82e509ca2a7c36785e1102a135476f8ef70a9e1b640b39314953f159454f44e589ca1fec30e8ab51e962b9a55ac5650ad62b9254fc56b177123260f687878ad628ca1c9cabb074a07b455e83c10d2a0b9446485650f0e178480b84d5103a20542b587e10f4e3b7c77b86d90bda17ac59483930ab6059c2aa85fd0c1e2c947f38b1c8f0f0f042b282e5153e3d042f0881509aa15ac76f8ef70db217b4594878707252a7e4ef84e50ad62c724efc5650ad62ca2464cabb074a277a272c469204648ac2a6845709ca107240cc14510312016020803f067107b61e084e703d917c636c8ae70c762b92194c623250d07b60f68329148215043758a9e865307b41e0869505ca1a720f6cb83157a0e040f68b9d06522bdc60a892d12562acc5de82d90c561fec234855b0fb22bc4303880511910ca655e838103da07243758c17156a2f0c3fd83290be22bca5cecabd070207b41e08695173a3dac36c863b17dd2e7655e838103da1bac5234b83874e2aea5c0c09d1de91e0e5dd878296df147496686be86b70d741ad8f6e8a8f199c2a38b018492186c2fa4afd8b9e290a57cc4af16392bde0d88c1e95c709541424abd87422aee34a8668823740a408d4a9f982e15c45f8478782ce153a334c2e50782485436886690f0d2516037806d06fd250e080923e8fe71ac4320842f0b6d) (ReplayFast.packedGroup 6 0x19d456289ef21fa286a4f7cac5155a0a7c3478f41102a3b7c36c863b0c7a26ec1c589ee958b096c107829f012e19d42b485730f963be45108a16955b0a7c04b85c1041e0a7c04b8a350ad61f2c2e786eb14f129ce5b681ed1735288628d8a2093df27c40f68aac84b7096c04b829f041e15942b885cf0f9625ce3758a3684b70a7c04b825b12e627041c585c114bd25ce4b9825b06ce19bc42889ef14120eac82d8603078e419c1318261220e4c3c0838bc1255a451a4f7c0970c7a0a7c34789ee92e7096c04b89730c3a282452f83c31ebd096e4f9809714e6270412d8f6094e74104504829f03da27ca510c4131e82402c80f4353878a139a107c20f0ad628aa107c29f0d1e025c1078353137a18f44f7c3c31263096c36c435392620d4c97d8a0486a70d4c498cae7147d0d4e520829f0cea27bc0f68a72841f083c1c5829f012e1704522420f841e0a7c1a981ed15890d4e1079041174615c45cc420f841e0d4c8208a0486a70a7c0f689ee841f19dc3378367079a0e2c1a58353041e28844989233183929ce5398a0495cf15c45154ac596ee15c45b54ac384ee03541394abf8a3a1f2a556ca07208226fa539c55914e52a863758a1094e705e496a8ff6948719d4337850a94430a7c2e080968feb1bac4fd4689829a07043fa8360897726ec8208a02853f0a7c25d8689138b15ac51c495785b20ed490487f7094a0274241482b8a3241ba25dc82b097525561d38668853f1a2414f8a6c92a71e9c22f8af70be125462f98af6853f1bac14f482b8dc20a7a3c3c24d25091be680b881b0f6e20743d384d9082647f42bd84ec8ce3136420984f08c73104c8709064853f1a24524829f0c7116d62df8a7a853f16d414f856b0d1219d4338854d0df2156463646f98cea025c30990fd0d12289a338c68908d2289c04b86890c2629fa31cc6390d12298a309c6150c2518e614f85710b690a7e14f85b58d1228e214fc5b50d120a7c53185cd8cea43f214fc68914fe12ec2e689cb07a21b8c14f45cd8d12292404b861d06ba405c122824d102a26bc50987c9251a3bea2dac689149212ec04b86890b6a173430e86e317ae2fec309c4131e823d3c93945cd8b6a025c30e86890d9e20743f087a70fae289c04b8689082612bc8328b87090611e40ee809d0bd6194c15d826d155a0ed414145b5812e18742da881d0f4e1a2425d86e318da1a245f48097170e30222dad017012d12ee3448a8286bb1674942881d202d0d1e0a38346853f025c80b881d0c3a1674344866f08c618cc2b185f5048640ac8078aff049a2eaa0fdc4d924e1025e04b868914e906d634d8668812f290c0fd80970f0e1f2a04bc1fb0d1e025c40a8edf036a18f47b086d907860d7452e8a0d25f627da0dac5b51389025e7a081b50cde025c14f83bb09750a7e14f8a0d25e626a225dca2120f64bd425d908f083a007c85985b6812f0a7c0fd85cd0776025a2e6c5cd17524bcc55f4097853e07ec7a0835d12ae2f4485986730ce2025a14fc1fb1e8219dc1d8829f25ce0d744a9895717a20a8e31682a2853f07ec7a085cd20920a7c55f45cd8ae2412455345b5a08206d45b8838b86ce0f341c541fb94ee16d40da81fb0ea916d653b81b50b070f2c3aa438b8cee19bc933435d8ae228ca151d0b325610a7e33b86750b6906d60da8ae70cea0a7c151835d18ea2ebc347863d07861b6441386f71e8243f45ed435d95ce06d414f82a314ee18e4348835d0db20f0c506435d904e1bdc7a0867521fa2882151c6f914b90a7e57386f90b061a3c31e861318b225444aa897316fe0f147b081ff105620a4413875f0fa61bdc2e28c5b0b9a172c37587cb0a3a1b3c82486bf0bce0d74151838b053d25ce1d5866f06ce0f1c833930f1fe62f0411c818107f1184e1d581b50d1225cc376861312e225bc812497394e21bac3e5851d0c964bec57385830c7a1a3c4b983bd0db213947af882b10521afc2f386250ebe1edc2e685cb13ee07fc1ae82a3053e00f40678825005a00c42794973a02627dc1e28ba71ebd1be60da8a770aca1f2c3758a710c27171453945b5a5ce40845504583836a29da16ac779235906d60da8af283f70f3c5b841b595862f0c28e8ae7051e19bc5e386910c7206d44b983cf261e1b840fd82d5103a207c3f286f90b6a160c24c8c0085ab3d0436786d325da2f7430983a101660b54808828303de08624b9c381176106d65e18ac307022ec40da8ae7178604945618bc70c721a44126851d051e0bec33783cf261e0d9c37081fb12ee25cc56286cf103a206c3af87e50fa616d435f84430b9a05341b0877b1e5a033406c82a0958b188c5628bdd076a0fe416ac2d504323c5c8294bc78dc231c2561cae71786049428e86170c6a17143678b89103a207c1e783670fae1be45e381b515862f243294ac385760afc1fc83b515852f1e5e48582978728343378bbb8796403c30386da974f18944d44ae794e22b9c3e585c50dd629ca5b8ca0d024a27da573c9c51786147453885c516e21e1c63b83cd06ce0b4c573881f0df22eec5d34ae79e8241245734ba78c86160c252865f0c522f842538c0496e32dc48208ba696e315ac8208b9f03da2dc25e1c66f17862f1c5814bc9895a2ffa5e3c3d7209e2e240928a0e97631b845d8812517152f0e37085c5160a19bc8154bc1875647cc9364bbb836a)))) (q (q (ReplayFast.packedGroup 6 0x19cc5f7c18d17d319d42af4733950218242fc85a5015e12542ad901710361edc5e985bf12ce145c3998c5e97ab48745ea4be1860a35125eccb570b7e2d725ebc3b503e52f563398f3297a72a043398f3317812f466d78da708ee32625e7c2e3074a0c225e6cccb09d635925e4c19d09192f062d28bc0978f444c7b94bc38b4a4a3a5e0cbc10b9e16fc63d4bc18b4a48ec63c4bbb8cf21a0c15582a906952ec607f8fde84f716a413d8baf847a07ca5d5d17f1a312ea66a385ad1b592e9e30485f90b4e2e9622b8ba38926107a2f1cd23192e342c06981470bc52e6e1448b99a1ae02b47a84b879a7e16b46d34b7f820e46325bbc303060a3a425b8cb9d16db116c2684af595ea29b25b5cb6316ae17045ae4aff81a62bde0a381b695eb1f2c6104af388b6131429f4ac588b63e22556c7cb14d924ae3e5892a95432afc35f4a43a4d23bb2510c05f00c614da4c9c6ad09be27ba40bc05f00c614ea407ca11102e264c835880e93df011c0258514901f203c53589eb8ad628da4c9c8171422203c52a8573146d203e4c9898f101d266e33e8f1a92af4b1457649539f9e02ea4a8c6b505e21a1a40bca110796284440b81790fe9205e51b8951102e29aa4a8c56714a924c607f9046924b012c8eb482193fa0f144e5481394c61594541480f82f20ebc92547f5a5ae1814967400b80b61c043c78719001610a23eac3ed1ec51e7e22984368f07025c365860908de4a8233ac6cb25461552176c0970d96137c35682ed25ad19b626b86990cd9199e15f8ab48c8302bc24a45e58b3a18747ab8fc889071bec1c8447b8906179423d46279e823ec483245ed878243fa2f5c6170da1175e34d90e88b9b185c90f458385c641641d2878280eb025c03a457583c634ea2abc08b005113ce30e8f5e853f1b2c9354253812e00dc01a8320839b3dec1c8409f879e47ba04bc29f012e073412985cf024a027c3378bbb0dc22842129c097053e094c04f86e10b9e27ea1c5ca07024a27c21aeca09024a27ca134c0410ccd094e04b829f013e094c2e086e10b9e1d5453c4253879e027a0e6c253039a291a129c29f0b9e025a0e6c6e1013d05ee0bd848c837f18a425f84690aae12320bdc1a7092103f640d8f40813f0a7c04b85cf02f6027c17d825317d630cc07e8c610c3a3d0440e87a718162e1c0df87ca813f05ec17d8097053e027c129838b039a292c07ec61d0bae17542ce84d908263d0457d881d10361f843d387b720ca20848fe90610ce213b493c80fd01ae01fc0a5835d022e1c8438789250146127413486268717175c2e085d505f62f9c4c58987185e0d7620984d90c3a3d0457d881d10361e9c3db882123fa418433884ed01fa035c0a58fe4813f094c04b861d053e17040bd809f17ce30bc1ae8c6b0d9e20743d38b87180d0d7604b829f0b8205ec04f8c07012e0a7c2e0817b04a6027c5f38c2f037e317a04fc6eb0cde094c0e68fb5012e18740bd835d183630847a0881d0f4e2fcc2538b831dea16b404f862b0cb2196c55b8f191d0e09bc1db8e8e813f025c30e8253039a05ec610829f1e8220743d3866f0c8216dc5f98ef5013a2e0c2d688151f6a175c2e7859d076e027c16c838b0511027e1db8c210f4e2fcc77a845f0c822adc78c880f013e2bd416992a70cbe2e9422984cb074e03946f682c71d090e2e1218255261a2bd21aec253039a0a7c04b861d0f961b3c40d87d308261edc8fb83b725bd0ca6307848c8547158c605425384a617340bd8a6502f60a7c52587cb0ac628ea129c6eb06520a7c04b85cf02f630cc4c7899307162b441da8253172604941518bb484a70a7c0bd80970b9e30cc1298b1123e62ed4126835c871705ec14f80970b9e0ca46198253162209141aec17b053e025c2e78c3304a62c442e68c610c3a0d74605425386ea41041294329812e0a7c2e0817b14f9094e5c981251769083e2ac8812837f15e422f8097082611c430e829f05f6405c2e78a21103a206c3f087a70f6e41942e084812522077406b820f04a6145c2c3859509da13cc72b84dd037d094e0bd825308e2083c04b9291094a104c2ac85991e4a127c0e38fb71bf1094e3758c50841f05ec33a908f07fe107c21084070cde290c62891e7189907360e68a19041e0a7c12989eb04b70f3c3aa4253824a2802107c583039b05ec514417d8f4e1f8430e859d0826117c1949065090207344a885d7010207943a2825282f70a7c1c5817b03da27b414f81ed041e025c2b587cb0b9e1fd20bdc38b012e15d4556825b041e0a7c337817b0bd64104501856b0f96173c550417b877a0f1441a89e9075605f4807817b05ea181c95689f10ae627b21c5c0970c3a15d4556825b041e0a7c2ce92fb071617ac1e185ed1402104c7a085cf103a28443f087a70c8241940ee8957133e254c50145ed84b6083c14f86751df21f2c2b58a028bd72ab412d820f053e025c33a85eb13723be488045eb8c3a16742098f410b9e20744e487e10f4e190483281dd12ae266c4a989ba8aeb27bc12d820f053e1a3c04b8ac50c3a24c42ba8abf0d9e139440d88150d7e1edc76f8a1721ca4b7c36c866b07420eac2f6838d140515d630e84f50a821a3c2bc8575142e1f542098f410b9e1e7c40e88150f4e3b7c36c85d50bd6120423c80d7096d24c604b829f0d1e18ec4984ac58cea43f412d49ef84b6) (q (ReplayFast.packedGroup 6 0x62c64a8d0904da01fc87542ad85ca09241c6407385aa15d42e58d8518b20dbc3418673055a33ac0398931063d01ce03989e6858f1a0c2d4867304a60c7418f8f8d17610ab60398c591ae20dbc34185a50b5219cc01f83310286353c10d821f055a3bfc78082211966358418e80cf11b22d5c5ec85c31fd901ce62c8d71116a0dbc2d285a906ae01cc6a7821f055a3bfc7808cb31ac234e48c282c71a0a4454649826d00fa43aa163c085058e054e2df8a7680e731646b882fb06de16a41988ceb12ce04cc039815303ea45924b3c2fb18b235c42d285a90b4e03fc8b281f500ee16cc21a8d8c916b011c02489668b9722d416a836f0c02182c2fc85a5131a42f44c482cb0b960a124c4c60b0d062b641d2898915c126363058683183a40344c4cc09073922d616a8c590d0619cc18e88b5130f261c62c868304a62fd450a4987930e0e9c4d8498798b2182c2fc897b051225fe34182530ce62e624bdc2cb05b2315a45ac36f0b4a3c04300860b0b52018402288b503e60b2c15948dd9ae635441988cec912b448c68b45758b4a0b545878c5906de1a0c33985751ae2225446e831f0bc224c44b348dd8b4a2b3c63a85a903ee3eec5ae48958b4a0dbc300860b0bf20b2c14282890b973c0497245758b4a1a0c8068a0f1312263462c860b0bf219cc1d383a5159e2d741658b9a85ab0b542d285a906de0a3c10f857503fe35441f283dd0b96316c5d945cb9a9e35243058683073a23742e58c8b04de22522e5cd4f18b2352c34185a90ce6172c0c4831f03ee2a541358d3091bb1a0c305839d18b2352c2fc826722de0a242e586830c160e7462c867311ba062481845cb8312458a2bac2d50b4a26344c48a0f0b9615d24b3cceb0662353a2bac5a518ea182c34185a9201e40745ae8acf03ee15d247ac60b0d060f941f683968b970f745fa42d585ca0a3c62c836f0cf2182430586830bf2169433985cb0d6e1b9c36382d511ea07fc63a89890c3a487c5ae83b7063a0c7c86b81dd02be48747a8896716fa189c5678be7015a1f64248845b05ad0b562d285a906de087c62c8d4b1aa208d41f283e707ba352468b8d4f01b205341d282d506c9172e2d285a906de0a3c10f8c5917822fec6a58d51046a0f941f383dd1a92345c6a780d9029a261c2e5899518f226642e18c548b9717042e5897b12fe31524c3cbc10b4a261c4c58c7518f6175462ac3a710492fee147836f0b4a31540928bfa98b30dbc61b83e318be318c63383bf18b23542633c60107e6182c1b78c3707c60ac42d28c6598ae2c3c58486e70b822c4a631c68307d6182c1f183970b4a2ecc5078c5b8b8216fc5db86e71769316662f868307d6182c1f183970c020fcc1b78c370562169462d8c5d1b0a0f8c2d2860107e6182c1b78c3705621a0c1f5839718b6317c62e8d63052e32d40ff8c590bf20e9c56780df0511317e1b785a5171a2e442e085bf172a1b9c5c94c5d877e316262dc60107e6182c1b78c3707c60ac42d28c57161e2c2437385c118a9316650781ff15c1315e2d28b0f162216fc5844c5598f62e540ff8b1298a730fc6d74c3d987a3492628c44f089a36da626c5a7224930fe2d98d58987b16cc68b4c3b8892113c6d54c399a7a466c6a94c378b4a16a48854c318b4a169c21a4c2f8b5a35142758cc69853325c64e84eb19012fee2d28bfb185123d647a898d03fe22d2615d12d198930962d68d44979b2f346b54bf58c161a0c5fa4abb95762c6a611c5a9175d30866a18c8908ee34f260fcd1904d6347a60ecfab07520e9c58d4c1b8c0217e432f48dd8c02182434185f9163623747888a94982f324c6c484771b2130562d3912b083e15745d34c09916222d48fd4c05990e34641368d14912b225444891fa97fb07cc188828897f30a5c68b4bf184723d625b5d1850752065469c8d6104da324a564c22d046234ca409c3b713cd1cce69d8d73060a334a1b7c7330dce0dba243c487083510de2d285a70a0e10da2cdcd310b5a354a1b7ca770b4a166c1b791870e6619e434086830b52169c33986eb159217045368bf110252b262d28a7c8b3726242e0899686df0fcc2cd8bf90bf2182c2d285a906de0d9c1f581f516d60a1456483a91f752b2656985c1159d166e39986e707e6169463a8c790d2217e41aa860b0b3616a41b7836707d607d45b5905b050a2ecc56483a505c63ba440d84e918512fee61785c118692fe6373873297eb47ec1ce42a78cf21a0c2d285a9069a0a9c8444bd3a27634525e1d1611a3d1cce540873306e22f02399ca810e6606f45fa91870cf2182c34185f90b52169c5e08bd30dd22f645e1916903ea07dc192807700e60ee4144834f015a00a4098853697b316945ec4bc395021ccc193918507da0fbc1dc9117178629dc5e086b70b4a16fc2e885d303c6261c4c58d351a66053406c8f3097eb16944be8bf38b7e26225eac305218906f6341867303791cce3998c29006a04448c38a810c2e19e434086830b52169c3398bd51e66145c367881b0f6e13bc26c8c5d17e3444c33a4bd597822a02320c6090bf21902399c733150219e430586830bf216942d48f35069a42241e682a7064a0f7414285bf17862d747ad8b0e8e672a045e08673076e435c8c38bd5006a3d440888a810dd21ccc2d28bf11b5a16fc4b3841317cd2f1e2d485a7178d2fc633c86810d06) (ReplayFast.packedGroup 6 0x5241f081170e461df4088897b064a35946a98f0d06560f9c6cd43e980fe035405143e1830a342c05c8d77046a0524088802d0b4a16a42d38305060634f46c4897b03ea07dc1408d6500ee099c64b80d522d60f843864185830a1c6c6914185830a03341f44185817235dc0a481b7017235dc39c812b1a7a170c17d81848b8702e46bb811112f635941188149005a16942d485a703ea01dc1f0d0ab1611061605c8d77022204ac69e897b1aca08c439c87370e3e05240168117000a03dc380898719dd04ae39c87790e6e1d0c38f8149005a08b4182811706ca001400687010baa07a205cc3e11aca02e4691814702de1ce41f08d65046602e469180d9028e178c0168b0f0e0102ee03e80a281730f846b280bb017204ac7cb81850306362464b826f01aa028c03e83e9a41a32da1f0c0bb02561c7c2d483e1192e00cc0458f8d031e34f46c483070306348c0a3811701ea03dc7a8804719dd0f860958f9707c20fa465b807d0146099c61185c31a790fa61f083e902562d5c69e83f11a46051c85085c384e22e321f0c0d307c10fa617d911b1a7a0c1c5c642418556400205dc2411a4604ac7cb8d0b0176325c1f483f11ac90fa606a85c322d5090668580bb192e04ac7cb814722da1c642e183e91b1102ee68580f90bc604ac38f82411a46051c08b82fb223634f4587822f0175178e0208989186e354a120c2411aca178c4b3871981f204ac38f811705f60c1c88d8d3c8bc7058405c80eb006604ac3a1814b027e36ac677845b1e1e3e446a9823f1a7a066c6c4826b22ed090605c803301f204ac38f82410bc6045c0a5813f1b5633bc22d8f908bc716a47c68d3d060e259a05dcd0b01f204ac38f8d23028e045c17d911b1a7a0c1c6c480bb07d30fa46b240bb9a46051c685802d01b21c0438c908b196e464414b829b1aa6366c19d8c36817304ac3a1802d0172354c02089950176359411288d91a46051c56c828f052e32dc06f8b9511b202e46a980bb1aca0894020915d005a325c2e185e2972b02ec6b280b91aa600b4020812b0e86265411288d91a46051c56c8297196e0a3c7f84ad99b5219448ae8fec91b302ec6b2812b0e8602e46a989951f2e236464b819d1b5923662e1916b1a161c6e0c38dac8b8716a4133826d210234f205dc12b0e8602e46a989951f2e1c6c65b8ad9192e01f405d8d230146099c61188d91a7902ee38d8cb715b2325c03e812b0e8602e46a98995008245746d48f97005a051c2e18d3d23b6088c38087390e3202ec25381b895b30fa42d48f8d1a7a02e46a9812b0e861c7c6c4830722ee099c56c808b1a1603e408b814707c12b6630485f924a612340c8819d1a16348c457c0f9115d1c6e09587430172354c4ca871f008a2d5c69e871b1a46051c56c803301123d4407a827f1b122e46183811684ff18242fc827f034e123483e4ad98172354c0958743132a2d5c69e8c9715b22e361f48d8896bb064c6d64b57808a09040958f970b5200dc88d81f31f1a0bec1338c97214245ac09f8d0b16fe33ba38dc12b0e8602e46a98d3d0e36325c46cc8d91b122b66138917691b3067c6d6471b8336236438d8d88932b36a42d480dd01a2035c06d8d65196e325c691819b1f1a23646c48d3d0e37099c8bb40b9a2ba36a411d8f59017203740688d65055232da05cc0b9186e0cfc677813f13120c9c0168f2d0e5a45e205cc23b1eb20a3c2d489950e5a1c6c1198d65055232dc05c8c971f1a08bc69e412b8e5204ac4cac995186d0f861f88d228257354c56c8cef027e08a401680410e522c3c37e8acf01ee04fc09583331b360f7c1f08d64961f16942d3843b08862c2621a8da695c3032c05c43e181b20f846914ad99aa60fcc6b28225008200b44c38ae10dfa036456c4ae1828e2b661fa8d22959f13d42d285a709f613fc6d58ae31b4d265619f832722f233ba4c6c04104521bf24c4c041007e354c19f8cee930f10ec61d8443086f10dc6d3497b8d0619cc13d831f22d1259e0cd8d8891b318242fc8bc920f922be0a381168b87308c13380a286df033406c8cac86330dc461b42d58b8216fc53f416f81b206da039c07318be170c53b82d5077a31641b785a513ce29f450a816f063222bc4d881e31a6a0d6445ac5bf15061b9c54048af86de01cc1de82d518be170c50a816f0632182c2fc82cb1e85170e03983bd0c161a0c77043198c02182c2d28f0122d20ac216ac5a50b520dbc16a821f18be01cc1de860b201e22d446c832b12ce35244bd8b0f115e2c24459831905aa16942d4836f043e182c03983bd201e317c46c832b065a338c023897b130e353a18cc23106320fbc6648d170292170c2df8fee92f7317c03983bf1429259e62f80730b4a308c16c897b077e283c5d985bf1769236616a85a50c1601cc1de900f18be16a41b7821f18b2352c62e8c64916b3164341867311690b5603983bd18b20dbc300860b0d06169433982d505623c0445ac3b706390b5603983bd18b20b2c1f686010c161a0c33985e1063a308c158407386de16940398b91171a0b5437385bf172522566d18d2085ab0dbc0398b8d0b4a2e442e08b9480e701cc1f682d4902716942d4823904351cce44a8d1a85ab01cc16a88128b9700d42d485a70122040401445758c2e187463b42d585f601cc16a8c590b520ee40fb83dd1ac61ccc69d8e890342))) (q (q (ReplayFast.packedGroup 6 0x349424d8a911a4d002e05c85a5001605847958d2482c302e42d3816108ae121c20d84710e2a1cac64c41618172058430586830b4a1c543cf871b08e2060c059819b1a1a36341ce870f096a283c1d38aa88e1f2a9c1d38b9e896b113406885bf0e1e12d23cfc71b02c21134068898682c316947958dae801702e44b38a8d1522002c05bc19503321e7a005ca910846180405b860b0b4a336c1f38d9f0016058446080ed1526314c6ac82b9053a2baa549c0391e1e204c22c8327067e36dc67990a90e523e5c54948c19b3e02dc300860b0bf2169432f8d69056a0a6c5748aeb0b7e2bb2005cd9f19b600b42218601016e00f43058d7d046a05244608d69056a313c14d800b1fda16fc57448c19afa336c01c86790d061694339897b1a860c841828b2f165a230461f85c104722ccc36384591f252a4e2d3841f1b7211c424591db19352a4622b912a951b169c6938457090e106c64384710e55265619f8c3692cf02e421f89671a5a129490e8d2901a200f42d3841f08e2122c643802b00fa02943868713236a1e8c68d84b507e62eaa4b3c967017126266de84fd19ed259e252843f01a2169c4b3841f130f1e7c0c3819f03324874238912b00ee26244c3872b1901262630586830ce642f43ec83f1063d261e016803d0b5207cc4c38d051926365469c8085014a052c1178fa6930f19cc34183230c160e7446c83070e5632224b3c6090c161a0c2d48673030606740cd8195073a366466f871b0f62420c2d481f71a8e0c1c46ccb17074e2a323cfc6090bf2169c5d1472384d641c238dc5a7083d1c66238841e8e2b1694795470f8e2a1eb2243c5a708ae121a2f2c5e509ee13ec67845e59b6213fc67a428182aa41720b7c047020e155a05ccdad02de02e466a81991a460a040a785871b550a0605c8cd50332348c0d18c97031a342c0d282811b11178e33c8681008e012c2884299853229b22eac04520950a0606982811f3e45b21edc65d216d0dee22d90ae853316948a041e581fe3d420b7cdad017233540b781a3192d05be0b780b919aa0a6422d815f0a7e1adc0cc8d2301a61b146bb8235029a06dc39a87390e4e1de40f2909b06c90a6614c80b919aa36ac2be83da853302e466a837b1b5606340d281990346342c6c48d23192e053c14c45cb808a172a2e1c5a50b4e1e7a1bdc16f0172335433c868108b6057c29b89ef07b602e466a81a3192e057c22d853709ea0634685853f006a1a0c33980d31f5a33bc07f8f351fbe06945628d8906f635dc18e814d047a45141378d6482df05bc6d480b919aa15fc1ed416f817233540b783db8332348a0b7cda90172335406d816f1a160f6c0a68d7722ae34f40d281a30376362464b873704e211ce7cb916a87b705bc68580b919aa06940d18d89192e0a668a2828184ce09c41378d3d184635920f2c0b919aa03d407f8cef159e44e20c2c523157e149a0b7c0b9031a335205cc16f017235dc0888231045a35944bd8d3c82df05bc6d480b91aee05240c28cef01ee0a6464b8281022e1c840f2874701ba26546b28d53054e204a140c0b91aee16a417d8305060634f46c4828103ed0a660c28cef01ee00fc0b78da9017235dc0a48111005a18042fc85a901ae079408b82fb060a0c0c69e897b064a07dc6b28d532112457432f8267066219444038b8b058a11cc14c82910bc9079601f80b91aee0524016872122ba3cb20c2c16f1b5202e46bb8149005a011c0c283db0e42170c2ea8cb7007a1bf43a185e31a7a0c148d381171a1603d400681e50aae325c1388b5d1b11155e2d485a70066155a2f1c16f1b52170c0c280b91aee05242ea8cb707b61c8408886830ce6178c17d831f022e03e45ae8d0a8bc702e4088897b1aca00f46bb8149005a16a419281f71aa6099c89345d582de36a42e183db0e42061402380b91aee052401685a90baa35942f18d3d006e2dfc68580f9022e0bec181832503ee36246a982670502263464b8f9707d1178e1ed87210baa35940b78da90b86061402380b91aee05240168305234e045c6858005001a2dfc37e80330e86325c13681e48bab011c05c8d77029204444bd8d3d060a469c08b8d0b01ea2dfc0339207177604ca2e1c0dd01b635941fb8d2287b705bc6d4874707b6037406889951aca32dc6a9843784720f861548f5887b705bc6d48185017235dc0a4802d0cf218042fc86731e5a010c020803d1b4e354c65b83db00ee11547ac8dab0d8e0aa435e8d650cbe194453f43db805a05bc6d48185017235dc0a48f2d008630c46d341858876112c21f84371b5505be0c28d0b01f202e46bb814907c20bec08b87230efa0444341867306420c7c11a85a5218a0c9c7808d53178a366c0b783db1a4505be0c28d0b01f202e46bb83e105f6044434186730642052408b871f0e6e25ec0b743e1830a342c07c80b91aee05241f081170e3e1cdc2e18d230baa05be0b78d648bab02e4088897b030a342c07c8d7702920f8408b87230efa1c843a382350b4a43141b28327102630e432e85cf2291170e1fb85c31a7a061468580f9017235dc0a483e1022e1c843878d650baa325c13683e88bab35942e18d3d030a342c07c80b91aee05241f081170e461df411a85e30baa09ac4b345d58b4a2a442ea8a928bc7170c30585f903360a122eac0b91aee05248ee45c3830a342c07c80b91aee) (ReplayFast.packedGroup 6 0x1c0a163c0b902c20b1c25a86790ce61b1c0058c4d0b4e107c2458c9d1936323c35e85810aba29b2163c6790c161a0c2fc85a50b5208841198235045e08a46ae8d351a9607d40f9827b12f6012421b8f15031a0b1a25ac0b902c2313425a87670016034c015871918a21c548e98d78896b1d9c00580d3005619e433986c70e3202e40b085a70f62230466e841f211e11c46d890ab0e1a12d2546c04319ad259e66d818d1a1d230635e8a6d0172169c2ae841e8f631d9c005809d0cf219cc3638719017205846268c510e2a1ec435e8c1514d91ec66d882350016034c01580b9008642ac386802b0dfa1c7c2d485a72256107c03b8471014a201c0048267022e07cc5f04767801602e40b08c4d22991d1638a80b8896b02948ed807f197e172c68844939912455c64741e5808e0792161c1c10ece0b0a0b0c0b9152205821f0c0d901a632320b6c14f028233d20b0c00b017244bc62884b50f62124c3958161197e32a41f0896682c3002c05c80390bf216a42d38161029e45d40a08cf501fe011c014846b083d058600580b9096a1ec4249872b02c23144897874502da08bc11983f31a6505b605c84b50f6205b401e800b225e43ba0b6c02f02da23040c48cfa92cf053c01789669313010c0208d54930f26246d947bb8e3602e2249c0b90c1217e42d3841f2116124a120caad1481058605c84b50f62058412047b18c1216a42d381f30f62107a120c00b0e561c64628912f017209046578ca9046a00bc87783e180861c5465c42418482002c395871918a244bc05c86090bf2169c3a283e11b021eec67d83011a0a06845d147bb98a2002c38c872b048244bc6c0803d031223043dd4719829e1c3e0a68d7e87c300f4120800b0e56314489780b90072182430585f90b4e1d1438c818b03120a2c38784930836018c22891fb11820f844b3c22f21dd0f866a18d3f07c234e2460c02f005632223a2c03d001602e42d2874503720a3c39a873b1f363cac4458f2d005e350c8d58d3e911708847ac915e8e3300f46808cfb046a00bc877424180161cac89780b90c1217e42d4871b22ea124c3d8912b211e018c03b81f304820a3c66087451116344c3418673064217e405c871b08d600e47a880f50c121ec4249800b0e5647ec0c791b9221a1c62445d185031e44f23a2cf9d23211cae06d91828483182405c871b0f6244ac03b824100151c666508cd719a2336c1f0c49b11b109062d481f31eb2457c0b6915522ea314489791e11b7105b6016802f198d058605c912b21162e9a0adca6d0f962cda005c0b90b4a05b4005824107ea3cac02280e1243a0f840ad8197032a1c642fc86730cf218042d486c70e1e07dc1fb83e702c244ac22b865f0b4a2dac8a18a7f159a16fc56347198072182430585f90b4e0a24145823d174a01e2387c6830b5219cc387831c82c30f840ca81970c1617e42d483f705120584387c1f3096b01dc8954161839219e490e86730d8e0f840cb8039008a2f1c30086810d060c7436d850b0dda451c0b085e5164d0f8690e86790c02182434185f90b5219cc38d912b00ee115c5d387b1033607cc19183f707ea197c363823a86b7311461383118b8a1704621424182da02e4626921d0cf218042fc85a90ce606640cf912b00ee0fdc1fa81bd0cbe1b1c0fa823ba30a02de2d284b4801705b400580b9016e330490e8c4d197e328433c86010d0617e433983ef07ee0fd4659831f0cbe32bc363830316bd02de54880b682db002c05c8ca515220c4468a822f005e011401c85a50b52349c226816d243a34a41208d1907c203741ad8745241e338407f8f5101123014387823b22e11c3e68b907105f63cd21adc5cb19f21c3469685a722b2107c643847100fe4692120c16d243a34a46938045007219e42d285a90b4e19cc21b8d170482035c6438089005203fc67083f31a361b1c15386bd06622e3c7958c3c84830c4468a84371a2e05b490e8d290b96349c226822f005e011401c85a90b4e09046438089005203d407f8ce1028a0d6c19983311a420f8c68d42419a2e010467c8d27089a3454117802f0b4e01fc12086fd1f2e473c20f4241a43a34a40a883f31a3505b6693844d198a1cac64380d70e1e09040a4814b1a3605b469442418622345421b8d17008208bc01780390b4e1bf47cb824119f21c648e04241886e345c07180450b52169c0488b7f0052338407a835b06660904690470f9a4e1cac64380d7198a11341888d15045e00bc02280390c02182c2fc8bab0cbe3014143888b0e1e2dfc670813f0b4e1c64403470f9116321c6628cf922d61c34380814b0e1d1e7e6908d15086e345c07a8cc50d021a0c670810f0666063c8608d1f0e3a2e42395c5a7083e122c696470fa43a34a21f0cd1b0cf219cc28b86bd0d8e0f82188c3111a3608d45488d27089a19e42d485a70ce6487469486c702a21af41f08f8d1846321c133841f211e035c2388d250086201a1f0c6010bf22eac32f8a7e86232a4469385a90b4e08fc88d915703e60bec1888cc5243a34a40a5870f22b200b4133844d0c1617e4643828901ae42844c683e11a2d1c3e30487b10e350586370848700e5002e05c800b02c202e4895845700ee487405c80b70cf218042fc867307ea1b1c8f685a50b520fbc0de81f5230a12d65a982d516b2173c5ad44878ad64afa0b0c5a51e56)) (q (ReplayFast.packedGroup 6 0x79e0f3827b019e35b213dccad19720f7c62741e78d02003404e8679084614446b680cf194203dc65f80dd00a9028601985a90b4e175202ac051000213ac8588c11181e187c3678f4f24fd00360e580510002102430585f903ce035413f828d058e170c0068d671a3233946b584fd1ada06640cf8ccb179a0a2407b90b101422ac2006c28d04fe0b1c2e181e70196072c0648001081216941f0800d064e204c1f88ce1194a34a468b8c3d1a4a0ccc27e8d2118820aac5e9900104f6455c0d4400d87c2079c06581cb001a10dc1f88ca4801b0f84146827f058e170c0e5805100aa014c000840507e234a468b8c3d1a4a0fec27e842b23961e8400691a0880b0f840e583f119c10f86146827f058e170c0e582a710260f841fb86790ce61b1c68d85a51a5230f435e8b8e87c30a9c40983f70e650b1e33c8681058e1442146c28d03cd09fe0f3827f051b035c0e58d2701aa0fdc6b4427f84fe032422d83e109a21b9c14643e188b609fc0f380d50396032468c865d09a109fe0f381cb04fe0f842c985851a590f8606b81cb0b2a349a13fc6790d02143c0f381cb04fe0f8421c84fb080a33842c68cf689f734a42c68dbc8873000420486090bf2162c24a44058af2035406581cb00a2015400085a50b2e329468c8d25086e0fec27e8c3d08562f2c620879908261ef429143e18af2079c06580d70002102430485f9092233cc65e8db700aa03241f08fb71a1d0f8627d800101f62064528841314350f7e2e182c788a644ca13fc5a50b4e10e20f3c1cb190e079c13f8c991906015433c86810b4a169c163850f06df115421a42c7990203dc00084090cf21a0c33f85a50ce6101422a8c29193a13ec163427f9906000433c868108460fec13f8c8101ee13fc28a83df07c2149463f84a106dd14960648fb687c313fc00083fb0cf21a0434186730cea0dbc527856314990f7e27f8c8101ee00041fd81cb190e10241b784991936164c6149094858f304c292427f8396321c0f3c199193d072e02a800101a6033416381cb22b631fc21b8c8b092632641fd85b303ce320c9068c8501f609fc21590bb227109fe24984ff193107fe84b87ec83cf034c0e582c722b6033463f84371916124c64c85b303fe01145bf81e683ff00042d2803703fe25ba0f3c1cb01a60b1c0668c7f086e322c8ad8493193216cc30586830b4a32140f38c93073a283c1c28c9505563cf20ffc5ad1911079e0e580d3058e033463f84371916456c2498c990b66000413d8c890b5a169453841cb81b60f8416380010b523e346a185ad01b616a41638f8d07c2350c39584371ab2011401980891ea203d4000840904fe364402881ff1b3e072c3a087470e42079c67981e51722336a0f3c051066643020e5c1cb00a6466c1d481e683ff0b1c1ef83e101b60b1c39584371ab20004204827f1b2216a47c68d4300a2014c34185a50ce635f418e830116a2466c3a1877706c22f140ff8d9f05562b5a1f0c5a9058e3e3406680010cf219cc1f08ca90b5a124c29a8cbf0dbe1c644ca86c7195e1af453a4719997e32e433c86811946144427e8a508dbf03341f08535092632e400082c70b523e3465485ad195616cc1f98cbf0cf2169433986c7195e1af46394535819a0f842498cb900020b1c2d48f8d195216b401980c90b4a116c29a8ca30b3632ac2d989711f0e0a9c6578331171114d622d8001019a0f842498cb907f60b1c2d48f8d195216b401980550192169402381591f0e01e46578239195616cc5ff87150f2a14d4238911f099a1b7c3d080730ae610aa38ac1cb00aa014c3a887490ed208148cd83590bbd166e02488131f0e0a9a1b7c05100aa0dba25cc3070e6112ce0008409170e16cc2cd44938b4a169c8fa43e181123dc4163436f82521cb43ce8426858f0f84845836e801708841198235045e002c6ae416181b2070205cc0f92325000605c921d017205842d39159000102ae2d491511f1a457a000c001045e0b1c110823307e6002e30585f90b5234cc5fe911a80030b1c05c8161189a314400585a7000236dc06d80ab0926456420f8c9d031a11c468891c10e261e8c25c865107e635aa249c0010e8a36c4055800b017205846268db701b645d466e802d215612ca055c0b9211e0b1c1aa87150926000464e800b017205846268db701b631443d887bb08e244ac0558d1123aa470467a870d0e0245d479a8367126102ae05c8161189a31440008715193a0b1c1aa84930f621eec238800b1b6e036c2d48077031a45d437e8f970156099c0f98d4504e2064c8b040018ece0002381d1df0df9000605c800108e21c6a000c0b902c2313400585a70e32058405c8c4d18a20b1c3a280010f62002c0a7835515221c0c24988c10dfa016c7cb87a32382259c66b818d1a19259e6268a9312ce063425c865107e633fa549ccdb198612e424d865119423ee466547038e0602e2460c7b10016053c1aa849300b61e8c4604a9182c202e46268c51058e1d143d8800b029e00b438084b38e7212ca460c0b9189a326c25c865107e63232259c1c1001500063d8800b029e0d5405c8c4d0072169c895841f00c6122c8ad84930dfa016c7cb87a3096636bc64d91c11a1e02948ed8001197a13f45bf8cf2892700b4017802b092632023d8c989132a44da38cd15922b51c5605c81610e07169c8ac44b581f2) (ReplayFast.packedGroup 6 0xc9c033803900d20bec77486e706fe0f8448a92f511190f8641487d3006a00e41ac86bf0a2e2afc2ac8eba82fb0054019803702fa0f843738439114623144ad8f6103da209c47f86f70fde3ba44434439802a15c444f869b078a1a74170843887c305f434d80151156256446a83c505c21a72156c0971f8505f67df801b0c4a05f434d8015055a0e841d5889b078a4b2a156c0970d36005401a803725a63bbc16f889b11fe0f1434e401b812e00d40198037003607b41568eef10fa1fdc48242ad876a0eac43e401b806600dc53f888d076a1fda00ac3e1055a006c28880150ae20f84274891e8a370b8421945118dd22532280cf4515710f8600a857907c20ab60328033007201ac280864b09d20ab42ad8524855b146c416801500363efc7bc8501157213a442b806500d6192c269881d0eb6185c318803700720ab4419883d106e0e8c257824904ee3a5c6a084750be9140600d86e710c513a6374801a880b104c09942ad80363efc41981e310b909fe34d895482fb0f041d382ac82673ba47d88ee280370054202827f0a22006c09988e503da23f482088c31dd20ea40f1835905c217ba00dc06700ca01a4035801b0a2209fc00a840502fa13a446f824925e620742c688e10a02173c476458d8b3a17c447145018072238c2b8856b11ce06fc49544e982fa144413f8015080a097c82088b703c6189c47085c111d6173c2d2864711da1404274417d8a22167413f8015080a1a3c2c68833080a00540f68511208205f42e7890482fb101400a81ed11f20054202868f04fe14442ce858d03da0a3c31d857111fe165c47b8f4102fa20722cbc033007211a42ad91948b1b3ba41d4835905c24aca288c27f002a10143478067007201a4099858d10361f4c288837f125e23a4465835907520c2c35f44e991ce15c4471430b8eda0d6417084e9061613ac6ba4511826610148208511125d1636824827f8b1a09fc416458d880a163443e8fc1120a173c480458d802a10140f6813310f23f0447685cf11d1101600a858d111a3f04202827f14fe0e8448385eb102a25e476f85bf0bda261422e88ee8b1b0054033806500d201ac2c6801b11de1a6c33489070b2e3de44ad4597802a15c4490458d87520e9c46b9041120d154e1db92d28a6b0d64170830889f700fc7e344338b3a200a13fc3ad0809006672883071ccd005600a86dd127213ec46d80150a6a25f400c895d04fe156421981c9252910ce1d4816702f2242c1718249157a3da213fc1e30c4a0ea449c8065006600e403586d1103a1f8459889190ab611a48cb848e803314d40f1862507521b4440e87e11dc62cc448c801912d2158c4914019806a006401b806b0aba3b94709827f09d6191c35285b71d3214b421945359122146e1dc840489f73efc00ac06900ce019403580150a36006c27d451b90d21b8400a88490a36241409288ed12ea0dd42e089828a37005428d452589a2123a28dc8490266173c288c8e9024a2402099c06900ce0194035801a802b04cc00a43d58c3a18944444133a61219241ea825f00ce0194034806b0eaa1f5477e82b0802b4c244cb893900ce00d401b806900d623c4820837f11b60d6400a89490a76146c7458e19060e0ebc758401591e2265c49c904111b60d64034806706fe00d4019803900d60ebc00a8ebb0366072429f40158a22019c00a81328a23019c03583af201a19f4342850f0b0e14fa27dc8f11272265c092890a87c30f844a6856b123910e645f857111890f862b292b484ff2fcc4c7401b84fe01e41eb801b07c221c406188430ad6215c2b9884d20d615ac42b8573109a488441e8623106e490c0b3820f0c1e181430484b910660e9421c86d1077a207415a87d705760b4c55a886288730b8c311843889731ad404b82e7053d10e61d2838e880b0b2c92c43f18c2e3d7a1f0c3d704fe01e442888710ae2210a129c2e706ce094a1efc09705ce4b4a13fc3d704fe21c2155c049008a183c30282b884ff09fc146c84f0ae6211a13fc04b008e1ad428a84df04f7211c2b88854812b025406341e7a11a469a028c4a1093e3b32006c1cb001a0144670819d19ed01566b680cf1981014600681cb00a206540d18d2c80a300340e5805103060644696405180aa003401981cb00a2032400084090d021a0c2d4810f0142079c6628ca501ee03440678d271a32116c7c6859b1a2a2f4c68b827b034e347c1838117211a466a13dc1cb1a59079e3408683021e015400680510b52058c0ce819b03ce03440678db90b26116c29b84f51ada3e3466f8d990972351a0f3c19d0142330202ac00d03ce09ec146819d19821a0c00681e704f609fc146819b0d0218240ce85530ce616a47c68f0301a236e46de85a9001a3e3404e82c70b86337c000840909d601546c68d3f170e459a02ac0f700a90a360e58051000234a46628ca509d603dc06881191a4e1c7416385c30e4e1c44692427f8b523e3400084090ce6072c3418183031e34a46628d151a3e0c8c275830717a62ce213dc5a9001a3e340e5805101921a0434180a1021e060c80082ab0f3d079e340800d013a072c34181e71a3234a466280cf01ba03dc6528d27092602841638d25021e05cc02ac4fd00a9079e00686090d021a0c0ce81830aa6043c05081e704fe32fc27e827a84ff13d406880cf1ad235ac2e184fd1acd))))) (q (q (q (ReplayFast.packedGroup 6 0x20b61868f3904ed20a63db876d24f219ac18645539f6200bc01885ae83cb0a6c2a940138026079240cc01323f51fbe0098bf48fab004c5e347c180262bca176c01305d91e0e00987828f77004c49247ab8026290a3d1c01324691e7e00992ac8f03004c9254777802649a23bac013245d1d9e00992fe8e8f004c7f14745802648ca3a0c01324dd1cce009923c8e63004c7ee44c180261302396c0132461131600984c48e57004c7c842138026084a38ec01324051c6e0098f868e33004c889470380263d4a37dc0131fc10b4600982d085af004c16b46df80263e4a352c0131f091a7e0098f508053004c0144079802601e234ec26f04d63752345c6c925b908663248645043119a613e83672211190e009845b1ef918fe61780008c770eec4bf46398d0a266a134c02f04d1121e36b84868be316a44a845ef8c3e18e22eac3a3227d166e30f90e28b1b025c7824117827e045a2a9c0cd2321027e357809e89c718c457742f385e6138a1b5c09706d5149604b90308a23025c87644cd812e435a18ec09706390c8e04b8322863f025c18f4439812e1a2a211c2d9075a489a105c3d10415106e04b8f02862f00c418b43e196aa00021edc61924e50ec61189198822f03dc08b427b88ee019200fc85b003e018c423885f04f620fc20d84a71096104c767427b90be211c42d827b10ca16fc43083b107ab159c42743b1809601242de427b84f611a400f80630c52311a1c6cdd31cfe11dc73d40998096011c26f809884f709ec4b6895f0ac6249a190c09706410dce3e08184867709bc1f440939fb6031406184d10996024c32191fe8617121c95f856314c904ae01587028173033405c41058292034c0958104855b16b42758b38852f05241828360852700ac06b86fe852308fc18a90f920e909fe01580cb0de9094e1b9907e81530d2482a834c80d715cc526406988b60f6a033c2710151019606991c08073186c12282bf04e500de53789f50782282a01ac145025100ce1f1901c8037379c72c82971cb9005e00980471f5d00567f592388027004c04b801505be154a00ac01304a620d400d8015074e005a00ac0150036049401a82911109005600d80350026094c01c80330c3a005445688ef049a0efc1c683a70522223200bc01b00663f2440a8ef7006e01a400a80170026094c10b8ae5076100de0098253007200544568ae511dd006e009825304fe00e448380150036242c0348017042e00cc2e09263141d00d60098035006e3ef2019c27f1202004c00d801500ce019401a8033002e00dc034806b07c20a4c4c08253076a144410b88e906361fdc15d83bf06aa25d49318635087225ba149c88907aa0e9c1f0801304a623a437d8ae484ff0ab400940399f7e004e185886310860194035830b04fe1b8c26886dd002620cc00a8033006e00e43198293115a29b448a8617095a1b3c40e87d712f2194c7ad82bb0a4a2232149c5cf10b9004e4218015105e004c1858862852300cc01b83b907e60a0a009c6190d9e12a430c863f08be0194035830b08e2133413f8013002a0304419801700d2207440a877f0fae194c14984a31976108c9869007052208646f742938952186400a8035002e00dc034829b05260a5c9868d571b3a33646a0821706760c146bd45258c5a1632274c2bf244912fe1df921e88731a7c3ba43df860a393a1d8c01b002a22c42e0926311510c2e370827f803621b2028c0511bee12646fa401b802a20bc13f830b00360ec41ef401b803610e44198f5b10b910e621c830b097e20b2185c27f0036185c274852504a6166c185887c8b37006c21c8631077218b430b8033006e00e4141925b057612442528f4d1571165e1d28fd28a4b005413f852504a6225a2c6d2830921149600a801b113647ac40e87d7087213a4439862d0c2e18c401980370072144415d8653094a12441dc925a8a230ee492c44e9802a20bc13f801b1f9a094c45d8f5b120109fe274852504fe3f3428888de84ff14942748015113609fc44c452589d210e400a80390a4a228444d889910e60b9434d83c10d3a4bd4451452589d2006c30b851111be0f0c90f88b71f7e23a42e788ee8a230d4c00d44e9802a20bc21c84bf055a1494274801b087212fc15685250c620ea428888b68a4b006c318801510e621e4288c3c5243513a600d8fe9102a3b7c7b088b71eb623a225fc033006e09641d69104887320f400d88491086184c42e43e1802a20ba185c8771fa505f61d387aa8037212400d88630dce05f20dfc3af20b505f641a8253002a0c2c0df868f115a235c1f089151e82205477b817d120e47cc446840512f10f8649085710b2e256a185c8270f021bdc7a0830b04a6005444e88bd02fa3ba447b91f311010c2e41386f704a600cc01b80390c521b4c1d08fd120b61fdc3078491097e4124556856b110506fe41a8039061620f442185710ad606fc428430b802a0c2c96286d90c76227a185c015105e3d0440a87c9078620dc97d83af20ce4b2442841bf837e2ab20bec3c320b1006e00a801b11563d8441386f7202e25d200dc0150d36006c37388ad03da226c00a88ad064e019c0198037007201a43f78873055a0dfc44b8ee907520d6440d830b207d006e373817d07c23d8441386f71e8200e400d88bd037e2ab42b588be8037412400d43e19ec2209c37b8f410d36) (q (ReplayFast.packedGroup 6 0x1c9c7cb9139083926060728b6c923f16e421a48e591ca2552475caf7036e053470d432d91d62454719432b865a0cac71848f19242247a460c8c111e125f64be8e4c92ff391c3288e48819b03340698dc292fb194472543019c3a386c1808e1292f3051c70d48d791563f2c46b49759cfa39a4455844312e300b47e5496f8c2a186c4d4496993ce26744e88fcd136523c65f28bde914322847684103876e040a477ca390b8a28d2446c499111922b624281b28ef31de445648db88c20052458c585099122862508dfc8fb72fe4652477981b2228229ec8b10fb50f7e031805f0a790d961188f6e8117022c05a434790c6068c44d4005836e1ce43bc873b06ca236c4788347000a4762093c651115623bc46b83df024e39824b3c03f1c81218e2fc8609091912562fc860909290c6e18f88630635043e3418681021d229607f88a492bb3e54690495b8b4a346c6928ce11a2e30f427f833116f5228e01f88a292b311648d8440188b2100244ec159113908660e8821892ab08d4119822f1d0523b64768e7e92a3000466b8ccd029a0c5a4a6c14d1e5d25264fc85bf13ed0a2e2fc860b051524e62fc860b051124be72f86511cdd24ae2fe9034924f17dc98348c18b9e17145ed48b7916e2302389c001187a32946938d250e26321a492c1d303ed22e645c8e349247051c7b74921828e2482426c8ab1caa39244268e689243053446d491f828e053470b491d95ee3ca404743df9c0e0f7c72e49199bd6128473e44b5828e12d248ac14d237507561dc81d4920300b4018802b1b8d239e0fa90a511cd22f645e89009147010c45148e99c1a39d47348e551c4e392411888e8918323046ff81431c11242e0db88eb0e6e3e5c20e42f9864e0be419949078c962cac2568af8920b173c566483b907605040a686511c6522f606c88bc920322f406e80d51ba123fe5e98c05135123f60008283191a35841388d328b6b16d453a85c514e123ee2e885d90b8e31ca465c23511950cce1998eb51c7a0cc47504333866638dc1958e2e86670cb41998e9c91f30cb41998e9e8b6b173c2da43298bfe0ca241dc141029a38da23ec83b08fa2102087c10f0d3d00660c78189003123de06d803f028247647d948f18ca23a92477c6511c4523b63288e6491bf036c94948d5807e2352458c0d9116122ae46f8e0c8fb722ac458401980321f6a161c0d9058522de0a388b691d705047cc81b691d30cb442648ab81ba22aa0eac1d503ee239e2d4868691cb0c9444848e384d626a2470c0311edd237e3288e0691b7194470a48d78ca2397246ac043008238b2465c22f1d190c0e024823900f1006600c8303060a394a3edc7db1c120c0470248c5807a3e9a461c4f520110476016811c918305240a3813f1c4922160228884917f21cc56e48bd917a034c06d8dd6917b373c06b8e62915b22b46f280cb1b9d22ee45d88bd01ae03446df48bd9ba2032c6f548bb81a6036c0668dc491733a9c1968eaa916f05340a08e00916341cc81e8df0915b034c0668dc0824f0cb409348ab819e37aa454c73715ed10766e48e2b083a3882451c03d1bc521e613688789143033c06a8dbe913f09bc05d489d820e04da3c9cf970006028a20ac73715fd001e0a3808f096a1c840038793082921ee43e887a8d931b147fd44878d961b24185c579090e0c2c51d489b8bf21824248489984fa494a44bc0430082396a448c233046a08a474d48498552085e11c82168e8f0bbc3a3400f85ee18e2004cf0709d60024007884890bb093442e44d388ae134a2ebc0970b4a1acc86f417d849205f2172cef71dbe0b941e085d6911b10fc8db41f183a607c2444c0eb08ae4712389c43d07f6126c05384290f1e1c4a433c1630a6d21964328866910f0b8c1728b1490cf219c54e488581c601e2441c3c313792206023804906910ec60a683b083ab07540fb44878af2121a43bc69d10ed21f643e85650ad22cea43ecb430ade2cf243dcb4f169215845a0427184e221e62d689a890ef3a3c1368dda855b0c1c1564875939e0f144d94867950e0f1454b486590ca219a439c3c113990b3e1e183bf13fd07e688481f9059e0ac2436c86d147629bc2b38a5890db44742b58569145906c62c281b0890f121c2b28a2e90d32da41708b1a90cf2a641df8a8890cb0f0c1e08a84836b0e940da486385d607ca345c4df0d15218611890ee8f0711b43c1485f86b21a5435f485d8c6a1fc242dc4d908c2104c83283d30fc615ec3d484788cdb136452543d388263e8c83242b985c619b2048c64704be0f4c10a9063246e024415c443385c610ca42bc14f1edd21460a081b6883b09b48b6440188021072427cabb07820f1456a484d81f22f5230cc6190fae495c2fa4849a38611dc85c484380920744396483f85ce0c72096c32d02591f76229920085fb167418382fd0fba16ba41bc83704b61b8c534483d88c243cc7a04837906e096c2b18a34811b023405a48378ac6159451d4829805600c46ec86bd1bbd1dc61d083af076e0ee441488750ee221ea414c02b005e18944148837117120a6774881b0eda20a441788fa8ee31dc44174837849220dc36a406d80da1662414c02f005a20a241bc75d04ed20d67a786d08aa718742a98fc888fb00ac018845f0c3212a423e4103820648fa07ec7b701f920ce3748866905f00bc01683a52621) (ReplayFast.packedGroup 6 0x30f43a0469b8d36346c0a18ce08d3705040a68ce6843f27ec2d285a9043e1a6c46e478b940607b451d469b93f62ef45084095812a184234ac78b0d2a1a6c541478b93fa1a3c4ff4429887e10a43c584b69223114c426490b89121322426c489223d1dde21e84471b611b0e42687770d8639aa483cf13086922c612a9108913316dc2fb83c5078627a2287c7bb0a1d09d613a8899078a09d44588ade8fb71f6c68c48f98ad615945394333894e0cca195c8f9065638ea478c8f1029a25e2478ce6d0292383a3fec4df0a1a143c35887fc81531ad405448c9919239c237dc50d00961bea450c00119be344c6248dbc9067228424c849f1bf50bbe1778918905320a4419489996ce22c45c9484d829e213243bcb630aca2d1a432c89910ee2192477c493113523b67598b771c3923ae2e285cf1605235e2258526919315f42bd8e6e917f2cac2bc8907164522e60f1862104ed0b1649a89330589040e15f81028aeb18cc46442758aea2ed45b08b11097e2e4a12ec61b057e091413a40f384ba03ca45bc2e7064122c61e183c115b522063d985de855711bc23682ab0051079644081e491370004204889a89a7197426945b78b6e272a12ac25522411b1e33986790d8d22ae06a82310e15074e0e98bae8e1709bc385833a8107442404148999d263b0c6ee82711d8d0a96354877084cb0b9c18f41d783ae0a94132489785a6481a2ffc26f22f509f62ff86070cbd008e44c827d0046484a05dc1cb0b96445466080bb193d201612c8804910f1b9c12048738cb60fe241dc83b21dd21a643483a9153521a658c83a7151d213e1718482909b05140a88e248eef05340a08e38868711a426442b3874e28520f8c3431501020e0f882b28103020c04085f48ee3025c86f4767917e26da36ac875109e2c521c5ca3d0716295a361c1431c510846191865881e7084415940b1816203ca32cc65913a20ea44cf4659874a0e9c4ce44c3898615f42bf8ed289873a042bd8e7e897b130c25e80788cab29642b38a3a8bf73e6c13f44e18caa13822fbca83142a27fc0928a4a8b6f26f44da8125136d140e182826d15150396000840901661252049c0e50125138632c8610883b189420e449788b6197a20ec249090510060af92bc877f116c900439f889200021c6c92d12c6104c488434394220f0c4e442a394c207662b18a36800b1b7400283b707720ebc37381d9054629ac00289ea85470ee41db800516c230cc5688beb080a31da0ecc00514d60e8400282a3000a0762196c37514f107660ec856506590a8e637834302ce43441518c60869b28a42028a7686872d845da8ad104920b8c0e68fe8865b15ac5fb42f9871a2302177c49f093237a2002c3ed0009076626f846925b1040e30b8f4d0bd500160818193000a076433985f90206487433c86090d021a0c33a817b0abd0766081819303b10b961df83c5136d076600283dd0c960fac1d083b903b22604300860b056a42b47ac41d98c0219e436d86830c160e7c2d2834b03b107fe21f81fe836f08341a4417387f610f4215412d8afe06e2093c7990855019678c83bb0649001600281730c96040c00280650dda157c1ee81930fe90196002864b0dda0f74356806502b21b6c2fb8605257a05ea032c0050206069c32581030dda1ab41ee86db0eaa0fbc1f5847109ea125c22c90af0326090447784ad00c90016081819f0dba0012032c8bd00ca22ac4bf8e271ba2049c3f64065916e22f403281b6824f3e3c8e040658e6a1cdc3938f97024e019471087ed1c05049e6e68dc9021703ec89c40058206069c09683a10a2e00142fd860d0d96121c2af8a4114b6124430b86d509b210249544005820604b40d388bd034a1b0c36285330d6e0014282850702161b041a183270ee2049a0ead3030ecd049e448812703aa225c22688d683ab24842bf885911bd049e4488127112e25d2093c8f1036e245439c90ab1d79001608183af07720f741db812d034e22f40c981a50d861b1435386b709ea22dc17785030d0e075427088e505ca049c00281b70e7615fc42c8a67134e476409942e5916e22f4172884d12160cb2177c6a70206145426f855f0d0a0d341d08401092e16dc0ec42e5917a0be445c80f5083904b636e812d020507664b786d5102a25240ec82e5141e16fc50641d982a629f2096c64b1162156c185410387de040c32586ed07ba2e740ec8241025a062c0c78fb707d622f43aa88ed11de23ac25687351d923ab46fe8de11f360a6c570412d87ba076409641e58eee0d32096c1030482192c37683b709ea1d541f588ed11de25f44c284ad1d7e3b24756814d036e1cd47cd872703ca04b46fe925f1c85076608181738c962dc2081c98f185a263c36e801f07de1b0c35389970d960a7c08184df02e6063c2a741738a621a9c0d5817303b1003e177800e8f3f221c43443bf877e21ca096c141025909fe01e827e80d715c40354297845a0a5a3a0c22320d102f611180bc80d3164403442ed93260bb210cc237043107ee30f81fa823700b408d412b81a604aa396c6b10f3d17c604b874083b3137c365854d0e5a48b430285f103b2247c31c499b8e4e1fb24c7c64b131e265e36e830b86164afa4c7cb850991261606c80db1d59259e021896693070f7436d48e9a5fa1b52270d245211e138428a441d916e23a40db87350e6e))) (q (q (ReplayFast.packedGroup 6 0x23943d882751e6a0e7c189c15d092644da13ac067058e122400285570342002447285a90c1617e414481f7230a156c3d882710b0a0fe436e83bd00e609d4189834793be01ca189c00100622cdc3ff8b4a858f019c002800108121a0c1638313068e0c7a189c2c700ce226c18980b3131d0c4e002800108121a0c1a38322858f019c44d85a9058e02cc0fb42c7834200140338313230a0b1a189c00108120d1a163c1a1001223942fc86010cbe161c00280670d6e156c1fc86dd077a01cc13a82c7168a15945a642c7800210248ae898500622eac4a6831284eb169446684f311a107d630585f9050a00042048d991ada351c5d488e280cf1ba4163800500ce002436286b7000200c4204898522ba07d413a82fb06da17848a8838d035e172c1c2438d800200c483e8385a2aa34b44a68d8086db26141338d2d1ada36046168233059205343b2427583ea0024000840922ba261403386c50062239479a8d2d236633da0fac009000a019c36286830b520c7c13a81f703ea08dc133893900021024341831f11ca45744c28031035a05bc34d89351ada30b44124275800a1a0c00486c5063e019c374918512de09d2033c6e900ce0b1e37384c8851723f438786510d39019e37486790d021a0c3398bef00cd09be000803106d9019e002868300121b1418f86e90cf21a042d485a70ce6157c033801d02f71c6433a40678012001436286e900021024341831f11ca45742fc86010cbe2614305828504de14c40bd806704e20a2a0bdc55f000a02640bd428b930a000401885a50b4e41f421a828a84eb000459b92c7164109be510817b20fa019c13882c684d709ac1378c8882f716a42d3855f0e3206a20aec1cb0d360572002c17b0b4a169c004800515c600040188d2d1b66072c021843d0d8a1dcc6c041bd84ea36920bdc1a502f50016296800482f70fb40d385570b4a169c004817b0b0a0014571839f08b6068400084090b5206f41dc88e503ee23fc138853702b244dc0ae437d8cf21a0433f85a90ce62f5c473436d84e23dba033c6830642019a0bdc3ed0002102430485f902f6069c4c285a50b4e00240d08587000a2b8c2d481bd077223940fb88ff06da010c5e88b8712250db61388319800210248ae88e0862735f43288d5c858f16942d38ae3000200c4145c97f1edd09c60a3814d19990686362800980121b1a0aec8e1000104162be8cdd1afe35140828c9c80cf349c88b88be801300240ae892904e2019c1f581ae80cf00248ab80010812068414583f300ce028668a8bd3183e26a2033c5a50b5209c4004806706da442c08f80a122aa455c8af8001006210240e58c3b10ae36f2033c6e90012019c79a86dd058e21b2145c60b0342455c2fc866484e3002403381a322ae069414583f306320dc44988145058e24d42e187770709040664487231915019e004915702ba1ba400084090b4a16a42d382710316040409182fb06da442c1898863226206241c6802900f636e46a38c9f1b32356c23b8066862700240c68271801218fc1389131035e0c4c79a8145000234b46dc8d13193e11dc79342718c7e00248ab8001103214a40d28bc305161ec4138837c903300248ab863f0dd206943d881cb0516182c341839d18a20de418c86e707e621a44b2894912651ec61458963000118fe3d8863f1a591ec6628800922ae1ba40008031039618fc8988dbd1a8e053c11785ad12c243ba31fc1a300110df66a285811a8500261be8d2d06fa0fac0d9837d12fa002431f81cb000200c433c86810cfe16942d4867302de0b1c2e187b10eee21e411f88e723123e3417d910b22a21bf438f881890f3002431f897d02de0b1c2e187770f62072c00080310632457c7b74819800236f466f90c919ed0df61f9837d0c7e064400084090c1617e40c98289131e23fa387c001192621e469c437d87e625f4004863f0396064c0c880010062182c2fc8289131e23f4119837d06320dc470582c7126a170c3bb8f6e8c7f18fc1f581ac8c7f002437483eb03521b9c48545578396346406a8c86870b457c0008031081223fc0e58f6e80131ba4000840918a200244319131070a25e4000838d0d6e155c07a870f1b790e1600486b7114100263748385229e0de400084090c1217e40c981910922002485e838d103221a21c2c3f3070914a68c78c86870b31444be80010062180430586830ce6306c4c28f3306f20c641f583e30dba446c8a8839d056214a45e1889504ea2eac8a5918b1ede24741c2863f120514a637489650a51263e2d49080930b072c69380dd1a3124a61bc8122921f00044878929082624fa3bbc7770001260600080310dfa43bc7cb8d2719f247346434933800200c40e090ef0e6e24cc7cb8c8d1ad209ec67f49499a3e053c6ca400998a21adc0008d951b22324c0048cd08e1f3c1c66f452992fa1adc00080311e5a43bc3e18d2912ea14a20b6c949159208ac69a414582da05120a8c1510e1e34a24bfc043007a32e24bed17522f925e635b80011b7a36e466f8009193d25d60008409185525be6dc857f1a59258e68a8d1f04e2321a0a8c151029e346a4a4cac91ab90516694814519c124d6020803f19c524ce11582251a6124b69808a6c8f1728e43c589ec92433c7c41f83490d664b0248fc5b3128124661b3883e91bb345c670800d000200c489b86ff0ea2) (ReplayFast.packedGroup 6 0x6443ec8be8801319cc0048683000e000c33c86010d0217e40c8867500ca4614341831f000a02da004c6830ce61a0433c81910cea000c30085f90012019632f84890abd002633c8003000a18041f186db0dd9001e00180bb00ca0fac0b681a70172000420488ff0aae064c304868125b217e4300865f000a157c23888ef073e001c5568313020a40dc0ac87c0800f09c40008951062e002486180071b9501962d480b903ee0bec032915106fa0fac0d385570326182434092d9000600142af903708e20544477839f1312037c67c8cc51a5225d408d40df800a000420480df155a30a42be812b1a21037e08e895081730fac0d381930c121a0496c85f9000619e4305867f0ce6099c1dd828711ce0c944728557000a0004204855f206e11c40a888ef073e26244038c29017102ee00286790c02260c37640b9990e321464081cb096902ae078845b0e35028e00285a513520b544828aca8143182c2fc828500021024050401d8d0616a407281f6801344f4137891d1519000e2c58587039215746288579000a00042d2801d000606940c680a307e600246938c870f6233e423b8c2300fe230413387ae8013072c0a88c510af20024153881304d224d44c040a3800606943f7818d003a15742bc80ab0146321c68f8cf9175634644558d1a8147054430585f90512261462881c10e6e3e5c08780a30bc222444c080411916352419d8cfc814705442fc86010cbe182c144898518a200142d48f3503ee23940518981016e0a2c1d2887e815717e4300865f0c160a242bc80010812455c47e88ff017608cc37183e30156265479a82b105f6246443281bb0e6e3e5c3a185ff020102ae2fc86010cbe261400285a50b6a028e6288005028a26041f089768007007434180030fde028c1f9831f12f642f437586590175028e30586830bf216a4144815d0bf2180432f860b05121a0c4c782110175000e1f6897d003a31442bc8001081216a44c283b7077207dc1f586eb02da23fc062809b0382000c5e68c290e6e3e5c05280a304da308204dc0050b4a2cfc04d401d800a1a0c2d481a7034600747c683230dd6007e1f9823a803b15740d381a303221fbc2bc80050d0616a4375801d20fa007c18f81f70475007e05c8683131e084200ec985034625f40c881a718a20004018860b0bf2099c056828522e602ac00f80df051e007487782c30082352200fc98512fa31440008031003e455487740e5931e0c7a05cc0011a3e36546688d05196613ac05c40c5800200c40e590ee8177226c00280010812169460b80e511822f7204dc0050b4a2dba00fc7db003b25f46288bab12ea0b1468c4013800a00045138a49082629d2004c6090c16004c498809b01c62eec0624005800a0024031805d02de165405d800502de165400e80090dba007a00ec16f0012012c02480050d0616940cc86c5033e0c7c00e9185119e12cc469417b8bca243a004c16f000a0024077845b0b2602ee37384d0801300141fb817b001217e43f780050c02182c34185a90176197c1f386dd03ea06840ca828903e63c6412982b1126230b410f41a18bf2180432f86790d021a0c33f85a90ce60c7c0fb88e7064a09546168253037905ee00487ef000a05bc1fb8005033a066430586830bf216a414486c502bb0c7c0fb865902b905be05d86c682bb1a0c18f90bd113600042048d6119a234e46498c170a0635c205dc3f50009019e00086830b523e340ca841b1a8e0ab466f400987de0016004806701760174002865d0b222db2002c06703421a0c002816f063a308c13385a91f1a02ec024826900960e7c01d8047008a0574389416f80ce068405d804904d2012c023869b22d205bc1cf82690d36346c46e8d1482df0e7c00080310076011c0068f6e81cb00042d68d38817700240d08067000a000401884090d0616a4072815f02de05ec18e8f8d047a308c321826722ba06bc2e58d2d1b02330405d88bb029a08d4462417b80121ba4033817b00ce05bc072916903420004204915d00623cd40068d2d19ee232c8d9416f801203940af86e90342019c00286790d021a0c339818d034605bc18e823d0c86226c5f44269846a08a46a5416f81ca002479a80670dd2068c0b7817b81e219745b6416f80ce06841538813126a45a48af869b001a001418c87b0821f00046c88c9304f63412072c1a100ce25ec3418321000a0394087860b001201a43f587ef0cb23662087c1a100ce25ec004800501ca01a424480f108b6461434183210d6e00043f781a90dba0f94087853306060b4483f90010daa382c8aa844912b9043e00280670342002437480e500d225ec3418321230a1b742ad887a81cb0684033897b000a46143418001081219e430585f90b4a16a48ae80e510c606b439881b302de099c78a8d4711e2356c006826881cb000420486090bf2043c24881a100ce25ec00291850d060c8437480090c161b7447a855b0fd603940ac817b0a620b444b4417b90fa01ca087c6e90cf21a0434185a90b4e19cc0bd855e81cb02bc0c8810e80cf0014341806704ea0684163831f063a000420485a901ca190408f81f300c21a7a163c27500ce16a416380e503ed0b1e00281f504eb019c00280090c161a0c2fc85a9058e16142448289034209d418e81f30dce42b213ac0050342182c2fc8067058e122414485a903ee)) (q (ReplayFast.packedGroup 6 0x1d1c0e541d3808e3f520e5c3ab20b507068a381a0837b1a9c08e41978d1e4362084c13b0212065a000d015000106ee1b38920834f18cc3f841a5834a0b5458585cf1619069658388eb160904060808a3e8187008406141a1876e00a20cfc6e500cd066e3b382cf1429025633b834a80d70adc04a82b700d615bc51641979262055c18f417d8dd6019a0bdc08121d5019e371806682db291c0928a10814304944e7406780ce156453080a100ce15642ae86e91572207440d88150fae1f4c76f8a3f143a298c888816d020228241e189c10b8a05be1ba8a5e82db171452f816d064e47cc04889a50cce28ba0b6c3af13e602b4820900d1eea276c17b817506b249040398a4c8143019c2ac8a6480cf15740b780a102da2b9c2b886e9146e3d0440a8edf0ae21e2c0338a03147244441e183751375019e7a088151dbe2bec2b8846100ce28d47a088150c4617143178389142502860b7855d0dd22b9c0b6856f075e15c457d8f4102ce20547ba90671dbe1a5405089fb1ec22722050d0c720ce3d241de882107360e642e2860704c60bdc05089bb0e5a0f145b9416f8dd22a045948a8282db15c450b41038c6a040a04ac06b145d0006000809482bb00041a0415b80020a920a8c00109c10516000877082570004345408d80020232049c0010125049e00084b8823f00043d5411d80020a7a08dc0010d810466000830e821f0004308410580021a1a080c35d14c503ce09886fa81cb127c38382050541037e1fd842a818b49dc25b40bf940e07b44f840bb80762a0205cc1d50ce902de0009005237902be1d585248123297c4f98091138102b64f983c5138102864f883c5137d026e4e383c3141d022652b8573147101ee5928a8280e71ac47aa87330599019e1f8911114f50196302846f042616e202ac78107ba1e8a028c9e715060d644ff40498d1e1a6452b403b945212a451d402986ce099200fc41300a100761d2884e803303c426940138c8e03ca006c3ad1009002e13c81d2801324940fc400583060062001c62502f90006002800100c6017c00f853f00ca000600f8009000200340b180050c0217e429f83f7092d00060028003053200340b18001081214fc22d88631b7201cc1f084af094e3002004c00d000600042048009092a06540244009800636f400f800d0012065c0c081951a26004c32583f70006327c6cc8d6d0016019a009c09b157e004a004c01f000a169400187d5125a00046de84470062337c00484eb029600a400e8c9f08ee36e432e8d6d0016035401d9143126e30642b0905e80770fd4006401d800636f466f814b000213ac0048447001a00c40c1819b01ce00ec68981f501f2007408c80ad0e3e45cc6ad898d00aa0fd4060863b07ce488a033c0d50e15012600180010812125443184711b7a003430485f90b4a169c66f800909d6052c4838db30cba028402a8089239100ee00680030336019c6cc401f839200360018d2d00f6007c0028065001a13d41ef400d80960e7c023800d009200ec0018001006233dc6ad8db3028208a41fd85b30147049c37a407b800634b40e5807b003e00142d28513173a40dc27a892d014601e422d896e814700040018449006216942d4813d02be05940ac8cdf1b0233dc07b823509f60c9c198821b1ab50286001800101360c5c32e82331ad901ee001801f000a16944968d2d0afa36f2032c5e30096012402380030b4a356c6d98987123d007e00f859100c901ce00285a511822f7416a8be280cb000c00f85a50b4e34b40e5836f000600046dc84450af218042fc8db307f61264032864b0cbe12dc21487ad0b663e6c6ad8bf1086e0a3c05f8cc080cb000c6dc8499000210244318579000a169403288c1167e104c60185c517fd019600083fb000a29fc21485c11801007e375801e805300142d28bbe803f007c2498003000a36f433c86810a1636cc27b835a803f000c2cc4009800600046de8cdf09d6026a003c05d00c61342001c003000e001402580470cf21a042d289ef07be17944a3893f0b822502003c0030096011c00286790d0215744f7881702f5000e33c801f000600143008009000e068c03940098cba002200fc0070332007c0038003000a000401886790d02182c34185f90b52169c3398557034a0634144867500e60dec032915703e607dc78c81510442047c2af802908e201ec249839f0a16262437e91470e023e5c8448739014a256c0e0857d1939019630585f90512001405088fd0e1e09ac4d4806514da1f2c55940738d0619cc3408679000e063433a80031136157a032c0010afa309200fc1a3000f007c1fb8006803f007c30586830bf20194144801d11fa0c8c38787ef0cb101960ce8006803f067c003c01f00e6000c00386790c021a0c2d485a703521c64032897b063e46143d88271205e1ec4002800108121bb444b82d30cba2fc4445915d22aa0d1c062407387da001a00fc007034e007c32e8003000e16a47c681a70322007c03291850d0619cc34086790cea1fbc19180050abe056c057914f0d3e144c17986e110ee23e4039406587e6001a00fc5a91f1a1a0c1918005003d002681786ec800f0004018860b0bf2001c00482890aae007405088fd0e1e09ac4d484490016028c2d6864b1912331c16481470ec61e4c89a4009800e000c33c86810c161a0c3398009003a) (ReplayFast.packedGroup 6 0x67c57a81c902fa06b20b4c9e71452136420980fd09da13c430f81cf0d720bf40b487e120ca0bfc5b241cf981a067e05280c51452279c26c816b2492059c7fc8ef1082603f4276851707c64a220b4c81d0435031651480fd1452279c26c80a5018a05ac92481670772104c27884ed033e1e943d38797103a05a4832419f8826187c230847903f615ec0e48bac82d7104c3e787cd0fa21f843db881f20ca13c40b4c307043503164f380c50b5605a440a90d482d3292c4f380c5145216b4171859d09b21c140b484f902d505a64f380c5145213642d6816902d7067c276416993ce0b8c06285ab0b5a28a42ce84d90e0a118435c816908f21e9c40e816a82d3113c4f380c503c200bc0b482b1033f1edc40d816a82d315ec29387bd0e7e15dc25584a923c626444b586e5133103165148169018a17cc2f389e705c602941338a4b0b3a1364209885b0b3641942f78705054e1f8c27c86b90f521ee423c82b101ae07bc46b40c58cda279c171859d02d20314382416982d2279a0b5c3a5043505a61d28f68818b28a42ce84610c3e1fc4525841310b641942f783d30fc6113c27c87a908f2035c326849d018902964f3859d033e292c26c81f71236245c5518b970c42078c17183a304920a941578fd7158609dc119816b04e2029408a870d061a17543a7876f0ed605a43f08ef70e0a16bc86e840b0de6073c19a8295040d0abe3ad881d1dd105ae12483a305c6078c31084d90e021c340b582af04ee1d643ab876d08663bdc18490dd0d760ade1978970840f16c410342af84e202920b5c24907460b8c0f186210baa20b40b580a4854b13642278449054d09c61d1807f08ca0aba0fbca4b13ce10140cf8a4b0826187c23089e7111e224c60e8270833f279c2a08a29075e067c2af82a503c60ea40fb42a5956e1be4560419f9362279c1d489e703c628a40e48579075e154c20281331276103c152819f186a173c3758c32854b3a447398ed921f63aa41d88eb283ef3a440fb90c702ce0a92138c6d104e2207440d87e10f4e1edc832848123fa0ac40f0807f089a035c7d442b189b2104c338814b09d90abe26c824905c60e443c287d10a910ab62b28036800f137c981800684af095c92842a79f0213b2152ca4b1452166c53b41ef88e61efa0f6c36903de20fa0e0c6b50289027e0e0809e83ab0d9c98783490d6a451a05bc3ab016d06ee1d3824903d902de04b86cd037e4be41e381d506d6098405b81ba85431abc987429fa332237c3294105849a0072003c0070209075600381d48173001c05c4055800e0152055c00701550a6600384bc851b001c233428b800e190a144c0070f810a1e0038782823f001c08f427b800e1dd213cc0070e8d09d6003874484e7001c2f841d3800e130204cc007098901e6003871a80c7001c38c4061800e1c0a02fc00705ad017600386de8097001c3524047800e01e2022cec90afe39da003c05d008a018402580470a1a017c0318099006e001c2b2885480c316440e9405d851a001e02e86e30dc2001c022c0450dc6211c0228061006e21544c983d480c3011402f80630ac615b449e81d30dba14fa022c04500c2211c139856312d909ce0308571108d0116030884700960114139827503a6161c41942758ae2252a139c0610ada211a030c061109509be11a868880c3211c030826f0ad6257a137c57900be018c13781d30133026429f426f8ad6159c4a54061908e0184556896d129e02642b9893c80c3211c42a804b008a1564419405d80be0174030806310e109b63198808842b06bc4a181b2838b0edc48c40b581d602d2082c0970e3a041201bc2410dba09b40e2803713ea29bc2738274838b09041b8826f079a1b745378a4104da282c10a89a70ff60b2c1dc845d143e0fe453486231e823d7c0e2859f0d2e206c13c8803070609ca13cc4d509b2296c2a78555033a24aa139c26f079a090410a89a707720dc416583f9038a1b7453787fb143e188c22e8a691ebe09b450582df05c60e1c87b89dd1a0e068412a9298842b0904520826d14160e9c31282150cd60b8c4ee81a102224a6428b88e8842b09b450583a71fd2206c312824904821aa413783cd0dba29bc241827313ba4c3c8f781a1042a451c53481270b3e1a5c52d8543100509ce1368a0b049229041d386251fd2206c3b6881d0eb61f8419387cb10b2299c0f190511dc62b0c1868235082225c2137c26f04da282c4e18a6f078609cc41189dc84e7090453789c304e609d63738a6a84e709b450583c314ce09041bc80970c7a290480b84e7103620544fa87b71dbe068436c81110cc61a642778a4f0a2e2aaa136c26f14de221c1368a6a84e3188c46d426f8dba0902136c6d704da27d497d92be84db29bc27383c513863de495f41c5830e06041b8802913ba0714505876123e6269c88483a911d907160c08029030607144ee83a505c6059c1fb86e70dba29ac53786170b2e120c4e18249055e269c1418927116109ae083902c823303fc09b8509023109a618a910884ab057c8a3893101fe3cd479085050289094e198823b828241da08cc5050231087e1d9821f1de60f9417a421f876602cc12c9084803f28ec00f8a768437188c36841d19e02074479b928a842728e40928a2a842329ec0928a4483f3116c84e41f582fa16620f6c6251fd21d7413941d5812e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c6c98d1d002a365c0be8372807b0104658803d002e2294667802d009a34746c7802f1b26160406d83f31ade00548da8fa48083005c4528ccf009a34746c7802f1b26112c06d83f31ade04ec0168017004a21246a68041044e248a02ed0091b1500be0268d1d07e635bc6c7845902b2036c00b80150b46168411a844d005e34dc11e8047110a03a46588c91007a00ac85f807d020e1bbc07a8136805f08d400b802f020e22744528d03199e079c0a1404d87e635bc00b804d1b26116402e8133046a08f46a68d37206600bc2cf859d016e041c38a87a0809b03b40aa83f31ade363c00a85a30b3e112c0268303008e3534110823d008234dc09f802f0fce1f1c3b4805b0e0e0a4c0688203192232c41479152809b112c0aa80170b42167c2288d8b027e1f9c3cc842b09ea04e200bc13d1a9a08a40718ccf005a03046c38113027a3534020804d1b260c9c00a85a30b3e08143838751017a08fc0618d5f002e363c22590bf0dfe3244068908b1961005e22b80f1002d030e08980bd047e0c9c2d1859f027a353410287070e6a038c667802d0182361c020804d1b2600549088d8f08ae1cac00b8d1d01d62bfc64840bd809a364c22783270b46167c09e8d4d040a1d343a1859d1a6e02f408980e30ea61f1c3a88ccf005a010400a86ff0bba0b0406140e3822604f46a683270b46167c2ce80ff1e6a41d417d8d370446424a060c113027a35340608ccf01fe050411190751a6d03060268d93088e044c19e8d83027a353419380150b46167c27581350f2a1e243a88725040a0824112828f053a357c65880e3200203020a3c4470269050e2d1859d060a07a20a0c3270b46167c09e8d4d040a1c1c020804d1b26005401884470dea365c0cc81a31a3a034c648413f8b3e167435e8235089e177a09ec33f022735bc0268d93064e00542cf859d0d7a08d42278112826b16842ce84eb0831015e3258066809b013402b81351a9a0cfc6b78265045a0c9469b41358452015e09f813d064e168c2cf80571a9a0814383874d00820134667802d0b4246a468180f90de201fc09a8c90825b036c0964135a3523474667802d02b2005409a8027035a400c6c381411b1e036c22286f48283116c851413f827a0c9c2d1859f00ae353410287530f1e01342d084f50a0e362c8df842d1b1e1284658908b241a06a209ec3270b46167c02b8d4d040a1d4c3c780b7064e168c2cf80571a9a08143a68041009a333c01685a10502340c07c81198de201fc64880c5833a365a02bc327067e35bc0628d1d00ae04642c48d96823300542cf859d0a26219c35b843b02270d8c440877a80af031468e833f1ade0134667802d064e00542d185a10b3e13d42838d8b008604646c3843d08561e6c3d0874b0efa015c6cb8187033a0d846818c91022601fc378411988b20462099c23900b904660168159016e041c3d080c90efa011c14b82371a6d041e2838d8b0086005405b844323a10316026833f1ade333c0ac832701fa041c6c38459018a2bdc39a8799016d03160ac80c50a75041e0ac80fd067e35bc0268ccf005a0c9c48a81070d6e010c8878d8a820f03f400a84491edd03f606d80d91b1e357c11c828a818b1adc48a40c387e6357a060d0991a0502de2d0859f09ea141c6c584430855015e2d0859d08921062026cc7d04a900562d1859f00ae005468e8147029a05046678d6f19d202dc193833f1e6a3534848804c816f005468e814119d2051c667814d1ade053c6c9813d18fa046200ac01507ea35bc0a48143199e24c4674404d8b4616740264015802a364c0a580b6809b0bec18a804c802b0054674813f016f333c052c1991b2d021e03f8059832a3242027c1811a0501360f48d36802b0c9c027804d00ae168c2d0859f002a32c402c80f5020e03fc6818ccf010a05243788d6f0e9a0cfc1028d4c80b30c9c02c8057027a31f42d185a10b3e43d484f8f2109ea14146c5814508561e843a88205010d005602c8057027a31f42d0859f01c2030c87a909f1e4213d42828d8b028a10ac3d08751002a021e6a6833f1ade3cd40a48cce802b168c2cf8203040a0a3c19380c100423e82008d041016d002600486eb0021002600480118a820c2a004c6e90012279c06280a5002200542e78bb6802b087c2e78ad31eb62c4a008c00913ce0314052859d176a2c4410f861d15a20914774881d250a302a004c9e7018a292c0528009176a00443fd8615183a00542318ba080232ed430a890d121216743fd8a9d183a078c7748133103620542df840b0eda283c1ba879f061a044c5d08169010e091c0084009814a087c4f38a4b1eea059c0048ad101fa2aba004c1670c3a097c26c81e307523ba400a881d103617cc231875b1fae302c2df82bb180e191c1ba83c916ea002415a82e10a3647c431b8355065e0fe40c98e9481fb49743e8881f1571031607e80c516c22a5412486150702167460e86d1102a2cd40b4c463034d031654080fd0702292c60e89b105c613642ce8f691dee1c1486e861505c61b4431b80c5103a16fc19788f313161d6c1ba84e9116503f6052859d13ce2a0430a83a50da21fec40e89cd0f0e28ea062c6150da2206c3b6881d0eb60b8c0f182490c6e2df42e78ac3061a17442e982b6814b292c05289e709b228a420980c5076603f4278811102d2158c0b5924902ce) (ReplayFast.packedGroup 6 0x542d185a102c6013c68180fb018a324401580d700fe1bc4377870900ba32c4070804704421bf421f91c1240a362a02ec01719d203ec052404f8032361c00b8ce9009e13d427f805c809f005c6748181199e03dc016803f0b4616843f687290de2060c648807d009d01662d0859f03fd013e8f88cb0805f01a468e802f199e005c674805901f6013a02cc0691a3a00bc667805300b206040438d0280b3005c674803f0b46168401a87290de200ac02c40a581a200646c3801719d200fc00a85a30b421bc40518729093604a4042c8c31b1500be00c8d87002e33a401780848147168c2d08952810b005c67480f7005a00fc2d185a10fda1ca43788d97033a324403e807f196247c468140699b1e112c06d8581010a014c0348d96810b005439e81b880d300646c3801719d200543c787b5006206146c5855d238d014e00c8d87002e00bc67440318b42167c27e842a805f13d427e805c803316842ce8019005e364c2238147082e333c029802f1b2600646cb8147199e005c674859f031a340c07d80691b1605f401840698e2242ec0514031803200bc6c98147199e16842ce8447082e11c46cb81991a3a005c674818d1a0603ec018803f002a168c3ee8453122232c42658c91019a021407886f10dde357c38b86fd0e120fa415e8ae0805f00642d0859d014a363c0178d1d01de112420b84710362365a017c0a51b1e00bc2c28d96805f02946c7845b005e1b246b7402f9b2e16842ce8019016e324401784710892105a017c0d3014a363c00b8ce9005e333c07b803100d210f46c587dd1962103420a40b7814a363c22d884c80d3005c674803f002a0d940348d5e814b0064018801719d200fc00a85a10b3e1674222841708ee365c64880a51ade067468e80db016e1adc11a9128816f00642d0859d088a105c6cb8477192202dc0c88d02816f00642d0859d088a105c0178ccf1b2e11dc648819d1a3a036c0528d6f002e33a405b85130af249ec8cf835711ed02de00b8ce901b613d42bf8fac814b16842ce8019088a105c23b8c911b2e02940ce8d1c814b036c0b285a10b3a0064222841708ee32440178ccf1b2e00c400b8ce9007e00542cf80a50d6e44a41108229046608bc6a68d5f1a6e03a433487bb03a1029606d8165002e33a401f80150322340c454871f115e0bec57b87350e721c9c380823b04420c9c1bf402f803200c42d0859d02be112420b80a51a3a00bc6b78053002e33a401f80150b3e16740558d5f0466036402d87c7014f177c35b81f8805f029468e85a10b3a0064224841708e200c40538d5f005e01a46c740a78462005c67480d92365023e0c68d0280a7363c017c477004732440d18d968033006468e878d0e4e005c674802f1b26008c667815f00a6036406d80fd011e357c6c78d4d1a0602ac1298d6e80a7006468e874b0e6e005c4288ce88047006468e802f1b261d2c39b8af7003234743c487250f2a1d2400b8ce900a6036406980db1abe32446c780ab022e35bc17d8d97028612240118d36805f006468e87890e4a005c674802f199e03dc2759180814713f40b9408f81a606246484079831a365a017c78d0062005c674803f0b4616846cb818d1a0603ec377807f0346324200cc78d006200bc03c8d9309d60064667407988921e4438687890f1a00c400b8ce9007e00542d185a1011e363c03c80c901da0384073805b1abe32c46488229046208ac053807d1a9a35bc69b82670dde09a407b8cce80f3023c6c7816308921e343cc8031002e33a403c91e51b1501e63c48795002e33a401f80150b3e167422a87bb0442016c06e8d5f060601e411e8d4d1ade1c5469b408f82c61e5422487690b3e1674077845b0b26011c29f8221009b1adc2ef40419a9a35bc3a08d36805f1e24392801719d200bc8538cce805f1e340188019802e33a401f85a30b4206540c08c911a0601fc07d86ee802f005c0178017008209ac68180f90032361c00a859f20da13d4026879b02e6362c2838d9309d642d40a3404d802e01041358d0301f200646c380310b4616843a581471b26141c6c580430231010668e80191b0e005c00a859f126201040268d93233a40cc28384f51b1610f406f80370f3206b439a8585025a363a026c041002e24c466780191b0e005422384eb026a1d2c3c487bf0e4a148c04784f50a72340a020c0410afa364a020c0170afe363c2bc8c7d02b2116c7d0811b0a7d00660268d8f008200642bf8d1c8033005c83680411262333c01680191abe01346c780dd0466041c2bd8d92808301346c780191abe167c2ce80410f6608cc22686510bb901063e18017008241b427a8931199e00b400c8d5f009a363c06e8015046611340838d93030a163c6cb40418032357c00a8d1d00821cec0b04041809a363c00b85a10f3a010481984f50a0e46fc6c540418f3a005c4988ccf1a3a00b40268d8f0032357c00a85a10b3e364c22580411b16028c2158d6f09ea055a020c041002e24c46cb91c7091606a2020c017009a363c1358ffd233a14e468e8d6f1b2613d42c0844b00821f143b4813e814708c406c80430882028c796886109ea1c8428c813b01ea4602051c5a10b3e1104051404d88ae365c2428420805f24c46674019805e365c242817d0031010600a8185007b05f46cb402f809a00bc01e84f51a3a363c6c985810896)) (q (ReplayFast.packedGroup 6 0xe00b8a83000627145364017803a284c3258617000629b4367881d102a1e9c3eb80490d5a28e4256826d0ac608cc53184df20564c0c87e89cb018e021c51384c9135e2a945c18ef519760ee42ce859f002a112403b80170bbd01260018a6d14ae159c51c401d8c2e1b3c1e5800314da20743eb8a39003a05e42b18a62803b0ebc0018a6d1de23d9c04389ae80071b8c541806f00da284c04189fd00060ef400e89e5076e0d9c48c8089163e07744d782bb0375007652486e300de2a0c036808313fa000c1de8a130786272c0458a5709ae01241d2801d23d60b8c00a90388117137c10782752606076a001c6e3150618c430b864b00de01b45098003135e020c4fe8067149202244f283a505720b8c0538a56811329242888af103ba29d43138a2681071b8c541806f00da133c509406f94c61b8c54185711471007650982fb0dc62a0c325806f14c615641dc801d02ce3c94044406f8dc62a0c1dc8a1323d6205477b881d0c2e165c4e581b513fa0b8c1d28631135e02541ba8a7b0b3e1a5c978406da0d6022202fc1270009004e1b382e70d660f3493340078d0a0bc4086827a800b156400286eb00d90016000929b0dc61bac4fd8a7f163a203a000d2210af202d494d92430ab241ac1078275016e07242cc852b0a5e1b8c4ac86050c1e17f491681770d9600140c583eb07da063c1ee89010c2e22f40038001219e48dc21a884311f6255417c89671075001e1d082b509c6226434a84c70bed00164ac86050c1e17f49168177000e048c10a908b00be14f4058808b00de25141fc83d90026020c21a8e1112aa23ec451883b000a24bc17788d881630a1405881eb008d017e02f9252800f48b400386b10b6902de05a864b244202dc0e385931e3a143205bc0b50ab248b42c884df114e14348fa81f4816b192c2ac806da4423c94135919d00da382a055c6b50239029e7928167071d02961dd81ed038618b405981d304ae0a3200eca7f13ca26bc30b801c8147451c0148108813314140e040958492151c1c8409382da27ea047c75b0fc2167412483a31dc63f5c45c864f08ea2c02043c61b139615d451c4077819e227a03ac6e10dd621b437082e900ea0e74791808f010e1b3482081cb1c160f8c0a8831d21b64954201850c80eb197404983e705d2023c12c8261012e024c03a8279072a098c04386eb00ee0a6405a81af0352157c49887fc80ef0ba404986eb04b2098403a806f0996434c185407580ee07cc03a4093811e410c049809902f20c2a049d04305d20d440c0858d047e0c7a047c37702421492043c2e9010e3bac1748087063e0594191823f0511021e0af86e703f101fe067823100fd0216178930480ff0a6c7fa4069937615c44e0402f96ee3a341838eb2801701a4375815f00960b6c16e82d305b21b9c1fb83ed07e60f9432b86e10cb6144c3f9824102be0a2c3dd800b0c1a183c12a80a9008a2264007839680171fcc22c815f051612342438255021e02340548215099a002c017831c80d301fc370806880ff057c0d186eb0096116416d828b0dc218a42488469061501a60af804b0dce1bac28987f304820b6c14582d30abe1b2c12a83f307ca02a410e8069146215ac3c5407d8422283a00fca4b003e28a2012c021004a1ad4079401d8492007203cc34d136101a651489ff066628ea003c6cb000d01761e782a08013002453b4059833627a41e189b480a7273c1d289e8809f0e94502404d93ce0e9450a404193ce00fe4e883c3136500f619382e50335008e1958022806b21d458a40318cde0252017c6850cfa143c31c402d879e3b52015c2a91021008e751832b1c7e0cc475b4019a28e24c40e08f34802f3e5c3f44015807a005c674802d199e03dc00a8d9300a600d439485a10b46005c674802d199e03dc011803f0de200646c3802b08ae2224648807d1b2e32c42429200802b01040168ccf009a34740188c9101a600bc6c5801719d200542bc81b90e6a13fc4cd4041805a00ac0268041196200c400c8d87115a0efa026c041196200646c3802b08ae31f42c98092808316842d1801719d200b466780f7004600fc0188c9100fa1bc439487170dde00bc6c5802b002a01043f6917915c21094193828f04fe07f46a690db1a6e08cc1168d5f015635ba020c01719d200b466780f7004600fc0188c9100fa032c051402f8032361c017802a806300ac00c920b1b0d00b600c8d870056115c01691af192100b601680191b0e00ac2218d8b005f0ff46cb402d805e008c00b8ce9007e005401887070082357c06a86ff0ed200bc016815f0056167c2ce80a6808300b40af80191b0e00ac22b801719d2167c05580f105160c0c11e8040806300bc0168023005600646c3801719d200fc00a859f0b3a1f9c37a80d31a3a164c0268400805f00b40af802b04420a2c6af8231045635bc1488d36805b00ac00c8d87002e33a46c980531b2e0ff46c58441006206643c78d1d0e5e042c047402b805e008e016802b0046333a017cd8f005e347406d80191b0e005c67480150b4215fc0278ccf01ee06e439a87990e4e22340429138809f01e4681804f00fe324400b8ce91b1e00646c38d970916068c8e38ccf1b1613fc02c404f802e33a407d803f0b4616843788737005e347400b8ce91b1e036c428402f8032361c0178d9308b2363c00b8ce9007e) (ReplayFast.packedGroup 6 0x1bac12082d909be4c0c92983f705a6016436586e105b6049c60e807f003204bc0d9804b0a960fcc16c83e507ee440c43986571192043c20381d70062047a03fc6b5189602a428a843103c9016626f86cb0dc20b6437383f7035201642fb800b0032232435a88a7153d0126375804880db1bac1f682d90dce0fdc120855f0e62197400584c280bb099405783d880b30acc4d8403d807a0162016ca15136200761d3841c802f185c41a83da801f003c03f80371456007451d8569145a005c02d8a2e802f003c97d807f002e007451d8ab9102a3b7c00789ed21fe0ef4518830a803b005c00783cb012a028c51a85c50dba28e200bc0170dce28da00bca2b146e003c1c0807f0dc228ec185801d102a3b7c00b801109763d844f6401780fe28dc51c8abf0dc20c2c51d868f002e003c4ea885f25f627b200ec00f1e820cdc50b4017801e005c272400f805a007400786dd1475003e01689ed140606d400789d4805b28ac016805f0dc21b7451b805d1471017e1e6828f064e01fc01b8a03108a210451d806d14721b9c02f83710d5228dc4ea80850c2e15a455c82e3074a28b440e881500421f9477b830b05560dd426f8555146a059c2cf869707224bc4128824f09b61374378879b0e9a171c2e48427040210ba036c375146a1704519405d8b8a020a016c07f006e280c4dd802d14760f0c411856513aa28bc02f8127146628e402485cf00d900b6515802d145a01fc01b86e1146e2ae440d87b7105604441e78a0303422754171929f0eaa28d2016ca2b0dc228dc55c88151dee0f3c50189bb005a275417183a525ee059c3fa86dd0dc228dc55c881b145e136451c9057106d00b6016805c81070dd451a407f8dd61ba451c8a370b9e28ca035c6e9005501a61e886490155003e0078a370dae01a41c086e70f1501a64f684bb1ec2209c37b90171465003e4f686d7001e00dc2b2800109ce01a41e084ba80d301a402fc6e91466017c01b40698dce28dc0348a030786139c4f640698dce28dc008835313d9003e4f68a2b00d21bac51b807f0dc628ec37480010a821364007806a80ff1bac51b8069102a3b7c4f68a030bda1b8c51d4069957225ca02dc05b037e0ab4374808c80b715c426c89ed001e3d0455c9049142e28dc5bc805a801f0ebc1c0881b102a3b7c7b089bb09760f247ba900d13aa0bd40b88175001e41143998a3480b715c44d0402b824e1b5c043805b061618c43478ab9103a206c40a87d70fa63b7c36c83bd00d212942bc82fb0d6a0c9c1b381c923de4c3c58f81f502fa00ac28b8099194e1afc1378d2e80d3185c3188bb90ca5016e0938a610ae228da023c6310d6a1a3c297852b0a2e13d486c86170bd60ef401f881d10361e9c3bf87d70fa61afc2ec85db0b8a0d541af809b0042020c02380c900d2488423e80b1078620e45018a0100b6117c25484790cce2ad43c7807f02e6128a058c47d106226ec4dc805b0dea117c1ed84a90f1e3e6c23f817315c2128a034c8c7078601a2052c9c914223b9c4f140a38c8a02aa02ac63500a901b630e86cf102a3b7c00886d714fe1a3c2e0856b14f2004c0f8895680bf15e430e86d703420444354805f0d9e206c3db92990a2e13bc26a81450d960c2a02fc5650ad615a451f812717d9006e0e28367076e13342ae80a51e32068417386cb00be028c0ea834f0cf6006a016c06d005902b6209862708f6077495740ab8dc2019a053c38b0ace0072033c6dd0dc61b6c3aa80670126028603b809d8b8a000a049c09314fd02561d786030059023621c827880cf00dc1e583af0d4619f41cc86ab0dc205e40338a6314c202262e28a5e80cf158435186e100ce021e0018a7e80cf1aac3568a530dc21ab41884005800a0f340454007800e0012013c02714ca1564297802714ca017c79281231496488451489e7147616442968a8310d621bc2bc85951e821bac40e8a8101761f5c55a8e1f1cfe176c2ec81152331009e2c3859100ce28ec52584d90a2e16543758a811572206c40a87b70f9213bc276925d022210240b381ad091e0ca492383ed07ba422c15a802680cf292c26c8517145220f47a08167103a206c3d387b709de04442ca81ab0dd6027405d927e804f192c28b859500ce3c9452589cd14ca185c26c86cf103a206c3ad87b709de04440d5809d035a0ee41d0825d13610086013802102620792041c1b7041a427c2de407d854600da03cca1914562ad45234071949601e44f340498dc221b2017c04913a1007e0178300803707040ad807102fa05141a2809702ba175c1e68011076e0dac0d086e306ce0c9c03583e50dd622441db84cd03920bec2bc90fd0a9a153c76b827307fe062400f801b0ef214ec2248e790d12113c75c4071879a0edc0e4908b1fe205f40d7401f88de031c76b846908da107c30285fd0d9601c421d808d0dd60f9400dc01b0b22007c2da81a5135a3f34508401b91221de446a86c31052468c7b7801b034901de03e89f880e7279c1d489b080df05ec77a4061a5ce05e4030406d8432071202ac2450eb6186412e404993ca02844eb401d9406084c4f640079e4a001c0554001800229942fb817900a9005e1de8a308003000c30b86cf102a3b7c00b801d0f1615cc2b580bf000200da00eca090bda27ca00bc8151dbe44441de83af146202b492685c502ea05c452f807300d5))) (q (q (ReplayFast.packedGroup 6 0x2ad422f850b05364992008c5eb103a185c00787d70b8a1d7c3ad832723e64bec42989a501220afc01c824504ba176c2ec865303be039485f400b801e000c51f80110bd6065c40e85730fae28f42e29221148a01e41ba89bd11060afc005401193ae4bec027400b940a47cc4d140098006001401580090016004c010800080170edc008868f05f6000c01481110026002c57e8ab9103620543db8edf24c23d2450383c30b8a006a009c04b00050026001800500562ca402540058dd2000e001803114ee00c4001800514fa170445a4005800600c400280090022285400989cd049a29dc2ce861d002a299480b881d250a003a00ac031000629dc30e80050012004c4e68367006e049c52c8a4b0d9e207440d875b0f6e20ac0888265116e0e841da81dd1e3226c401c806c8013000c01880150012299200ac0030062279c002801502ce4bec50a804d05c6007436985e70399005600280310006005453e802f00be00b426f86b3087202e2017c0310006005453e802d001e279c00280370c2e2ae4256881d0fae09b41ba89cd057e26c48f98a15009a007441181670536137c2aa83b9260601fc0638df2805b000c436401fa5f6285200ec0030062279c1718381002a29f4002802d020a11744e640158006005401880331505005602f80030062054a001c059003a005400283cf0006007c093809e803f1d544f040038006003a00dc9d9137e004c529400380b21b7400180370b9e158c52e401580b21b740018037001e006c01a80150036001402c800f006e0f3c36e80030c2e0114475801f141e04140b387f50ace294a00fc059003b1b7404e4015802a0bec00f80048037096c0024015801e00141eb800500b20f3c36e80030c2e011417d86590da2171400a8755135500560028059079e1b740018037103a1f5c2e2861704da0afc3aa89c6801b281c1d289d8800b001400a800d008a00dc017801d0c2e000c00d85eb10361f4c57e85c5157e01dc42f864513d201a403382e30b6e0ef42a2401b874a006c28e8a04803b0164006401b80a616ec42f40158dba0036002803113ce007418589ff05c200341d7802d02ce485c038400d800a00c44f3801d13623ba440d87d3102a2074039830b13fe0b8400a800d007a00b40b3805114524344525801b14b10146018830b003a26c4002807313ce3ba440e801510361f4c006803d142a023c53b403d9ef20cdc4e68a29057e015200ec30b006200dc1dc801d007a01f419b8f770c2e2ae451483e5103a003c14187a7170100f6002803113ce27fc1dc801d142a014451487fb0166273401e85cd00c9014601880370c463d0425f881d139a1e9c165833900b612bc53b80ad14950076002803113fe0c2c1dc801d03ba018401889cd000a279c50a803d0b9a160c02f8050803b0774133803113ce00dc1478f790ff628540268a29002a188c7a0881d10361e9c3eb876d0a6a2f3c541835700be003c319806f04d90036018800500be2a0c34a80511542292a002c063003a00c40358a15000a00c4031806b142a007402f8a83001a01d440d87b705d2025c057811100ba292a03ad01714ed0176018926114b212c453e80338b8229da006c03100c600740358a1500be1a540068a64800b0eac03a800507c6020c807400d8062410402f8a8307560ba452584d9157e02144d88efb20260034019818900b902161d5807520820014824881b0f6e1f4c04184ef0d7e403c088835500b901ae0188063003a0e0402f85f680c7016400ec063010e011400e80a7006d018e0438045003a021404481010d5a025c176812b00d60bac2188062811301140504087803a0004042c085006d007601b8031003a1b7432a401d8dba0074353809700622854174811d0615007601b8031003a1b7453280858ac6003a00ec0310dba27fc5258097037a0b7c35384df050e1b740188ab9102a3bdc96b8167003a26c404287df139902160188a770b7e29f41c9800f0c2628a2035c4df262e43c2018c031006d002e325806a800b002c00240798c9601e2033c64b00cd01d603a8004810709f4002407f8c960d0a006c00d000901f6211800480db4b0c00240658fee001202fc6e70009016e315800480b31b84002404b8dd60012022c6e1008901264e09221137101163718037000a1b7400183cb14621d5400780358ac60222015c6eb010d008e7908064804315c4007401f8772082a002c005148d006637b903b1001001600c8a810062001200cc0190dba29fa00cc01f13f600142bc81250031007e002801f14aa159c007401f879e007c53092d10fea049c4e4816713c6203c1d2921925ed007e0ec80048037135c3504005806e001437183af15021544530856f00b62952002c6e9142229fc04986e31502006c4f183a505c61b4c052881b003e29540028a610ae2017a00fd29f0659006e53f802b03422954088856f24c229843db801b10363d045124019901e01f2005c0190016156c37586e10615002e37386eb048219741f683f30dc2006431483e507ee21b42358b850986002c0d6801f0d6a00840bf808d20b5007e16d82d907da19741f982d30dce1bac12083f70986002c18d81b3035a0f9402286e1233a226417a8f8d042e007c011803480331b9c3758241003200c62b5800e80331b9c1f286e100da28c42fb83ed00da0f9451880490dce) (ReplayFast.packedGroup 4 0xac003800913ce0034008861725e2007a008c0030d1a1a4c3488a5914fa009c762802521e204bc2188023041d00360038a4b0c2e000c002802b14ca2ae440e88150f92003c319846324ba17140b38a7d001a19840b482431dba285442e8b01139a11744d8400d800e000c5258a650c2e003c002802b157220543e4925d02ce136400489e710d621bc006816925e2090c76e8a14801b2ae440d87d30a4218cc55c881d0fae185c00185790bb61764005c1c9053e015c6954007800a0084000800300560024007800713b6002c0cb857313b2171491089e113a60dd4254803f1366040c8f9899c80170024010800713b6000c002802b0002003c34792fb0a023d242b983bd0082022c00640078006001400480210002003c2b9800b074a0ea400892fb0ab2003421c8006802328248f989a48017003c2b98003000a00ac00480210002002c318868f0c2e17ac40d876d0fa6171429080110b2e20bc2e78a510026012400a816e802717ac40e87d70efe1e9c2548ab508be185c2ed85d9002611fc2fd8ae0802b000c91089b906ea288a009c61708be005c23f84a301aa010c8e881728023000c002802b0d1e00240108001001617ac40d87d30a42207400787d70b8a1dfc0cb85730c6200445048a07141e137c91086b506ea28044db80470952)) (q (ReplayFast.packedGroup 2 0x6440d87f91016200c42f85210bd2147c2ed800a801b001c006859d14ed00360078007000a01ec00180050056001c525800913ce0034008863310d621bc30b801309ae137426d8a59244228a401d8f4108be207440d85db0bb217d43d387d70fa60dd423f8ab50a42273406a808104962032009c003000a) (ReplayFast.packedGroup 1 0x437180028003000c02580090006001401585790c2e001c437886b1496279c00689ff0d2a000417084d91572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26980 : (runProg 6 (evenMask 217) (s26980,get4 s26980 0) p26980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h46 h47 h52 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s26980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R (R Z4967 u15 15) u79 79),Z938,Z938⟩,⟨(R u65 Z1694 65),(R (R Z5739 u103 103) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4142,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1119,(R (R Z5053 u15 15) u79 79),Z1119,Z1119⟩,⟨(R Z1949 u46 46),Z5958,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2942 121),(R Z7479 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4398 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,Z5297,Z1299,Z1299⟩,⟨Z2213,Z6250,Z2213,Z2213⟩,Z3353⟩,⟨⟨(R u78 Z679 78),(R Z4692 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1447,(R Z5488 u114 114),Z1447,Z1447⟩,⟨Z2472,(R Z6518 u46 46),Z2472,Z2472⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R (R Z4996 u15 15) u79 79) u114 114),Z970,Z970⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5773 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2760 53),Z7182,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z244,(R Z4214 u106 106),Z244,Z244⟩,⟨Z1152,(R Z5132 u114 114),Z1152,Z1152⟩,⟨(R u47 Z1995 47),Z6030,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z3015 57),Z7599,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4542 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1338,Z5356,Z1338,Z1338⟩,⟨Z2258,Z6314,Z2258,Z2258⟩,Z3417⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4910 u15 15) u79 79) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,(R Z5541 u103 103),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6581,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4077 u15 15) u79 79) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z5802 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2833 117),(R Z7274 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4272 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1198,Z5177,Z1198,Z1198⟩,⟨Z2071,(R Z6086 u46 46),Z2071,Z2071⟩,⟨(R u128 Z3084 128),(R Z7723 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1379,Z5389,Z1379,Z1379⟩,⟨Z2295,Z6377,Z2295,Z2295⟩,Z3488⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4929 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1566,(R Z5667 u106 106),Z1566,Z1566⟩,⟨(R u52 Z2668 52),Z6719,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4104 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z5032 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5834,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),Z7425,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4322,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),Z5234,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6174,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u68 Z589 68),(R Z4651 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),Z5414,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2402 47),Z6454,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3545⟩,⟨⟨Z879,(R (R Z4947 u15 15) u79 79),Z879,Z879⟩,⟨(R u96 Z1638 96),(R Z5697 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2721 53),(R Z6870 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R (R Z4971 u15 15) u79 79),Z943,Z943⟩,⟨Z1712,(R Z5747 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2747 117),Z7071,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4166 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,Z5072,Z1126,Z1126⟩,⟨Z1965,Z5974,Z1965,Z1965⟩,⟨(R u121 Z2976 121),Z7513,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1310 u58 58),(R Z5302 u114 114),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2225,Z6258,Z2225,Z2225⟩,Z3372⟩,⟨⟨(R u78 Z683 78),Z4706,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1461,(R Z5494 u114 114),Z1461,Z1461⟩,⟨Z2493,Z6538,Z2493,Z2493⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z5001 u15 15) u79 79),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1788,(R (R Z5778 u106 106) u114 114),Z1788,Z1788⟩,⟨(R u117 Z2782 117),Z7197,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4234,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1161,(R Z5143 u103 103),Z1161,Z1161⟩,⟨Z2033,Z6046,Z2033,Z2033⟩,⟨(R u121 Z3029 121),(R Z7648 u46 46),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4556 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1342,(R Z5365 u103 103),Z1342,Z1342⟩,⟨Z2268,Z6330,Z2268,Z2268⟩,Z3424⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u62 Z1518 62),(R Z5560 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5807,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2847 117),Z7301,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,Z4288,Z334,Z334⟩,⟨(R Z1208 u32 32),(R Z5182 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2077 u103 103),Z6118,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7783 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4618,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,Z5396,Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z6402,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4933 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1581 96),(R Z5674 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u52 Z2673 52),Z6758,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4110 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1082,(R (R Z5037 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z5843,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),Z7438,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4346 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z5262 u103 103) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,Z6193,Z2140,Z2140⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z618,Z4670,Z618,Z618⟩,⟨Z1422,Z5430,Z1422,Z1422⟩,⟨(R u47 Z2407 47),Z6470,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3550⟩,⟨⟨Z888,(R (R Z4952 u15 15) u79 79),Z888,Z888⟩,⟨(R u96 Z1643 96),Z5702,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2726 53),Z6939,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,(R (R Z4975 u15 15) u79 79),Z956,Z956⟩,⟨Z1726,(R (R Z5755 u106 106) u114 114),Z1726,Z1726⟩,⟨(R u117 Z2752 117),Z7087,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4186,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1130,(R Z5082 u114 114),Z1130,Z1130⟩,⟨Z1973,Z5989,Z1973,Z1973⟩,⟨(R u57 Z3001 57),(R Z7527 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4488,Z440,Z440⟩,⟨Z1325,Z5309,Z1325,Z1325⟩,⟨Z2239,Z6274,Z2239,Z2239⟩,Z3378⟩,⟨⟨(R u78 Z687 78),Z4719,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1472 u61 61),Z5502,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u128 Z2497 128),Z6546,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4055 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z5783 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2808 53),(R Z7223 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4250,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1177,(R Z5148 u106 106),Z1177,Z1177⟩,⟨Z2045,Z6061,Z2045,Z2045⟩,⟨(R u121 Z3039 121),Z7692,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z535,(R Z4570 u106 106),Z535,Z535⟩,⟨Z1349,(R Z5369 u103 103),Z1349,Z1349⟩,⟨Z2276,Z6350,Z2276,Z2276⟩,Z3445⟩,⟨⟨(R u78 Z703 78),(R (R Z4920 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1532 78),(R Z5573 u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u52 Z2622 52),Z6634,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4090 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),Z5813,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2878 52),Z7400,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z341 4),Z4295,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),Z5189,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2081 u103 103),Z6130,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7819 u46 46),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4625 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R Z5403 u114 114),Z1392,Z1392⟩,⟨(R Z2345 u111 111),Z6414,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3505⟩,⟨⟨(R u65 Z840 65),(R (R Z4938 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),(R Z5681 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u52 Z2678 52),Z6787,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4120 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1093,Z1093⟩,⟨Z1924,(R Z5853 u114 114),Z1924,Z1924⟩,⟨(R u121 Z2931 121),Z7448,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4366,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),(R Z5270 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6206,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u78 Z631 78),(R Z4676 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1427 96),(R (R Z5458 u103 103) u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u47 Z2415 47),Z6494,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3570⟩,⟨⟨Z911,(R (R Z4957 u15 15) u79 79),Z911,Z911⟩,⟨(R u96 Z1649 96),(R (R Z5713 u103 103) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2732 53),Z6976,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R (R (R Z4992 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨Z1736,(R Z5765 u106 106),Z1736,Z1736⟩,⟨(R u53 Z2756 53),Z7123,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4194,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1136,Z5101,Z1136,Z1136⟩,⟨(R u47 Z1982 47),Z6002,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z3011 57),(R Z7557 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4510,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1331,Z5333,Z1331,Z1331⟩,⟨Z2243,Z6302,Z2243,Z2243⟩,Z3385⟩,⟨⟨(R u78 Z691 78),Z4727,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1496,(R (R Z5532 u103 103) u106 106),Z1496,Z1496⟩,⟨(R Z2502 u111 111),(R Z6554 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4067 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1817 u103 103),Z5792,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2819 53),Z7243,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4257,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1181,Z5158,Z1181,Z1181⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨(R u52 Z3060 52),Z7707,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4586 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1367,(R (R Z5376 u106 106) u114 114),Z1367,Z1367⟩,⟨(R Z2291 u106 106),Z6362,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3471⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4925 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5655 u103 103),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2661 u116 116),(R Z6658 u46 46),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4095 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R (R Z5028 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R Z5823 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2899 128),Z7412,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),Z5207,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2089 57),Z6145,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u68 Z581 68),Z4634,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,Z5408,Z1398,Z1398⟩,⟨(R u78 Z2378 78),Z6426,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3530⟩,⟨⟨(R u65 Z851 65),(R (R Z4943 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1605 u79 79),Z5692,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u52 Z2683 52),Z6831,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4130,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z5047 u15 15) u79 79),Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z5861 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2936 121),Z7461,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4378 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,(R Z5292 u114 114),Z1282,Z1282⟩,⟨(R u47 Z2195 47),Z6234,(R u47 Z2195 47),(R u47 Z2195 47)⟩,Z3337⟩,⟨⟨(R u78 Z635 78),(R Z4682 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1433 96),Z5474,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2454,Z6506,Z2454,Z2454⟩,Z3583⟩,⟨⟨(R Z916 u114 114),(R (R Z4961 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1653 96),(R (R Z5732 u103 103) u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2738 117),(R Z7012 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R (R (R Z4968 u15 15) u79 79) u103 103),Z940,Z940⟩,⟨(R u65 Z1698 65),(R (R Z5740 u103 103) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),Z7062,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4146 u103 103),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1123,(R (R Z5055 u15 15) u79 79),Z1123,Z1123⟩,⟨(R Z1950 u46 46),Z5962,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2943 121),Z7501,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4399 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,(R Z5298 u114 114),Z1300,Z1300⟩,⟨Z2217,Z6253,Z2217,Z2217⟩,Z3355⟩,⟨⟨(R u78 Z680 78),Z4694,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1448,Z5489,Z1448,Z1448⟩,⟨(R (R Z2480 u46 46) u64 64),Z6533,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z4997 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5774 u106 106) u114 114),Z1765,Z1765⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7190,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z249 u14 14),Z4222,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1155,Z5137,Z1155,Z1155⟩,⟨Z2000,Z6034,Z2000,Z2000⟩,⟨(R u121 Z3026 121),(R Z7601 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4550 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z5359,Z1339,Z1339⟩,⟨Z2264,Z6318,Z2264,Z2264⟩,Z3418⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1505,(R Z5543 u106 106),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6582,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4078 u15 15) u79 79) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1023,Z1023⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5803 u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2836 117),(R Z7279 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4274 u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R Z5178 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z6106,Z2072,Z2072⟩,⟨(R u128 Z3090 128),Z7735,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4606,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1381,Z5390,Z1381,Z1381⟩,⟨(R u47 Z2308 47),Z6378,(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3489⟩,⟨⟨(R u78 Z797 78),(R (R Z4930 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1568,(R Z5668 u106 106),Z1568,Z1568⟩,⟨(R u52 Z2669 52),Z6721,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4106 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z5033 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R Z5838 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),Z7428,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4326 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5251,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u68 Z590 68),(R Z4652 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1419 u32 32),Z5416,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2403 47),Z6458,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3546⟩,⟨⟨Z882,(R (R Z4948 u15 15) u79 79),Z882,Z882⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5698,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2722 53),Z6910,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,(R (R Z4972 u15 15) u79 79),Z948,Z948⟩,⟨Z1720,(R Z5749 u103 103),Z1720,Z1720⟩,⟨(R u117 Z2748 117),Z7072,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4175,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,Z5076,Z1127,Z1127⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),Z7517,(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1311 u58 58),Z5303,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2236 u111 111),Z6262,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3373⟩,⟨⟨(R u78 Z684 78),Z4707,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1464,(R Z5495 u114 114),Z1464,Z1464⟩,⟨(R u128 Z2494 128),Z6541,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z5779 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2783 117),Z7209,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4238,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1163,(R Z5144 u103 103),Z1163,Z1163⟩,⟨Z2034,Z6050,Z2034,Z2034⟩,⟨(R u121 Z3036 121),Z7654,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z517,(R Z4562 u106 106),Z517,Z517⟩,⟨Z1346,(R Z5366 u103 103),Z1346,Z1346⟩,⟨Z2273,(R Z6333 u46 46),Z2273,Z2273⟩,Z3425⟩,⟨⟨(R u78 Z700 78),(R (R Z4916 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1527 96),Z5569,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u52 Z2573 52),Z6610,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1836 4),Z5808,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2859,(R Z7339 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z335 4),(R Z4290 u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),Z5183,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2078 u103 103),Z6122,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7787 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,(R Z5397 u114 114),Z1389,Z1389⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R (R Z4934 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),Z5675,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u52 Z2674 52),Z6772,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4117 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1087,(R (R Z5038 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1907 117),Z5846,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),Z7439,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4350,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5263 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z619,Z4671,Z619,Z619⟩,⟨Z1423,(R (R Z5454 u103 103) u106 106),Z1423,Z1423⟩,⟨(R u47 Z2409 47),Z6474,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3563⟩,⟨⟨Z891,(R (R Z4954 u15 15) u79 79),Z891,Z891⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5704,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2728 53),Z6940,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z4976 u15 15) u79 79),Z958,Z958⟩,⟨Z1729,(R Z5756 u106 106),Z1729,Z1729⟩,⟨Z2753,(R Z7091 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),Z4187,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1132,Z5083,Z1132,Z1132⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨(R u57 Z3002 57),Z7533,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z450,(R Z4491 u114 114),Z450,Z450⟩,⟨Z1326,Z5311,Z1326,Z1326⟩,⟨(R Z2240 u111 111),(R Z6278 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3380⟩,⟨⟨(R u78 Z688 78),Z4720,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1473 u61 61),Z5505,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2498,Z6549,Z2498,Z2498⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1813 u103 103),(R Z5785 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2809 53),Z7227,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4251,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1178,(R Z5150 u106 106),Z1178,Z1178⟩,⟨Z2052,Z6062,Z2052,Z2052⟩,⟨(R u121 Z3040 121),(R Z7693 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4573 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1358,(R Z5370 u103 103),Z1358,Z1358⟩,⟨Z2278,Z6354,Z2278,Z2278⟩,Z3446⟩,⟨⟨(R u78 Z704 78),(R (R Z4921 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1534 78),(R Z5576 u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u52 Z2623 52),(R Z6638 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4091 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1044,(R (R Z5024 u15 15) u79 79),Z1044,Z1044⟩,⟨(R u68 Z1851 68),(R Z5817 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2883 u64 64),Z7401,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4296,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),Z5191,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2082,Z6134,Z2082,Z2082⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7833 u46 46),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4626 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R Z5404 u114 114),Z1393,Z1393⟩,⟨Z2346,Z6418,Z2346,Z2346⟩,Z3506⟩,⟨⟨(R u65 Z843 65),(R (R Z4940 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,(R Z5687 u114 114),Z1590,Z1590⟩,⟨(R u52 Z2679 52),(R Z6789 u46 46),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4122,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1098,Z1098⟩,⟨Z1928,(R Z5854 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2932 121),(R Z7449 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,Z4367,Z384,Z384⟩,⟨(R u121 Z1277 121),(R Z5273 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6210,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u78 Z632 78),(R Z4677 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1429,(R Z5459 u103 103),Z1429,Z1429⟩,⟨(R u47 Z2418 47),Z6498,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3575⟩,⟨⟨(R Z913 u114 114),(R (R Z4958 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5716 u103 103) u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2735 53),Z6995,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R (R Z4993 u15 15) u79 79),Z967,Z967⟩,⟨(R Z1760 u106 106),(R Z5767 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2757 53),(R Z7124 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z225,Z4198,Z225,Z225⟩,⟨Z1137,Z5108,Z1137,Z1137⟩,⟨Z1984,Z6006,Z1984,Z1984⟩,⟨(R u57 Z3012 57),Z7567,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z464,Z4511,Z464,Z464⟩,⟨Z1335,Z5339,Z1335,Z1335⟩,⟨Z2245,Z6306,Z2245,Z2245⟩,Z3386⟩,⟨⟨(R u78 Z692 78),(R (R Z4904 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1497,(R Z5534 u103 103),Z1497,Z1497⟩,⟨Z2507,Z6570,Z2507,Z2507⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z4073 u15 15) u79 79),Z88,Z88⟩,⟨(R u68 Z1004 68),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R Z5796 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2820 53),(R Z7244 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4258,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,Z5161,Z1182,Z1182⟩,⟨Z2067,Z6077,Z2067,Z2067⟩,⟨(R u52 Z3061 52),(R Z7708 u46 46),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4587 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1372,Z5382,Z1372,Z1372⟩,⟨(R Z2292 u106 106),Z6366,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3472⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z4926 u15 15) u79 79) u103 103),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R Z5656 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2662 u116 116),(R Z6673 u46 46),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4096 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z5029 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),(R Z5824 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 Z2900 128),Z7416,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),Z5218,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2091 57),Z6146,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z583 68),Z4638,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1403,Z5409,Z1403,Z1403⟩,⟨(R u78 Z2383 78),(R Z6434 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3531⟩,⟨⟨Z859,(R (R Z4944 u15 15) u79 79),Z859,Z859⟩,⟨(R u96 Z1635 96),(R Z5693 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u52 Z2684 52),Z6842,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3763⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,⟨Z1113,(R (R Z5048 u15 15) u79 79),Z1113,Z1113⟩,⟨(R Z1946 u46 46),Z5867,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2937 121),(R Z7464 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4381 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5293,Z1288,Z1288⟩,⟨(R u47 Z2196 47),Z6238,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3341⟩,⟨⟨Z644,(R Z4689 u114 114),Z644,Z644⟩,⟨Z1435,Z5476,Z1435,Z1435⟩,⟨(R u47 Z2459 47),Z6509,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3585⟩,⟨⟨Z917,(R (R Z4962 u15 15) u79 79),Z917,Z917⟩,⟨(R u1 Z1663 1),(R Z5735 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),(R Z7018 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R (R (R Z4969 u15 15) u79 79) u106 106),Z941,Z941⟩,⟨(R u65 Z1700 65),(R (R Z5742 u103 103) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),Z7068,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4150 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,Z5058,Z1124,Z1124⟩,⟨Z1961,Z5966,Z1961,Z1961⟩,⟨(R u121 Z2944 121),Z7502,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R Z5299 u114 114),Z1302,Z1302⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,Z3357⟩,⟨⟨(R u78 Z681 78),Z4698,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1450,Z5490,Z1450,Z1450⟩,⟨Z2491,Z6534,Z2491,Z2491⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4998 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R (R Z5775 u106 106) u114 114),Z1770,Z1770⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7191,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z250 u14 14),Z4226,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1156,(R Z5141 u103 103),Z1156,Z1156⟩,⟨Z2030,Z6042,Z2030,Z2030⟩,⟨(R u121 Z3027 121),Z7635,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z493,(R Z4551 u103 103),Z493,Z493⟩,⟨Z1340,(R (R Z5363 u103 103) u106 106),Z1340,Z1340⟩,⟨Z2266,Z6322,Z2266,Z2266⟩,Z3420⟩,⟨⟨(R u78 Z697 78),(R (R Z4913 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u62 Z1507 62),(R Z5550 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6586 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4079 u15 15) u79 79) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R Z5804 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),(R Z7283 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4282,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1205,(R Z5179 u114 114),Z1205,Z1205⟩,⟨Z2073,Z6110,Z2073,Z2073⟩,⟨(R u128 Z3097 128),Z7754,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4608,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1385,Z5393,Z1385,Z1385⟩,⟨(R u47 Z2310 47),Z6382,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3491⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1571,(R Z5669 u106 106),Z1571,Z1571⟩,⟨(R u52 Z2671 52),Z6725,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4108 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1070,(R (R Z5035 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u53 Z1891 53),(R Z5839 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2922 57),(R Z7430 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4330 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5260 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6186,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3307 128)⟩,⟨⟨(R u68 Z592 68),Z4655,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),Z5424,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2404 47),Z6462,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3547⟩,⟨⟨Z885,(R (R Z4949 u15 15) u79 79),Z885,Z885⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5699,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2724 53),Z6934,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,(R (R (R Z4973 u15 15) u79 79) u114 114),Z952,Z952⟩,⟨Z1723,(R Z5751 u103 103),Z1723,Z1723⟩,⟨(R u117 Z2749 117),Z7076,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4178,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,(R Z5077 u103 103),Z1128,Z1128⟩,⟨Z1971,Z5982,Z1971,Z1971⟩,⟨Z2999,(R Z7518 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1313 u58 58),Z5304,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2237 u111 111),Z6266,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3375⟩,⟨⟨(R u78 Z685 78),Z4708,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1469 u61 61),(R Z5498 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2495,Z6542,Z2495,Z2495⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,(R Z5780 u106 106),Z1791,Z1791⟩,⟨(R u117 Z2789 117),Z7220,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4242,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,(R Z5145 u103 103),Z1172,Z1172⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨(R u121 Z3037 121),(R Z7674 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4564 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1347,(R (R Z5367 u103 103) u114 114),Z1347,Z1347⟩,⟨Z2274,(R Z6334 u46 46),Z2274,Z2274⟩,Z3427⟩,⟨⟨(R u78 Z701 78),(R (R Z4917 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1528 96),Z5571,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u52 Z2576 52),(R Z6614 u46 46),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4086 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z5021 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5810,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2865 52),(R Z7384 u46 46),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4291 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,Z5184,Z1212,Z1212⟩,⟨(R Z2079 u103 103),Z6126,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7797,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4622,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,Z5399,Z1390,Z1390⟩,⟨(R Z2342 u111 111),Z6409,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3500⟩,⟨⟨(R u1 Z817 1),(R (R Z4936 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1584 96),Z5676,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u52 Z2675 52),Z6773,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4118 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5039 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z5847,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7440 u46 46),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z377 68),Z4354,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z5264 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6198,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4672,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1424,(R Z5456 u103 103),Z1424,Z1424⟩,⟨(R u47 Z2412 47),(R Z6478 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3566⟩,⟨⟨Z895,(R (R (R Z4955 u15 15) u79 79) u103 103),Z895,Z895⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5708 u103 103) u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2729 53),Z6949,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z4978 u15 15) u79 79),Z961,Z961⟩,⟨Z1734,(R Z5761 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2754 53),Z7107,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4188,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,Z5087,Z1134,Z1134⟩,⟨Z1975,Z5994,Z1975,Z1975⟩,⟨(R u57 Z3003 57),(R Z7535 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z456,Z4502,Z456,Z456⟩,⟨Z1328,Z5326,Z1328,Z1328⟩,⟨(R Z2241 u111 111),Z6294,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3382⟩,⟨⟨(R u78 Z689 78),Z4725,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,Z5507,Z1487,Z1487⟩,⟨(R u128 Z2499 128),Z6550,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4062 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R Z1814 u103 103),(R Z5787 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2810 53),Z7232,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z277,Z4252,Z277,Z277⟩,⟨Z1179,(R Z5153 u106 106),Z1179,Z1179⟩,⟨Z2053,Z6066,Z2053,Z2053⟩,⟨(R u121 Z3041 121),Z7699,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4575 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1359,(R Z5372 u103 103),Z1359,Z1359⟩,⟨(R Z2289 u106 106),Z6358,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3469⟩,⟨⟨Z758,(R (R Z4922 u15 15) u79 79),Z758,Z758⟩,⟨(R u96 Z1537 96),Z5583,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2639,Z6653,Z2639,Z2639⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4092 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R (R Z5025 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z5819,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2893 128),Z7405,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4298,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),Z5194,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u68 Z577 68),(R Z4627 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z5405 u114 114),Z1394,Z1394⟩,⟨(R Z2347 u111 111),Z6422,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3521⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4941 u15 15) u79 79) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,Z5689,Z1594,Z1594⟩,⟨(R u52 Z2680 52),Z6800,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4125,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1100,Z1100⟩,⟨Z1931,(R Z5856 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2933 121),Z7455,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,Z4368,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5276 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,Z3323⟩,⟨⟨(R u78 Z633 78),(R Z4678 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1431 96),(R Z5463 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 (R Z2423 u15 15) 47),Z6501,(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,Z3577⟩,⟨⟨(R Z914 u114 114),(R (R Z4959 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5718 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7009,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,(R (R Z4994 u15 15) u79 79),Z968,Z968⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5769 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7133 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z228,Z4206,Z228,Z228⟩,⟨Z1146,Z5114,Z1146,Z1146⟩,⟨(R u47 Z1985 47),Z6010,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z3013 57),Z7582,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4522 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1336,(R Z5352 u103 103),Z1336,Z1336⟩,⟨Z2254,Z6309,Z2254,Z2254⟩,Z3412⟩,⟨⟨(R u78 Z693 78),(R (R Z4905 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1498,(R Z5535 u103 103),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6577,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4074 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5797,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),Z7259,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4266,Z304,Z304⟩,⟨Z1183,Z5165,Z1183,Z1183⟩,⟨Z2068,Z6078,Z2068,Z2068⟩,⟨(R u52 Z3072 52),Z7712,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨Z1373,Z5383,Z1373,Z1373⟩,⟨Z2293,Z6370,Z2293,Z2293⟩,Z3475⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4927 u15 15) u79 79) u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1553,(R Z5665 u106 106),Z1553,Z1553⟩,⟨(R Z2663 u116 116),(R Z6674 u46 46),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4098 u15 15) u79 79) u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z5827 u114 114),Z1871,Z1871⟩,⟨(R u128 Z2905 128),Z7423,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4312,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),Z5221,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2093 57),Z6150,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u68 Z586 68),Z4646,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1404,Z5411,Z1404,Z1404⟩,⟨(R u78 Z2389 78),Z6450,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3534⟩,⟨⟨Z864,(R (R Z4945 u15 15) u79 79),Z864,Z864⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5694 u114 114),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u52 Z2689 52),Z6850,(R u52 Z2689 52),(R u52 Z2689 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4134,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R (R Z5050 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1947,Z5914,Z1947,Z1947⟩,⟨(R u121 Z2938 121),Z7468,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4382 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1294,Z5294,Z1294,Z1294⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,Z3351⟩,⟨⟨Z645,(R Z4690 u114 114),Z645,Z645⟩,⟨(R u96 Z1439 96),Z5481,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2461 47),Z6510,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3586⟩,⟨⟨Z922,(R (R Z4963 u15 15) u79 79),Z922,Z922⟩,⟨(R u65 Z1689 65),(R Z5737 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),(R Z7023 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,(R (R Z4970 u15 15) u79 79),Z942,Z942⟩,⟨Z1706,(R Z5746 u103 103),Z1706,Z1706⟩,⟨(R u117 Z2745 117),Z7070,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4158,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1125,Z5059,Z1125,Z1125⟩,⟨Z1963,Z5970,Z1963,Z1963⟩,⟨(R u121 Z2945 121),Z7506,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R Z5300 u114 114),Z1305,Z1305⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,Z3359⟩,⟨⟨(R u78 Z682 78),Z4705,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1459,Z5493,Z1459,Z1459⟩,⟨(R u128 Z2492 128),Z6537,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4999 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,(R (R Z5776 u106 106) u114 114),Z1787,Z1787⟩,⟨(R u53 Z2763 53),Z7196,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z4228,Z251,Z251⟩,⟨Z1160,(R (R Z5142 u103 103) u114 114),Z1160,Z1160⟩,⟨Z2032,Z6044,Z2032,Z2032⟩,⟨(R u121 Z3028 121),Z7637,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4552 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1341,(R Z5364 u103 103),Z1341,Z1341⟩,⟨Z2267,Z6326,Z2267,Z2267⟩,Z3422⟩,⟨⟨(R u78 Z698 78),(R (R Z4914 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u62 Z1509 62),Z5559,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1833 4),(R Z5806 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),Z7295,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4286,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z5180 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,Z6114,Z2076,Z2076⟩,⟨(R Z3102 u116 116),Z7770,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u4 Z557 4),Z4612,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1386,Z5394,Z1386,Z1386⟩,⟨Z2313,(R Z6386 u46 46),Z2313,Z2313⟩,Z3493⟩,⟨⟨(R u78 Z799 78),(R (R Z4932 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1580 96),Z5673,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u52 Z2672 52),Z6740,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4109 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5842 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),Z7434,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4338,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),(R Z5261 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z599,Z4659,Z599,Z599⟩,⟨(R u96 Z1421 96),Z5427,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u47 Z2406 47),Z6466,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3548⟩,⟨⟨Z887,(R (R Z4951 u15 15) u79 79),Z887,Z887⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5701,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2725 53),Z6935,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R (R Z4974 u15 15) u79 79),Z954,Z954⟩,⟨Z1724,(R Z5753 u106 106),Z1724,Z1724⟩,⟨(R u117 Z2751 117),(R Z7078 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4185,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,Z5081,Z1129,Z1129⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨(R u57 Z3000 57),Z7525,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,Z4480,Z436,Z436⟩,⟨Z1317,Z5306,Z1317,Z1317⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3376⟩,⟨⟨(R u78 Z686 78),Z4718,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1470 u61 61),Z5500,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u128 Z2496 128),Z6545,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4054 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1799,(R Z5782 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2807 53),Z7221,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4249,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1176,(R Z5147 u103 103),Z1176,Z1176⟩,⟨Z2044,Z6058,Z2044,Z2044⟩,⟨(R u121 Z3038 121),Z7689,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z529,(R (R Z4566 u106 106) u114 114),Z529,Z529⟩,⟨Z1348,(R Z5368 u103 103),Z1348,Z1348⟩,⟨Z2275,(R Z6336 u46 46),Z2275,Z2275⟩,Z3430⟩,⟨⟨(R u78 Z702 78),(R (R Z4918 u15 15) u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5572 u114 114),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2585 u58 58),Z6630,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4088 u15 15) u79 79),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1041 53),(R (R Z5022 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5811,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2866 52),Z7399,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4292 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),Z5186,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2080 u103 103),Z6129,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7804 u46 46),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4624,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,Z5402,Z1391,Z1391⟩,⟨(R Z2344 u111 111),Z6410,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3501⟩,⟨⟨Z833,(R (R Z4937 u15 15) u79 79),Z833,Z833⟩,⟨(R u96 Z1586 96),Z5680,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u52 Z2677 52),Z6781,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4119 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R (R Z5041 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 Z1917 117),Z5849,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2930 121),Z7447,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4358,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),(R Z5267 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6202,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4674 u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1425 96),(R Z5457 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u47 Z2413 47),Z6493,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3568⟩,⟨⟨Z901,(R (R (R Z4956 u15 15) u79 79) u106 106),Z901,Z901⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5710 u103 103) u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2731 53),Z6965,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,(R (R (R Z4991 u15 15) u79 79) u103 103),Z964,Z964⟩,⟨Z1735,(R Z5764 u106 106),Z1735,Z1735⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7122,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z218 65),Z4190,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,Z5088,Z1135,Z1135⟩,⟨Z1976,Z5998,Z1976,Z1976⟩,⟨(R u57 Z3010 57),Z7540,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4509,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1330,(R Z5329 u103 103),Z1330,Z1330⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u78 Z690 78),Z4726,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1495,Z5531,Z1495,Z1495⟩,⟨(R u128 Z2500 128),(R Z6553 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R Z5790 u114 114),Z1815,Z1815⟩,⟨(R u53 Z2817 53),Z7242,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4254,Z281,Z281⟩,⟨Z1180,(R Z5156 u106 106),Z1180,Z1180⟩,⟨Z2055,Z6070,Z2055,Z2055⟩,⟨Z3052,(R Z7701 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z543,(R Z4579 u106 106),Z543,Z543⟩,⟨Z1363,(R Z5375 u106 106),Z1363,Z1363⟩,⟨(R Z2290 u106 106),Z6361,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3470⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4923 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5585,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2660 u116 116),Z6654,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4094 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R (R Z5026 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z5822,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2894 128),(R Z7407 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4302,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),(R Z5202 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨(R u68 Z580 68),(R Z4628 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,(R Z5407 u114 114),Z1396,Z1396⟩,⟨Z2376,Z6425,Z2376,Z2376⟩,Z3527⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,Z5690,Z1597,Z1597⟩,⟨(R u52 Z2681 52),Z6823,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4126,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1101,Z1101⟩,⟨Z1937,(R Z5859 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2934 121),(R Z7457 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5285,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),(R Z6218 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3331⟩,⟨⟨(R u78 Z634 78),(R Z4679 u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1432 96),(R Z5465 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 (R Z2426 u15 15) 47),Z6502,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,Z3582⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4960 u15 15) u79 79) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5728 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2737 117),Z7010,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z4995 u15 15) u79 79),Z969,Z969⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5770 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2759 53),(R Z7159 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z238,(R Z4210 u103 103),Z238,Z238⟩,⟨Z1151,Z5131,Z1151,Z1151⟩,⟨(R u47 Z1986 47),(R Z6014 u46 46),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z3014 57),(R Z7584 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4526 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1337,Z5354,Z1337,Z1337⟩,⟨Z2256,Z6310,Z2256,Z2256⟩,Z3413⟩,⟨⟨(R u78 Z694 78),(R (R Z4907 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1499,(R (R Z5536 u103 103) u114 114),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6578,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4076 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5801,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2822 53),(R Z7261 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4270 u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1186,(R Z5166 u114 114),Z1186,Z1186⟩,⟨Z2070,Z6082,Z2070,Z2070⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7719 u46 46),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4600 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1375,Z5386,Z1375,Z1375⟩,⟨(R Z2294 u106 106),Z6374,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3477⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4928 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1564,(R (R Z5666 u106 106) u114 114),Z1564,Z1564⟩,⟨(R u52 Z2667 52),Z6716,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z5031 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z5831,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2908 u116 116),Z7424,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),Z4314,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z6154 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u68 Z587 68),Z4648,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,Z5412,Z1410,Z1410⟩,⟨(R (R Z2395 u106 106) u126 126),Z6453,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3540⟩,⟨⟨Z869,(R (R (R Z4946 u15 15) u79 79) u114 114),Z869,Z869⟩,⟨(R u96 Z1637 96),(R Z5695 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u52 Z2690 52),Z6858,(R u52 Z2690 52),(R u52 Z2690 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4135,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R (R Z5051 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z5954,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7475 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4390,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z5295,Z1296,Z1296⟩,⟨(R u47 Z2207 47),Z6246,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3352⟩,⟨⟨(R Z651 u79 79),(R Z4691 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1444,(R Z5482 u114 114),Z1444,Z1444⟩,⟨(R u47 Z2463 47),Z6514,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3589⟩,⟨⟨Z935,(R (R Z4965 u15 15) u79 79),Z935,Z935⟩,⟨(R u65 Z1692 65),(R (R Z5738 u103 103) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),Z7038,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26980 ok26980)
