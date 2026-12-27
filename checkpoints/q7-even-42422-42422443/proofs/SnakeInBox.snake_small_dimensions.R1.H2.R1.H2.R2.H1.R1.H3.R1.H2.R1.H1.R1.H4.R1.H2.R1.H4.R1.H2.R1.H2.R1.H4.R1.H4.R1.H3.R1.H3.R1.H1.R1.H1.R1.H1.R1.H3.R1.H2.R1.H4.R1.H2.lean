import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s32149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483354682) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 136354072559706) (lf 11611234443) (lf 11611234443)) (node (lf 5302181903) (lf 1044959920871243838) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488242360368) (lf 8117360113933724549152) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112709673787531) (lf 125354929586206) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695672361) (lf 1035941170838765646) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211594469526) (lf 7674584201973245181964) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104127525053) (lf 8560226090190170095654) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959676955) (lf 8043618181331607306286) (lf 3959676955) (lf 3959676955)) (node (lf 139100906021037) (lf 1022401787338113038) (lf 139100906021037) (lf 139100906021037)) (node (lf 12913288357932064948254) (lf 8117360104038119899150) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3457325) (lf 1153035866970128452) (lf 3457325) (lf 3457325))) (node (node (lf 6509830161) (lf 1035953265466703926) (lf 6509830161) (lf 6509830161)) (node (lf 5436416069) (lf 1022438072430329888) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 8117504223624242528278) (lf 893027) (lf 893027)) (lf 3391845))) (node (node (node (lf 106663500660870) (lf 17046683653) (lf 106663500660870) (lf 106663500660870)) (node (lf 97318390292621) (lf 138553901154406) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1022435876628267088) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 7231979448788838760480) (lf 1859763) (lf 1859763))) (node (node (lf 113810124972175) (lf 963857188119035934) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685090995) (lf 1026940568519573594) (lf 12685090995) (lf 12685090995)) (node (lf 6107586587) (lf 7674692288364302270476) (lf 6107586587) (lf 6107586587)) (node (lf 141304291885304) (lf 1153029268558086192) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6241345549) (lf 7896134300734210031662) (lf 6241345549) (lf 6241345549)) (node (lf 140200551866543) (lf 1022401787874983958) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1153049057485979662) (lf 1892579) (lf 1892579)) (lf 3211577)) (node (node (lf 10773096719422698307588) (lf 918836586081779770) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 140752723410980) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 8117306067439661121562) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 598033) (lf 117656804786262) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 963882476886474828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 6124958620587021942796) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8560226086891635212320) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 783720899605282860) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 1144040757645852768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 1153042460281896972) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 7969930289725995352120) (lf 3326217) (lf 3326217))) (node (node (lf 2214846479) (lf 1135002771931267118) (lf 2214846479) (lf 2214846479)) (node (lf 11953832472922519257092) (lf 140752723296278) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 8117288050842128351254) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 8486285992611741450374) (lf 1144016568389992506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 1022421580829409328) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8560136011600552755226) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 95668115193886) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 9150621000632472748108) (lf 131404458762415) (lf 131404458762415)) (node (lf 1777861) (lf 7674539165976971395084) (lf 1777861) (lf 1777861)) (node (lf 1040507) (lf 7674728330355460833316) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1022405085738827788) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272543) (lf 8559982882616152113166) (lf 6510272543) (lf 6510272543)) (node (lf 3326231) (lf 8117504244514963456060) (lf 3326231) (lf 3326231))) (node (node (lf 105014166282391) (lf 16912449590) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217821732469624815622) (lf 1022438072027676698) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 7969822184643240591382) (lf 66528037642341) (lf 66528037642341)) (lf 3293529)) (node (node (lf 11879653543) (lf 126457662455886) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1022438074040942648) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 7010501426313609642016) (lf 8523735119) (lf 8523735119)) (lf 10604306462)))) (node (node (node (node (lf 548871) (lf 13825531982) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 15435874400) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1022431477776384068) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 7010591498306157215776) (lf 958547) (lf 958547))) (node (node (lf 112159850864778) (lf 138549069316126) (lf 112159850864778) (lf 112159850864778)) (node (lf 11216124826914660876304) (lf 1026933972255146062) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900407449987498056) (lf 7674593209172499939340) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1139548160517701820) (lf 6936804530807277813808) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 120407194820747) (lf 113261375242286) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576148527) (lf 1022413881966198798) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321697) (lf 7674692289463813898254) (lf 6510321697) (lf 6510321697)) (node (lf 3457327) (lf 1153035867104346182) (lf 3457327) (lf 3457327))) (node (node (lf 1319070) (lf 113262180548666) (lf 1319070) (lf 1319070)) (node (lf 7047094345) (lf 140754333990944) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1153042460952985622) (lf 909355) (lf 909355)) (lf 3408231))) (node (node (node (lf 1105927) (lf 981896878013235276) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 17046683760) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 140754334384208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 8117423164328507850784) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198828687) (lf 981871587702292510) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548467) (lf 8486529214475047567450) (lf 1548467) (lf 1548467)) (node (lf 121510733373595) (lf 1153024868095590412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 8560226095687728234544) (lf 3195139) (lf 3195139))) (node (node (lf 6241624097) (lf 9150512897748741242926) (lf 6241624097) (lf 6241624097)) (node (lf 139650796044462) (lf 1022413882503069718) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 7010456384819777716246) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 11611185315) (lf 927843785336537146) (lf 11611185315) (lf 11611185315)) (node (lf 13893214411) (lf 1022421580158320678) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 6936768489915630878746) (lf 2056363) (lf 2056363)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 119855828041818) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 8486484170782192386124) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 5682272791614206427148) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466033208) (lf 8560280130087163756576) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5436219409) (lf 7527109346167288709164) (lf 5436219409) (lf 5436219409)) (node (lf 1405154423445192728) (lf 9150621013826612281444) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389369933) (lf 6124994650483552600078) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 1153040264211398712) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 981886979388424246) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 1022408385213284378) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 7010501420816051503126) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)) (node (node (lf 1384489) (lf 117661435084876) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 1022435874480783408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 7674728324857902694426) (lf 16980484301) (lf 16980484301)) (lf 3473789))) (node (node (node (lf 10403045515) (lf 9297942726354516951070) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 963883576398102606) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401671) (lf 1153006176397639692) (lf 5973401671) (lf 5973401671)) (node (lf 2089211) (lf 6936768496512700645414) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 9298077842039919706156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029098) (lf 1022418279878557708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107619407) (lf 6936696425724523053070) (lf 6107619407) (lf 6107619407)) (node (lf 3277089) (lf 1153040264479834172) (lf 3277089) (lf 3277089))) (node (node (lf 105014032031887) (lf 1135019264605519926) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023044291) (lf 1022407286104293408) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 7231970436092025864214) (lf 136904835916005) (lf 136904835916005)) (lf 3440987)) (node (node (lf 12416524453) (lf 139651802185806) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 1022421581634715708) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 1153011675298037792) (lf 16040911055) (lf 16040911055)) (lf 1026907585519583262)))) (node (node (node (node (lf 286739) (lf 14630838362) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 17046683744) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416656582) (lf 140752723673156) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811091) (lf 8560118000500578123808) (lf 811091) (lf 811091))) (node (node (lf 43433863553039) (lf 918821192918990878) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318457409680) (lf 1026938369496318038) (lf 97318457409680) (lf 97318457409680)) (node (lf 103972048137830297584074776) (lf 7231916387398939181068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140754603163886) (lf 7969840213335401267248) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 119857371897994) (lf 125356003328046) (lf 119857371897994) (lf 119857371897994)) (node (lf 69823216705583) (lf 1022425976594284558) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 1153025967741452302) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244337) (lf 1153040265822011472) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1022420480512458788) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 6789122479731647971354) (lf 1958125) (lf 1958125)) (lf 3211625))) (node (node (node (lf 581639) (lf 113258758144078) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 7896134317226884448332) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858317001) (lf 140754334449752) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 7674728328156437577760) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581174406) (lf 86868935573534) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1515685) (lf 1144034160576168026) (lf 1515685) (lf 1515685)) (node (lf 9224362949183415074970) (lf 1153029266142167052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 1153040263674527792) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454295) (lf 963865985285799982) (lf 18144022454295) (lf 18144022454295)) (node (lf 1597507) (lf 1022424877619511318) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 1153006177068728342) (lf 130307766132933) (lf 130307766132933)) (lf 3522875)) (node (node (lf 1026915284316102818) (lf 9371909862027747311674) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893198019) (lf 1130517866820010022) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 1153018271965249562) (lf 8389533805) (lf 8389533805)) (lf 3252619))) (node (node (node (lf 1384593) (lf 136347495694343) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1026932871938179148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 141303956054201) (lf 7674593222366639472676) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14026940559) (lf 113261241024556) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 9298276031209849946212) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 8117243010447808053262) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 8117423179721670639676) (lf 3260687) (lf 3260687))) (node (node (lf 34636696838159) (lf 13825065014) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 1130506870898262042) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 8117315072439892623382) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3490125)) (node (node (lf 7046766631) (lf 13691125836) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 140752723509296) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 8117504225823265783834) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 13624369291) (lf 1026907583170396190) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 9298122896727891165262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 7010483400919983849484) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 8117396146029278461990) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 117658348609670) (lf 94565516967980) (lf 117658348609670) (lf 117658348609670)) (node (lf 9224227823600260169882) (lf 1022425976460066828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107553823) (lf 8560009904213916385294) (lf 6107553823) (lf 6107553823)) (node (lf 3309861) (lf 7969930293024530235454) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187414) (lf 117654187327542) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8486466154191170060422) (lf 1022420480244023328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 8117414151631694954518) (lf 136904835899593) (lf 136904835899593)) (lf 3162463)) (node (node (lf 15637881001) (lf 14362214486) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1022438074309378108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040714415) (lf 7010510433512864399392) (lf 16040714415) (lf 16040714415)) (lf 95666571755566)))) (node (node (node (node (lf 1597575) (lf 917509) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 138553766936676) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416623758) (lf 1022438074980466758) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056419) (lf 7969840204539308245024) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590043142) (lf 927828391100006430) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959873587) (lf 1144031961552781398) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 7674674273965792755724) (lf 16711885001) (lf 16711885001)) (node (lf 140204511707326) (lf 1153025970023153712) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 2214813709) (lf 138550143057966) (lf 2214813709) (lf 2214813709)) (node (lf 69823216672799) (lf 1022438071222370318) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944727638820388896) (lf 8560226076996030562318) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 1153042465382170712) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1022435873675477028) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 7969714100451206758426) (lf 1941675) (lf 1941675)) (lf 3539307))) (node (node (node (lf 1630343) (lf 981902375571374166) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 8486430127586663841868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 140754334482524) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 8117459193125526880288) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731791) (lf 9150611968144450551838) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 1135032458745249888) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725987057755) (lf 1153035863212032012) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 1153024871048380472) (lf 3211529) (lf 3211529))) (node (node (lf 18144022421519) (lf 9371927869829187059758) (lf 18144022421519) (lf 18144022421519)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 1044961022799544484) (lf 6936696430122569564182) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 9371927876426256826426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1044959919260631078) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 7010609509406131847194) (lf 7315693645) (lf 7315693645)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1135033558995271782) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1144026463994642508) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810643) (lf 6493947545257412608012) (lf 1810643) (lf 1810643)) (node (lf 140754200232120) (lf 7674692301558441803812) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 9372063008604333998182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523620443) (lf 6493947546356924235790) (lf 8523620443) (lf 8523620443)) (node (lf 3211543) (lf 8117450201319434911804) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615255) (lf 15301640246) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630687899719) (lf 936833391532834842) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 8117360108436166410262) (lf 66527500755045) (lf 66527500755045)) (lf 3342673)) (node (node (lf 3825606697) (lf 117661569302606) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 1022424879901212728) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584210991) (lf 1153040262198132762) (lf 7584210991) (lf 7584210991)) (lf 113258757996549))) (node (node (node (lf 5167521805) (lf 113260301500446) (lf 5167521805) (lf 5167521805)) (node (lf 1450033) (lf 9150566958536455831630) (lf 1450033) (lf 1450033)) (node (lf 118761685926086) (lf 8117288045344570212364) (lf 118761685926086) (lf 118761685926086)) (node (lf 114852565098911132447113276) (lf 7674701309857208188966) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825475609) (lf 981880382318624814) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 1130524462145044492) (lf 8389107771) (lf 8389107771)) (node (lf 8523538463) (lf 8117315068041846112270) (lf 8523538463) (lf 8523538463)) (node (lf 3227943) (lf 1153040264614051902) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 125351037239350) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1022424878290599968) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 8560145016600784257046) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342687)) (node (node (lf 3959808043) (lf 14630518874) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 1022424880303865918) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454063665) (lf 6936768493214165762080) (lf 62129454063665) (lf 62129454063665)) (lf 95666572099630))))) (node (node (node (node (node (lf 155653) (lf 102263641866298) (lf 155653) (lf 155653)) (node (lf 11745452195) (lf 138553095848026) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 140752723623998) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312604388730732592) (lf 8560081971703559094304) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552835723) (lf 126454441230366) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695672337) (lf 113257214640206) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 8117306059743079727116) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910172) (lf 1153035864956862502) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107160603) (lf 837765194645454894) (lf 6107160603) (lf 6107160603)) (node (lf 16980091053) (lf 1022405085873045518) (lf 16980091053) (lf 16980091053)) (node (lf 12913288354633530064926) (lf 1153018271159943182) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3359023) (lf 1153042464039993412) (lf 3359023) (lf 3359023))) (node (node (lf 10625756950164884619280) (lf 1117019159478976566) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286981) (lf 1130524463487221792) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 8560226081394077073430) (lf 892971) (lf 892971)) (lf 3424613))) (node (node (node (lf 106501) (lf 17046683655) (lf 106501) (lf 106501)) (node (lf 103915460059301) (lf 139653412798566) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192783) (lf 1022438075651555408) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7305766425083811184672) (lf 1728691) (lf 1728691))) (node (node (lf 96217938911371) (lf 9371909846634584522782) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416606373) (lf 119854284406874) (lf 12416606373) (lf 12416606373)) (node (lf 6107521051) (lf 7969840193544191967244) (lf 6107521051) (lf 6107521051)) (node (lf 17249059068) (lf 1153030368069730352) (lf 17249059068) (lf 17249059068))) (node (node (lf 6241624091) (lf 8043708253324154880046) (lf 6241624091) (lf 6241624091)) (node (lf 140200551866527) (lf 1022405086409916438) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859779) (lf 5903651740395191353366) (lf 1859779) (lf 1859779)) (lf 3227961)) (node (node (lf 88255274378863047984037892) (lf 7896134307331279798330) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1022413883576811558) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1153011674895384602) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 335897) (lf 1117010364392734806) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 963882477960216652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 7010402336126691033100) (lf 6107619411) (lf 6107619411)) (node (lf 66527500640313) (lf 1153035864554209312) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957261) (lf 11543167020) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 138546787516512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057741) (lf 1153049057351761932) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178765) (lf 8117504242315940200504) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1144009971320225838) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1022405086678351898) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 8560009908611962896406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 1035920284480454790) (lf 9150611983537613340730) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132727140365) (lf 1022424879364341808) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 1153024869035114522) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 10403029131) (lf 783713203023888414) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 9298276018015710412876) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810629) (lf 7969687071156861091852) (lf 1810629) (lf 1810629)) (node (lf 1007707) (lf 7969876235535350530084) (lf 1007707) (lf 1007707))) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 1022407284762116108) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523620431) (lf 1153006176531857422) (lf 8523620431) (lf 8523620431)) (node (lf 3490077) (lf 8560226102284798001212) (lf 3490077) (lf 3490077))) (node (node (lf 105014166282383) (lf 17046683702) (lf 105014166282383) (lf 105014166282383)) (node (lf 118211393167559) (lf 1130524463084568602) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227497) (lf 8117396137233185439766) (lf 62129454227497) (lf 62129454227497)) (lf 3342681)) (node (node (lf 12416524455) (lf 13825343566) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 1130524465097834552) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 7231862355198526914592) (lf 8523735087) (lf 8523735087)) (lf 927828393717252126)))) (node (node (node (node (lf 155659) (lf 14362402902) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 917600) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1022435875822960708) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 7674674284960909033504) (lf 958515) (lf 958515))) (node (node (lf 112161729912970) (lf 139648580960286) (lf 112161729912970) (lf 112161729912970)) (node (lf 97318524526761) (lf 981902372954128470) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438467608) (lf 8560036924712169029644) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 1153022671488221232) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 117659421818926) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 1022418280012775438) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 8560136005003482988558) (lf 6510288977) (lf 6510288977)) (node (lf 3522863) (lf 1153040265150922822) (lf 3522863) (lf 3522863))) (node (node (lf 10805821584) (lf 117660227125306) (lf 10805821584) (lf 10805821584)) (node (lf 7047159881) (lf 1022408385884373028) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 1153049058022850582) (lf 811051) (lf 811051)) (lf 3424615))) (node (node (node (lf 122887) (lf 112159246516300) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 138555109113976) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 1022438076188426328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 8560145022098342395936) (lf 8389566565) (lf 8389566565))) (node (node (lf 6420178585566483398790) (lf 9371927861033094037534) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466533) (lf 1026940569324912730) (lf 1466533) (lf 1466533)) (node (lf 1126020867820241098) (lf 7674701295563557027852) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293443) (lf 1153035865627951152) (lf 3293443) (lf 3293443))) (node (node (lf 6241624077) (lf 9371873826633658515502) (lf 6241624077) (lf 6241624077)) (node (lf 139650796044446) (lf 1022418280549646358) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280644) (lf 7674539171474529533974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 15369281699) (lf 9371873833230728282170) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 1022424878693253158) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 7010555466210603302938) (lf 1663147) (lf 1663147)) (lf 3391859))) (node (node (node (lf 1187975) (lf 125351037239303) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 981896876469731404) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 5903633720499123699724) (lf 1728707) (lf 1728707)) (node (lf 13872496543862660726840) (lf 1153042461624074272) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956877) (lf 8043618180232095678508) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262794264) (lf 9298194966416557129828) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832853197) (lf 6493929531958414721038) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 1153042463234687032) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870927) (lf 102261024309302) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840311491) (lf 1022413882771505178) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 6936723451720333836310) (lf 131407143297191) (lf 131407143297191)) (lf 3342663)) (node (node (lf 2751782949) (lf 119860458373196) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 1022438073504071728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 8117450182627737239578) (lf 16980484269) (lf 16980484269)) (lf 3539325))) (node (node (node (lf 11476787339) (lf 10603642910) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 8412679181188222074958) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973401623) (lf 6493974566855176880140) (lf 5973401623) (lf 5973401623)) (node (lf 2056411) (lf 7674638259462424887334) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279848181766) (lf 927836087681400876) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224227824150620029082) (lf 1022420478901846028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523571287) (lf 7010483402019495477262) (lf 8523571287) (lf 8523571287)) (node (lf 3178789) (lf 8560280145480326545468) (lf 3178789) (lf 3178789))) (node (node (lf 105014031999119) (lf 963883575726948406) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023109831) (lf 1022408385615937568) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659625) (lf 7305757412386998288406) (lf 128108608659625) (lf 128108608659625)) (lf 3473755)) (node (node (lf 15637749925) (lf 119861129461846) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1022424880169648188) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 6494001599448057430048) (lf 16040911023) (lf 16040911023)) (lf 1035914784774340638)))) (node (node (node (node (lf 548883) (lf 786437) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 126459138850916) (lf 33538393350181) (lf 33538393350181)) (node (lf 936862535504150670) (lf 140754334285892) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 811059) (lf 1153022670414479392) (lf 811059) (lf 811059))) (node (node (lf 81604190059559036492267526) (lf 9298077834343338311710) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318457376912) (lf 1035945568885276758) (lf 97318457376912) (lf 97318457376912)) (node (lf 12691900407449987383320) (lf 7674638245168773726220) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153061709118554302) (lf 8117414165925346115632) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 119859250970779) (lf 126455514972206) (lf 119859250970779) (lf 119859250970779)) (node (lf 69823216705567) (lf 1022431474152505358) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332555800609) (lf 8117459183229922230286) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260721) (lf 8560280156475442823248) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1022424878559035428) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 6936696432321592819738) (lf 1941731) (lf 1941731)) (lf 3359083))) (node (node (node (lf 1171591) (lf 113258758275150) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 8043708269816829296716) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858316945) (lf 1044959922884509788) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147447) (lf 8117450185926272122912) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574514024582) (lf 1134993975838244894) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1548453) (lf 9298276025712291807322) (lf 1548453) (lf 1548453)) (node (lf 1126020317460381850) (lf 8117459182130410602508) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 1153042462697816112) (lf 3547567) (lf 3547567))) (node (node (lf 18144022454287) (lf 981880382721572910) (lf 18144022454287) (lf 18144022454287)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 6125039690877872898070) (lf 128108474179749) (lf 128108474179749)) (lf 3277119)) (node (node (lf 1368103) (lf 981886979791339578) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1022435873809694758) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 7674674281662374150170) (lf 7584194637) (lf 7584194637)) (lf 3375481))) (node (node (node (lf 1646737) (lf 139647037456480) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1035940071327137868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836819) (lf 7969669056758351577100) (lf 14832836819) (lf 14832836819)) (node (lf 136904835801273) (lf 7674638258362913259556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715085) (lf 117659287601196) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 9372063007504822370404) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553297944780) (lf 1153003977508569102) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293455) (lf 8560145037491505184828) (lf 3293455) (lf 3293455))) (node (node (lf 2080563215) (lf 14362001462) (lf 2080563215) (lf 2080563215)) (node (lf 15369609413) (lf 1022421579353014298) (lf 15369609413) (lf 15369609413)) (node (lf 1071983720075411622) (lf 1153012774138593302) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178833)) (node (node (lf 3288670245) (lf 136353133035596) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 140754334122032) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 8560226083593100328986) (lf 7584211047) (lf 7584211047)) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 102265185058846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 9371909873022863589454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 7231844329804901122060) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 1153022670817132582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797335) (lf 1135001672419639340) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 1022431474018287628) (lf 1548349) (lf 1548349)) (node (lf 8523571231) (lf 1153009475066789902) (lf 8523571231) (lf 8523571231)) (node (lf 3326245) (lf 8117504245614475083838) (lf 3326245) (lf 3326245))) (node (node (lf 855771900802187406) (lf 119853210615862) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8486466157489772093574) (lf 1130506871300915232) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129425608) (lf 8560136009401529499670) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244383)) (node (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130524465366270012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712428351662) (lf 7674593220167616217120) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11677319173)))) (node (node (node (node (lf 1335435) (lf 917511) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 139653278580836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071970524325265550) (lf 1044959921408114758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056403) (lf 8117414157129253093408) (lf 2056403) (lf 2056403))) (node (node (lf 96216999387275) (lf 927828392173748254) (lf 96216999387275) (lf 96216999387275)) (node (lf 1532083) (lf 8486529212276024311894) (lf 1532083) (lf 1532083)) (node (lf 136354006221000) (lf 8117396131735627300876) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304359002361) (lf 7674728336952530599984) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 4093911067) (lf 139649654702126) (lf 4093911067) (lf 4093911067)) (node (lf 69823216607263) (lf 1044959917650018318) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1153035863346249742) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 1153049062452035672) (lf 3473719) (lf 3473719))) (node (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 1022438072698765348) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 8117288053041151606810) (lf 1958115) (lf 1958115)) (lf 3285391))) (node (node (node (lf 139271) (lf 117656804655190) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 9150512914241415659596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791199888) (lf 140753059471464) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 1153030366995988512) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473615) (lf 9298185920734395400222) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930775) (lf 1144039658134208608) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510321755) (lf 8117540246923703418892) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 7674701319752812838968) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121431) (lf 1026916379263762478) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161633475) (lf 1022438071759241238) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 7010483406417541988374) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 1026922976333529146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 140752723427366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 7674692296060883664922) (lf 7315693613) (lf 7315693613)) (lf 3473785))) (node (node (node (lf 1006739467) (lf 1144050653250650119) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 8486529206778466173004) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728709) (lf 6789095450437302304780) (lf 1728709) (lf 1728709)) (node (lf 136904768684216) (lf 8117414159328276348964) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14027071633) (lf 126455380754476) (lf 14027071633) (lf 14027071633)) (node (lf 94905178115550791936065562) (lf 1022395190134030348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305311) (lf 6936669404126758780942) (lf 6510305311) (lf 6510305311)) (node (lf 3227927) (lf 1153029269363392572) (lf 3227927) (lf 3227927))) (node (node (lf 88521357615247) (lf 15435874358) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687948871) (lf 1022431474957811738) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1153018271696814102) (lf 66528037642343) (lf 66528037642343)) (lf 3178841)) (node (node (lf 7046832169) (lf 119860592590926) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1022431476971077688) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 8560280126788628873242) (lf 8523735143) (lf 8523735143)) (lf 125353386082309))) (node (node (node (lf 5167751181) (lf 117658348077086) (lf 5167751181) (lf 5167751181)) (node (lf 26941189365801) (lf 9298140911126400680014) (lf 26941189365801) (lf 26941189365801)) (node (lf 118761685926038) (lf 8560009903114404757516) (lf 118761685926038) (lf 118761685926038)) (node (lf 141304224653533) (lf 8117423167627042734118) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5972959257) (lf 95663954509870) (lf 5972959257) (lf 5972959257)) (node (lf 8389107757) (lf 1044959917515800588) (lf 8389107757) (lf 8389107757)) (node (lf 8523472927) (lf 1153012773601722382) (lf 8523472927) (lf 8523472927)) (node (lf 3260711) (lf 1153042463637340222) (lf 3260711) (lf 3260711))) (node (node (lf 2214846489) (lf 7516979254) (lf 2214846489) (lf 2214846489)) (node (lf 5436416071) (lf 1022425977802244128) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129196200) (lf 1153025968278323222) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490145)) (node (node (lf 11745468587) (lf 125358956118106) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 1022431477373730878) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510992464) (lf 7010555469509138186272) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1105974))))) (node (node (node (node (node (lf 548869) (lf 1116994970222804999) (lf 548869) (lf 548869)) (node (lf 12550791339) (lf 139652607492186) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 140754334236734) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 1153018272367902752) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 10604118046) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 1135020364117311566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 1153011673955860492) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606910140) (lf 1153042462026727462) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6107389979) (lf 9371783754641110941742) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198956) (lf 1022407284896333838) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321753) (lf 1153022669206519822) (lf 6510321753) (lf 6510321753)) (node (lf 3408175) (lf 1153049061109858372) (lf 3408175) (lf 3408175))) (node (node (lf 10805821584) (lf 139646433361974) (lf 10805821584) (lf 10805821584)) (node (lf 7047028805) (lf 1044959918857977888) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1153035863883120662) (lf 909411) (lf 909411)) (lf 3457381))) (node (node (node (lf 303109) (lf 17046757502) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 16643981424) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1044959922079203408) (lf 62128917192781) (lf 62128917192781)) (node (lf 137454121795762) (lf 7674701306558673305632) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 113810124955787) (lf 981871586628550686) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515699) (lf 1135026961187078234) (lf 1515699) (lf 1515699)) (node (lf 104576584816600607743361050) (lf 8117414146134136815628) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249059064) (lf 7969930285327948841008) (lf 17249059064) (lf 17249059064))) (node (node (lf 4093911053) (lf 927837187193028654) (lf 4093911053) (lf 4093911053)) (node (lf 140200551768223) (lf 1022407285433204758) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859747) (lf 6493947550754970746902) (lf 1859747) (lf 1859747)) (lf 3277113)) (node (node (lf 10773348921001831055364) (lf 8043708259921224646714) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107537483) (lf 1022418281623388198) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 7010510430214329516058) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 598041) (lf 1144031962157006934) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 981896875395989580) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 7674485122781442850828) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 8117540257918819696672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288604689) (lf 94564442882092) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 139646433362016) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 5682272792713718054926) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 8560226100085774745656) (lf 3195149) (lf 3195149))) (node (node (lf 17044242358287) (lf 9298194936729743179822) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940559313576148996) (lf 1130491477735243802) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1153009475603660822) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591)) (node (node (lf 1035923583082487942) (lf 1144016568390123578) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132458639373) (lf 1022425978875985968) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 7674701303260138422298) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 11476770955) (lf 8486285987109820284958) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 9372081008709192351820) (lf 105015105904783) (lf 105015105904783)) (node (lf 120960776290500) (lf 8117261023746805940236) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007675) (lf 8117504231320823922724) (lf 1007675) (lf 1007675))) (node (node (lf 84022336846697872777953286) (lf 918828888426643500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1022408384273760268) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510207007) (lf 6125039686479826386958) (lf 6510207007) (lf 6510207007)) (node (lf 3178785) (lf 1153035866433257532) (lf 3178785) (lf 3178785))) (node (node (lf 87421577519247) (lf 927853678659469366) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393151171) (lf 1044959918455324698) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 1153022669743390742) (lf 66527500738601) (lf 66527500738601)) (lf 3359067)) (node (node (lf 15637749927) (lf 136353267253326) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 1044959920468590648) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 7674584212968361459744) (lf 7449731119) (lf 7449731119)) (lf 963857190736281630)))) (node (node (node (node (lf 286731) (lf 14630469637) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 16643981408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 1022438074846249028) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 7969822190140798730272) (lf 974947) (lf 974947))) (node (node (lf 112161729937549) (lf 7600977379558972555294) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318524526737) (lf 981902374027870294) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691900407449987498008) (lf 6936768482219049484300) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 14093884496544902529086) (lf 7010609521500759752752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868939) (lf 119858445107246) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705591) (lf 1022420479036063758) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 1153024868229808142) (lf 6510288929) (lf 6510288929)) (node (lf 3178801) (lf 1153049061244076102) (lf 3178801) (lf 3178801))) (node (node (lf 1319056) (lf 119859250413626) (lf 1319056) (lf 1319056)) (node (lf 13490512069) (lf 1022413883442593828) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 6051252716781923729434) (lf 614443) (lf 614443)) (lf 3457383))) (node (node (node (lf 188423) (lf 963883579015348302) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 139654620758136) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298454544) (lf 1044959922616074328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 1153025968949411872) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600770206283894702214) (lf 1026907583170740254) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685090981) (lf 9150612001129799385178) (lf 12685090981) (lf 12685090981)) (node (lf 1126020867820241050) (lf 8117423153333391573004) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326211) (lf 8117540266714912718896) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020239933452) (lf 8043744282121173909550) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1144019321196232862) (lf 1022420479572934678) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280612) (lf 8117261029244364079126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723)) (node (node (lf 11611218085) (lf 8043744288718243676218) (lf 11611218085) (lf 11611218085)) (node (lf 14698520779) (lf 1022425978204897318) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 7674638252865355120666) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 1384583) (lf 126452897726560) (lf 1384583) (lf 1384583)) (node (lf 61027123601455) (lf 9150566957436944203852) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698602707) (lf 6936651388628737638412) (lf 14698602707) (lf 14698602707)) (node (lf 141303956185305) (lf 1153049058693939232) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805715087) (lf 837764095133827116) (lf 10805715087) (lf 10805715087)) (node (lf 16711622825) (lf 9371981942711529554020) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 6936651389728249266190) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 1153049060304551992) (lf 3211535) (lf 3211535))) (node (node (lf 2080595983) (lf 1144016568389681206) (lf 2080595983) (lf 2080595983)) (node (lf 15369543875) (lf 1022418280818081818) (lf 15369543875) (lf 15369543875)) (node (lf 1071984270166999238) (lf 7010510428015306260502) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391821)) (node (node (lf 3288670247) (lf 13690994764) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114897932) (lf 1130524464560963632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 8117459189826991996954) (lf 15906480301) (lf 15906480301)) (lf 3359103))) (node (node (node (lf 13624270987) (lf 918821190502891550) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 8486466157483194499150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 6789122472035066576908) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 8117360117232259432486) (lf 2056379) (lf 2056379))) (node (node (lf 10604437638) (lf 963864884700430380) (lf 10604437638) (lf 10604437638)) (node (lf 9224227824150619963546) (lf 1022421578413490188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107619359) (lf 7674566188674247294990) (lf 6107619359) (lf 6107619359)) (node (lf 3195173) (lf 1153042463503122492) (lf 3195173) (lf 3195173))) (node (node (lf 7010483411371519295630) (lf 981897974504865846) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7896134315035445444742) (lf 1022413883174158368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 7674692293861860409366) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 12416589993) (lf 14362083414) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 1022431477239513148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718415) (lf 6789149504627947126816) (lf 17114718415) (lf 17114718415)) (lf 1144001175831429150)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 15301738596) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781587041621250719886) (lf 1022431477910601798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 7010609512704666730528) (lf 679987) (lf 679987))) (node (node (lf 81605370651179753903570950) (lf 7896134291938117009438) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318323159184) (lf 117655261151318) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564384969) (lf 8117360102938608271372) (lf 14564384969) (lf 14564384969)) (node (lf 140754603163838) (lf 1153024870511509552) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 119859250946186) (lf 11677859886) (lf 119859250946186) (lf 119859250946186)) (node (lf 34638307647519) (lf 1130517865209397262) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332555735073) (lf 1153030365788028942) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309873) (lf 1153042464845299792) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 12483166266) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1022425978070679588) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 7010483408616565243930) (lf 2056429) (lf 2056429)) (lf 3391851))) (node (node (node (lf 1237127) (lf 1117005965339246599) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 927853679867445324) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791199944) (lf 140752253116508) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 1153029267484344352) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 1144001175227203614) (lf 1187857) (lf 1187857)) (node (lf 103366442500260) (lf 1035953265466703968) (lf 103366442500260) (lf 103366442500260)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 1153049059767681072) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121435) (lf 981880383795314734) (lf 34636831121435) (lf 34636831121435)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040516) (lf 6493974572352735019030) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3350935)) (node (node (lf 56628540203047) (lf 981886980865081402) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 1022438072832983078) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 8117396139432208695322) (lf 7584194605) (lf 7584194605)) (lf 3408249))) (node (node (node (lf 1646761) (lf 1035953267681312868) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 112157703012428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777875) (lf 8117243009348296425484) (lf 1777875) (lf 1777875)) (node (lf 140754200363224) (lf 1153018272636338212) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 1144040757645934694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305367) (lf 5903651735997144842254) (lf 6510305367) (lf 6510305367)) (node (lf 3326223) (lf 1153025970828460092) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 14630469686) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649893058) (lf 1022424877887946778) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 6936768487716607623190) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 3825541157) (lf 138552156323916) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1022420481854636088) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 1153035864151556122) (lf 8523751535) (lf 8523751535)) (lf 3473791))) (node (node (node (lf 1155085) (lf 837756398552432670) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 981897974907617358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 7674566187574735667212) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 7010609516003201613862) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410071) (lf 1144008871808598060) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 1022435872064864268) (lf 4094124077) (lf 4094124077)) (node (lf 8523538511) (lf 7674593210272011567118) (lf 8523538511) (lf 8523538511)) (node (lf 3162407) (lf 8560226103384309628990) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802154638) (lf 119854284357686) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486466157489704943750) (lf 1022421579755667488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 1153024868766679062) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277151)) (node (node (lf 3154485291) (lf 138552827412566) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1044959920737026108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 1153012774809681952) (lf 62129856913489) (lf 62129856913489)) (lf 11677319175)))) (node (node (node (node (lf 1597579) (lf 16643981319) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 15435956326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 140752723689542) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8560136014899087638560) (lf 2056371) (lf 2056371))) (node (node (lf 113809185431691) (lf 9371873817837565493278) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466531) (lf 9150611998930776129622) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1153022669072302092) (lf 1794139) (lf 1794139)) (node (lf 141304291885304) (lf 7969876242132420296752) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6241394715) (lf 7600977388355065577518) (lf 6241394715) (lf 6241394715)) (node (lf 11732696719070564040734) (lf 140752723230734) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 843875) (lf 1153040261392826382) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 1153049062720471132) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 7600977394952135344186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1130524463755657252) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 8560009910810986151962) (lf 2056431) (lf 2056431)) (lf 3375473))) (node (node (node (lf 204817) (lf 1026938371845161046) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 9298086866831360507980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912791167120) (lf 140754334580840) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798647) (lf 7969930276531855818784) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957263) (lf 9150620975343705309214) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 126451354222688) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605901) (lf 1153040261258608652) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 8117423177522647384120) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 95665028595758) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1130524462816133142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7674566193072293806102) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 127005338427555) (lf 102262098362426) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 1022418282294476848) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7969840201240773361690) (lf 8389501005) (lf 8389501005)) (lf 3187075))) (node (node (node (lf 1812045835) (lf 94568603549726) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 9150611993433217990732) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 6936669403027247153164) (lf 14832836805) (lf 14832836805)) (node (lf 1153058409375531192) (lf 1153024869706203172) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14027202705) (lf 11543642156) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 1022399588180606988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510272591) (lf 7010456380421731205134) (lf 6510272591) (lf 6510272591)) (node (lf 3277079) (lf 1153030368875036732) (lf 3277079) (lf 3277079))) (node (node (lf 105014166282395) (lf 917558) (lf 105014166282395) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 1130517866014703642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 6936804516513626652694) (lf 66527500755017) (lf 66527500755017)) (lf 3227993)) (node (node (lf 7046897705) (lf 13825212494) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 1130517868027969592) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1153042461221421082) (lf 7449927759) (lf 7449927759)) (lf 126452897726469))) (node (node (node (lf 81000834017446539126980612) (lf 119857371365406) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 9371927887421373104206) (lf 26941189365777) (lf 26941189365777)) (node (lf 972895731106496662) (lf 1153009474932572172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224653501) (lf 1153025969352065062) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5973155865) (lf 1144009971319881774) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 140754333827084) (lf 12685107373) (lf 12685107373)) (node (lf 12913153246644708950046) (lf 7010555459613533536270) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3309863) (lf 1153049060707205182) (lf 3309863) (lf 3309863))) (node (node (lf 6509830175) (lf 138546787385398) (lf 6509830175) (lf 6509830175)) (node (lf 5973286983) (lf 1022431475360464928) (lf 5973286983) (lf 5973286983)) (node (lf 1117020815994978472) (lf 7674737329858134196246) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3514795)) (node (node (lf 11611234467) (lf 126458467762266) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 1130517868430622782) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 7674638256163890004000) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060483126))))) (node (node (node (node (node (lf 286727) (lf 13691314252) (lf 286727) (lf 286727)) (node (lf 11745452171) (lf 15301640288) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 1022425980218163268) (lf 131405666967751) (lf 131405666967751)) (node (lf 958563) (lf 6936804522011184791584) (lf 958563) (lf 958563))) (node (node (lf 94567664820362) (lf 136350046027806) (lf 94567664820362) (lf 94567664820362)) (node (lf 11216124826914795094032) (lf 1144027563506270286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882121) (lf 7010510422517748121612) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606779068) (lf 1153049059096592422) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102815008776331) (lf 112161863598126) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 7010609502809062080526) (lf 6510321745) (lf 6510321745)) (node (lf 3440943) (lf 8117504250012521594950) (lf 3440943) (lf 3440943))) (node (node (lf 10805821584) (lf 112162668904506) (lf 10805821584) (lf 10805821584)) (node (lf 5973352521) (lf 140752723378208) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 1153040261929697302) (lf 909387) (lf 909387)) (lf 3359079))) (node (node (node (lf 565253) (lf 927853682484691020) (lf 565253) (lf 565253)) (node (lf 103915460059277) (lf 16912449648) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192777) (lf 140752723771472) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389599349) (lf 7969849211738563002400) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198697611) (lf 8412697169198452523038) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685041829) (lf 1144034160576036954) (lf 12685041829) (lf 12685041829)) (node (lf 121510733439131) (lf 8560136003903971360780) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249042680) (lf 8117504237917893689392) (lf 17249042680) (lf 17249042680))) (node (node (lf 6241394701) (lf 8486430111093989425198) (lf 6241394701) (lf 6241394701)) (node (lf 105015844126878) (lf 1022408384944848918) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 6936669408524805292054) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 10773348923201055662084) (lf 927843784262795322) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6107553867) (lf 1022420480646676518) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 8117315074638915878938) (lf 2056395) (lf 2056395)) (lf 3506545))) (node (node (node (lf 598057) (lf 1035947770123173978) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 8412697194487219961932) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761491) (lf 1152999579327774732) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164280) (lf 1153040262600785952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436088337) (lf 102266124582956) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136281) (lf 1144052852273938528) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 5903633721598635327502) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 1153035866164822072) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870935) (lf 12482723894) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953940561512800755716) (lf 1022407285701640218) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777095) (lf 6936714444521079078934) (lf 131407277777095) (lf 131407277777095)) (lf 3227975)) (node (node (lf 1035923583015338118) (lf 113263388508236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 1022431476434206768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 8117423161029972967450) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 13624254603) (lf 9150368773764572102686) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 8043744299713359953998) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 8559982881516640485388) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1153042461892509732) (lf 2072827) (lf 2072827))) (node (node (lf 84023517438318590189256710) (lf 918828889500385324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1022413881831981068) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523620383) (lf 6493974567954688507918) (lf 8523620383) (lf 8523620383)) (node (lf 3244321) (lf 8117540273311982485564) (lf 3244321) (lf 3244321))) (node (node (lf 105014032031895) (lf 112156629106742) (lf 105014032031895) (lf 105014032031895)) (node (lf 127007486173379) (lf 140754333941786) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751456828358694338600) (lf 7010609507207108591638) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835)) (node (node (lf 11879653541) (lf 138552290541646) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 140752723574840) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 8117306070738196004896) (lf 17114718439) (lf 17114718439)) (lf 981871589245796382)))) (node (node (node (node (lf 548875) (lf 14630469639) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 16912449632) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 1044959921273897028) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 8117396142730743578656) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 918821191845249054) (lf 1171471) (lf 1171471)) (node (lf 97318457409704) (lf 9371927891819419615318) (lf 97318457409704) (lf 97318457409704)) (node (lf 12691900403601495359512) (lf 7010555458514021908492) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358887615) (lf 7674692308155511570480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102265185853578) (lf 11677728814) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638576082975) (lf 1022424877082640398) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510223393) (lf 8117423154432903200782) (lf 6510223393) (lf 6510223393)) (node (lf 3211569) (lf 8117540284307098763344) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 12483035194) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1022418281489170468) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 6493974574551758274586) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303))) (node (node (node (lf 319495) (lf 981897977524863054) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 139654889193596) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461164236816) (lf 140752723837016) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842263877932630150) (lf 1035914782559698974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548473) (lf 1135026961187209306) (lf 1548473) (lf 1548473)) (node (lf 1126020867820175514) (lf 7674728317161321299980) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3416479) (lf 8560262124484747264048) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 963865984212058158) (lf 1302559) (lf 1302559)) (node (lf 139650795946142) (lf 1130506870629826582) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 8559982887014198624278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491)) (node (node (lf 15369347237) (lf 963872581281824826) (lf 15369347237) (lf 15369347237)) (node (lf 13758980235) (lf 1022431475763118118) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 8117360110635189665818) (lf 7584194661) (lf 7584194661)) (lf 3539315))) (node (node (node (lf 1646727) (lf 9060614240) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 9298140910026889052236) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 7010438364923710062604) (lf 14430134467) (lf 14430134467)) (node (lf 141303956185273) (lf 6789149506826970382372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456911) (lf 112161729380396) (lf 11879456911) (lf 11879456911)) (node (lf 16644513960) (lf 1144039658134306916) (lf 16644513960) (lf 16644513960)) (node (lf 139103053766861) (lf 7010438366023221690382) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244303) (lf 7231979464182001549372) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 13690830902) (lf 4228112411) (lf 4228112411)) (node (lf 13758963909) (lf 1022420479841370138) (lf 13758963909) (lf 13758963909)) (node (lf 1071984270166999206) (lf 7305658333195195957270) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457357)) (node (node (lf 3825541159) (lf 126457528238156) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082885) (lf 1044959919931719728) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 7969930273233320935450) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3383707))) (node (node (node (lf 11476885643) (lf 86867861487646) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 963883577471844430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839052823) (lf 6936696424625011425292) (lf 5839052823) (lf 5839052823)) (node (lf 2072701) (lf 1153018272770555942) (lf 2072701) (lf 2072701))) (node (node (lf 14362534022) (lf 981879283209945132) (lf 14362534022) (lf 14362534022)) (node (lf 9224218816401005428890) (lf 1022424876948422668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523571279) (lf 8117288046444081840142) (lf 8523571279) (lf 8523571279)) (node (lf 3227941) (lf 7674728344649111994430) (lf 3227941) (lf 3227941))) (node (node (lf 720663361889681550) (lf 113256140750902) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 1022418281220735008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 7969840199041750106134) (lf 136904835915945) (lf 136904835915945)) (lf 3539291)) (node (node (lf 15637815465) (lf 125358687682646) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1022435875286089788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 6936723457217891975200) (lf 17114718383) (lf 17114718383)) (lf 11543830572)))) (node (node (node (node (lf 1138823) (lf 15436144742) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 136354743648356) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074416656526) (lf 1022435875957178438) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111830139851395718072385586) (lf 7674692299359418548256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723237347941498886) (lf 8043708244528061857822) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1135024762163822678) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1153018271025725452) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118554302) (lf 8117423173124600873008) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 981886983952621706) (lf 136351119769646) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216672815) (lf 1022435872199081998) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 8117504219226196017166) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 1153049061915164752) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1022431475628900388) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 7674566195271317061658) (lf 1941707) (lf 1941707)) (lf 3457387))) (node (node (node (lf 1368199) (lf 1144027564110495822) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 8412643151291691417676) (lf 130304812884133) (lf 130304812884133)) (node (lf 941365585509941392) (lf 140752723869788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140973581) (lf 8486529181489698734110) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 125351842578528) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817037) (lf 8560226075896518934540) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178761) (lf 7674692312553558081592) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 9150566940944269787182) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1130517865746268182) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 6789122477532624715798) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 9298140900131284402234) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 1130524463889874982) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 1153022670011826202) (lf 8389501029) (lf 8389501029)) (lf 3424633))) (node (node (node (lf 109962438246534) (lf 1117019159478976519) (lf 109962438246534) (lf 109962438246534)) (node (lf 105015240155307) (lf 1135019264605683788) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832787653) (lf 5903651734897633214476) (lf 14832787653) (lf 14832787653)) (node (lf 140754200363192) (lf 7010609514903689986084) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14026940557) (lf 11543511084) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 9298276032309361573990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305359) (lf 6125012664882062114830) (lf 6510305359) (lf 6510305359)) (node (lf 3162391) (lf 7674728343549600366652) (lf 3162391) (lf 3162391))) (node (node (lf 4228112399) (lf 786486) (lf 4228112399) (lf 4228112399)) (node (lf 1630279) (lf 1022425977399590938) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7010555464011580047382) (lf 62129454243941) (lf 62129454243941)) (lf 3244369)) (node (node (lf 7046766629) (lf 139651667968076) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1022421581366280248) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 8117540254620284813338) (lf 7584211023) (lf 7584211023)) (lf 3539327))) (node (node (node (lf 3020038157) (lf 112160789856286) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959233624260750) (lf 981897975981359182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 7969714092754625363980) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 7674692302657953431590) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972893719) (lf 11677384750) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1022438071088152588) (lf 68723570860077) (lf 68723570860077)) (node (lf 5839118367) (lf 7969741115451901263886) (lf 5839118367) (lf 5839118367)) (node (lf 3211559) (lf 1153035866567475262) (lf 3211559) (lf 3211559))) (node (node (lf 855771350710796430) (lf 1144034160575987766) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 1130507970812559392) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 8117423158830949711894) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163)) (node (node (lf 3959791659) (lf 139652339056726) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 140754334220348) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 6789194540624220913696) (lf 62129856716849) (lf 62129856716849)) (lf 11678048302)))) (node (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 136354877866086) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412365) (lf 140754334302278) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1153024869437767712) (lf 1859795) (lf 1859795))) (node (node (lf 96217938927759) (lf 8043744273325080887326) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550824099) (lf 1035945569556414550) (lf 12550824099) (lf 12550824099)) (node (lf 6241869851) (lf 7010609501709550452748) (lf 6241869851) (lf 6241869851)) (node (lf 141304291885304) (lf 8117450194722365145136) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 4093861901) (lf 918829987938271278) (lf 4093861901) (lf 4093861901)) (node (lf 105015911243935) (lf 140754333843470) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876195) (lf 1153042460416114702) (lf 1876195) (lf 1876195)) (lf 3178809)) (node (node (lf 1351717) (lf 918836585008037946) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 1044959919126413348) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 1153009475872096282) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 335889) (lf 1035945571099918422) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 9371873843126332932172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912656949392) (lf 5903597691702104670220) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986667575) (lf 8117504229121800667168) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 95669054717996) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1135033558256894048) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 8560280119092047478796) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 1153025970560024632) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121423) (lf 1116988373153349678) (lf 34636831121423) (lf 34636831121423)) (node (lf 1613893) (lf 1044959918186889238) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7969714098252183502870) (lf 57731273252903) (lf 57731273252903)) (lf 3293509)) (node (node (lf 783718705347707014) (lf 1135009369001033786) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140421) (lf 1022420481317765168) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 8117414153830718210074) (lf 8389500973) (lf 8389500973)) (lf 3219847))) (node (node (node (lf 1812062219) (lf 783713200205316126) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 9298185946023162839116) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810649) (lf 7010456379322219577356) (lf 1810649) (lf 1810649)) (node (lf 1024123) (lf 7674701308757696561188) (lf 1024123) (lf 1024123))) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559987) (lf 1022401787203895308) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523620439) (lf 8117261024846317568014) (lf 8523620439) (lf 8523620439)) (node (lf 3293463) (lf 7969930291925018607676) (lf 3293463) (lf 3293463))) (node (node (lf 88521357582479) (lf 16643981366) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 1022435873004388378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 7674674279463350894614) (lf 66527500754985) (lf 66527500754985)) (lf 3277145)) (node (node (lf 11342766245) (lf 125358150811726) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 1022435875017654328) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927727) (lf 1153049058291286042) (lf 7449927727) (lf 7449927727)) (lf 9060614149))) (node (node (node (lf 95117487743115) (lf 10603986974) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695688749) (lf 1026933971449806926) (lf 62125695688749) (lf 62125695688749)) (node (lf 118761685827734) (lf 7231862344203410636812) (lf 118761685827734) (lf 118761685827734)) (node (lf 141304224522429) (lf 8117504232420335550502) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 1022399588314824718) (lf 16980091067) (lf 16980091067)) (node (lf 12913288357932333383710) (lf 7674638246268285353998) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3375405) (lf 7674737355146901635140) (lf 3375405) (lf 3375405))) (node (node (lf 6509830169) (lf 139646433230902) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 1022435873407041568) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1153030366324899862) (lf 909421) (lf 909421)) (lf 3375461)) (node (node (lf 12550774955) (lf 14630649946) (lf 12550774955) (lf 12550774955)) (node (lf 5436465167) (lf 1130524465500487742) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510795824) (lf 7969786161343779700768) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 136347495350279))))))
set_option maxRecDepth 524288 in
private def p32149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f2601b8fc8990b085c1098c8490bf092442f5077815601ac83ac06d0b5941ce75a8eb10c863a2a838ca27123209fc470506f86e2148c19c8624a0db169410582090c4a41ae2278020a0d3387c77285171dd1419e2d285a300e63ed2832c5db0a85417e068840520bd418e2019061866e0dba82fc06d01594176019803704e126de3318665136d416e68882491cf9416682c84e309be29c282cca8509ea2a5a82bcdb120ab046464b5053892e19624a2c5e30bb6251280bc01d076a405a828c3b5014a01ca827c4570c4941361d48416a09711243125049802e0442823c88902fa283a7f1c65f1fc51ca628e85df0c7a06d42a1460f8cbe183a35ac6b50e51411638382509f2318ac2db86738cbe19ca380c7a50e0119d632f86749da7087c2d6460f8ce63e443074ecf9da614a47674fe39fc61ca2821c4710c49410633281f906120b5281fc7090e591eb63dc84410f5940f60e58bb8a05b40b4024503b84b2097c1785039892e11e23c2c7a50f0940de334866d04be0cb281ac8730632251a801c5db0a811aee3d886bb009110b621690030091402e024900b034140ce3c187b90f8d40c623a8174a05f1d6c36bc7bd0dad1eae3e287ab0c2d0a1e02486bb0f621c44143502d8d8a1ae2815c7150eee1b4a812c669204a40a681484d509ae13645395029a0522a1c2748a98a05313ac2778a68a04b19ac3349025154e409e53a84f51515409633586692042408e54784dd14f9408626f84e314cd407e508901d93f213ac4f64f678cd23d9a80dcac720332a942758a96a02f0dc420d47198fa61ee438c50158f721eb63d68616a0271b3c3aec7b10eb91b2e3de86caa01f403c4cc50118f1a1cb23aac7550d8b1efc362500f861a2582806c0db00ad402e37686b88e2f1cac38b500981b60632803c4930d7b012435e875ea007400c35d50058eba400e3d88756a0031b3c377c7b10ddd3ffe06880569ffb125c23d4ffb889a0ce41b64ff983a60682349c6690bde1a4a7d5c66b099a1a0a7cbc0d9031515d622485748f27163c2fd8fab0f253d4e06e80568f9b199408284bf1ea51cc639b87308e371c6c3c6c7a50f191a36332830d1f2d183e3e687290cc21a3430782d49fef3d243e04ff584f209ba7f9c0dd087e3fc602a82949fdf3ed42d64fed819e02b27f5c5a30c3e12c21adc35b0a813fa61a480209e8f13142e0807b1e8d3f9e1cc80569e470eb422484cb09613c863368f2105de3c8c14f8fc29fcb1af40244f218cda16ac104820b1e411c8e3d887229f7f07ac2bd47618ec21c9e3bb87268dff15242bc46b58d6a1bfa3cbc7970b1d1f0e3368623053e3efc25946af8d5e1f0a7f1c6b50f8219ca7f0c0a9082d3f7e1a983ea9fbb19b419085ef0d311d963e787649e8b19b408683b91e8a3f6e336820b021a0bba3bdc053030d1ac6358877a9f1701247c582ca9fb3112c01042918cda0c8c34c428f852201441474fd78cda042c7944fd58bc6198431c83170d193f4e1da83b100413f4633086350bb61a322a2c51d0a893f3e29085e906d6154a7e6c3a91f511a4e19086929f9707940ef85369f93148429281c09f8f1ad43c9858e9f8b163c3e087cf0f251db6358876c8ecf1f143b34fc387723efa7e0c0711f7f0edc0104fbd875e0eac010433b8c4a01c419d80209f770c042e5823a84b7096c1494fb98aae150a7dbc78b0fa53ed6291852500411d3e3d2874e9f6716d421083a300f60f227d8c5fd1f5f1f0c3e2879e9f5b3c943ce47038b6a3e6c2fe87031f571f3c3ce4fa98b9a3dd27d3c5d51f4b19843464fa38a3e170c29b4fa18152081418f82729f3f0814139470b9f221f32359c6b30e151c1e383878b8f721e2a7cec1f904a13e6e0fa827f04a11e563ca858e9f3303541494f9785320b527cac1f905320b727c9c7651f231f3c3e047098f4a1c227c7c1bf0bd6070a7c6c037037e17ac7ab4f8b8e4a1af63cd86bc9f130cd41b74f8781b206327c2c03703c2096c0df4f83845e021a7c0c44d09593dfe14d82e89efb188c23c4f6d8a920e4c7b6454b8a42152c2d64f7b832606c27bcce2306fe38aa7bbc1e103be08ea717ce2f06f60de47184e2f9c6e0e047174f758cda07fc2d64f738bd20ea42d64f6d806e3db27b8c03703c6015a7b7c3270bde0caa7acc1d9059100060e9800d0002084c0d08f5905093db60e1801f06e13dae01c839300ad3da672685f91c853d9e336832a9ecb14847b1c6690c493d8611a80869ebf021c04485cd04753d76170810e9eb7034c0c24f598e1e1bb63df86ec9eaf077c01b819303853d5612d803703c207123a1c7bd0e853d4e16d861509493d4633385c30d093d3e1ce80569e6f19ac79b4f4d8be2106a7a5c10900413d263e787288877198414c863905ba3cc43464435886a014c21d4f47883e0e8c1e44f458c4612ca78fcf1f09653d0e1b28020843b170410e4f4182e2097c0b745358a3e14d279fc6db0f621b3a79ec66b075a12c279dc6770b060b521a5c34b00413ce6335844d1e6f0ecc2554f2b8cd63caa79ac1af1e67147c1a9853a9e5f0b5c3058f2e9e631f44395c7c50e55087603d821c9e5f0b642c186729e5b0e642bd47538d961ef43a94f2b87663ca622684b28f2b1f143ca4f2785320b6a792c7cf0f993c8e258862305dd3c862588f1f88a200822bac4cd095515ce2b980550ae9) (ReplayFast.packedGroup 6 0x3d0c23c51519f6219c2892cfd32249453e09c80f3228a037c36786db01cd004e7f280490dba1d2c074801306b9453619480a90655452e226847aa2931ddc3234edf9dbe143c70c47b38afe3e9235fc6bf0f65394e0e681cb1ca5451e05d80b91bf9451602f8094a287031c05e8ce69d3b0e1c1c08e9ca2830e1c612513f84be0cba89ecc17176614fc616513ba1e6026289cc055059d44de02882ce8f4718d47e88fb70f4544d6311847a84a707e412947cd871a1f32899c191034144c611581b0a25f274420f89e2a25b19b414d82ef0b4a1892895c1ff05d944a67ae8272a24f034c04651258bd216b2891c063022144860a28ceaa23f0bfc14d86850b320bba521c41f148544760eb8fe4a237189c33a5119840a0bc21e5c3a5079544567f29114a22f178c49e51158ebe123a836d06d05d126a62e583010d091d563aa807c934326a420f89a0a227172c34251118bd20dac2a6510f873e15f2886c1fb047d442e0fd8272a21307ec2d648e78b7a239a883c1e7052544161718624a2071c4439182caa20316f452a50ff80c2008287ec5bf0ce143ee0d7853691cf16fc47350f99f6e1ca238dc63d036a1ca438d82c0a1ef082c17650f58aaa153a879c6bb0d9d43c62d5823ea1df0a6416b50ed81a60fba875c1e3038943a602881869fdf04341738fee86771a3c19d8f74a1cf040416b50e585c2044a11bc2370b59438e0d785c70a75438617f8688a1bf07dc16c50dd85c20caa86dc1ff05d1436614d8624a1af1f443578670a1ab16dc3158670a1a701ac05950d183fe3dfa867c209219b082c7ec50cb80ca021a864c1a90475431e371812ca18b15a483c50c38aea165c7d550c18bce1a4285fc7370ead42f60c48e2ca17315a42a685510b2217ac7e5cfcb217206fa85dc44908c91c2e3858672a173064c29b50b7866a0db285ac6731fee0b5a859c5e707220e7c2a650b18bce154c2a681e50af942be22384648137081c04d8272a15b07940df50ab86821d0402450a98b861a0a1a8c5c506a214d2853c20504ed429616282b4a147170c29a50a180d202aa84fc657073e196284ec6af0f69426e32a909983e215da84bc1f10af5425613982750406070a849c069016542467268e470c86384a847c1af0569423622484cb06a61192845c6d70d593f7e2e28fdea11317243414fed80d23fb2843c069015942162659083889212aa840c5ef0d2141fe2f78696a0fb130c83dc5bd0ce141e62e283530a6941de0fc82f90cf241967fb82d8a0970344058503b8b921a1280bc5c909a21a0a801c0db030d3fe6679813b19a53e6e0f785769f2b1ae438a82889ebb033402b4f3b889a12aa797c1f905b93c9e0f7857a9e3f17b434847cf819e02c2209c59f08251f3619a83708f8b1e543c447bf8cbe3cea3dec03320ed1ee600b90168f6f0e943e6470384fe1c0a3d8c66b1e3d18ee32f8f2e86b718ec1ad443b861a10ea3d7c51d20c91ea6335904a8f4b19b481d47a38a3a400a3cdc0251ff11e662ec8f9a8f2f0c247ca478780c63d7216cc66505b114ae28d852a8a8314742a041a3804a068a0d2c0250349068601281a08687009c1a14341804e0d021a2c027068901f6011807c81d300b407440e7805a039a075c02d01d5039601680e4812700ac04940978056025a04ac02b012902660158098837300bc0dc41bb805e06ea0dbc02f036d0d1e0138346834f00940d347818cca3c9a1afc03106bd0d86018836086bb00c41ae45438a3a150a3a6c7c50e991df63e287808d7f1f3c35f47498f9e1e1a37dc79b0df51c4e3cd87128da31e6c36847478f361d2239ec7b10e791be63d886f88db71ec436d47378f621d1a38ec7370e391d463be87508dc71df437147838f4a1e5a3bcc7a50f451dde3dc87b68ee31ee43c147358e6a1de23a0c7350e811d8e39a87628eb31cd43ac474b8e6a1d2a38ac7770e291bf63bb86fc8de31ddc37846a98f7e1aa239dc7bf0e751bd63de87708d831ef437a46178f5e185a35fc7a90c2d163e3cc858e80931b0402446b98d7e012235bc6b900911ab635b8048802b1ab400a46ab8d560052354c6a900293ee62e9851d1f710b5633282d485bb199416e42d78cca0b5a16dc66505b519c632f86708cf3197c33c46778cbe19da252c663094914b628d852c8a5f146c297506180724182831c03920c53fb60198fec9ff700e47fd4f8d83be3e327c7c0371f1d3e0e06a8f829f97147c7e54f8980723e227ddc1ff1f753e862f88fa09e5319ac7944f818cd63e027bfc66d1efd3dee0ef8f7a9edb07947b641bf806e06fa0e0c0370381070e01b81c2838f00dc0e3437180720dc21bac03906e90dbe01c836e86db00e41b6437380720dca34ac6690d291a5e33486968d2319a434846998cd21a620e2c037038912be33584ae895b19ac25642f18cda0bc2259c66b096512ae33584aa896319ac25845758cd615d2343c6670d0d0676292819c867b148c19e40af806602ba059c0330165154e290855281df00d407740f1806a03c2058c033016102ae01980aa815b00cc05640ed806a03b229bc51f0a6d14e628f85388aa314842a8454f8a42153a2a6c5210a990ba633682e885d719b417542ed8cda0bb2177c66d05dd14ee28f853a8d13199c34446858cce1a12341c6670d05417e019905e936f197c4db4f238cd63c8a7f5c66b1fd5)) (q (ReplayFast.packedGroup 6 0xdac8608d21103a078c6828643106a216c2718850903b00c468a802f19f6152469080ef08ea347490291f9103948160188d15163e2c740779203a3fe0a9482946ff83ca1bfa8fcc02f19f600c468a8b1f163a47fc0cc81c323f20b3a900c3b3082d47fe23b8624903b3414321881ca3fb1b9c0c151fb83c6070a8fcc5490ca947de06a8086a3eb07840f78550a3e70a7c10482e8a3e3154c856854ca3df14ec0f58534923b1094211891ca3db173412051a58c524692876c0db21d947ae06983f0a3d300d40198176a3cb042c3e191e4a3cf478c17751e58216478c17847c38c461f0a8f1c5ab0412082c3d851e18c723e928efc52123b5477617f8684a3b7111c312435b8a3a0d6a7c9cf93094947662f68290a3af18c425c848523ab19c484ed09d0c89474e2a0864506ae120c23c51d186d6473e0768480a39b1f243bc85fa8f8712cc1dc87c2a397113423c51c986d611e28e3c5c7047d47162aa85faa3873f5c08585ab05e147062b08644a37f13443444f738a423dca387c7310fae3e92362c6c50e1d468e8d18644a37b3e942c482d4a377191c8dcc7770f4146de2b4865aa36b16cc2fd51b38aaa09e42fe51b183e20b3a8cbc5d50c5a15848cb8fa4a19b188c8c490cd05dd46be3ea87d3214b1e143bb852d0c8e067c852519ba336243a8d6c3530b8a0acc29d51ab835e171c11d51a98efa1e7a8a4d1490fa5469e2b0852d2346191a8d2c5610a55468e3be87b4a3433c947d2519ba33641f426c85b10c56467c47f829b1222243428f87a890bf090c11f81a910bd467e26382f90ced46762ab852aa33716c48cd85b1098e0bec338862b120e244479a88bea337131c33b4f358b9a3cd28ccc3b3210543ee2e390faa32f3eb42fd51958e5206d48c9c78f0e3a0b0a8c8c435087e034420d518f80c2032c043808922b202ac8c6c3a90be2361a8c5c74b0da90fd62c8859f07dd0fb61fa859707d90fa61f483d70b59462614f820905dd09a61348d86a30f14fc0dc51858dae1b0407281b7025e091405551838046030c35645318a620f6c1aa51818b3216ac1f8517f873a10fa20cc74b0dc1104e2098418a2fb179c34c517b81ba10fa8bcc0d7087945de0728011036d197614981ed03de19728bac1ed052542161d69084a2e7058c20b504d8bda41328b8c49b22df014c0c6516d8bde0c9434b516b8b22167c1f851698a163aaa6c3c5cd221124b62378d869243248426a84dd1245248649684d71241457e02a805108794546069818c9fcf16c48a84f7981ba10f4711c055052538862cb85ab04752dde2e58688927f0f4c1f185ac879f0754012802d01ea3f920cac1951c460dec71283cf18e20de471083dd01ae0ddc21f456f80c60b8c08a4195927e38940ca8e27070215ba49fc3cf18e224fc0ca8e2716ee101c71686990c9a1a925bbc3cf18e2035c1bb843c927f0ddc5ba8b771c563de41c483851c4a388406b83dd066a0d5421b84070806457c0464863881210f20efc1df037d15be2308e208a6711d4077448780a215da1e7c1951c4e2dd45bb845f08aa38a40958e15055218920cac0450082011c1bb838b070e0df41c18e2b1c4a388c7108335090e34ec2b780d101ae03746758c711bf6016c0ca8355127e149c29983f71bc208542358153012a1b3c36d86ef01ce00440d14195870e38942b780d718e2034467580dd1bf601441c18e2106fa388c19a8039071638ac1bb8b7516ee0ef41e783db08660dbc29e85470a9216b46f8819510c6063c0c88de10a6606c442fc2010041065610782151bc214cc0ca81b08adf121c69d83831c420df4711833500720e1c712838b1c560114023837716ea2ddc7f381e503d607c40f78df11bc238246fd8191057a217c1de83dd079e0f6c63882150ade33ac204836d06de119c29e8547037616b437e806b0dbe02b409780ea8adf0104023824900b615bc0db485f83ca37c469d81f11c120af40f78dfb087210242038ceb02ea09d40a9885ea0c7034421c493f871638ac1c18e2106fa388c19a837706aa14cc6f08527070e3894023836f087214f42a480d701ba37c46388dfb0322092449f4487890e38a41c184631c41121e1be8e2300720e0c71083871c4a0e2c715804106ee121c7c483f7081233ac83183bd07ba10cc6388fe700b607940f581ef1be237846fd8249042a456c366807ca0c70e1c712837d1c460e0c7108377090e3e242048ceb080e0fdc3e6847708ce418c19a850500720e2c715804116ea2ddc1aa85310c4a16b40cd802100b201bc6ca849f029a13f404a91618da21dd249fc215037245840d148638082011c124805b037215be03e86c50ded121e1be8e23071638ac2a383831c421a64282803910c6121c7f3856f0d4a38b2243c3871c4a0df4711840919d60dac1c58e2b0a9237c42a383831c420cd41bb80dd086637ec13a8355049215a44978487127d218e1be8e23071638ac2a38377070e38941c18e21066a1a642a48df10a7a00e40208047087a034406b80dd19d609d46388dfb00b60924492894309f613bc4318093126605cc367810900421be40c781b8a2cf018c044516588f60db28b1c06f0221458636086ea8d9b1b14366515f8b8e16b41128536a2bb28444eb84c3145d456e02d8096a2b3018406580aca2af183430991559f4a3cc679882d4a2a70ecc2594f43a0d6) (ReplayFast.packedGroup 6 0x4a3494a8651106a3ed416682b10386090403f80612016485421a514f8172453a805d263201549be5af851716b5402e94b926f20154a5e5fa811b16c94a3622f928ca51f49d485f528d8b4a20d432d90bf05620902907c51f0a42193c326929103d615dc1c9839d24c6483c5085035a06a266c4b1830b111540d681a830d062621aa93ec98f24db0c344ab4835809e012c21f9263252d1d0605c8b12868f172c18185a5251a172c1818689068e118c5bc4347906a2da410783030b961a142d289c30476090406a928f170a075c34d86890c4214842928529070a4a440f68293048a069c93e81c30dd61bcc1778b6b0d961b043a08191230e2dec9368b7d253e02241de8346a53f09142cd85a500b201845818277017a024c097832aa523188415a528f8c42193c15a48358606172c34289c30c821a2428f8521106a08ac5b6928f16f2009c94f8b850c9e07ac5b792910aee0764165837707260e743928b7b16fa00c40648fe4a53f0c0c2e589c30d121554158929588be196a949c5f916f94a3e41a822b16da172c18186890a3e1484291928f07320e541c68b8516fa2dec7ab85f916d614fc50e48358562172c2d28303047e2b844e186890a3e148422f8b7f0cb63e6c1c98399073a2dec5bc8b7d06660f040618834a5230ac45b780fd08be2dfa941c51f0a42285c50a927f8ab6284a530c55714c149ce93f8c0f0702309281ed283207a2e7a556c0110341270e949929f13862ab292cc0cb161b01840554aad8b961694181823b035a01fe2e58303237e49d403f49c3a53e18842d28303161a0bbc291851f0b961a24949928f248a4964939822b25224a5422f8bf5169e2e445f58bef0a52190c4e18105099a2ab294fcb0d24b249cc2e583030b4a08fc94a9299969e04645754b0d860616942e58b0d253209040f3823ea533172c1818b0d00a249f43444b0d8b960c0c3448b0d009649f402580170b960c0c34485a50c4208fc2669049022a0ba418f8292a52f482c4294b0d8a46147c2e583030d124a4c947924524b249cc94b929f019e035422f929b01f24a645fa8bef07162c3294fd29300ad4a660928afb15de2bd456d838b03ba4a6294dcbd5024a2ba2949d24524b249cc2e583030d12013c1bb929325362fd45ea90bf161b03e40ee8aeb004602fc7da845f00d22fbc5868643253b00ac7c5529b824a42fc57d8ae903ba03e47da846308be01a45778af515b64a660138643005602e47c552978b4a42fc11f529386ee014c922925924e6172c18186890b4a4a4407c9293047e118c94c811b16ca2d2c5aa81dd018a009c268808900c22c0422f802b252e2d7a94cc0f9009e2fd45df8beb018a009c7da81dd06ee0184586845f00562fbc94bcfe50c861c941655293860649649398621252a2d3c08c929315d54a56310812502362b7c949c22b05694a465ea811b169949662e583030d12117c92c528f89a20d5292cd2730b960c0c2d29259251b3e1c8a8823ea4b3148428f857316de2dfc5c2864324b14a2e1928698a5132fb428b8beea50f0344030928587c20222941c1d703a22e2a940c027004a2e4a93fc389070a3022805cb9117da2e9c5f7802503ae031c1c4802f032203ec805527d89a2459a93dc0bf018e2bca93cc0cf24ef097c1495275802e012c04452738b960c0c2d29271056208ea938c1ed059d49be28f811b16aa2d1c2948a06a4db00e42d2838f2412090411f81e91ea549ae017802b160d49a603080aea4cf499c5e781cd1771499e0ed81d1174549969318b7f0a162df2931c50f0a1a3082930cc2324bf17e45e551978b5e465a92ec59b0b461074208861f09562ccc1fd846914ce2c8424f8b3aa4b7039c817d02f091520d62348834a4b3289450b92578aae287a92ac75f0925494e3658092a4a31b5c0724ab78a3e148455b4abd97c2190c6154ab7956e2ad42b08abc956f15642ad8ab6a49f187c232524d8a522de2925c0f301cd4926018802d16653e560628f94a48f134421f52458a3e14842b952438cfe30ea920cb6f0a262f8291fc61f08f52f9e61d8c2f0c862f9a91ec55b0ac2284a03fc05700fe3ed291dc0a1082d48e60be8884a46f148429281c2a46b142461152338a0e2df2918d2310a2e145461552319846144c610522f8b1a1292916c45f0cb148ae6178c270a2e2e1a914c2bd1645489e1cd849aa44b01243a08346a4470e5406b83dd087d48863e8872b05ad487e28f8521009e01342bb521da40a2e1290dcb8f0a522f62902cc33023a481290cc6bb23f9483e2cd85a30c3e11e4907521781ae10da907c411241d48561c7841aa41f482c2d1861f204e12cc90792111142484e27a8898a42304247da520f89f2483627d8a68a417166c2d1861f006a00cc01c8481083620ec27a8830a4130f84903c0d7087d409e3459029204d48165b28c33024e47e657d90bf80c63ed268ec051031934161ce8b1d81ba10f24d6c5d50c5a3e9242dc4eb09b226ba42bc9ad09be26ca37fc3930dfd1c66016871919a5214635e848a906b0e1c28583fb06ba42fc214481d8b22166413948058e8e1d7a3ffc5c70a691c660178cfb006234540708b1f163a4814077847523fe347414b8199053620740e181c703ca078c8408d211a0a190c3ff880510b6215c31c830d05861c647e8481d80623454077802f19f611d468e92050a92))) (q (q (ReplayFast.packedGroup 6 0x1dac16e8615094946ee8dd85fca69b006c0fe92628e171c2c7d253478aae1ca23b0c0fd0ec144962909124800b00b4002506d8cda41b27f7c66d1fdd435e2d890d680270df40095329827e4ca2967c379259d4be62908624a0df00e4837470f8c721c3a6b4c3871ad14a9e0a292f890b703cc95344ff80be13fa42bc85b10ad465631e9194a2af16148ab47038bb21c0a99ec299268d4c8e2f391f0a3c317548f04d478716351a806c03520194b1e05e92c6a55b030495652cb817a4b2a961c38525854af605e92bca30f07448c352f781aa4cf2929c3932699469617f9322a2b7079497b5133839644ca2eec5af23490d6e2ee835aa28f02dc8ad513183ce44c28a1c0bd228d239e06491428f5f16c447346358c6a1eba3cbc6650f2d1c36929870ca577018495d5299819e4a6238cc02b0e3149a60659268a37f17248df4f8d83263e327c4c38d1f114d562f880a904ed1c3e186870f0d194d1e0fb830d05a9435e86b91e0a6870c0c34245838afe160c8aa5341875a3cea99fc1ed00ad4cf60f3822b052912360f7857c891311cc077404589120114246533781ae0232402c165210d03a6234850b01d2201424540e988d20fec1ae4013806211b4002c013000a000c36e80e8a16314d40d84d7380aa014c14a41a383a214a40c881a29ae3033c057929920e935ae2cb84169ad3142c1ff84289a9703f435d4d4781fa190c2494009804e1cf435d80090681313606a931a965f033c85045318ea610a2281c5a10b56106a112d33d267e140c69385311ad20e0c6b783791ad60e146b983811ada0ddc5978b2d09364d04203836b044a351c626422580c6459c043893f044a4c3a6a3d337031a34e23d1c0d707c2459a281c5311ad20e0c6b783851ae64d1c2988d69070235b41c28d7306f235ac1c18d6f267a3dac0f58d4703ca352c0c881ef1aaa07c46ae8047244e117c2338d71093e4d041fb84092162333436786d50492053437c8735037206dc28182b90f454d061bb85311ad20e046b6933d08794cfe2988d69070a35cc1c193471add4cf62988d6907024cf46b650b18a6235a41bc8d6b070235b402084092682017c66645318a6235ac1be8d6f08ba0dfc6b983771aea193435286a7264a42c42b9533b84ca16b2944c13325114c0e2c885a104751c4e38986e88a6314c499d50b781a202ba298c377066a4cfc298934d165e2cb485b8c4d01ae0194981534187ee10249a08ccca16f42dc9a14f4f83de3d3a85bd33f066a00e41bb8b2f165a11846b7838b1ae64d34298845b216e00849a9c07100de16b285bc33506ee4cfc6b7838b1ae614c49a68b2f165a18940cd85ad080611ec85b535188b618929a7c0db087d4d362a3840706dd4d2e06b9302a693125c2b953478c9a35d29a2c29d00414cfe99f8d6ca677118499d53439a4e04842318d70a683053404a533f870e11846b7533d81b6035c69c933718994cee6b7838b1ae54ce606e843683bf064c0ef5337824e35c422f8d6f0706118c6b4533585320b0c38b82d4a1b319b486c5333853a3f4a998c0cf0f794cbe7d785fea65b148c290861f08f24cae1c7836ea65302e48fe52f9a58a037c97c53278d961b5c04a800b01c909d6029849a84db09d42d0826ca64b170c34453239efe4c862cc8688a63f1f4439590eea62b4c541f5452f8f921e14297519d8b5e467298ec0d32637018c0435319840201ca98bc1f90875416682c8ac6a62b173404383eca627057425752df87020ccc1fd92de89233f943af8490a6230db49668370a61f15cc799c5c51e654bbe19992eea61b141c24f84fca61706440db5309804e0e047f25307823236a2982c39100ad4b1e02f92c69d133a3415d8e88a6070f740445301825e061a97fc3850d754a1606b9284a5fb0ffc04a52fb8e760d02121c39d0b8e15f211cc2390b32090a97ccf3f01c94bde2a481c2a5eb0e4c1b852f3873e126a978c0d3011113fe05e83ff0a0e127c04a916109fd4bbe1bd835ca5db07c402b4727819a062a36fc7270dbd4bae2cb841aa5d3056407852e780b64b9605b8094a5c70e441b652e180c2032c04452df88de0d7296ec16b01e14b6e79f92c4a5b3112425652d78bda1a5a7afc0631ebd4b5600b8056a5a70a8c31252d186f60fec21452cf80620ccc85552cd8bd2153a032c06500ce16b23b0c4930ec20b2a965c3ff02820252964c24f01254b1e1fe8094a58b05148a252c3866614fc1af52c182d2428295fc231051d4af602d83c100f94aee0658086a573111c240475581a6015a215c381017a0f0402d875508554ade202840b0b594ad61cd843e8e8b0de4199835d06821cec3a252b38bda1a62586c413075210448b585f116194ac619281bea55f0c0c5bb426384b2098c2d652ad842a01f20e0c01f06ce0702955c02f25531ae439382c8a23b009407b802d07164472953c1d505760b22952c01d015d4a8e3bd849aa543072c0c881a4a53f07c40f48536800b1d1c7f2800506b948660629218a53301ac12c80ae9e9f03747a7528d804e0e0c7f2528980be024a937d299024a046c56f52638476090406a8088a42b11b459f520f940e402e2ab8a08938749bc08d928880ff172c181868909a201fa41ac50d185901fe2e583030d12118c03f434780d23ed203fc3470b960c0c34289c30d361694344859b0b461484292820f241e) (ReplayFast.packedGroup 6 0x1a2c32082990c2e18a42ed86a506063eaca2b88d886b7156c1ad45db8c2e18a4179863305324554333868b0c8207dc38785d50bb6178498b8a1d09be139c26c86a5151220445468935109250a44544a89951229dca2bc4cd21514c5e17981f70e1e17545055221815209c28cbc4cd25b1204626691988c2f0c3414c861710223eae179830311ba488446a4811899a185c186868b0c82204435290171f5642a42e588d911ba465c46748118c2e0c0c46b461785e607dc38785db0bc24c5c17982990c664554333861709be139c26c890d13fa276c43e8811285227aa30bc2f30c660c3414c861722aa199c4fc890f13ba282440a844309e627b443f9429a3be0dac05493331e994c5e31984cd03ee0bcc18682990c2e110425583b30e1e1784333942909be4c5aa14c1f728521c3a910c105244226b28cbc425232d515630884a4a77f4efc2525453820a451e25f9146a8a3165c25553179012276425585a307720edc98b544f86d61202a24c1f7289d1a3614c830d0b0619cc3469448a89f175438750c7a18e1cbaa26c5eb0a9d512e08f8c7ca62f4d149e951c78bc64c5a8abc1ff238d0da6226866b22ae0da423c541da83a1a42a24c5830e151a363e085891e921a32381c1b50e05511e2f89108a2af14849e948af820a22923d5c4b5286d16162ad88ae8b031eac2c0858522ae19c28d4c561235151162d88670a2c716841489162a8870d9419e4369853a4dcc1b48f4aa67b0bd499e544183ee1c3a2a1c55b0c661e2c3bb85430572191aa1fc051013e4252a1ec44d23a14f663e487c70f1a1ddc9ec82b90a8550ee2ad94398f2e404439454378baa435a1d1c1f9074548be082922f05b950d67fb82d4a34715848d185dca8670bfc7bf859923b9133e1d684cf1e7550c62c482dca38706d42a147b382161f0c8e147ab8cbe1eac80a87d10f8e1eca9dcc2f503ee16d49dc542f8a4215cc61d52f180c64bc28aac3110bc607e48aa542d815217c4a15c7b70b5609caa14c5e113b90e8e2f283a31f8d509e2d0823e8f671ecc338536fa6da4dbc255542589d62282832d0650ce9508e0fc82da956b158455a54218b5e1e0aa0fcf3b0b3e1a42a0ec59f1e51506e34a8f6f0d21506679d8f810772043a153c2a70c49505e3538694a82b1134335847b02ce4fce9f98f28a42708342d6520d86d617a48f84a8b8d4a1a1a330c4f91515185e3308616a343468427c9212a34348344505157a3421f0230bd1570c2e405439887d32379455e2c59156a81f503ca0a84fb09e629d2a0acaa709e22a1aa09c17502e201a405754119a1a050470f540f916a22942778898a81b016c05b807ca81749a40b75409821a3ed2711c0531c45501e68681531ae9383e191810b1c1d50161d483eea8070c94959537d85fe4df2a00d35302294ffe89b818ca7fb4e6c8f853fb8bce1532884c5cb00fe44229fcc5c30a754df6190937ca51717bc94553f7875a0fc29fac06501154fce9b993f18b4618929f7c38b09214ee69dc82daa6e70a749b953eda68a18929f5c29b05e14fa62948342a7cf17c420b53e5853608129f1c5ef0d314f8601b80390aa54f7e2d5823c8df706dc37d86dca7bb0a6c6d953db836a1e622a1c5d30ab618bc2a145878b0e0f229ecc55b0c5e191a9ebc3b3095d4f561d987b6a7a7113431253d18be20ecc2d653cf80c604529e6c15d03094f2e19f841d07d54f262d785610bf54f1e21085faa35317748d485faa6ff153c9bf85528e0f094438385429feb17f47fa8542a78b1c243bc82510bfa43d60d990f48d571bc435553c38aaa43ea9b1c29d26c54f062f3854ea77f19943b4876f202a1cc42c582dca6c707f49b153bd8b2e16ac12053bb803a043a67ec14119f9297e2d985af14bd4ee63098782a76f4aec0b9421b80f6170410d53b59b1e052469a4ce999d2054c69c53b399de054c6a04ccd827a050466653b1987e054c62551e383fe0a6c17e82eea1a30bf48685119a3c61f0c1774ad78ac22b5a707c2f107cf168434c43d587aa0f9c2d64db38642446264ccdb3193204647054c9b9b6a383c08c8c9aa34f16bc8d35147874a1292366c6cd228d4ebe0328088a75b498c0318240a757035404653a9867e1772990d32105dd4e9e2ec85fca74b15a42a741ab8b8a14d40d58536a60f4c1c6fc53a3803a04429d0c31f26f94e7e6c7811f18d54c1e9838c8ca73b01243ac8428a73700e41b480209feb06cc7fa53998b3e12ca9cbc0d726354e167bd826f04ee079c9c253958e921e729c9c1ef05294d869b084aa959b156c566539180e2018c1f8538f806a00cc0ba538d81ba0a529c5c29f26ae0bc29c4d1ef0af614d29c3cfbd07e13cb629b8f2d0a754e1606782949fc3478c3e182f0835706ac1a547b78be23f82102c205063e0bc22c7c3a50b1e1e0c398876b0f6d4e0e6548dc32703018c045537f872615f2864c1fd21914df61028f7ea6f7028420951e78216479a9bcd093016601ac17753778b6e18ac2965375875a12ba9b9c6231f8612ca9b8c4af26df0ee4010536d88a20edc255536b8b9a0fca9b4c3ad1f514d9e16782b4a6cb008401c9322a6c706a40ce53618c3e16b29afc5af0ac21e143bc85dd077e17ea9aed357231145262b09149135941160da9045268d4d6e0f8857ca6b30e4c1b653578036044230ac6610bc607e418887830e5a)) (q (ReplayFast.packedGroup 6 0x1ec1e483810795087606a829481d308745178543133603a450284cd08920bfca28868881d308745178543133619040748a1b0b861a948ee42c78f8a1ca215bc08b2702082c1774211836a288a074c54313360874517864101d203fc352911e81d318cc10e8a2f0a86266c17f829b237e275c2dc85271f860adc51483a5097e18a428d86630cda1294222844313ee477c51185d301d2469c32391bb033e1eec13c87831f76084447140e98ba616e43148633058a0b1c15a819f0a5a1dfc3b887850e921e843dd85410bf619141be80e8856f18a43b590a50ed10876313866f0a86266c336864114521a7c2d8821d056e238c0ff85cd0b0e19c41e687c913d21e347b98a230ab6470c9f4918d1235161e2638a10879b28a42d886270ce21f243bc8a29056e238c2d8946f2792284215bc2fb145216c431386730f8e1ddc3e487790f1a1e1410e83bd0a86266c3368633079a1914241829b0b0e286c2ee82b70996284450293c923ae27dc3a291df1446174c2a042b78f8e1ddc514821d079a189c31986470f921e1433786410d3e197c3d68fab056e11242238a0501de13046c445879422423450283530b8a47bc7999079079a28a42d886270ce61f243bc866f0c821a7c9e491d713d227dc8ef857b0566014c218818d20d10f362aa90791f85087651485b10c4e275c264907b0f921d3c3808779142210947a388e305f601ec1e483cd0b0e163419f85551f8608740cf85389e8f3d1c4eb45878b0e17ea7a3c627099241ec3e387770f921e142a1899b0c6651bc32382c505360bf415a908f033e14b450d4675a6ee40cc86a458b81164aec99b8067082d150e1b48a1106d23d1c5178a290b620be431384c70cea1f243bc86410d420b442a180ff020a28142248f2322a6275c21a89e9084a3b949e4946f0609150e1b48f47145e28a42d882f90c4e131c33a87c11e921f1c3bb87c90ef20a6433286330f020b5c2c581f70a8640544718a23088251bc32293c9090612144f491c913ed51be2aa90fb1f853d1e1b48a1128f6238c17a81f71e8e13342688a0513ae04142e0807b0f021cb4397874f0dc604b27a3c36928f6238c17a8a1128fa1cb4397874f0dc651fc4eb85c100f63d1c4f4812d23322812096c4c5020a51bc287812ca8ff19043529016a8fb0da4a3d88e303ee0bd43c080ff020a465c502547b8c8251e63528848879712fc1e55477a4b6000c428542f874a1e0a9f4c51f285d4e2e1c293e8841308249c553d18cd64f426b4c0bd1ad113fe0a684fea213199c8844a5f8b62297aa3acf6b00ae00cc209433b8cda0cea8d7c629235d4aae01292aaa8e7014421f547180a215f2a37c3a5096e0f22a36c559159d51aea0980cf02e951a60fb88bea023410480891c2a8cf164434854658ed21dbc80a87310b160b6aa31c197038d51862c485faa8bf4e0404583b91e5151760548f4ca373158451b91b92791516e0be8e2ca8b33fdc820545785320c2c87353c98bae108c2fd533d8ba617ea8a4c33f0aaa428a820c29920811afe28d86bf146d3f0e50d856114512a2e0fc82d48b03175c21193c886d316041868369135a24d650584d913fd192e4ed84d913b9176e2ba85970d1116062c085db0d1619042668a8a8c2f16ac3eb45818c9612d41868369135a24d43198fa50afe0a647e1861709b245241d98581144d4a7e81986708c2f0c3431983691f4a178430b89e6a293185c501464b86d23f0c26c830d135a192c8cc89fe9f87185c50749358c4e289a325c30d0c660da47d285e1135a278a1b4c64106d21a2c2ed8a8b0c961f4439584cd267a23543e9c4d911ad192e2ed83690b96190434586a50d090da630b83688c9307f40df436986d227d432484eb140519261b489f50fa21cac99e88e1103e1f4c3bb85db0c6611243248629143243ec7e18555058a192c2428a0e8c9311241b489f50fa21cac99e88e1103e1f4c3bb85db0c66283c2428649058a3f0c50c8a37144d0da61b48a0309b2283a1b4c4470fa21cac99e88e1103e176c32083690c5228642e38fc3253e0b3a1b4c6410d161a8422387d10e564cf4470881f0fa61ddc2ed830d0c660b448a482c51f862864a2b86450906516449a8efd06d215caa2cc7d30eee1914241881f282a0caaa2bc561144d3f0e0d790e30b8e3cd41a6908f269a4d142318fc304024eb425851498eee18cc323855521f628648a48a26a88f0cd41aa54318892454aa14c4230bfd4d0e2ea85fa8d8b1b1414245818b02110433887c109663c947a48fa501fe50c292dc0f724b51aae01286ab254146ce87d91b323550d3e232834f00ad4c5e11d823f035200847e180630961185e17c86168f5b1ddc3d652218b3e0fca3d6c51b0c521eb47d551c183524d3285ec46321c53eae2ee8a37067e120c2324a89951204ac0948c70951338a40928cac946f18a48e049458846109451b48a98cce511a296c6290b7214b2424c5cb26851f5e2f892208bb7176c45484d91091176e32085db0d161a841798617061a0b443eb832b126b411c85e47d7928a0ecc33582f3061a0a6431988a90c2e176c224915301fe0b5c39887d7135a3e947e884df13ea24d40548f4d06d628724a2c8a909c60bcc30b85db13cd24d64a2920d053a477a454c5db05e6185c507484985e6185c2ed8a028e1f041450146178c66189c34645db861a) (ReplayFast.packedGroup 6 0x2e8aa36c4b1140944f62d286210a4a148c1778107104a008284cd0bf00964c6a5cfcb2d057a2e9a56cd46d18752b5656c8a2895832e7c5608ad50a3e148c1c694fc95ab2e7ca7990990a422b54a7f8395072e288ca7c913d0a2e2842a7fcb9f1582147c29194fc95ab2b045cf851f0a462b54a7ec355055e46fa56acac100fe2e7ca7990990a42014c02a8395052a0634a7b929315a953e6a7c8c14a9ef53dc5bd4ac1945e2e7ca7e839708ba53cc84c86210c3214843518c3b186e51b424b906f183a131c56054fda1321a8c61d865528db2b3428f8521144a51b456a5141a2820e2c1c48c20a283450461654fb8a42288aa7ccc250a7e2ebaa7bcb6b0a7e2e1260ecc1d187514be2db862b0a5e4352a7ac3850716302aa79c5210a4a47eaa6ad4d5142130765dd853f18390816a748204973f0ac45cf54f1a96a28a2a75c1ed27192e7e51494b521322e7c31082af17ea53ac03f91bf29de0bd410c899b056e2beaa77c07f11c553ae35194ea973314a45cc4ba1987630442948ba0a9db49345c254eba132147c61d8c11174214a450d54e9820e3ed2a73c0e914595396108891aa9c7266c17c8a2e842308444b154e1985e14345c354df82c6062a915c99b0612258a84cca1129ba46c4329864f0a3e1484915839d2131537628f852122de4262a6dd2d5010d52b628f85252959536657783c31811535e5b6821316e153560be888aa97f20947c38b85297e481433f8bf4a9a720942d28621217e0bbc17c899aa9a32b845b6821516d1533e0d882ad047d53365908b0102722d0aa65cbcb1736085457b4b8f977a2e3c10a8ae8a99307540ec8b8ca98f08f418254c587ba0d52a61c5210a4611d41b84b8b971614a45d5524da49a2da2a60c0a5082d52fe094845f18654a7e94f852aa97b2b7459a83c1166152ee95d8270a4bf497c61954b98a3e1484243c053090d474e290852323a52b362908acca96f078414a54b58a3e148450d855714452b6648d827f11c52b4e26a8a04959b2b342b0855715b12b3628f8521159a2b4a5e8c5f917a152ce28f8525045252b60f381b0a4c349846195293970a4a4c5b64acf8a3e2b3c29094ad15a952c65cd8529181952be32c839f1f3552b632b8a250ab230ea894c59b0b4a44a47e454ab873e15daa54c51f0a42121aa53c39b08795296a518d9f024231f2a51c11d024e31a27ffc39b1ffd5286486827f11a910ae78a8f1d1d66399c7818cc11a3e0ffc2fc82150855527e725850f1e2952767258f190a2e3c526b5c5911ad5526e2e385690a6d526628a85131e21473624b8654a0f716f4313855b239a41eaa4bc113021e112400d936ea5d716449754f099a361004784511f8c4e447aa4ac44d291d4f9e1d993e6a92717b41d4841aa74b179c9f0537187220e6c2084e0fa6da3d2c9b849319262137c2758aa292632a5426c8a8c909f26544988e0f109e4e92a47c03500721202427c8851452139c27d8a831e56213c0868fb5089a43629d2ce0f126228a44f884f91109383e4988a29132a042c50584df09c627c479589e29263383c498832313293f2e9d285c70ad23f2a498c9951c1e523c44283b312ba0c8450584e10aea112425982e5031248e478f86a70f52149429081c716d624c454fc49701da11ea498c931036a2a7aa48cfb50f51383e70792b3291f282c44284e513c552362858e249c1f26543cec10b1c1e188c3ce530580724c12863c2f500f6431c86f4f9583b23e52a1ecf290b3e1a629e3c44d07664f1ca1e50df85ea437a8c9d1930a8909462ef8250a917178c3025489897a41ea9f3c5ed08353ede1d493e68c6b3f447db8634a90f0e3c1b853ed8c1619ca1dcc66b0b460ee49f653f18cd64fc425953f38cd611349f954218a3650827e2c51b0b6e3f147c854858f8219da7f1cfe305b53cc639887cb0ced0c3e0fc830e8c1f035c8bf45798a42147c2bc46058c1e18143058f308c0b3e94302860ea9070c348f054818b6219ca8dec639237940fe2a9854f066e4d62128c309208206d481f8250a8ff077c0df81e3056951f60f581b0a8f701947c14d49842a3522a37cd7502723432a28c693051d50ae1db833c85cf0bf417353d38cd64f4a9ccc17100d205d291dc4332475408e81490229fdf154c7f7854e9473109451c50f58a1e3bc23cccff7151519c62ec85b10ce21f24384827f0f3243d47f351f18ac2156450e400783a60a1438886ef0d76001c0d0479da7321a621d1c51b07461e748f842e785ce478a8f8c5d723e1474e1c9836e874719941d1462f8c5e474a173c2e721a14f2675085291ca903a60748962a78f17a41b5944f02ca106a976c31125d94dfe4b6836913494bb618b8946a3e315849e351dd86ca10428ebc5cd07d50c3e18782d8a37716ac9314ecf9d9e395a45ec5571179469e1b391f08d1b18e434651778216478a7f7c39303d615f27e0c1df035a4dfa173c2e71fde4eb40d48fc0a23f18bc2d8855b23a9429639282c8a06728042b089faa02b3ebc7c84ad18ab6155c5684ffd8bda10427e1c4111f770e441b84fab80d2043a7a3c0d905291f161ce92ec8f5b1aec36785408eff0ecca2e47698d363c7a3a4c0a90be2036c06c942a8c8b0bcc8df45dd888e3ff22dcc01b0229161e36d86f922ed150602d80928a5b08bc62644458c4a129c08a43cd819e0a4a1e5c3a50b82)))) (q (q (q (ReplayFast.packedGroup 6 0x168c30f85210a461be45bc8011025e1dec0c380cd161e105c0a9836f1662117c37fc47901e1004637c8b791812187c5178b5508be302c1c386ff15b22cc423d925b1076228485f834700222bba56ccc090b36168c01a834702b22c3c20b83ff113128be60480ff08be302c56c8a2f0eb61b2c36b8b53166200d45a48fb500c2016458780bd25f92d4e06f86d301cd2d2601a9067165b057c3934ad981fa2f641578beb22a2047c57746f98df203ec56046f998121be45aa8137018e060c373875d145e2b0622f8c0a945f30241c3848b0dff166c2d185210a46119c36984691662301c01a80f106ea53047da46f9818e147c22f8c0b01f60e1c56081830dce1c8c3ae8a2f17b21be41588b9325021aec249848b0396075c32084691756303c37f8c06958304f40a08b31161e00d41a34a2f81f614842928a2f0392073c0e18baa945f0b241658643181e24145d582bd05722cc45fc8a2382ce03b250dc15d031120960f0825d1f911e961ce85768e2b097c96046f9805e53cc5d546ef8cfe0c1236dc18b16f11b4e23385210a4611ac2378c0b1f76301a1acc37729ea0dfca618c0684ef08d495d41bb82c63e5a021c0611f05004658780b700ea00ac09785210a4a004402186d302ce05745988b7901e60bc436786f903762eac0e3824504ed0bc602d85210a464b2c9728c0907ee10049958c068377008c37781bb05e22f620ddc6db0c42186429081cf057a06ec35d80eb06ee119c1ac906f180d1b4e5aa80df166200d483342f1855e2fac1588b93043244ca13bc12f161e02dc2a086d30e2a148429281c31eae2b340e48b931786085414240438b361694021826f84ee2b341394043961e2fe4137805b016e04bc17886cf0df200442908525038e2eac0218b31057e06dc0e781cb17b20ac45c94043961e2fe4137805b016e04bc17886cb0dca1b3c37c8075006a419c01a8bf90b36056434c8b790146148429281c717560044097921129d2010c2ddc30d11fd010e0db88f9008613640c1426f8a421494122824f04dd0bc6290852501264b24122826f838e2eaa102c0b9018a2c220d9cb9f026204cc57f40a392c606cc18385a50c42028c18483151116266c41294e905e1028e48d85bb03660c1c2cd85a50a42028c7ab826f0d462b62051cac10c420ad417985bb0a3e28bc50d85b70c56028c13c8a2916923ebca4040a392c606cc183820521a2266c185888b104a166c2d285250a4609cc0518020840b2b0431082b50b7606cc183859b0b4a081401b8acd04e60d1c1788304840b2b0431082b50b7606cc183859b0b4a09bc13b8033040916ee4b181b3060e2b042cd85a500fe16ec3d2899b0612539c48d8657120a2cb413747a583660c1c2dd94328ee30afc59545bb8b761dc417f899a8ee306cc18385a50c420ba44cd45bb8366258c184807f060e2b042cd85a50c42147c2908a231436246c471863d0b7607dc5149385296a174c15a82f30cfe1dc43c0872d0f1a1de47fa47718b46187c07f810528d908161a387a5060906ce4b1820503661dc428f8a1b145e16dc13c82f31f221f243bc8a291693148451194b522b92b66560851f0a422d242b98ad89693147c29094af0cad2b36290852503c2070a108cba316dd081610881b30b3616941028271120a2e3a102c211040a1884560899b174e2b3419585a50b36417430f816902d62d249f88105140908163b882110b4a166c82e820511162e9c56682e1142206240be8b53168508163108204974f06cc2aa8b8f8d462e3a5cfcb23028a2c0a5c7cac10cae2b625a9c0ff0c3e1884445810327e228125a4c34716a6099c5a44acf85c23eaa566c59b0b4a09bc4828c008423084448d41b38ee201fc17f81b306522b541478bc08367539c566877105fe01fc1798ac10a3e14845118a1b11c6266c514863d0aae07dc14c82d50e5a1e347dc81b3057a2b3c5968657297e196a567cac10b361694137827106564aec0b4816b02c62b745a4811916452b365608acd29e22f92566c77105fe2b045eb832929de2b3433f851f0a4215cca5c864d17be06349208a10959b2b045668905171d2b365608be5159e195c5664b8f80fe166c2d2851f0a421494a3e8573213e3e6ca5d8b8e965b52e49c949058a4214940f281c28ee308443b88be915822f545cf85a50c42241417794e9165a53545b84b2d8c4216941778ac117aa2e7ca748188920b2b045ea8b9f0b36187c2d286210a422e9c59682b51eae03b40b3816b169e4fc489e8271120a041449c513d8c42147c29282b52262419a5d3cac117aa188429082bd174e3d5c15a4b9f806a00dc5cf4771a9f6084456085a50c42147c2c98525056a067c412891b143644f42aa947d00fe28bc2db94d326ee08fc3b8827914521e848aec5d30bf944f6a738ac10cb611842d185a50c42164c89e899b05d20bbc18f90bf08be03b44458fb50d120fcc0348a1122ba06240be93b2a27b0b4417a94ef29c52ea65938b3f0a7e2cca5a4cb4916420af45a64ba3a4522daa108c5210a4a09140e38211065253945d44211848a1694310913d17460bbc2908525038e08445a495011f0e2daaa80c11915ca53fe117828ea27b14842928245038e209410894e9065e2ea25d1c2450a4253942908525048a071c5d4832f227a0b848f18ba2a9fb125c32d4ba38a42091429281c715aa) (ReplayFast.packedGroup 6 0x441cc8a572462047408d8bf105662e6c0128a3d03923f9442886e908ce12c40c1812f01e12eae90f90bf16be011408e8c2a974f04cc96347138e260a125d2cb5515f62bd457b8ae301f6144c0eb88509747031405f8ae6973f2bd42898af6972703ec0798b38971f17e458483fd17892de607d80f917bd2d56012802315c52d4e0e48fc920791d060638740969330b490a8c1a8ee32e943b88bd6957b196c55e925f14492b665af8ad916c92cce066818c95b3190c5a6404580220114231818d0a3e148c0298ad89663037c92d4a6783d615da022c0450022299c5814b0f8cb6190c5064a678a5e00cc292852314ce43fc5704a6794ce2d0a577c12116852b661aa85a30b26036c8f54ab7956e2832560c0db08791b4e2908033006e2c4458d8b19160e14fc3694a978bb22a4e2d791a8952330941fe8c1a94f70fdc271940e94eb0fdc271902694d7166c2d18416947b147c2908576905f0df46a544b1985611b459d40458022168c30f882f008a2d0c53a8a5716fa118c5c084b108c229ac1de8a3d15822dea51ec08f147929ae52b8b7d011e166c2d1851f0a460d54029838d011a10545bd807f14d529d65a18ae114cf04842318b80808b0044022846314cd29b661d8bd1184d28f62cd85a30a4228f2533d16f14cd29ae1fe87f094cf164c2d1851f0a460d5480483f0808b023c008859b0b46148452b8045147b105c7c44045905e01123f8c7f1147a130451947f1897e132453d40458b46004452b859b011e1054548861f0c424fc4230846308f22a5c54983bd0fe2299c008851f0a460d541cc814d258e1b3c36a875d0e6a0114615849f0a0e29d2022c51f0a4211a4285930d14d629b4022855918651fc660a8c171832142c3f84a938c3e11e431093f10b46166c047841515b2305460b8a930ea635a256ccac114cf30846118469093e299a560c14d017a4b1c36a87591ad24b442838c2a952f187c23c85a30b36023c20a8b5f16ae2d6c5b084690a0e29a2549c0bd228a4b1409780f124b92a4652b852107ee3e2437c4a578a3e148c1ca94c4949f30642378b3a945f408481348c18c5616dc94f4899913211a42358b329133305c2378b3890b300d485f48478a3e14847cd48398c9a15ca417c01108c620bc5c090090b46118c047859b0a42105c7c486f908c2187c2908f8908f2147c2c985250a4630ac60c846914da20b47da939106aa01541cc8c330a7e070c5da482f8022166c2d1861f096a12ac41c90bf00c600e4824948f2696045420886f9052220b441784eb014520e6008883908c2148442c8f89108e10048048b7a90b30e5428f852306aa1184015808f0b36168c30f85a50b26148420d843300721f34233847b00ae072442c8b7f15c2141401180b702562dc415782b316de03f4428838b170a3d3c4828b6d047a53441388b6b0492230242cc159030d211e2d1861f096a12ac99688470b3614842928a69204e2a0453a84ed0146226434c928b02ba24940e3896f036a2daa423c50520122dfa41cc5a30c3e12d4255801108c2023c2cd85930a42105c1f88f890df21fc4282850718411fc651a84bf14e91be61ff840118291b6e1c894c288fb187c01a803908f91b4e423884d0972216233cc2bf0fe1123e3b1848e8a57447492a4437898212ec25f8a5686eb0f8499b4359898a131c5274011802230341ac8b5506ea048457743758a4a148c1ba803321fd0dd61ac8b550022166c2d18b0f086e0fdc20b841b01ae0e3c3bd84670a562cc41ba914f0db514ae30f84fda986119221bcb0f0022187c21b846509fa0ffc2008c09180e0e6ca6144fd802230341ac8b55093e168c30f84ab14ea14242838b792012302221bc35916aa2c3c0a68011181a127c2d1861f095614842918b310da60dd4452889f0a0e11ec2408c0907360dba1bac35922a205ba1acc5a30c3e0044255859b0a5e0d6457790bf00c600d401c9049291e0454598841b05221b4c814883886b314bc03a83590b46164c00883f3161e30342cd8c09082e536428383ff14690d660088c0d06b2036c0938b7886b300446068127031a2de2178c0d707c2023403f84d28023117c1788011181614348048b7885e3004422f8c0b0a56187c3108359093a4fc43d18aef0a5e2c3c1ba8055009a0144908818716f2132c0a0843705e20fdc27e452f80660d1a295c46708d21dec60343758a42148c295932d14d20dd42008c068a57023c2cd85a307ee106c1c7877b247e40345bc814105e213f68b084fc86b3117c60580110c3e147c292852b08ce11eca47932d08f210241b18fb5161e00ac297807f09a24cdc5778023016e19e480681b125aa2de45c980dd295203ec5e18c0f03a60d64428467980fe4cdc57780b700a206345bc80fb02820bc436586e5030514be22f861f002214ac23c932d08122c3ca478fb500b20d8c1fb84671816134c1f0843315de015c05b852f0d9e0254097814121d22de2297c75d008a19043538c108a57302c25a851f0ef6301c2348a910df22a5c26983e1145e23b4295819f0a5d14ae28f8a910b6e18ac2908a930b4a164c12082f30cf21f243c2852b0aae2a52517c51f152216dc315852115260bec87e8beb0f921e1429585550ab22834157865a8df301fc26893370df22bba3bdc5210a46521a37cc8ed00f62902008c0111812142c56040118b36)) (q (ReplayFast.packedGroup 6 0x53dc5bd846d15360ac492645678962159c32a92708acf062c0f694eb052601fc94586a283771af4258853f247e1dec1b080b700822b340dd90090cb62dbc2908b7f170a53dc321898283772b34258865b247e1dec10881bb0ace52b403f86a716820af45dd45678cb6147c29086fb16722cfc5d485670d891bee32d87150df506ee5668b0b03761dc238ac011067e147c15e8bad17722e2c236864315391bee5ef82bd17651af629f8361018202dc0618041016a2df45898bc7104a2ebc6108b350c3e537c5fd82bf08f611ac4a9453f86c214fc061804116fa03047c38bc68a7f02d40c6853e8acf004419f85291716486c15e8b248a7f0d8406080b700822c0c5b68565008212c441294f7170a2dec0198b2300220cfc30f851f0a4212042378a9b249a079c7ff44fd88d6037c0a4925a86c301045708347816a0632102c69927e229d405140418082004405f80b9040a13f493d8adb0962209457d8ae50aca2bc4199853f068e2b742978adf01be04c42b383610832492a2b3c56508de2bc21a3c0bf09fa02e456d8033068e13f405f820501722b6c4128ae524f612c457d856515e214fc01980110c3e1694310851f0a422b7c2b38aeb05de264c1698aed02d64b7423c8fff026e079c45b852915c5159e27e80bf040a02e456d882515ca49ec2588afb0aca2bc429f80110a3e1484a598ae30a52284a27ec4fd0e8200cc85f80c709fa08143a0804317da046c5ad403d807a00fc05a82bf230913f61028acd0172157c35e84fd1622004410284b11636149428f9131160a14a4020803f160e14fc37d87150ace1e4437694eb041e068a38ac1ed0c820b3a37dcb171636147c290865b16161b163218ac88d7b02e42af84fd1622004410284b11636149428f9131160a14a405a852107361af457f8acd160e14fc42a933f16160af44c046bd87361af400880b90abe13f45888333040a12c458d85250a3e44c45828529016a00d402b81e1160e1b1439f938b077a485a362c6f125411af62af84fd0b36168c20d438b807a01041c544fd8022081425880b90abe2c6c292851f22622c1429480b5071e482401c8011067e187c58c850909fa147c57f933f16162b3458382bd12f11596204852a8abf00cc0308fb48a571484291932a89630e74423438b8716039a249c33306b90e6637d80e487171b743a3835c840b0314063820517462f1c030838b250a2f2a1c5c0c517460814019811d217e2d2a02dc1c903b607740eb805b1779011628f8521107100460088461008906061bf8fe4812f147c2929267226240f202dc5a50a3e164c29294cf171901260678714808b004423180450092025c5cf8127024a2fc4157805b008a025c0bf81810046049c08c8c2b18662f845b0838b0c860774297929d1631025e0228097004602fc0938119024a30ac5b08bf101f614bc1578b1917c200ac02d8c330716190c0ee900680b70114093801107320e5408c8b610a5e2c6402d812517e20abc5f080bf0a3e148c1aa83bd108e24141598bcb176a53245cd8249042a1b14956409780220e641ca852300920114290852515ea2bdc07d811d02522b7c575852f055e2b6c574802b0172124c4238905056628f45738ae516aa53240268249004201649228641200e0b2c1be871f15e21b2c7c483f7012d124e5748af5161e2bea217c37d10a10e660248045073230ac0938af48733011421780c70022147c29185930092168c1f88355071a0e641bb923101f6124c245875f096214ac093812915e22bac01882b3174914ae57b8c19004604940188bf11fca0abc0ee8be089630114008851f0a46164c2d183f106aa0e64027920489270114008851f0a46164c02485a307e20d541c6846908fb30640938af0885f004428f85230b2601242d183f106aa0e341cc8377008a48c46108af3184a305407d8023017e00c4217846910a110be0ee81d717b60ac45cb4049808a004452b8049018e03143a08c23178e01847c1812917d90126258801114ae01142cd85a30d7a14bc42c90bf007211f493a8415077a012458d8b49152220b2024c03910b22e4c8a09231092614ac02487590ec610bc6108c15166a11b424540498052147c2b285590abe1f6c02445658052147c29088550fba1594024452b8a3e14842b0855b10a9124e01c885917264504918852b0eb21d8c2498c21162e305c1fe84288a57168c2cd8039082a00dc01488591726450491885210a56499c02487d90fbe1f745c794f88a5721645c9851f0a4a44c4296903d0a560124094802517211af635e8045055e2b665ab811d02362fc255ec0351f691af60228b790022295c25891410d7a047408d8c2318662f845f88abd03ba0acc7c1822f1736018414780251632091401590f325111af60228b790962196c0088a57228248c45b28b5f16b62d845a68ad9025207745128b4f0bf20acc5a58b471f0600940308b0100561af46a34b5796c204a45a7452b98562e6c2958b3a8963147c291801107320d541de804514ae48c42908bab01f612c401c8f890f9a42fc1fb84671642308c08e8b5a96430e1c2149005091512c60228011073212c460c8a3d009a42fc08e8b5689632eac0088399008a295c91884b1147a0df401880fb009a07240f581ef217e2d2c5a3802524322144097846708da03c459044b197560df4018804501f6) (ReplayFast.packedGroup 6 0x4b2606c1f70b82163a605c26520be16b2604d47d0569301e14d82ff26412d562268f62946f02cc058801b00a206fa3ddc3b707711ed63128465067e00423cad31f29051c562ec8fc68cc716d433181f50bb209fc2ff879f0ece51543ca470d8b66109499e46bf892e2832000c213000100360068092800302ec0e9824b050a0004386464983f61922318c2b5053a06fa2c0c02301823f92250c715094224342c0881112111606250890d0e2a243c2c086310f3e242c3a684cf120e13147d988bf0a4f133495744a18e2a243c2b085270c82301c26d84d709aa1a9443089091216111c2f686bf05224acc48388f711fe0c1c2e483a909a218cc14c87b516aa4f2c25047b58906143428291c908f615cc0b08e488d7f243c2b087151812242c408890d09b6218447b863325660c8c47f8299088e0c1c2938641084a1284241850d239211ec2b9816702c204146ce44a18cc615842d78629146e1afc3dd87b509421de4395946105b9302626a881112191c56487864112321a9c38a89091e3e246c26c84e709be2434430890b07663f5c47f854311ed1c562c0879f0d5e435438a84b9120e42144864c07921e136426b891b1e3e2422600d35f0fa916ee97685bb11ed2fee4e8827f120d161e28f86248373076c0dc4399839a161c3678093001600341cc4bf982760aec0754beb81be11ac3684be982e245340b74be583ce0ad25f0c299020a0b725efc10521bd2f6e07e92a8967304142608b3897b30e94a4484bd1f252f5e2868eb097ab03ac79f92e697a309fc9d34bcb8cc650ba1a6c34d00412f261d5833c978f007c5e1cfd906792f0607f9430977b018c087430f85f20c3a5ddc5c703fe0bf48f181af1e6a4eb2552c43706b22a925dcc66d0cd6044a3c8cbb90f223a9c1e08e9e8f230f143c84bb9992a324c1df8c90976708fc10081ff021d2ebe65482151cb92eae13a92b497530e6c7a94ba59ff2054409f8d44974703d4072475387fe141c0a984290ea64b9a0ddc0bb037520be018882e8cbf197c7e24b9f8c46473a355c02f0d5528f61ce8a3c86b312ec1ac4a7b8d1629ea5c9c59f207d2e3e1d4923a879712fc1e540ad81a202b2249c37909252a6e14d8a9a840f0ed41034b8b83964c2a5bcc0b925111e76191879c889f113ca214541816e15025b6c447291d2dae33293b896b7074c95546ab83221aaa5abc5d320892d5631491a2969f19ac9b0401381ee004a5a6c027259d2d2e0ac80ec845708ac6264b49969222225a0cb411c5a055c6794b4990e60bdc42e4b41828605046884b3f967e222c27289e8967f139c271887896730be48324b3585f2515a594d4091fd51f8e019803908261f8a187c101061d214e6c48d1f0272392a3f6cd89028a347a3f1c7e310a61fb42728836956731e471f83c11c651f8e40a8ab309ce1f8a559c4e31029298e025818a90c7034421e474787ee29eca0784d711551b4609880e686bb327466186431979025604a8ab3097e298a04ac4c910c5003e3688747012a003c1ae434586660de41a24b258046030c35c4b1b8702009c06380f90d6d2c4e01180b70d5902b620480ac961f059c3c34b0b888e40e2584c66d0536477a583c05300a215ea582c0a90be20c7c8534b018be20dac2a9945d15ff06f47e944fb89ea13ec44f4af1873645ea318c5af0c6212148dc4ae990f6137443f4ae580d21ee256ec6df01d52b6e12582491cf52b366808cf9048e343a564c4c9098a2b1a54ec01d02292a6e17e82b4952317341008083047929d60348a57a10a0452437c8b510de0c3443a4a4d81ee039a103c207014e01ca4c1c4250842269a4c0c057267e07bc32b490581ba3d3c99f865690e300d402b486389822932423c5910b42090241ccce7049e37aa412c1f505ea086c35a90408fbf16ac1f747dd888612923edce95192e086472a43a38b5e0e8a128c1f904a11f6615086248b1f198c2c7479187863a6a3b8c31103f2522a302c2f70c091d662ea831921ad1d0607781748bfb17542fe47158c5641f2389c2731f1e09b237dd3c71e55159e2b383f28def16c433b46c58292331a35ecd95224234ea354c5cd0479159e1d4843c8a7f14fc3f284f50fc514fe27c84fb10590846068821086c31c4c0c14347871a511a143c0d1071e218a108c38f081210e2102c0d1071e1024952836e8377092414241b98bf20e2414340919f1e442c0df404388aa189201fc221219500560208015068e2c8a01ec011067e493a00ac3470376010428f8525040a2d0c06f801516fa02f40648b0316da018495d91310086083c01e4015808208145a180df002900ee2608aa0802b01045a181bb016a004419f851f0a4a157c58181b30176017c5b6913109622da4a768acd002a00e41c7816f267e08444384015802201045bd8333170a00ec01f802716d653dc0c880150d521d2c37b92c3012206e2102c1bb0082004419f851f0a4214941028b7d217e157c01b8039160602ec5b69131096253b4a7b8854840b010405e852f160500f60208b69104a2dac0c880b50c420ad489981ed0dd600f493b8b7483770d84060853f0d7a48fc3bd81bb178a2ca40608bc908da004419980b7161201045b680b50b36187c310852f1696061c06f812f02c608141c541bb8d7a14fc91f877b008202d4008833f0a3e148425881bb159a159c5918b7f170a))) (q (q (ReplayFast.packedGroup 6 0x4562695c1371a550e2e23780df0715435e70085f91c91429e07a9309079e378a81fc02d207d33160a08cc4a13f0664010509b8af615cc0f593f8a12b223443f507d8bda41be20b906588260ec41b84d2b827a34aa6a7c02d1a9d0eee98884130775239e06288e68d7b45f42f7909482971af40a58cd502a2348a699c2b91a65384660988e69a4b04dc6924ccb8282332a609c0c9182537de6fb85f91c2132be19b836c9913004461183c520891bae07c8caf18c232240d1813101be0af492886eaa08b009429483852449353e018802f1a9d40fe017802b199140e601b81e100ad332e09e8cca904f109421188269ca32e946888e2d027235ea0e8c1d703a23942814c3672645045e0348169022d2ba65748ab5956a283245ac0331169409e05a8c3f0066015a811c03700ad3c0e0a58f03027e04ec6625021a5661a8a802cf6f26760c9a622cc45017e031c6494c4598d6030c6fe4c3f988a30fc802488d884a108c4464c3f818602f461f500598ea02dc6764c45817e031c05c8c449ff3367c67981451a893fd668d81391b093d4e284850f1d4d33fe01980cb00ad23b678088ec97f73bec28a8ef691cf450c4738cfe956b156c55a4ae99ea615844a2493790e60c34445460399ce054c69a460195d221e22bfc6030afe1802494c5151d55219e494893709e2219a25ec9cd097a27e22b3c567087d233e5fd88ce9faf09fc48b47ef8fee09fc3f74c298bd64f8260fc6690bce4d4c9b2491f8842277248ec1d922060a12475c91d11d6247a609c0bb19d93036606886f119d303613f8bfb084224225fecf630b361a625eec21511b12ec610a8c0c96bb4a2c0574a7d818a29f259bc8d904fe244258acd8b0272348253ec0bb19e50606018818094f3235c13f890e936348f416549ab84ce0c9a4d2c16701e1253632d849701dd25262dd891a920324044b68c289203240433586690b4e16745178b33082d2406480866b0cce25244b6894d09a60ef4233850b186211d422e8c1f18260fec3a2497789b2138c9bf8a7892db19a433386a2929319a433386a30c3611ec480894d129206324a6c5071871252633585a70b2a199c269845d21d9240658a896d02be3f5c58a896d02b62d740af816317fa19ac33485a70f6e24044a4894d020a25da4a6c6690612246a4a4c901166e19ac334861b0cda25344d882bf0576513c5d890eb17b92406335866d09b226944a4831712012696186831111f125b658a866b0b4e167433684171ff205640b08b5d17fa3fd44d584d912da0c344d249ab8cd619a43368a7d020a26aa7ffc4d709c628127fcc5a70b3a105c7ebcfd71feb135c27186690cd628127ebc66b1fae13644ed4fd78cd240942ee94e6962b19ac33485a70b3a03b459b8727082e2c5444b81530e8e2272614cc290a1e2e227eac5930b460fba7e4c2a900853f1e1fe92c72316124a7e2c16b01d93ee663b811f1b313ece0b080ec9f5f0aac3124fa9805e00ac6724aad83263e1242dd1ff01e11c8612e81e1037d03960ea82bb10b61c7c39086d70dda2ab407246df8dbe0b227c9d0f700413d4e5128425084628ea781cd291b2a04e466e414b9e06052c09a8147198d3c0e35e81330262333a1ccc24907313c0609b86c59e0205343624f0199aa054c6914cb19e023c0c66083bf19613c0e1e083c31e051f6634d87d919093c067808cb9078a3c523eccf5d0d36199c23186910b22166c2f386851ea60634243865508a61f627c1cd0307fa3a8a68ac3ff07f634527aec69b1eba3216a338682975f07540ec8e548fb71f6c6428bae9ebb1a6c9164f53855a14ea38ac1f90e293cfe12283269d3f15cc1c98f8927113a6e7de83ee872b0e5421f4e5d822a50ac0104deb99d24ec409593b29ad3392c0958c7c8b7f0bdc0fb85bf27da0b52317c55b0c5d0f1e2d987790e9e0f1c8a485fa9a9726643cb89609a8f3ef47d44d0f81b61f12302c1f70c09197e7a48f2505320c348de43a7874e175c32f4d018bd6442267cd0f91fa933660198ffe8337111c7a1819b0c492cc61c38b309923188c232474b80d201bc13946c9873a10f21afc37906660ff495e835f0e961b2263fc1df03ca18c2476ccd91b1e04e469241c38332070a462c8c501c623b2616ce31078a31d2615cdd50a1e367a5b5cced1be609246fe4a998b261a0a4dcd095287e015421f486f884a21ba4d8c9b109aa26e245ac0cf00ad22be9cc81148edf1dbc45788748edf040408189b28cc3227c33088b5153213b4553476ba3d205dc7ae81708e031dac3b7874f0e021cc41e4821b0bee2daa60bc03703ca015a493c5d90bae174c4934c1586d60d8c84d48a58b2e164401980390835198660a8661114930562799424982309fc41248eb927a108449248a3839e1d8235ac6b50f0121be21088ea862721bc18988a284330864606c52911b126864c189a11379260e4c1899f08462672547cdb11baa17e46ef4a7b815220724b7c2f5181922ae4b7830d150d228e53d897e913f227c27384e109b62a3a44fc89f11561354451489f89be136444f4a7b86162702481c50f0a1a3c4247dc027004a008c63f46e38dc627044bf830912851b8e3718903062e252a371c311061a23ea096c6e3025922568d084e709c6137c44a4a2fa05228ba44bca7b09b2139c44b4c0fa5aa0452517ca2f20462a9a096c07b0b82) (ReplayFast.packedGroup 6 0x1dec2af9492904f17341d4846100863f348c6829d28020c9c0b7803308122f0a375c5ed0cd2481c97086d3082e3f2465f85970b560ed49314117822e450210fcf032261045e05884610ac6115479b83730932194433481170da632fc7e4821f04711b4e29185210b460dc436941178bda1a6434d8e370cd21bac0218cbf1f9208e49de829b15e2105c08b8826909b385c2838e1a904f08a43f5c7050e4a046c3f4c12518c91c9665281191b7d1c166378c79023e366a375c5230b464c44369c5ed0da510de21b887c8da746447fe41479a8238a40a38d9a8d572e045b881231685180665f82408beb2b6c566456387524daa25ec247049633921b9d171031238dc7c385ed09321a640c690092806058c069907d082e4b340ef90e88163450432680b108c21ffa1afc083010a4c52058c0b1228212643348461097a0d7c0c680d306b30dcc1ac8fc8897b10d48bc85cd06e60fcc2d18fc886bf118405891410d3619341af85210b26168c94983eb210638c44f78c25246a402a1afd1410cd202c41af837316ba03bc23084990c9a010c65f829b053a38848eb908324ea12f41b68a9d07f112f65e1806307f305bc30043738472461465f435fa28203bc23080b10c9a19a47e485930b464a4c1f5835916ba49d485f8aca86b316942c98253856608f2114caa5098e12f2110c0f91f15087e0f09039051a18c20e1c1e1038502c67c391410ca21264326820f043e11542308221016212b484284ab00e2165c8dd422181de118458e866903ce32fc97b88b5204e48dc2918521002249cc1f6903f06da009c1af8221128a31ec94d856301f23f9439289b08443148491a94f9141102c607782290d1e2c747c3869b0ca2193405880d5044208cc81c8373046e4a445ae868f0c9a19a402180650b5a436414e8089022a3ef483a90f70d5634ac3f487eb0aae374a058c0b103a3164c2d2824081634ef458e83ed060e03bc13c86690086436414e82971f0a4f0411b833d0da616641ac80b1128a260c63d85570bea07449a28073011e097c47582530e0a1cac797810513f90746413884c81630a747c28b1d0c824f041078c9907f202c409781d10dd6385c4dbcc75023e365a375c0bf0dd50fe661f86ab1a5607421acc29d1f0a4f044db829707da297c183827901fe01240898c3f025e0c94493835911d625144c18c7b03f2146c2ab8f2f0e5a1c243c1825307f228e454043598c8207466a78c7b03a23bfc1ac8e1718ea04ac71f435987da23ec6af86bb1fca1b9c392818306b20b2c76146d38b5a50040fd929902de0c9a114cb1d1f0e19a48be86990b2216842cf859b0bde0fac65f946b275a440a10fcf8722821a6c328864d0cd208a4118821f045e0dcc11b846101de3f242d1859b24922d3c1f986991eaa10d481e8aa91912320436988270df220c2644cc891849320621a8015240a32244a2921b296203e46404c89802a2bcc5cb8d5f1911462e17094009e27147c2308cbf0a75374e6e98ee302463c4a738d3c106da007c0df4945928a29fc4a2842114a118063008e70a30b164c2d2823e997f0aac0214c6f98de364c0908e1a994f005c0874c7b98f646146538129197d461609281271dd531ee63d8e1d025639228b0d315011145766fc85f91c2d43c62cb90f0a2931644a134caf864605d252dc5610ab6296a1b9d0b3195d08de1c883728447088c11b4e4182fa2ad269ec7331a7a37f2678c6c5116e36747208e4909fe33c283ac68f0cd205bc19280af040241d28a1c6c5116e44c28a0d2af0d4d44f66f2887ea267388c24d4acb82de1802554d4f729da2e0456584c1155144c663d8e4902423672640c011024e0efc640435f802253dc5818b7d16f60d7c5704caf8cd24f049fd8caf0a9544862e683f08c0323b4300511d8bf2319a881c0b1029618027ebcfd711bd43fe25089109faf230c2a188c69deb3f5c46f43a783ee0bdc1d34d839b063bd2762c5ef04e1360e76282bb1b0543f62fc8eeaa1f3253c21289569d133a246aa50f79012108c40a50f38032209c1aa8791105543a62cb93dea14f16c42d78a189fe3264c2ab89909f7f242413f88d093df27bc4ef84e913f52f0e5e180209dff0e141bf8efe9c6f19349794e31a4be38bc28a84bc95af19346be4ad195a22b5c5654e2f93aa10945074df384520a3a6bec39f1f7d3116851839f21351cce6228df2863b00b40ec82bb214e1ccc18e4d3d9afa38bc71b8e311c7e31d47058d3d06660f140ec80f5215535f6018802d1af93c0e874927f142d35e68af938c996f050c09e8d788163033c45a828b015602c400e806d06e23ff2640d04515c53146290857325251bae6288c810dd632da738c6c50c0131160628c449be7311406480c118e934d66fd81551a6937b613a8ff10935379628785091e2534be430827f10b9338609b813d1a5d23b678088ed19c2332e2fc8d2a977f0e6c2b34b8da9da534446c4ae7802208e45738bbf179e08645c648bd80d2105a301cccb0c0522e62118425138d054667881511a8522de45e88b90ab622da0a8c1511c55229e45388ac99db0aec15f8e7091770aec15f8dec914f22ec45c88a7116e12e488f46ab9c6233b469e8d971c82379471b8df300be037c29483330d55052e781814a917b158445e4d5f81e603e46af50e98ac2495a670c14119c12d76065806116ba)) (q (ReplayFast.packedGroup 6 0x201c92c841a843f087c000845f2332115419e85ed117a41249ab93a302220a6c7e980691eca3eec20a421f9c6e117c230833d01e202c455a86a71bda126c85190b3043e3c0c5a7913c843f000455a849b08be1a9c19e8e372166118485180b113de062410f4ab588c2117c058800113de0fb419e81890cd212643698fc90e0925167819204917b4664089473382223f4c45e433d867a00042f680b10cd2251455a8ad108be489c71b91990ed21a6494582910e6632241478307169229e483894a1166e131c86a87c109aa3d244698bdf13152d265a48b53025232925a9cc6b025638025a4ce931bf2049c6464adb85ae2b5e7fb919e95a300042f6833d156a03bc22f84551e6e2b5c9cc8ad1234a045256bc5ed02d20c8c20b83b502292b460588001067a2514230845f07da2b4435384990da52b462f68669204205a41919201082e165ca004ab582ba1a6219ec33d000202c44a24a5f94f241c425c94a0928b4aec4f7900901ae25124f7d2bb0bda105c82683b501150cf600085ed0cd20cf4353845f09364dc42cb85a31f921a22318c3a90b920fc219ec45f13de126431880010bda19a4230845501de05bc0198409080a02948c8833d100e4d1402149ef88be00042f6829125161da424c864d0c6202c4334846101de1ccc1f6816f0da6173c01980a500864ccc14e92128c63000471b85ed0cd20634804917108aa014c02880cd171e194483e86d3251632fc9e083730c61251698d872491d74db49d147df9b023b0c73f8d1709ff03d45df43f98b321f7a18ec3af00e50006058831d257603bc0009381263a018c8428111195e0452000c00107f242cc24d43f981de02c418e92bb000245440b7894508be489c34583f911d641e46788f031ba613fc08d81291bb513fe6e08eeb09fe342a4a2c45f08c200049138669128a236c7e4494588aa0dcc1fcc0ef01620c7495d8001244e023489393ab160e0fe2475cad7261d0ade14d82b68fd303bc0bb472581de05ba18ec001063a297c000831d074f11844a2431d863a0e9a382c7050dd71fa437587248e0b31bc38281230256315a3f4c11b02521fa218ec45506e608dc15782b3063a03c422f846100022eac0c480b10cd223ac71b849b1bda14e40278fc92526492491b903d19010c76000831d08c2117c4a2d22707d923b609481271941025604a84c10992156c524431d863a0e9a3c8cab5098e2b42399c4610a3e32fc29c43a7800209d447593051c6e4fec22f846122e21a9c62283319e0631ea18ece3708c20acc29c82af000209d40c682a90936013c475930508be11545d580b10cd237b418e832501de18945a992932492320218ec0b1000237b471b8461056614e41578275031a126c1bb88eb260a4fec22f8bab025e1a2c0779413048a1ccc47d8f03066237947158d3d1bee350c18e8e028663255c4ee89cd0842360a0a8cdf9027a3552040ccb702a1000605886690c9a1264328869b000241e4230845f074e45e495d915111b63f2465f8043053603bc842808100a2021c98d801d02de4b8c9fd833116921e446dd8e17023a3b82198c6c5128a3382040c29b25760ef4a6d821d009602d40409345022a0cc40b788ed16921e443f58ee31d6e35b472c8ed71d1e357c0ec802d004a0e1485548db8b26168c1f543a788be1184326800120f21a6c058866907da529c804915f19b2012c4038fc900860a747de83f30b22349414d90850d32525c1928adb18f627bc2ab899311b6278451083a713f93496230845f0cd2201c7e483ed2012115434d8f2301de05bc896884d1362411c0b782f914363c04540c13d1a4d286e43d887909d221f2426c16f0d8a2d2463748078b26168c1f947ef88ba45aa3f5d15d1c391e465a4887f0a1e21321dccfbd1fd22f0a14ad1f31f25000632680b100024eac89392bb270210d407783f8800310d434d84990c9a02c422a846108be1fac0008a1b19122a0414a822919c90a5684183b70b4601c41dc90d9021e0134025928b052a1fbc3c8880699cb38fc770812519692a06644845f08aa10d43348c7b0bf22a0484183b70b2e0ee4789804d00960a548794a81991208a46728a811d2632960928c9499130b84182400188aa117c21a86690d32167c2cd85ef21063f2465f90d9051e044c08a812f00d208a46448ef31cca3b8468b80011d4d32261478ca48fd7115422f84350d36194432680b1095a34946448d2b04521fac05881891f0e0c941918ca4991302c432686510d36115422f8d2501de10d433483051f920dcc7ee8323056608dc1478b53031249249498c89169e4252692c4ad01de10d433486990b3617bc7e4828f1a4a34ae1148dd11dc2047c65a4d25845244b44d08e2f21f20be487e8e8884df16941374b359e622cd2672c28f1fba0c940894ccb849e39b2652cc0d1c5e268417c8e92993319a4a008c5d864604425dfc2bd07312d3e6708ccb15952b6e8598e7127f523b647686c4959704f46924aa9977e0fb2552c2311da52a0686b8e3e94bf13443534a3990e60be444449b190e605f44c7494582fa483a475c055093502c622f80b0904f390445b46eb824e047462e45c78b8e4e221b9c2a91ec9045e0f788b4816302c42f6811706e6489c24d839126e2104c1d492e086e7045c05883730bda19a424c869908aa11840778f370dd6020c1d4835f104e) (q (ReplayFast.packedGroup 6 0x2aca349c6931ba123b66398c2c9173047409388b918c10a366c78d9d0bf2365a145c28d0516015a45cd11d18b10fae46d8fc90b2a169c1f5486790ce046c0948b6290cf2fcc08e8b508fff077c0e3829d05691fc667288ed19011fb614d81148d2736bc2fc8dda8c030b9419545c79172247a1b3c039259a0d9c84f44398b5e16d446c43a7874e04dc09e8d2c874f366c0a48d4086630cc46cf81491a890cf606890a0866304dc6984081a94a392c66081191bb9000604080011e3d08de5308a5c81030e9c00080ef0102035419e82370662421489190c10c0239b483c915908be1a4a198c3a7000203bc04080d5067a08dc8ac8461218218047368e590b8d08de4338331046d0e9e077833d08be118400090c10c0202047369227074e10e457445c78ffe37b221cd16d22650cf67c38080846f45b4a054081867a020421c9085224610e40408601000243046a9845f046e0cf48ac80f10b8d1a4e6aa8139116d171e09c8d5e8873000422f8601010209d48b3808d25e64b644248acd0736485a19ec0810c0200048b6926901de08dc13a816f195e0cc60318a5722cd08de8a88080812b329ca4b408188be18041d3823708be180400090c114be4bcc04090a90d0e1a0c86185910d2e43947818d5481030004040859108be165c84186970b32297c11b80f108c218048608acd07362f7c04a87ed21ca0cc204ac0f12182171c29c82b31eae31ec5a48ec5143641c46f58de5012a0494660408194be08dc078845f08aa118430080012182120c65b85351b020e6c5ef843900a2012c3f694970d26071486080f10fda525c3498d85010243945d987f081033904040833c9b0b420c9b7859f26c638c43f847eda286528c3f64a5f846e180495147f198f62d2477a8561166d08de000946708be118400090c10c0232dc29a8d85046e0c8c0ae8a5f066108de000860101de45b47108d8508be380c2cf908308c2346c00090c10c0232dc3418237244e056c5548ca50fe1380e00086970646297c23090c10c0232dc29a845f1b0a05741984d85800243043008461196e117c9138864996f0e7c9c4857294bf000430090c1046e297a5efc39b20c5297e22f868308c20c1415990e3047a43a42b9820103fa420c1f981151786013c025843910cb2aa45a98121151d1bae7088f068c03117c00086eb0c0203c486082370d223d6c5ae859f0932420c8bc8d85224604e2375c45f0c02000437586910b36167c22a90831c051bae000869110ca166c33486ea90cb0624300c00110ca42047118cb721020a3c348859b0b4216443348fc90c01219622f800101de1a5419186910b3e297c5ae915102de018c4324a5f80021a4452f84611a35297e21a8bdf00021a442c886830b36167c840866908aa420c31282a92292297c5a446eb9f921baa6c0c0b116a6049c5544bdf80021a442cd8591218219a45ef846108aa18946c0848703192f7e00086910b3619a45ef80010cad39b61cf8f269ccb134c730c4490965334e0a0813d19a5361665288789a2b0f8421a4ca59a2a3c221cccca50731219e8b6832310ce32ba52fca5f293e29e2434c0bd0192340a1cccd850731219e96b926890cb420c08a44379a8a054c679433d886e0cf44338869223e219272cc39b267139065a088b695d344cc6f6907f04be1ffe3ff8ae89c6f302c3de4e318d2e0b841934e2f8182030c7554e2b9e063c72710c2752825069e80081a69c3b05a48494e118802345a698c13d1a612b2e56593b49c0743640894c7387860efc6394df785ea0be44704d859b0a3a0c15e8ec69bcb51bc70f4d81855614ea58ac2a50c492ba66f28b15116e2ba46c04b15962a425478b4df59e062c547264de59c9a2ba47214dd398fa392c1e18e42988f02e405f8c469b7f041c6c1c29f004136067fa8e429acb384c6a282bd1be935566aa8f1c9abf41e43f688b71aab377c08e8e4c9aa70e7c2bd81eb261d065e0cb81be9a9f173411385ac9a8711841f641b38366533269ec5cd224211741f74d2b8b9a08fa693cd8b1ab617e46c24d258bf23bf268dc5912441239e4738e109a1701341dc47ef8b3e164406d80d30fdd0e667558e831d8e36141cc8d1a8fbf3a9c3ef80bb1a2d0e6605d80f5073133c615f82bd1d7d33866bd8d53057235923f7c7ef21d92efe01380251cc1247e48f89cc8b0b161450647ed8fda2efa665cf031e2d32de06a8f99009a2602652cd1b1baa05146c247ed8fda3772646c25f0f9d320663a812b1c2d1bae3758d691c3d31be88984d2988b392c776811b1bb91f7e3ef8ea697bf0a940214bbf916e3c725a9cc97198617e465c4ad1809e126a566c22915512ad6157865695533c544f7ceb30bf23c7245ec59b1f9112de11793aa82733fe425b8ce3027234c2452d3c91d6921362f791088da7189415086568beb148428f94ab14d912de099813119a5105653c94a1096e233a19ec5f5159a332c74b421fa7d60c12058cf691c09000619e80010bda117c22a9199043e0e6c05888bd02220a6c7b28ae4816319a410f92270d360e6c000845f067a062422a846101e217b40588699082a2134219912d0da60f8c95d90cb010e3dcc3dc46d3886619a422f84611552201c4528043064e0a7410383b908121b4a426c0f1087e481c068912d0da71bac4264415873617b433483051f923f742d1877b0da6) (ReplayFast.packedGroup 6 0x2d3e83c8437210a22dc8728d8b1c9a2d3c6ef4a5ba01204e41cd8b1d0bea45ec52d8bfd88124ae252dc13902de14b4170845f14b52ea65fe93b2973f097c81b840b257e4cc24c0c5b1265e1bda2fac139073645ec58e847308ea17d43338625173e0ea423a945d06060a3a180c28f060232dc19445f582720e6c58e8c8125661a8c01a8ba908ea47d47a7917b08be17d229bcc3d130214dc7814c8188ea04e41cd917b163a0ea4640828f196e0cbc09c839b163a45ec1d4847519020a3c65b847302d6167419482df0c4932de3348f1f0d1e2a92640c25f1e9917d67e4849720f217d2628c14d19d5195ea798656924b248c4924bcf884a10824a4d05b048e092c67d49458b2a169c1f748fda7364ae247cc5bb2456252244ec0d125691b166a986c5027a331209cc45f02711b4606f86d0904f0ea47fe4373a062104a0d9c8f909b223f209cc1b30272148428f8373269229b21b9c13900220cfc0d983730736125c4138f5b100e4d3a413cc37170e4fa42848ab68f2330e457e8127171110de66984368beb30e43c88c3c82730dcc076813887d70fdc1de846720f244447818bce82730dcc09c8bb91f9104e61b981b30312209c1f58d4f08ce020497081390bea08a209cc1391c96362478a8ddd1a3e42541fb914e87d7209c23083ea904f06cc6a78827086a3ce41148c391f91209e9a0849708c20dcc0d98189104e4d5c9d1811321ca4124891802105fa46b45848d1b00d21d2c44e8b411c8234bc75a4827892e0e6c23083730366353c0c48945086602041f18c510a6a44446aa88270f22392a628ccb7182e3f3a5a7d14f1a4125161cd8373036606248bc8080913b15cc887915f03ca3f3a0d9c89d0b463cec44e859b092e1a9434c889d092a125c35283730312148428f85730b36168c30f90e5291e357c4a2809d18a2104423a8b4e813b187ca4784951f6a06cc95a9207013a419a0d9c011067e201c2af81b30db6524a4a2c61f291e148428f85730b4a148c1b78481157a32044a28c50990332048bc831d0869357e290851f0ae622dc90e489d892e1a9444bc6691f911d1e3a3940f112e2272674c6271fcd33366668ce88fff43ac3ff425b83c2096a6a9c0ff1e012fae07d8bea97f303cc5fc4bd18b6a2f42368c0f30da12c4e0158b1289f713bc27d41bb839a06ea137c59b04dd304e0628c129aa352549f9444f8762113a6a4c5d927890cee172833a9a8706bc7e04d2581ee51da482c39b1209001e0128006837303240dc4a878ba641ea210ca870842296267ecc69042a368a668cd49189d2ff609e814119a12ba66928ef69567047408c8af694bf04dc0a08cde94bb104c653841700724cca45cc065156515be67e8dfa86e70abc1b943d39c761d1471a43739172454445c83730ade0f4c23083730ade3e041f58d531aa10f4e2308497092a111c06b920707a645e41f18bfd00c233fc20492bb1ec247bc1138a5f09022af452e8ae922223c0c61e4bfd82de11d452f859d0836166c8ed4bcf9e1a1d147824ae9a576089c95b4a619422277427789f886e70dcc20ac4970d4d0dce45c91510ade3e04333867d14c2111c24a84970d4a4a2c2308fc906e63c4c1f5807f18a2426c9308509082a2adc5e74a61917245442b7839b22f2481c24b8a60917315bc7c08ae917fa22e46a8856f15d2354c45cc4970d4e199c45c818d009603348338fc8917319f4333849708c212547898fc90a42314484d88b924c12bee0938afa97fb350c574c56f07362ba49a792b5086a012c068816f08ea419c7e4859d8b3a169c20d4ae997fa1184403844715d12ff63338461100e3f225a8c41308ea05ba530ca6108121a9453ad2b302d64ae2530c16f08ea524c35249398f6e0ca22b7c56f02d224e495d92e121a229d249ccbfd14c215bc0348033022a111c49c456f8ade3cec2d185f58cd63f222b7c5f500c615bc6af811516a219b453591da9abf17d4031849522f2118408a82fd07d6022a2facbfd0bea354e34185931a9f199c7e445f597fa04bc2fa83f70566353c0ae8d530452347c7658eb319823bec73381d9049608541424d538fde06326a7c4471a9e05d41708a5b1aa308a4566cc39186e3f222fac44717fa2b340c6900900a217d45744acd888e2ff45668d4f806a24e452d8ae91a6308a461b4acd85520acc230849717fa05d4170811500de3224871823d1256165421a91df0ae62b32142c0bb013240ac1424d0b9d32356c15d8e8a99cb125c3524c8181a2529a5fecc8102ba111c24b82a917f9329e2098a6b208532061548447092e2ff43528c810956168c7b14c81892e450464482e1092a0acc2308c81022a148428f90992136005c4a28b8c97fb2ff43524c81892e1a9435386690d1e19f48c54c738cda441249cc66d05c653a4312492b8b9a43a41f9464b9ffe192a491c92b09c61364491492b9272135c4954c2d94f22b5426c94a08c97192c4f44a858a2a2a142648a3497e70aec15c8d50976709246434b5180c64e5c17e811495d30acc7e490d90b2a16a4a634ab39a9e021a530d2d92186420c0858305056643a252fc61d0c423f2252ecf33182e443c0ce8d0a8fdf1fbc5c74a5b88c2421440381151f9201c42ca83f2846f296c11b43d5867e0044135826507a9286e7d38fad0bf915ae1a3856b0f99247e29185210b46166c7e148ed91da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b499b4d5581fa34da6a9c027004a378a249c0f901e63582236d0cb127d10666cd8e451a8211b471c8e3301be124c20c8a4c9a9f3ab42868e009a7f32ec2868c78998335a40928129198134f62e493f69a430eb41d9843499f7035c8b34cf980a651c266bc0f51a7d334e04383dd003642c20dec1bd04e133160f18196996f145c6eb46478b3209c2314c6290c8d2e5631b863912e12d3e5a78b95203d322614c895698873b440938e148877263c5088a0b11ae17540fb843b12ad30765d98c1c969f2d3c6218c8916ed2b4e26f8ad296ef2ddc26f84d913d532260858f2098872e5444f49cb898a12ec4e54b958bb62e52236cd411c7211b47224b4f972a176c5a7898d131613ac4cd4b4f969e2dde56989f6969f2ddc5a78af8988351244a94b4f969e0bd427588d4969f0bd44694af9969e2be25d0c48722fd2e565d08b9518823c8408589ed142213e443f4c41972a2e84351898f141e0be46208eec972b1a8c58645118a225272586cb0d172931062649085139930f66fb88c705f6266260ecc1d0a1a143c7874c1d9c8a142c71f4bfd91fe0be448c4bcf83fa0082288d4991c8e14447214bb38a0a14242838e3c97432bec351901f172b392c2868f1896a3283c17d88d695f725ec2638afa969f14142848e18961b14142848e4695f712ec5014af99dce143470d49c5938a283242bc857138116162c289be955f2adc9f44a5d802241145a68b94938b255c2a1898e930b28944e28543130925164a283f52801296e5c1811915f125f64ca810513fd25ee4fc84c1141d250604183b8920b27042a1897e91db539c4c6895506d2280245bc4c709762aba2c2c585158d22d656289bd06d225ea44dc4bb098a292a125c89b048e092c620489b9766310a44bc897048e092c66b489799ba09246d2403b9f2200ea448c97d157e33e44a0485580220f141df8af2828f1a9ca2841359ea63802098c147026a04ec0988dc6826b34b409a8d768caf195c70080c118f1195e06280bf192917d6008838506f2306a2c7c9950a8625722c2c36912f915462d192111e5114b601b85210fc2205c0be94f6899f0a644bd44b3806600e420944159fa6105a1f5c3230d290dce0ba82e102dd096e4df8941238e25f211bc2cd00ad04e600d810e822f224420f889a813b04e408b85210a3e0044a59833f013a3e1c24b8e6d04b60dcc1f5867f11b612dc20a8b8511da08da20ac51f0a423c0c206cafb18650fae22f8a9886e7166c353869084b7004419f86a527d22e84941409d822e004419f851f0b26148409c839b01ba12c48bd8b1d2012096c78f837300fe1da4267867f051e159c7ee928b0a5a027445b8b8518662d94284876e86e704e41cd8b1d04b6105478f425b82720e6c8bd8117296617d42588011067e1a8c61d8ba1250612c428f85210cae241401c8c1d10a908c60fc858e822f353c08b421f88c232c44e6421da4fa284208bc139092a15440198447043e045c2598b2e822f087409c84950aa2045c88880cf00660dcc24b86a7043e096c1f5840d081e08c412c8bce87d73cac24b86a702723e5c1f58b0d096e02021f5c4970d4e11741f584d28aa30dcc10e84970d4e04e410f8f9704b6104c1b58e6d0aa230f47e44551892e104c1b58b410b0a14de22f88a686e7087424b86a71e3e04e410f913f043a125c3538139043e3e5c1fb825b08ce225c2098f2b08ea0dac7368b4f096e32da118c0cf006637cc711828f022e08c429b8aa4843f096c10e81391f0e087c1b980a9051e388c9c79021019e0a4c0f781e11f9e08c46f985371f91087e09c8f87043e22d402484970d4e154245ac1391f0e087412d841316a200e41c88c8905c222d478f828b065122d6351868f0cd229722d3c5a72801087e11794ff063e0c1210ec4950272087c10e8033191a4a647f68bfc843b087c09c8f87092e1a9c12d821d0a5a225c34a8b410e8e421452d489785c21e467b786910655087610f81391f0e125c353821d0d2a2d043a385f388be4b6210ec1391f0e125c353821d096e154210ec21f02723e1c24b86a7092a096c233855101aa08bc8fb821d29fe40e400e81ef289a0dbc0768ca5169d154622f8080843f04e47c38447092a1e4401980cf043e0124402946b09670a2c86c8304843f04e424a8791116a079c01980cf2072045c94c8f87092e1a9c223825b112e12dc259869502e2087c23a82310516154429b85f31ae112ce067825f015e01b42598cb789a6020244bd299019e00cc44b821f045e34f41458c81875e02ba44bc0cf04be0a3ca7f8c81015d1e4624b86a702723e1c44b852d08be1e447e44c81875e34f244bc1391f0e111c24a816f02e600d486c83050516225c1944bfd8f9e2f3e145821e88432f3c2108423147d2e7e2d8877094b72d0484a8e431972117c0938f14914f527c28385091c850c062d88fb10ded096e09c839b163a45ec1d4825b0b920c0495985f599ca405a180c6670602095e12b82610b59096e52d813907362c7412d85f505e62ff4801839b163a4acc351917b0752107413c84831ca22e7c24b90851cda41e472088a71c9a15fc80a9046973f0dac2f4841a94b704e41cd8b1d04b617d45fe900902e9096e09c839b22f62c741d4825b0d4632dc1478fdd0609096e804813907362c7406e825b1f9e17d41fb917b08ce296c5cf84971cda) (ReplayFast.packedGroup 6 0xa8a31dc63b0f7e03fc08284b509924b64522918d145d1dc6718856d11e51a3655c93c3112118164b9944111dd17f6346897109d625ca2b6c0a9210a1dfc9ea838f269e1d022b4c5d50b622e54455870a899f2e542b489bd099e24f22b4ca83172a1b8c7d287d10d5e3e442d8919b0dee1dc44d384c1137642344d9443b866e1ea212dc4870aee3dac1ce8412813f024429088750d4617f412d8c290bd619542aa856d0ad208dc04f86050876282a302cac7201e3b5480c82a10f5110ee50885b1172a175421d862b137649b43028a1b11b209e4885493b843a3b5212dc6a30bfa02443718ed5060a0ab4166949b0caa03bc12d856d01fe1daa2fec6a30122196221dc5d5172a16c438594811c661f243bc85fd0bf609e420e942c84b71b8c12d843b13822b1455d897f0b6218ac14c8fe303f2250a21dcb95150624ec2db862b0e15108681092d68123386c048421f8c4e427488d4091843e10ec210827501221a9480b845f01021a0c2e5808c843f407c210843b04ea204426694a70d4a405c10f4421812210ec56882750d3a108480f810b08be2ca451a4421884232d421d8a0d0b0a0be442b4cb58876283421088f32036215c31394810f823c94482926d0ca5087e8b3821e946b02046f584ae88434214210845f2331108621d8bab0d3a28347189059146a114c151862722361f047928cb5084222ac4d64cb588be3c52639ce3f1ba2046465a4aff94f2282a55fd0571c09133e26791549553263c17a88d6934f2e8c4d387710992267a541c5d5222d269e5d1867690eb283c17c898e8c631344318486f995221d477647ef8e62185e3e586f68877386c21d44e989d22a0a21dd01f087617cea188594887717cc21d8499210a45ec3f7845f043d17ce351886f0cd63f242ed43378c3e0cda2cac9ed142213d44ee443ba03e17cc21d85950c2e117c34346178876165417f90c30cce126422f845505521a0c08a92f90b222b945174595887603fc048859516a2185c70f901f210a4e0c09386d28c2f165430b83048b2b165430bc10b203d165621d80910b2a117c30b811500de018c11f8cc10b9a37ea30bd08508924db484185970b5643c493a93168b2b126422f845505660aa430b811500de018c11e85910b2a28bc97c8ae490df028c905921088771a8c21d886f08be1154344859321b121be17f86a2887703fc21d86a30cce01fc7e485cb00fe199c2ed81152802018c8a447ef81aa07023a4cdc31c3e0474369c45f1dd9194e7d391e10c6e25c230bd0830b461ea22d3c78d268d096e12d8ac688a7416417c82a3935e269c4e04091812245c20e0d08522ce02240338e608123386c048815d0be628bc048815d031a03347c390090382194c32885f3123e1fbc6b582a30d0a1a0c33384530da502460c680cd009601440298f872012070432986510122479471e94e9145e1fbc6b582a30d0a169c34142a38452134c55488f28123070432986511f0e40240c680cd0096014402991510122407c335844921860cdc15187a8866f188490893f085471b4c37182a31daa08e45a84091a85a09b48948a2f04da421486187a9053a37cc04882a316a21d220e0c1c1066e0c8c0ae85f3203d0cde7c38e1b066d0eee1148eb2866f06340259009038205741948337077628bc9bd87b71eda185a1ddc4490f76398219bc1c102c605748049151031a17cc43783290096014c517937b0f6e081c19b906515fe0eea437c3292012058c8428fb7145d1d2677287db10dd070680481c089ff02ec27f45a788a631ca0e0c18d019a014c55f81c122fa41f20e0c18d009607048f2901e838338840c680cd157e35ac9bd8749123e02d40288f871c824ba40e08a9d1f7617a42d38416838304bc90085e91f7607047084e41a862407a710cabf2042204480f4abf9c360634066804b1f0e2afc72092e91ca202d40258e209caf27b44ee84e913f1026e7c7809a9c4328bc8128e5708924844312812f1c4209b47084e2188923db40cc8e209caf28bc8619085146a38c422f8aa89ca347945174e418be628ba71ec0ef0ed52afe0c686a300962afc71e867f145e48443d4829d1c1d38f635185db145d2afe3519197145d176e26685da946b416455f84c9148213d451a4e33915626bc4d3c4f5134d22ae455868d09ea25c2718cac5152a13d45414e218212383c22e8e5c97bb2f747464e1b8002282a708c6e31a233a646bd8d111d7e13fc73e4e038b8e282a5e1cfd31785239626088e49bf708a47764df78dc63b526f9c26d033237cc7c78f9e9be70664048830495d32ba474c4ded954612fc52a4deb8cd6165c2cf83ad275d37966c981491a71378e4bc8d9502aa348a6a7c5051a9d368e05b92a69b2f311c05b8cf29b0b171c8974d818726305a6b4c011067e3f526b0cf03142a47c45124d5fa30a3ebc11c47b58c42187c3da488da71a53ac0f7865a822f223408b4ac9856208e2481cd5f12062b226afc9031c8d2f767678e5717ba327a1dcc50d1b3d0bb68c482ed04160ee25d1c5b122012b262858e4292f305240a78d3a92630aec5d148f392622b12478c561235d233647882fb05f22332478c8f305ea26fa472c62b286d21be472886f11e121d60938e1e86270c4c4e088750632252a49dc9bb1276471c4bc4abf9592296255ccac3157e22442ab8ab89aab03dc6aa446d81ae)) (q (ReplayFast.packedGroup 6 0x2e4e70482bd1be12ca6082887c958f39f46788d7a95772aec6eb8a1b943639124b7c3e1242d124e4b7849319ae3832458d09511612b1604e80009507330c72681191bbd24f649e8fb9024a046c63142039506080a561cb7f16be046457a4abb9576318c0938d98957704740908c7690e317748e68b0b072621c214ac295020e00822fcc5f91e212ae62858ec6954f0afc7394a839506512c6cf4a83823604946344a619c2636dc08c8c9c948b031c9844a4384da23e251fcc471b2e31f251dcef90a163bda45bc8b7158613045514a318a1617e62fc8f1a92e328c4755481d903a25c24a4c9491d3239bc1278d0284370bd410d4a3589c613649bf4a319d46340c7508fc71b61286e08c8cba89ff36247428ecb1d6613fc68f49c19bb2046465e493381aa24ca4a1c943024a046c62449439896047c6914933807e4eba492c44708f5248e6768bf31ac513be4928923126613bc4a1499d933a36d21b0c0c506c126f61e08b208aa33ca42a88dea839b074c0ec81cd1c9d22464488ede937736fc83649b79e5226d62d18dea93673bd451244a5954e12944d949af8a16226a4d3c0bd07fe45121afc3ed1f7a0d7a4cecd2d19be36bc27f8da692e307ec4b8823c92ff00b469246eb8dd60fec1ff8d1292eb142c6ff45499b02152458349738eba1aec245802f005633da4b8d10b1f1a09b24b4cf8912d20fbc029906092df03ec6aa493d9c3224f46de4969a80a32041f749679b8a047c6554543931227942a1895092cb2b5461689348c97192c530494b9a6634da4a2d26f16e123be75b8d6d1d1e23bc684493d8232328a497c0d10d9124166c985171b79200e40189b7023604946304803994236ec08c880287d301fc1f4452b953a0dbc1c78f89128a14ac6b448f383fa41aa477c4ff1ced23361d9857525663cac0b38856916b117c23d48ab9b0a380a44dc38710a12246286850b1c2d21d644d8dec90af177435343e983fe172c8a490f10b5900fe06a803f07d1107e525841f14ed20ae4158bb3100520ae20e8c1d0cfe142c70c48039c7e19fc70b47fd871e4d3a3fcc4c7098a25a23eec04b03191f5680b84348fa31f44518842514dd1f462118a42888728fc221899c8f7f421421a47ab84fe26023bfca1d036a24523b8d3a50bda19a41d985ad040207f43d890291e951db626382f90ecb1fbc820436986d226d22b8d4a113fd08c62ec8230850b092414243518ae20d4238dc45f1dd11c5e38b871b024e047462c471b9b5e046464a47179b1e38040908c6a8e17326c3858127023a316a385cd91024231b2380d39f0236049462c45958ab61652371c51d0bbe2f2a35ac10b0f86479a151c5b503ee041415184bf074a01ec380468d874a25bc17a834c8ca7185c48a463b85ea235231bc27f1215185e87f891686d30da44ba434d8c0e0d32305c1211b71080e70f8ca90232370a0dec2030379181654e816e8bfb16cc5e545f3846e196210dc1f70d6a086a161c29921de1c5c161458da1aa2642252c30d12a90d36308860d0c260d34252444394760da44b24439835e526a048c7d10d5e466a01dc03b0b1a024216bd01712cd02464c78091087200ec16b88110ed228344fc8a0b12ae2824082943b2806243a1adcf5724c502464f68e57087202445068a0b13ba28242eb835b0ab642143c585c7139a1e848da4091807610e416b80910d364a2c32a86590aaa263c34d82c50d2a0c1c4ab890f14120a6438d443993da00ec16b85f30bfa45f4a0183070bce282c4c789f912ae243c22181050f2e07e4396872f0eda451c4e691bf235a0c0c57f84391a9117f601d82d71cae17ce40893a5089213342ba8f651c1e06645c94595a3864e545e842d785ae00ec2c6d1d90f3a395a16bca0f131e0b5c2c685950075163616b803b10ea282c2f9830712f616c464486770f821d947a4858d0bfa182491745f38d2a408472b42d785ae283a21dd3950bf50b5e4c7803b05f242145d18449251610ec2f98699060e0b5c39887cb0cee12d4264908310561eea2f9d28b05f2167c2f990830e62282c25a861688770a5c14c87fd08750b5e54582d70ff203fc9b9843a8be7167c2cd8e610f5203fc14b9423121d16362fe84c1020a17cc7f1892f0b1a1f722fec933208225ca2f9c1f920823f8c08289728b2b500c72b458585fe46fa298c0bd0a6245122b6d3db141115a608591e923c9133e774846b1ae900ee80f803b021617ca229d04112ad0d3633294648547110ca29403b9422407401d88110b29027e3158a068077284404f8307007626f44d78803137e17542d886371f4a1f543e887790d5e0a8c37b90d505e623344dd91b321c607f4100834c85471324260899f210a26ca01dca0f14160be404f83070baa16c45ca86530e161f44305872b0d5e0b5c37b80ff020a12d415193d70c0a18ec01d42a3860e0be42d886530fa21cac2ea8b950e16182c16b86af0dee03fc25a92d9145d027e151809f120a2832151c09f141a22d404f8a0d0ad226fc31382a3129626fc22988570ada466437187aa854726fc04882a3099d15a604f8a0d0b0a027c50680910c4e0be42fe85690ada133a31dcf350451027e04f8a110d4621d410e8ed518063014182863b20321a3482c83b30be202a4552910a8c772e5404884cf0ee217542d886530e161f44305872b0d5e18ec151c8570ada) (ReplayFast.packedGroup 6 0xa601481888377169428f8593047a532c46c40978426085c5714073895608a202dcb6929da535c46c403d8022147c5758b9117622fd200ac675110100260049009002a002401e84970b36168c30f818d08be062402580cd095629ac833815d0d3228ba014c33709a500568a88009807a004419f859b0b46187c31086190b261484292852300e60e6c02d8009128a14bc22f849707e60054328864d15e20ad46af90b1009a014401087b90879005601e805b0012117c437400980b600f422f80a3217e2db402d803d00e6117c051852f01ae459c1de8859002a426410790bf006e004431085210a463eec01486510c9a2cac15a85f5012e00245a6822b0e222c445d681bb178900a601e80730a42148c7dd80d700b6117c0519167077a216400a90bf006e00a400881d1045612c404b8b87043200ec0bf8892843314b440a41d180b600f422f80a3217e00dc2c986890b361694290905d103e1fec40a88170fee131c0da8bb481472b64355405b807a125c07780110a42148c01e84971f7601cc22f80a303a20de415982af067e168c2c983f3004e169428f801524922cac10c864d15e208f45c6840d00b609bc35b873b068909be008833f296214a40938ae2843300f40518521002201cc22f833f0b46164c1f9851f17422ad20e8c47d16f5028e03980d7014642648b382fd210a4f3a051c03d00e60e6c24b845f0a42148c7dd80110b36168c7f580a30d220004077869b22f2464445b83f7077a306452787448147166c2d18a2f0abe106a039c03d092e00f4008833f0b46164c03983ef0146117c841868904522fc45c0812515ed028e01e807300220cfc2d1859307de074430f851f0a42117c25580a30076045c42a84bb1492292c52388290aae487208bcc230a1e2e02051c03d00e6168c22f8ab30c3e12ac2cd90e50d32045c0514073807a0864008833f08be236c03992e10e4901ce01e82190c42187c9f8826f08be004419f88db123e03c48ac86c500e61a6c3a3426f8c42187c9f8803d123e166c3488a2e8433004419f845f11b64a3a0e8c03d00220cfc2d185930c9a117c841868311b634c208bc91f112901ce2648117184500f601e9009007a004419f85a30c3e169428f85930a42148c039865b0562063402980cd01a60364876818914d608f41b782af08f203bc01d88990fa22bcc6128b9704322fb2039c03d00220cfc2d186190b2609bc32c818900e60fbc3ee83370f6a134c310851f0a4a0742137d4dd0079074603f867f181101ce8a8803d80220cfc2cd85a50c42164c29085250a4600f4039852f03a2196432d826f147a0e74258804d00a2457c0f58567047a008457282b5247e03b4a7486ee84df004419f85a30c3e164c93283ef14d6474c23c803b01e222644508a6914821be4a5e813d16050746039852f007a1904008833f0b36187c28f85210a4a0ac415782cd15de07448fd926b09f6159481e860f006a288c07680ef066e53a434c826f08f24cb4051838f16de16ec8bd8bdd16ea0494576460f80220e0c30f847b002a2c8c3bd88988acb13ec29082cd0a3e1e9227dc0730a5e148429291fb24d6004401e82af15de0e0c15881d10c82009c28f9265187e29ac27d903d200e03ec5b48b7115c208645c244fb8b36187c32791d30d2211e4051803b112901ce01e86410b46187c2d2862127e22b0c559894505e219fc2698d69055e196c51e81c922be079427d8abd00e6159482886fe89f700441c1861f0a42148c23d801515ea4bd444c8b2285e30abc32c403d8b36168c30f8619007a14bc85f8859009e00e4a47889908361ed441d896f24c900f630c803d0cb60bc430787b485e3187c93282f1007611e423d91d3157a029453542f18c3e0bc455e80f100c211e453591d285e349942cd85a30c3e1484291847b25ea104444c91590d8a228201ec6210c3e4fc401e82f109f60abc158864100220cfc30f851f0a421494932876f0076119c23d91fb157a025c02c806114d625cc58b8b7d29da2c0c1ff8a7e8edf169431082ef0c3e4fc400880270a3e1dbc5a18b5f168e2d940208b1703ae14a4456884b154213b49f744fb807a188430f93f10a3e1484291864f0f8a499427d803b08f20e4c60a836e89f703b430f847b0b36168c29085230c9e4bd434884111132028c27d8a6895df2bbc5bf4b238022009c88a80fb1645183e1f0860e8f8b0f8406b92750f892c9e156823c962f03ec5af811b17dd25ce9358011067e49cc013897316fe2e145be8b03017a4fba4b9d26b0022009c020897310a21b3c61092cb162d2c8e07b8b2295eb00bc0168b2695df2bd40928bee928b49bc4a28ae1023e2d0a559cab315c22bbc5c04b73809e012c21f4adf95be37025b7c4330862303a5a2cdc90706373a433c86717062d140918b7295bf319c0928d9c8af3013c026857895672acc5b0812715bd2cae5958b6f01ea2c8a595c0f301f22caa5e8c8ed09762712458cd3d0b724e1a081c1030202263208bc11711612efe4a8842312b92ece0138025177e354c28b8e62974700bc0158fa919ea145c67b4aa799c20aec5534b9581f203f46ff49c19382391a56ecadd1eb10e66455839894bb3c5472181271971187630e9400916734bc44247018e024c1a437ccc110dd224e5a68a5d1835223e3218f1c8993132426284c71125132644784c91165))) (q (q (ReplayFast.packedGroup 6 0x224e440813d1ab5220609780ec90e3018c98e92f10996434408a485b8a1e1434760485998fa143465e485583ea09fc6a4443b8bb2156c21d91c2863324dc18c830b13351c1e2ef81b50e0d1dc63958be0807f1dc401f813290970e3c9fd4843888e183a41fcf512226236241ec62d11e226b23dec15d23c5197e34d88488167434c3de80b28b07160c32f94848f27146c2b087929073388c8bd441f883e10942118a328fa30a743e84835854a20a622c8414902f04ac09493b0897b08045e743fd897a20e2007c0bd07fa003a40ac16f02e20c94057480781da01ca3fdc62723a9069e716813d1af501ce0d380728fef3f4c8ee80208fa306a415a47ab8bb21eaa3e2d06b03791ef6036847c8b8316cc2e088dc8f7309fc47f47b580d242da3d8c44708f11ea60f9847c803f4eec00f47a5a09609ac31045bb8cb20a842dd461d81a2421a28ed1cd20a607c443842c78a3a07e41634009801218723bdc009208500fe004803e8ee30024499476f80121dc23a9c0091f5d11b6004846c84af002412b475180123f223a3c00911711cee00493ae8e67002471b471180122a9237fc00927e91be60048c988ddf00248c542238012088a36dc009197d1aae0048c1e8d1b002442d46378012351a153c009054d189600490048c430024605461f80122d5230cc0092801066e004819a8c1f00247b140438012010a2fac00928f516ee00493d2888b002422245ad80123f322d2c00926a5168e004918c8b3700249e8459380124da22bcc00926a1159e0048d7080cb0024032456580124ada131c00904c5157e00492d28ab300248ff452f8012480a296c00923b51496004918e84d3002413445238012361a290c009127d0cee004833a8a3f00243de451580121ea227dc009209d12c60048f7488fb00242d6441580121892206c31f160a3e8486894b6878b16c49a1436985f2265a1a2c0ed0bb90c5618a8962868327942ca8908846708cc512433785f22632166c5ed08290a8e082868c803f007400f83b70f61040e0818295965221ca137d1f3052908f69ab873284670da45584219a272425a0e8c009162906f600490d8813702349d58051013506ee17c8994836318dc46941379bca04dc540407380e6378c09e8d2881374b84045808d04da006c04d41a78286378a0a5c14b029e050c0ab8cd48297052c6288d94829704dc0a08cdc826708cc9d5412d863223da08bd2e101e21b12072c32b0295028e17a82a280ff120c6a7404181e6010201ec2f50079006600e801880530f0c0144073826e25e202dc5eb0379011614d9490808304ec072403d8ea204b200cc019178d00a6061875280230ddc1a0400983a2010401e80290012004419f85a30c3e164c022868922a245c41f984ab066d011601e900900520104008833f0b46187c46d8072808300a42068c3300b600f47c38219007a147c292807f1a3a45440d881ba807b00f40148011067e045c40390bf0146004419f8133008a2e140148117100e0acc926800903a2236c913809d217e3fac0d380410a3e12ec55541a7826601141668b84808b04cc0e88045170d04ce09980410a120b32099c0410a12069c0148011067e045c40390bf1fd607440208045153225ea08bc0290082045c008833f0b46187c28f8345026609bc57083c5047a12ec0958b71056612ac9268a4684df010408b83450266142401480110b46187c28f823d078a12fc0948aeb056609bc2558aa0868b045c02081d1068a215411e92330a2a049c5794345805200242c990bf1fd608a403f8689011a09d419bc09d10e9069e0149204826700a485f93371fd601fc1144117822e10345c2411780521034902404183a200a40048011004e0cfc5c08041081a30cc1c28117077a236c403839b244e035c85f846700ae2d840e48133167600b4079908b0da104ce233802900221b6c55e8c1900c21d142008b18822f00a40e8840d18662e0408b839b15e204cc014811703a2103461981bb034e014495a41a78a3e164c292852303620acc42f4133808200a4008833f01ae33ec90b92e1266e015c5b083f71632083c0e481ad02664514a5881a7173506ee0148011067e52c40dd41178052103408b802918660b360048ab6847b0024506851f0a4229442ac8a5283a3186401487b480b730dc014c05b0fba00a202dc029007b00242bc8039006e00d430f851f0a42523c5688899108620ec41e883f0ab220d4a7b402980523e1c01e80290c4211f403f94ad00b60b3415a403d80523e1c00482af081a117c0e8867f0079074610c8009007b2f9ca708a0c805300a403f803d03a20024310851f0a4a34740d8936683a300f422f80290cfe402415781d0812f0154a39403d8052025c33f807f00b60dd422f840d00220cfc2c98525007a42c402a8051248d025e206834480b7117c206800924ca2adc5c2805b17ea08f409291f880b70024206845f24ca2adc921802988fa402423e83371ad200a201ec5a50b2608fc28f805b15ce00f404b88d911ae004441a850d173111f62068219068b00245c3845f187630bc2868ab6866f45441a280090d4e0cda1a2c0d7068910360049244868b0f840e084d2866f00245578c270a1e2e1a166c07f29d5016e2d285930476004419f851f00b508f6004929713862ada10cc0090d4d0746004851f0a4215cc5368be71449) (ReplayFast.packedGroup 6 0x49c0e581e903ae117c2318e551d1600ec7588b951d4200940ea84670706214211ac2a9082907a60178e05023622da0eec4890829075e0178e0508be2f5a0e5c02f1c0a046c1598e94805f0b4c6ad8027005e3ac40e58db103ba340c01980cd19b24c1402b8eab1d460e5c2378ea125be1cdc3b981e903ad07760178eb105a6356c01381dd08ce11bc751930501b600ec755850703ad077604781cb005e3ac409781dd07360e5c1c8897083bb072c6d8802f1d62009c3ee8755192e04840ebc45f1d65072e0178eb105a6356c013815b1a06072c75583ff08be3acc23081dd0a0e3a8401d838108ce12540148745192e3a8c01c87548397057474c815b1a0600bc75882d31ab6009c06d839b2046015c737826d049e19e2017d16f0fba072c6d882d31ab611ac07b802d004e00bc0c68755201202d464b8eab004626ba0e5c2d31ab604bc0d190091d55068e235850b166100be023815d05a6356c23580f7025e00bc68580eb0dc21d8c8049169091500be24182d3056239540eb81cb1d6a39bc01b8d0f1d56142c01d847f0bba1522013c1a31d62009c6d881c9025e00bc0ae816702d238146ad81271a0611ac286846301723a841c1897e805f068c7588e991a3a381409384631d420e0c28681a31d6200bc16281c900a201543b0907312ae305c15c8e6e834701440c6805f9c0a117c09340278686017c01381a307c2049a0d1c1a30e3200bc07c805f004e072475582350a1e3aaa11ac03b08ce049c1f2808908be1d7c7588e9d0915068e02f8027034601445e992bb0b9a0a1c134823524d2103c3a3811b1d2908d611a8eaa84d30f5c0934235815200bc5e9852304d209ac7378e9905722efc4ab408987c20f947558a451d41017e07f8d1d157d009e07f81a3005e015409783790e32340c68e8027240e2afa013ce05017203e407f81c900a201547558385157e017c1fb91450d9e1aec01388ad024d017e7558e0501f2017c0468089003a0db423382351ab611d475889032596404c24542358172037c92586dd02360f3c74a82351ca90e161c48381070e3ad47508eb10ad60d1c238845d215212b41dd437980a20de40c68e0486f34b8482a41a383460d0e68e8e0483470d0c82b812703460e141bc84d2870b0d0c028804d00aa48242a88eab0076145c35b437983460144424808c8687068c751802f058a0d0c6ad80f506f222646ad812f25e2056c0ae8c971a06342c200846f17a90de61a181a31d4601448b38c97070a38141c5837d06f23ac422e8ea0870b325c05f80231ab600bc0e4812f08de1b640b48d0308020e1236cc02f1ab603d416281c91d32342c36f8bf88687068c751802f0392014409782d302ca381468180b908020d0c8b38c9700460e1697386cf105e1ada1a1c2d31131068e0d18d1d113107a609781e92619068e7518031005e07240978343192e008c1c28e0505a6356c07a81a31d5638bc1bd8fe50d5a0e2c36e86cb1b624b1c06f8d031262058c74c41a3805e0e1470282d31ab603d41a18c97077a3a8c09783d91d420de4199838b1b62037c0d180b71a06058c74c893125f61b621c5c02f05a6356c07a82c5039204bc0ad815d1a06342c05b8b1308024c9a1c2c343192e0ef4751802f039203e405f83851d560f645a68ea0870b02fc0118ea300620dec0f4850f27390d0e1de8ea3005e0f841f28eab1d420d0c70280f9018e068a1a1cea3066600bc09782d31ab603d40f481a310d2056c1c58db083d30fec75141a383922d32017c05100aa3a2c7b881e903e239bc72a8eb50322347470288db070a23c475581a31d4600bc1de812707ca3a84452833306861cfc39c86fd0e86461c961824507ee49a47c1402f9d5607c41c281e91caa014402a8f711cde049c0e4805122ce36c401780fb0d6f117c758402f818e009401786ad0d962e9c44a41a39d16347470288f11d56031c0f888db070a07a472a802500a201547b88e6f005e072448f86b70dda049c49484631d6a395475081a3041e0232494ce8b1a3a38140f481f111b6049c75a892907ca4f22494ce8b03e2236c1c281e91caa009402880551ee239bc0178d1d1c0a23c475580c70392247c35b86ed2541247e07980fb1ab614cc75848f191b6015468e8e052412049a1c2ceb507120e1475592231d41236e7458d1d1173325c7028125116f0abc74a43c188d603aa169c3c105523a547d98e99169636c41698623006a03bc34a81bd27e6263c4c6853189b2266a1e0cb4b1b6222dc759845f08c63ac40768ea1025e057c1c18d03031a40240698eab192e0ffc1e0850b0a6122de5e98b4b1b6203b4077818d201204bc0af855901a63aac6818ea3194a325c28383c306f614c244cc1271c0907761de83c3113106060ee8180915b118c7504899a5e2325a132c17102de49a4132826b0a4122569708d028f0f031c05c8eab19b2340a093ceb3112604a408e81271d2a36c464b82af112a03b43c38d0b10d5225675981291d2a04746d88127192e05e41578e8b112a2f4c15488991ab6288c296874091333acc08e8db102523a541578e8b05662ebc72a8127192e225468180b911320b849e7850900763cec79c93410b2e33ec3418eab07fe2a1244cc0e11d1603e44498d0b1d320b240208723041e1b9c9cb8929030522565e9852504ee4aec0b281691caa083c6ad80411d31)) (q (ReplayFast.packedGroup 6 0x2e3c3b492af219618c41f9841d067e0d4c4ae895f11ee2a5c4ac42c1888e117423d4289853a14b20ebc1f5071626544ae8a270532103c48a83090512285431585b70376075a144c289218207d42078915144e25741c589950bda0b043138a251f96431450587af07c90b064ca895d122a0c2414c8a270d4e3f2c86282c085130a2478f42c18f5e237417b81d6851307d44ae8a1d0c7a103c3bf838b132a245418481f90532289c353842113e20a240dd933485130fdc4ae846f0c7a177c18481f905320f5c2a287890f1e1cac35786b30e3a1e5c2df82551f3a0b0405d81d9051240ac96244218bbe215c58580e106ae0f5a207d16d064a40821e7c3a9081d0eee9a2841487233a442868df8870b17340fe847c86a300cc01c84b329262dca0fac1f50bda0eec78f869925160c1c1c88961123207e41e78a1906a223342108a030e1e28845f094390e5a155438490fb27b623821a8c391079e28640fa83bb251624644b08a0f0bda00044fa835113aa304426a88e114063f2c87d94311442155407f943886a325844fa863f251624640fc881f0bda1a6418383a9171e0d4411b91b70cb628842aa94390e0e03fc3879071095e0e14871442186d642e21e7c5af0a3607d49458391123207e42ec8961103e283c2f68699060e199433483cf14062f84396878d0f062f2c9a383a113aa135451089f510aa4834470829d06ce4be21e7c391251624644b0881f0bda07d4a18851501fe042414e93450f2e469c39685a714410e462f68699060e4a2c0fa85b1079e0e44315842111ee07e42638b3920ee2f044aa44218c5616c4945838b05321db45fe90b501fe0414a18890c881f173423e43cf9e3e4a2c0fa8957121e00ec46682f912f61d921c8c5b10bda1a64183928b03ea0e2c334839107520f3c14c876d1222103c2e287a8879f17b42d88699060e4a2c33488f712b207e417c919f0f823d2454582d9052e04142c3844912a90e461e788f70bb20e421e7c5b105320f3c2c485d9081d0f3e14c85b10eda2444483840f233e10940fb87c9079e22fa207cbfd286a467a1f2c2f928b2467a1c8c5b111ee256487c84c7233e0e443e488c3079f1de48e290fa86cf173423e820111e50d2e4d9833283eb0eec1e78421064a0c1c1c58999128e23fc1a588c703ea26441b383e5130e10941c843e5a0f243142aa870313250d9e1c584c7133107d613f81f50716251c4cc85ed0c562d5c4c984c70ce10d2e1c583cf08420c942f6866906ce261c1d485cd08fa07f41a5876f241a263426a898a86970ea41c588ff0bb226642d8894713260d2c4c88ff10c564d1c3c4878b0efa1abc3d0919d288a17ec19f84b5083a475a1a5c5ed0b9a19a41d4847d03fa08041c588010696438a1b3c38b079e108419288ff0bb226642d88947084a0d9c4c983e50bf6155487d8ff087cb1e843c593470e524f0c4c84367884a130c47f85d90b6217b47e5899121aa1f243bc85fb0aaa44449fd898b09aa2634a18810906ce14521ebc63d036a464a1e7c38b131d0eee3538f1e872f17149c4439185f61eaa1c5c32308410e163e683d9104d0de603282068687113c9a2433b80d23332199c28f005d0b4e24b85ba858b3f3c888829d21590afe2798a10849f03b4362423d81da0afa08bc09510fe062411e8113049e4abc26883030b960ae408b42bf8a4a1b1208bc11701e201cc362832704be443215cc44701da22d2127c095047a044c43f824f13f213b44f682a38552210a127c18910fe2aa4127423d812a4df415180ed04790a8e13589a8847b062443f828f15fe2b2c301904921260cf42f6823c84d70bfc9ae85cb21a2478c824833a849f03b409b40958bb60bfc04a41e9892e00020ebc7990ce5072e25f82a2812b133404a9196824f129c0884089868a198202fc3872305011e025804f087e1f8a017c02f1c0a00440c4402f824e1adc4498011004f143443f40118396340c0138eab050e017c7588011005e3814286847f0075009e02f8eb1005e381401380111ab622e40f481d71d15009e15c81cb1a064b8401386e10ec61b7402f8eb1005e38140088d5b01e600b409380890a1a011c24540278396340c06580111ab600bc7028027049e09ac3688e991a160afc6d88e6f055e0ac47af864925750ae60088d5b00be11ac758426b80be3ac40178e050022356c079812f0781093e02f8eb10022356c0e58d03005e38140b48beb1b6100460e58d03005e3814013824f0f0e3364755850f08be3acc13580cb19fe4c141bb83971d463a841fd8333077e10a43ab873d002109ae0e58d0302ca00bc55f424f8396340c0b28db1005e381482a8eb10396340c0178e050a1a032c0b5816500764aec34a851d23c627120e5c1cb1b6200bc70280b9005604bc093824f1ab6059c74c805f1d6203ec286803b08ce09ac75587a3192e22e40928e8b1d2a118c0c182b31d421ba45d7928c84d7143407d838709161d74994405f805e017a127c02f1c0a049c35b81cb1b6200bc7028127049e3a2c45c87a31d562f4c28b803b04d30a94296424f805e38140798127039636c405c802b03ae117c75881e91d561e8c64b81251d2a0acc5d790a5251a22b20f4c0f3025e145c1c3803b08ce40bc07541d7858a038415e8e6f005e3814093845f1d62143401d85dd08fe28342a49072839700bc70280b90056) (q (ReplayFast.packedGroup 6 0x1e2c3d084d10e1a261a025c04b05ee2542025c01100661a6c945804b06061ffc027804d011e15542b982192872423c07f810526e62802047c69b0cca174c87d8a171e0616bca1c82c7020a0e842ba8a00809f4abc85e8652809b156c14c85d303f206d418491c3287640448ca878f01fe047c07086b304aa023c0b78d1d22de15ec8a88c8a8097065c1a088d0808f03fc082919713b500e60fd93550b460ed41ad40338d3600cc9578303096a4a2c4898017132619942ec81f913c20bdc1848a09143e46fc2ed89cf13fa10942d983a517c21e4c39683c7142500ce0cb89e0802f1e7419182ff05360bac8b18f7e80232db400b840316da202c01980390022104c26e8808806b2fec7164011802e1f84008804b031a4e3a008c04b007200cc026804f07ae103c21e8b730752011ca2e83510a06106c8428c0f05c20a4c22286a3002200d43d19149058a00de57f84d90ae100d600b804b006e00cc01a886f1ebe0ac457d84fe888b012c0268b73009e0f5c8428c0f05c246fa023cb73008e0f5a207c3d700964f321ebc7dd081d005e00b84b3025e012c0198035030e2dcc3628047a10a412200bc039006a005c23f812f009600cc0c386c52092111402383d71075011e27b84e11061005e0239085002d11160978444802f04bc0258017006600d408881850d89011e023804b2601011e097803500661b148248047009e525424d4047808e2dcc2594047825e00d40198a630d8a4124a4a804703d2210427b8832808f04bc02344458a7e20dc27b8844885304f4675440f806600d42078428880700ec43f43d7825e00e401993e7093a0f5c20144298d8a1f82207c035006605ba201c4e110590f5e27287e7292a13743f243b183f608ec1208261007d0dc632791b086d303b419843438bae50a216ac69b0cb10b366c1810e83cb44441cf8fcf03ca17a49f0844700ae0b349bd91d0859b111c88885e927c20e7c7e781e500ae10cc66c91910b3a0ec41da83ba858b0a3c56a802e85230da4515419783ae2044162819705460a4401d42c5812e46fc0eb4097812e065c8ec8994812f500c04b4291852227fa04bc097032e27440cb82f7122a209446e41f385324104a3482d4812f3c7c13c81f3064a02a435e8097285907ce0f981d71022065c57f8571052313544f8420d915e05c20f9c3510bda210c0f98a752666106a0f9c19703ae4a2c57f88110cd2210c2f68291088e0b143b4836303e61ff4903843f160e0aa43a98fa31ac231ec33d861912fa2b7a0f9c8430bda4acc1a881f302c64ccc20b41f386ca19a40eb884306a207cc106840f053a0294166420d983a1d4434441f38b8635ac1a380a506850666754850b1d5d065e0eb8197251606640f985ed0b160a4478f88cd25661da4334820d02ba18642dc85c30cfa48342b98d6118f508360cc81f30bda162c0eb8197256619a41068251855214b2106c6890e0a165c1f9419983e617b42c581d7032e3c7c1a8928b051e4acc14888cd0ed20bdc334867f0cf618642238843058a06649998ef50ae20fcc23187530a7615cc59b8d6109422b7c082825083331c0499983f2832f08342f6819703320dc420b83b507624e942074371832e06642f69201041a45f4192828f000207cc01d8c1d02c20f5c1b889c9084a0cfe19f8ea686e30a3c4e58d5908d63ab20ccc197041a45f400081630332307401d4199841a45f40528325274a17b43348459082a0eec14e91a6832f08340f9837101a219a40eb876903e608341b8819719f2170c2f680db01de05bc2d2917d10221be203fc07f1d5a14246ff419783ae1da40f9820d21820dc4028917d064a17b4334854f27f6077c0cb81bf0806152c0cc867d26cd0dc621f917f109508360f985ed041a0c9405483711fe626e21b8c0a9064a50b46b9907c867f1414752420d841a000401d833f076210a460e916f06e24dec0c644298766165c0eb85ed0cd2402420287410d121bbc392433fa5660c8c2f68669067e075c0f9820d07e600ec2c58811051e18641eb8716867f075c1068f1f0cfa03bc408803b000217b40f983f3183a162c19f838f25d610860b48704841b08341da83b106a2103e3348459077508360f9803b0bda162c0eb828f00021da433482911e3e4acc33f867b08fa0fcc207820d0e0224f424281b0881f0a3c4d98701041b1694106829d08890fce804917287af06c41c5c4d50ae10cfe21f919101a20dc4657860484a3231c2ca899283e7075ca01876903e6185c8d691be83e70e2c0eb85ed04a2172433483a908fa2e3c865827f25660c1c2ec85b50bda0a442f681d70b9219a41d4847d03e60bdc40884d1237e18c41f991ad083a0cfc2ff8a930f3e26443b889fa8717075ca0185ed052209442e48669075211f45c782f7117e231c26891bf05e641043968785235a432c46c93a907e509460eb876911be075c3b4940313664acc18385ed052209442e48669075211f40f982f70b6a287c4cb89171a921cb417a904084a3075c32281d70ed217b42e48669075211f429e82f704a2265c94582ff051e518c48b89b3036a39a2128c1d70ed20bdc94589171366094217bd40303ae20444ae82f70bda19a447b894f12aa16cc4ab84d512a64acc148852d060e251c14b82c503f204144ad86e30e5a3cba1a9c50f12e90bde0eb85c909a217b433483a908fa) (ReplayFast.packedGroup 6 0x2fdc5a58dc3001e3ba48048ee5070e142c0778467025e057c68680bd228a1b3c36a87370eba1cd49868eed08c63b6c24592ef01fa3b7475c82a50ab1003e007839b1a3a4032007cb4b1b8603bc23a8edd08ce3b941bd83fb01da04bc0af8d0d1f8e003c76d8775261a11747764195880214cc76e41858306047406380b91dda3b949438d0c81873ba470f846701863bb4289811d1b8642bc031848b26960e1c77240c388ce3ba4061848b20d21e8c06b837507c226dc63740c386ee0e1c9048ee480f3122c3ae91fc80ef21fc43e84b9111101d60a48bb910fe03b40c4807500ee04f40a08c4f0a4a333a03bcd3b18e2054c2928cea80eb062407681490c822ee443f8023030a00b403a845f027a0654713815301ee11ac675848b00d21d7c088810f094e01dc2488581016a030c03c8d352142421c71282590b3610241ef847f139101de03b81d11c1101de11881d9039e47cc69a87211be101d60a480ed0312061443f813d0292062403a82af01da061401680230c822ee443f81951c121d440a980f50462389c675846b00d2124408880b5018201dc85090871a6a17c41d98f390e222312118c1d50566378203ac0751512310a0c2cd3b024a359c43f80750282333c034810f030a428484385f10d3217744f684f9142106160678d5705660bf466888d6829321fc0768073030a0334118814d0292333a118ccdd02a634a20fcc04d0462045c0fc9416849b111c23d8481092a0dba0fcc447037a013479f81f8846301341a241f9941607e44878fdd131d07e60fc82f90b6219bc026887f121e08c457d8b3512ad08c6026887f27c60c1c17c82d12832187c25a82970cee3fdc87341f9809a045c507404d94164a2c487804d131e072e22381bc809b07e42ec81cb009a0bcc17a88d710924abc32f8017096a28341fb84d10bb6255c45589cd13f20c241d183a517c2281c1e3872c809b19a4229872d0a5a1c2494589570612013434d865f218215b446b404d92ae0c2414e8669141a404450485e7009a4ff446b82010b960c0c6a180650481072e50781f90b620be40e582310e621f2c57d867684630be422941cb9aa2113430f844f01fe0a5c79d82db096a1fba0bdc5150451028e366940c812f13744f5407b820a12fc2e083a500f60bd445f809715aa185418886110c0e183430993be812f01ec17a88dd117e0b4461e82f30b3a20fc57f84db1a5e135c00b407b877a08c40e5807b0bb2175405185d70ba6246c0d889091226111c04b91d080f708c40e581f700f60e942e084bf077a041440d8819122a178c13d827d0bca093456a89e305b2431c04b872d247222143a7817b07920f2c2164231897e0e94082834d0b82237411888be8b3b07e42ec83a5020a1994a10872d0f2e230a2cac28b03f61734695823b010a06b402b42e7854a196a135c3031092172c13585450b260b9a2c5cfdb00890d261a484bc8b131a8c16241b7836e1bf459240af82ee05c406680ae85ab07a416a42f785fe0bdc0de44f389b213cc43f4095812a16244cc40958b164a2c04a458ba51621cc4c684db0b1226fc94581168b1316244c5866f21021a9c2c5812f0689162e94588728b1319bc4c784dd1312075c27088728b0f43044c9456b821a0082113c22723010d0604183408aaf263c5088957238e243a0e1c7ff1eae07ec11d8f7703864d9a1dac201076a11f22a8c85b1c1a142c705454b958a19fc03f45458b421a3c7bf453f81a21cca1b5c69b0d0d0cce2b8833284d74344424832304d507961b581e48a3f16842cc80d10a3d14f6335936d25b2420c224841500e20042166c44703a2414a008c01105990eee00883ba86cf00441b344bd802212f2293c0110fed147600887c4803f004400f426f802209ba28dc0110be5140e00888b089ff00444dd435f80220d7a276c0110d69130e0088bc285db004417644b38022250211bc011046d12860088b4e851700441454489802218da0cdc011033512160088b00808b0044022444f80221eea222c0111fc110e60088e0e85cf0044173434f80220d3a20dc0112231103e0088f4a87af00443d943a1802250521c2c01126e50d6e008933286a700449a2435180221d521a0c01110bd0c0600890ce85ef004486642eb80221f0a16ec01122490b1e0088f4284ab0044835421980223ef20f9c0111fb10086008802080af004402b41b58a1e3a920d5c1ab11762e4a0d5c94b1a75023e28690f4808f00442318e9a802f4a2c0088047002e075c493808f0f3a0c8c86889e713c224244ed88d109821a6417d827f13020c042d085c70aaa155c9f589df020e06aa047c01703ae279c4c4890912a216c41f289dc808f005c0eb917d0bce0c1c1918325008e30f44f38989121225440f988d10b6221543964047a2fa0c94191801703ae1a9c21c89dd214e011a027c51509a5012e26982a90a29011e4f3898912120f944a84017802219a434d801722fa179c1838323064a011c0cb85cb0606350c02540478bce19a44c4890912a20a640fc85d9008e0b74396804d11a24abc2e5852709a2276c30c89c7086a22ac5ac85fc809b16d442a404b809a4d340259124809b00441d48f73070a012e8d384bc807334748b7857a80670d4c6fe401780661a6c00b8669009626244c78997032e0bdc95785cb0606013447f8325007222a2026c55b2386))))) (q (q (q (ReplayFast.packedGroup 6 0x4c15e832904ce2eda03ccf670a49017e230847e8083075c40a402984ce0f54132936306bd004e07980c503b20b2438f87230dae1b9c0758ad3030500160098005008200a45b18fc51a5a00b41838b331b361c141578db501f20acc6d081d518ca02fc097802303061b9c39186bb05920b2c15e82a90076111c30791df142228242ae8634808300a45b18b331b360104382401380522ccc6cd80050e0a0abc6da80f9056636840ea82a918ca02fc09780231b8e004c16487230dce060c6cd8b630083143406f401381f22d8c15d8d2d01de15640ee84671b9a375c018850d085d0016393802901da34b46328d9b0e0a0acc1578da11b6a017c00280130e2e08540208dc704ce28da009c25d0f9d00160148705055e36d41598da103aa2d8c07680050026037a002c029000a374402f8705055e36d41598da103aa31946cd80bf01da34b4079802d00460aec6e3826700f2006c0c780ab019e1c5c10a80990f36375c37684611636372a03cc0291ba2366c63280230e4242b438b8ddb0d2608541c48f94800b017c0148705055e36d41598da103aa03b469680d108124f5c00282bb1b8e099c055801b038e48349918660800b34b42048dcd08de03441fb8c651b3602fc0798013000a375c1bf80791bb5017e0148705055e36d41598da116c603b402f80df8ea2375a02fcd2d1b4e0af40ea8c651b3602fc079802d0046004c02f8dd1209609145c586c10d5a0ddc431405f832207541c381b716b609143e78dae802731946cd80bf1a5a03cc016802307ee004c6e684091ba20e9c02f83c0813303cc01683870a2e11ac428402982621c1415781310e16057c50d80fd0052296c7e2809901be1c141d3818508d6039c63986dd030e100c69f850d00460a1c0a2819500aa0e7493c8180832b03447e283a7087a0fdc20c82a90af1061e7e2828708fd060672486570301061604c83a70345057e0988a5b0ea21c120a2ce39023232ca09ec40b0c42147c2b2413180520334a6f40c7873e07aca3a405f870e1b7436b8fe500be031c63c40bd817a39ea014cb33005102f64918d77057a3af2014c0290e0a0aa452d80bd0132047629680ee81c3505c35040bd81c205c2014c705055e1c2c15980bd03aa03b40988099005232b408c87271c5102f66f381191905026662a81191a8101e61cf8c168053037c15d80f50dbe24c2007c669081603440eb839507b614fa005c003017a000c014800b1b8602d40668d0d00f23ba40078d75028a037c26783ff25b6293203cc0030052034c654800b1b8604843694029831a000a005c0791dda000c005800f0a0e026401484cf1142061c06694068053000c04c80b7195201e4776800f1aea118476d838100521c9c68640b781a60704891409980f23bb4283800b007501e6005845f1dd201e4285803a80f3117c00784cf0006061c0668d0d08c63b6c7ad8ca9001e35d422f8ee901ee02da005c0030312000c04c8079001642bc08e8ca9001e35d477480f71db6119c0ad8d0d017a02de05b850b07fe26f208ecf5b02ba21c204cc0791db6002c7748383001e35d46e184fd00163ba4001850b0179002e00180991b86002c68680c3819a056c0c5400b88be3bb403c8edb0132370c0618ee5077e0e042238467001e35d45fb83ff00521d146548edd00c6002a061d0090005026622f80ff1dda1a1c03c8003013202f68048ee48133111c22f84ad045210748a883ec80f3118400789248007387c05e800f1aea387c09e8bf7000621fc230845f08aa1a1c76d8eed0e9200ec437806308ce002c76e8079045204541de8bc904de1d140b4819480f33cec0e0908528be10e42cb80d52191002e3bd83bb26da1fb2001c00f099e3ba46ba8e1f027a03cc43f803b08fe000c0058ee5071e118c9048edb19520e0c05f80788017003c6ba813d1dd2133c07980c7070e01e2001ce1f1dd2003c6ba813d01e600b4776886f023a370c03190af26960e3477280c7070e122c3ad875f0d961b5c526800300163f9496581c919fe3432007c00f02be00ec078400f84623ba40078e1f01f6119c28680991db60e0c245875d0dce061406182111dca031c59083bd25c250440c142118186096476e838f240e030c118809907c242ba061c00f1c3e08c4774850d01f6119c04c8edb0706122c3ad86cb04b23b740c28ca9017e26f477280c3081203444028202818706140078d0d28224b9a04cc00f1c3e08c4774850d08ce061404c83bd018609ec77240c381f6031c590409984b23b7419a800f1c3e08c477480fb0a1a119c0c280c31dca031c1c38b2109161d6c04c92e119520f0c2318eec8187096476e8335001e387c1188ee901f6084404c875b0186118c4374099801e387c1188ee90a1a504443f8d0d0172119c0c286cb0dea451404c85011b860914345816709fe37da13dc3dd07b221ba12cc23106ae3df45fb852c8463003c70f82310a121b4a118c473001e03b43a481f9037a059c49d4195880234320c2c3f701da057c0c2845f1dda00ec23a81951dba34341fd816b02ca3b9476a86951b864b645ef849f05da12920c2c0ef02be07e422384671dd22fdc0c28edd0a5e06f44e2418582be003c70f80fb01da04bc1be8401091634343ae81650dce370c0c2820282bf003c70f80bd8a12143438d8eec801f4024772800f07fe2cb4686400f81da) (ReplayFast.packedGroup 6 0x220a0c9c0010cc105ee063887d09ae21fa013c0c710fa21fc26b887902f6031c43f887d032617b4348802701da215a0c9c4d510f5063e3338250804f063c063819f0206064c43b84d1018e21f443f81890976366c0138dd68327031c0cf8103031e21f425f81931bae06240138d9a8327031c0c9887c833f063c063887d180e064e43f84d5057221ea0c7c0c710fa063c0c9817b018e21f48df8877097e0e942d9888726ae044c9d180ff1fba2184435887f084a198c21d885d1106172c355418f831e199c296887b018e21f420a845903260dac275888a8327031c17f8112831f031c43e82a505aa05ee279888a823b1a6c01a40c78a7a2214265887710fe133425a80c702f621e426e811d068a21ea0bdc4cd1112132c43b85bd10fe031c2f6943101fe1a6428a830705ca0a5c4398a3915b5047643f84251112221c3538a870239031e0638b3f10fd031e063887f111605ec26f887a82f7112454f40c7910a21fc4458887102222248cc84b50996031c43b887b084a2a1c37d8882803f06f400f83ba823b430444140c789be21fa05bc5f1028a149a04dd1bf06a902262c88646805b478c016800702ba02da016c007031e44aa011cab91d91001e011845f21e2420c0118007002a07fc08e802d1a5608e410782b10d4600bc09782291d96076432583f71f42077c74282851a3e22740508f15031a031c4f788a7141500b60ff8d2b023a134a003c0150112001a011c2390562001c00a811d0d461962003d0d1060e08e48f18193159200540ff823f1a560474878914922ae1a7c0058a2302f63fbc2b98ecd1986362c743802329ce00b415e8959129e25744af89610136001a0bdd1e3035206f40bd81ad0d3e134c1148f1d04861524208864a832700540ff8d2b023a45248ab82390aaa067c7f7854d0326478c0de817b06720084083869f001606242698cc0833f455c6b0417b9e8a0084253936c802b4524348811d002a1a9a079cba9102e333200ac2390562452434c83230312455c8a4811d03fe34ac11c819f1fba077c34c832305360bbc0bd854f0cda10542a980f3009e155400a8449045204440348ba8802b132400a888882f7452434c83230312452434881ff22ae0474695869905360bbc1918fdd034619345d0848701da42840278c1d10fe05ec5d441a38cda105422a865a81970f8c065419b82261b1209cd1f30271023e047948d1c4d06560ca8a7709aa29ba0cac4dd09ae2a320c7d31d25e2018c8688a56830f1a740054185861a0a6431c85828187095c147409b8c5a17546008fa680bf013408b4035806a1a0c343866700be061404d8c85059a165c2c880c326260fcc517409b830a026c84481892472392c26289d0830b282c04dc0350d0e0bfc04d818500761e420c2c05f0cce0b3204dc05f006a1a0c2cb85910d0e0bfc333809b0656030c989816107e606062ee8a2e81870aa40218b0c8137017c3438ac505e1017e01a86830b32165c2c8868705fe422495790a9190a0cac194805f0136063c01d409b9e762714586809d130a1364119405fa626347489383f3201245bc7a3816302c215f41388f7b145e017c43a809d1249017e215834700bd00d634185970d0e0bcc17f9089255e060404d8279051e3fcc25b8f8714ba020407f80351ba632c423085111416255c061821b029e23d2061c9830f6e26c201ac09b1f0e1a1c84484b7010203fc0c082f305fe00d416b8a5514b2053c4cf4035a55e026c7c3868721123fcc0c082ff030e061401a80ed174a0c64436409b83021a1c17f9089255e00bc04d88f915fe3bec26288ce81371a0c2cc85970b221a1c17f9089255e026c1398185032a062468e916f165a030c3b5419581021d2c08781151e7600ea0c2d089030a2c3444e88a6830b06140c4418f961a2eac4534187830a229c34390890d06060495782ff1fe610d453d881111f2272c77d4185a55e1a0c84481810d0e0bfc68e8f472012165c84189cb1df63c5447c8a7b1155060634185910d2d0526189814882f3199438a415f836227c20a7c30d0f2902fe10280be828b16941bc41318c360d9a08ec66d07d103e622a81bc81e7186c346404d809a00ea075c1651f55039e11c8bdc81bf172428140cb81ae334a064c5a9033502fe9348968817b20ac48140999c0e34e415e8dee80f3414c0774041954e2b1a014c9230179004e765888f1e31001e2b085d50b6e18b486a88c10cea33a43fd87c90f8e1f041c1821303a61de43bb8f25078a18a47d280c901fa001c18b8bda800b0014014852500262ffc5b1814f0cd619b414a4029800a4aec014822f04ee004c10792e1025e43440208b2d26ea01e404c866917062e745e682af018a074c5f180f911f20914054891d06c228d40744099808200a4154811c80f301040148013055203bc5ff852c8083004c020817080c30d4c2964029800a4aec009912b00521494335810316c5010600280cb031900a600280cb031a00a400292bb002644ac0208e288053001495d8013225605e4014804182e24aec06592e101de111c020859524d24acc47c404180aa12541a740299b8e046c7684013800a4aec03080cb00f2058c0b592af23c601041948013000a4b8403c8163257605ac05480288027001497080cb00c201e40b192bb255e05ac020937523c604bc4338b83167a08bc1578bcd17c6)) (q (ReplayFast.packedGroup 6 0xa1480f4009801200641428661035b2ddc01d41718cce18620a5c0ef026305c411840098cbe006414280090076017c3304009a55e117c142814b001209740988019032303bc106414b801209740988285060600642e5866722de34741a88f87031a452406686190fd10026957845904ba04c4156803f0296212418192af0032172c14286670ea603bc1d883290d1e00240b792e103da20e46af414b8606199c8a88f871abd04c61428019004e136c27089ea811f17b41e740678646436a01fc66708290066333852d00320624142829b022600fc02ac807004d00fe00c829b06064abc2e58667064e0aac1d84019807e172c0338667011e11f40fe820104aa4abc0988019250a149a00cc067011e44242e5866708fa07f4100825510920154352803f02620c0c9fe81c300c2013495792691a2a0c0c95785cb08c6117c00c90bd237e3a7c6b081991156052c32941318606199c6af403f8b96019c333808f08fa080442480550d4a0a140988619009a0c0c957803f1f0e117c8df80c9086a07b2047c08f00ce015442483030d4a17b4426868f032245249819269035a05cc8b78350832317b47c3817324d2033c12c408f82620c0c1428667279e023c423413180aa0972083c2850c95019e2d583030b96199c03385cb0cce0c0c14485ab0261015618185cb0cce0a2404180550b56041c098c06104aa0eac20a82ab24c5041e2d583030b96199c033c0670482023e22387528107478c083851c80ab212402a864f0105015602a88490d36023c88480a5850a27e44c781050aad023e0478667255e11643a9408f8cce4abc181808f0b960a144239303279e45447cc83b104c605ca047c1ad260607bc94a40838cce125c173852c80ab212418192af0b96199c0c888a90106193c3268c7f1f9e4d8c16380a5076a42f412d80550571020e0c888a9060644443ff936329fa212434d819111520ca447c85cb0cce194416383b50106101c58540839092194418192af0cce012c04780831f0e452411c81310abd0686268843483230a84424869b0c820c0c95784670b96083c33382ad086a470422384970a5a0af447c83291de20a9432d90ad1cf21d4c75d81cf01fa397c231819103423bbc3798383091d0af6333852d2212340415292af092e0c0c85e865b05720e4c58542b99f3615dc0d69302855b134495742a1a55e13444554299a882255a14ac33f0a16141c75642858892113c2ba427d93c613744f841498656052213dcef90a1a38b213bc0f3116509c6352802e84df1a242e4843484d72624484830912a109a626d84e71409099681989fe84c3009c0be89f884bb09aca3c42598bde441c4234077987a01da12bc1550286351211fc16f1e82159a11ecfef0ae502de480916f1a3a2494050c41306ca11dc2ac815907760d441ad823c8097240402584d3092e08ea025c901009602dc34285910b2e35ac20880a501420d8c1b283bb08e2146a05bc9010496339433d852d05360a7405b832911f2023c11f818c8477472c1b2823a84973c7c34d81d68097125c025867f0cb2090e150852c847f0334069937b06ca17742968b4b06b60d4c11ec4170b42414211dc44d1e5604241dd423382be00ba072c1130a4a449c0724095812a23fa0f1c29d26c606a415a81e326cd08c603980268437005c4f1419d855a43ac0ce42138ade055c0a18ce68423164c9ab8488840b148467d41a5800a33ba012c5a10b222c9c11f400d8056009435c86bb0de21b3c00681a483030a8420a414b9a3209247404127824e06f2096c12d0b423074481867f0d36052c102829b1efe05a4177414b92061a6c0968c1d0cce0604077845908c62c2c29681bd0ea60a74152865b02964fe48ad85470726059c7cd8a43011d0606481812d183a19fc0ba816f006e240c09681750d3606042cf89388303240c34d8c1d099a0602102c14b120604b460e867f02d205942ed820c82973074481867f03da052c8df92e0829704b4333817302de0ca413085eb029609a4077414b983a240c33f81ed0b4219ec33380ef088e196c8df84630ea64fe411d8487011904b6096814b1ede023a0a5c667183a240c33f812d042207b429283070296009a096c213183a240c33f8667004e04b40478205047a07b2096c027043604b42f88b3e84370c6c18a412d825a246a109cc1d120619fc2a24211983a240c33f85db0225081633389030d1e3074300882883db307425a8903127a142c4014037806e0c8c3528167025e07b42ee840283db00dc19186a502ce13b42ee8b76806f0c8c9d084ed109200da0f5c57109b22b5201bc28f058a00dc01741dd831207740ae82f683bb3dfc0ecc3010379074e85784a0839304144d041c1857603d456e41b79d1a36ac08f8c8e836306c444b82490496047c68341b19b4a39d408f8c86828b17c40a241a38346371c656811f1da1068e0d18c9f0246317a0d1c12b0c15067e48d8fd1122623dc31c8fa50bc2242448784df09b2242c37d890c832719b429640ad80d202b423f417b83da2f92063c0d30e7501de182800a804f2214013807710fe05ec43c8483018e21f40c98497088e02740f28887237e220c43b855b0ba6272c2d983a5084a1c343d0879f0f4e1e2c3bb87670e9a1ac431783c90a32182408c914680ef05ec43c80270906031c4448193092e07944438077223e) (ReplayFast.packedGroup 6 0x22f40b840198006003402f8233183a0a140898009032e10d401a867d0cce0aa40b885791a35000e142800d022600241198003032e006403d828f1af217bc04587f101be22aa045c00d0cf605c203dc285001a044c0048003032e017c119807b1692117c01991bf086901ee8df807a810f0024142857109ae3efa03dc285001a044c001805f0466021c03d8009032e10d444888ab08be1fc2043c285001a044c00480030032017c94580170053135c2b84019850a003408980090006065c02f8035207610d412140038d4a000c004828511da3f5ca7382f509b2263a006c009001a0a3c0148019010e17bc04580d500c9022e014870509a200a400681c300321c1422f80870116017a043c6a50d0a40ec099820280330034014808708be0062043c0090e0a1a242e493aa803300340148087003200240e191bf2756022e8bd81ec810f199c34d811d08b2117c01fc1d10cb1006600c803d092e00fc1528658807f00fc33d84b500520024006828f0cce111c01e84970ea60a9432d91bf08c622340a4853b27264eac2438803090a22aa01fc02901161c12014c00d0cce00a401f8087023a094400c4087801a00a401f8009051e19fc840867f029207f401d403f8386002402f8a0d0d4a405c01a93ab08be1a0423182b3055e270429d8a610c8612345414029801a0abc01f8f5d00120a3c2f782af0552070c333928b01da021c01a867d0bea00a4421849a8053070c0048667183a124c55d8ff3271a2c74282850d075207841fb8c791b3606946a080c30052368a043c009051e19fc840403f801a0024154803d051e0a140778f41113d00f6223803e801b0034017803d0cfe09a403f800d005e00f433f80090e2e4aec33382510076093c201403d801a00f41388701010e022c22f800d0e0200bc01e8271010e022c268867b0012199c04686ff08b220d423186670cb61d4c29d84870bd60292045c0090d124c942c885c900ca022c029801d0136074c3208009050a199c35f803b080603c40724087801a00f4380827100120a145bb8497012500f6006802f007a0024333869b00be021c38080bb08c21b6c22f91bf27f2023499b8cf9026a3d4c14681230fd502ee02f8009012701fc1ba8032810f152c02f403d807a01ee004899505ea237201ec00d005e0a144be89ff141636a425d867f1b5d003601e800d050a25f44ff8a0b097601ec6cd9239006a282c14289ff09b2081c514407b850a2654004897d06ea021c268807a810f002446e82f5141630ac12288191036282c33f8dbb1b26241491c817f03723704326928b0d490036142800d0206021c082825a810f002401e800d010e0a1408192bb131a085400482850c76032446a408780120a142b8810500571ee4463400d801200f495d80bd025e083410b82550976337c6cd80bb02fe003412e88bf11fe1fcc140802b0a1e3742015c5b500124aec66f802b1b36199c20e846d01ae488c2e880871b96080402c872d01261de436792ff0bf500366cd817f00124aec66f80bb006a04bc3338245022e0984236933701ae488c2f8843d1b961b248af83770196376c6d081db0a520032130c6931ba2193465b4217841a00f405e800925760dd410b82550cfe0a0c12d928b048a19fc09784d91826002447188211046098212dc2550a6200240cb825a85070954609812f0012097445f88ff0fe61fd4130c28105ea098212ec25500120a1413f825d1859085e004803d06ea02f46ea85f7001230ac46b898f009a0bd414c8a10841b00f405e812f00124aec142857111aa203c40689f9131a18ec1228281050608341ba82610cfe367c67182171ba909866c98dbb19b6085e0bf8423084e44ea106c009050a18ec46a92bb006a045c34d80c8822f00d410a86a4817b00241428667042e045c2b889f90c7609846c9820d0bde2b1423680bc822f009c26d8116842f009c142898f09b6263210ac32502e5080608280092576437c183813f02e6009a01ec2a1007a08540048285040225f410b88dc8403080c00482ad020a085c46b82bd11c62b1410042bd80121f4a156c20305e60024142833311aa4a2c064c0c9140901ee00482850ae201ec46742a18012231c10a8285132a09fc47f898d131e4a2c29842698cce1d4201ec21500120a1412a803d11aa097426c88e284bb002414288d5032e07de26b88d0807b085412a81f70079096e26b898883ef07dc103c009032e135c10d41f780120a149458570807b0024142803d131a28144ff863b019351244aa403d81920bd401e40c98a62095201ec255007a1364514403d84aa00f406484eb1881032626a89f6807b04140fb82550012199c26c8ad512c61e04397803d09ae275c4f485c90752081c2f8945d17d211f423a80c884ab0024142804d11ae263c50589f914220bd4082814f12ad0856142821504c2009c0be8117822e0afa10bc203056633f210ac2850206315c10b8255042a0acc6c64255842e0a140818d9f0cfe366c004828504aa12ec46a42558012235a10bc009050a040c62b8d93042e235c10b802709b60024142863b119501960048667011a021c2e4806482e30a140b8424388be240a119c285279d08361428269004d08061dc89c083fb199c121905283bb0bfc0ee41cf80121a9416241b5851e08ca019c0330a1a06d20e1c0091ae504f609e87a48033))) (q (q (ReplayFast.packedGroup 6 0x265c4af83e51419039e0a980e722ee2eec868830712be539c01e8a0111ca285a073c99701ce28b45cf803c82f32b5c1874123988a048c0948d9e82ef09648a4415f82be27c20b8c6c505c203ca0afc4f713c5054e04d834a82930c8c8684147813606d20a2c66d051104d6313944527b250da099c0d90cb904b63de90d081f728bc00080fa80e30634038827500c2000450589f109c21374013824b13c501c622f818d01a6036c23083ed01b203e465880710cd602f461c407186b21d4436d800b0fb6232417c807081f7065455184e9152903a60a98428817304b478c8c3502663bec0b0816702d6392c7c08ddd1a3e03ec05c8a0d025e060c01f895713f21b94505862709461b2ca1b85b1288a269c5bc80e90f8210ec0bc83eb0b0d04ce09683070d2a283401f8957043a282c3138b09288a4f64504412d9e322c3428590091e29048614d858a823b0e8401d41178126012c44840e1854a1452001c00301c1041e0018186809f000c027400f8006003a082c0030b11040e0018e6481ef000c0fa40e780060a42072c0030ff1037e001885681af000c57d40d580062d42065c00317f9032600181468187000c85340bd800608a205dc0031a9502de00194e2815f000ca0b40a5800641c2050c003208d026e00186a6812f000c50c409380060c12046c00312c1022e0018918810f000c538407f8006279a03dc00314c901de0018a2680e3000c474406f8006173a032c33b021d018600186a280bf099c666401d803a21fa02dc00309a5012e0018c3c807f000c507403d800628aa01bc0f7113500d60018a028053448c6604019800601da006c00313160be44fa400983ae000e00182ff053600240ec82ee8013000c17f800d006e0024142866100060a6c01e400d8cce000c14d828505fe3dfc004820b0a5a06b408840098006002400c800d05363f74421828f00521664870805f006a065c21a803f08be00ca01fc009050a0e2c0af4035800600a4142820b022100a6004800305fe3f74147829b0032210c15b800d0cce3dfc4d28323005201a401a85450b4a19ec13b8b48806b000c01a8459037900a6001828518b90076459803280331614001400d83ba000e333800303120064006801d02ba058c014803f0d1e012c03285c900b646041f8831d07560182032c06f00060074014803f0d1e012c3ec818927fe4a2c004819700be058c0ae8161003204bc68e8f47050a016c032841f0ae236b464981210fbd01be00180290fb200740c4800d2516347433392b103be0a74223823526cd019600180290fb2017c25d805b003a06249ff8009032e058c0ae8161003204bc68e8f470fbe07244ce405b800600740c4800d02c2117c492403f806a000c01487d9031200740b08009032e4304268928b1a3a07149ff816302ba00647a38398805300a40018189003a058c0068019007e041c05b89c4807f00a4352845f006900a60018189003a058402d401d801a000c68e80091e8e00a401f801d0bba09c200ec0290006062400482850fb2065c945869500ca007454e80ae807f00640018d1d00123d1c0c48285007e065ca168964807f000c599803f050a000c0c4802902ee2a742dc8d1d00123d1c03287d9022a01bc389896480cb00a400686a522fa093202dc5dd001900a60068019000634748b781890cce2cb40508029007f1a540834029801a000c0c4803f0d4a4a2c68e80190cce2cb48b780a100b609ac34c859122fa00e402f80091e8e0a1422382350ea61a24796845f0052066426b826480530024142802880b7000c0c4800d007e1a9434c85911a3a45f401c916f06a200643338b2d014205640048f47088e08d43a991bf03463cb4455846312ce039a01fc00d00061f6468e916f06a2062400c8667165a02840ac80091e8e0a1424b8447007a2c2c11a829d054a196c8ad826d11f206dc0d884ee801b000c01f87d90019012e0698064807f00fc02586a50006062401d8285032a005c26b8096809700fc0018189007634740048f47050a012c8b68195010e00ba025c03f050a28ba01fc003031200ec00c8d1d00123d1c8b78667032e00fc05485f10f6e35ac83785ab00b60b7201fc6a500120a140454019a012000a006c003031201ec01d400380120a1400681130006006408e81970342003414280030032044c026811d0d36090a00cc03f006a00640018285001a044c00493cf022a01bc034804b02e2172433e80711fe62d2403f827302ce177403d407f80120a140f54071801a012c03f8285022a01a4038841680ff00fc01a800d009605c433e85c9050a4f3c13788ab0fe1012e01f804b0b221a241548285007a28ba025c03f0b221a241348019050a00242f8828f009601fc56a857109d6057a025c591031e1a2201fc01900060a140068a9d0226199c22f808d007e19ec41a81710cb611648df809308f2151c1c9836f24a6012a049c093001a0a140c88112812702348df8003007e003433d8171050a045422f80190cce0ca40968145086900fe22f800308b2199c01f408d88be000c33f82f080330a1400682550225000e00c86a5006a117c00180190d4a00d43408285001a002480b89c5120610d40b885f10117073c26c833280f70a145bb401980060a1400681130012017c0cb80190cfe01ec3ea890280f7117c00cc003001a199c01a867d0032) (ReplayFast.packedGroup 6 0x1de42d88325002e135ca50834280e7016c21a85c71dc1019e00a80f7210a07a421a811d031e045a022c01501360062019c4691259007600a891b003a00ec26f890a803b007400a891b07ae243426c890e803b00540048307003a022c048819e803b246c00ac01d1fba0a3c0a48fdd008a00540194045830e0434022401d803a019c8ec879d27ba01ca033c01d002a061c03383210065019e959801d030e04ca00ec01d002a0c8417283230a2a00ce03f8026803b4acc09c8189019200cc033817f00122b1421a8fdd183a424c00e8aff042504e68ec879d02673f7403940c985fa019a03fc90f09b62432019cfdd210a0054019807f121900ce019807280ff136c00a890e80e700544878015121a005426b890880cf0f9c7bf4033a3b2009a00ac015048a0a3c8f18015048a00cc8ec8f79009a0c8c7c3828f001251ac03382e300d704cc07740678d3207fc33682e9158a08bc60e818302fd00ce00a824500ce3e1c1478009165e00cc34782e105ca03b4035807f00e621fc0b8817b1f3101fe711828f1ef216b48bd4073983a064c000406b8422013a019c015048a43441474015802a00cc0a4818880670054019879d031100ce0048033048a2bfc13f88d500d647640fb406b83120056004803304fe09140358323004e01fc00a8aff09b6145446a401580fe01cc0358323004e019c34785ad002a0b8402793d7017a03b41d3401580e6019c035868f03fe01fc1918245002a0bbc92c806303fe19b41028d6b24021be203fc073006601ac191802700ce1a3c1228623053e0b9416f915300fe00542449259017a016c0a6407f85ca188c8a980090646009c13f824515fe136c46a4073801200cc0358323004e09fc122807305ca0b7c20d807f0272009c00a9259049d01fe191802713ba13c44fc407380d619b4191852d004e01cc27084e513b101ce064802680d74acc035803300fe15a42228027027601cc17185148277002413f824515fe04e627288d080ff4acc004803304fe091403f8aff03ee235203fc14901da01aa039c13301e101ae03592b3001200cc13f8067004e1e74026821b09ae052446a406b848a01ac039917d038d01ce097829f0a2a0822035c073006601fc074806a80ff0ff409d813f048e3322039c245025e01cc9599092806701fc0978189027201fc09782450cda2b2c301925921260cf495982e105ca054400a80d5008600ca09cc88100fd048669083d100b501fe03f8027001247643ce8323009a052c26381bd02420bcc1808f7e824317644c0842313b613544ec407f804e01343ce91d900fe135c01a40c993ba13dc4f64067848a1a540338323004e3c7c064406780ce1a54191834481931a54064818901e20cc2064c0f11c3a04e2033c14b048a06f40338147019200bc57f84d508920cca033c29b0296002412282fd1776478c86881e300ce03c4a3f8027024205142f685ad017a055489c913726b6062c96093c11be90556004829b05fa078c090947f17762a6c7f7823d00b638aa0a2d379028a10da0a5c29b108504f6335823a81d30554074412185fa0482047c669011d01de11a8d5e8013002403b84db14150026013813d001201dc50584d713c504f603b849d126a28a203bc9ff00ee059c28a82eb05ca4acc0a5813d02bd059e0a5813d145213e44f8414b804e01dc4ff813d13e2042ca18879d145213d44f14077827a27c403b802709c2282a03bc14b027a00ec0b3899500ee131c4ae81851451059e09e803b001209f20a5c1bb00ed04f64ff895d029605dc03b813d144a026c319941f2182059c25a801922960b040dd848321c6358410f413d82ee26540d385dd027a059a0d3c07702ee42144e885bd14164a2c1f2891482cf1a54a0d8167283905de03b80610296163c51282d30376002a0a5c2d1109d04f61a2809a8273062421b40cf96ba033a099c66922fa4acc34c869500061774223852d1616125c7c48465054a42f44a683930571015602a814b0d3216440048173251650f434a917d0cd2000c2968b0b092e3e2405f805b1921033e0bb80cf229104ae1ce8902824f2ab46b240ab85360ad2035cd4d0492333a010c6550cb207c46828e231f3204cc14785111f36438c0d784570302090200fc4bd1a55004609b80ed0e4e008411880110a4a0bcc010801f019e097c93c80ab03ce01ac036810323da0a3a087c3df0279007e29282f300421c9c008845f127a007c087804b21e2452411c81030556148c196846b10860032087c52508360a6c02d82ef08c6166409e83f8804300440348127021d004639382f30a4a1c1447580690022008408781390092001c0958043183a0352095c72705e6149438280690222417c841401f8e4e0bcc0768525128601a4087801f189604a462a845f18a6143443f8143189e012400380d4803f1494076894300d20444092812b1a82129c00f41a58a1a3c6a0d1d3ff0343125c0384199813600ba0cbc4c705f206120cac627098250da0c8c257034d063e0ae8187870a14520a2cf970059020e0a28082830713ec1fa417f85c6013a0a6ca5f1b36053467741538b9a43241a0802081cf040c257403d807a05fc0a981ff01ce09e48f182fd177606f407f8a1708820484088862b1402018c5ec8d2b13a505fe48b80e7007a265c2d8802702f22832073c917007a039c0a981490b62)) (q (ReplayFast.packedGroup 6 0x3bac76c8e5b0a522be45034035803e0a9402280e100c219a4296800d006a011c17c84d5131d011e26a803e808b007c152801d008a046c09480470cd2105428a845910de4f3c6ee4047808a049408d801f054a02dc28a803509d60034223841516ce4f3c57e4045803e0a9400e8b89082a010c2bc84592176035c725401f803e024402380b7008a0184829803b09be003201ac3370069011e022812f003e018403c93a10156077c02380410056020c8bb81ac808f007c0488045011a0bec461808322ee254c4b184eb12a9011600f806100f2024400e8641004e01140238d451c26012c02a8d65057638b41978267086d015601384e712c5012e06a820f21a22a6c1978957048a384c6a280f5024e3594017826714fa2472023c027014205f409480d51422255c5dd809f0eb1011601390350656516c03a401f803a190400a81e90cb6007c01380ed0096011c022894712ae23dc04685b102f1012e01380a1136205f417c810103f2255c4f6830b0c7e038c1128d5d1ade228c1614047804e00540238947011a040417c80651b25011e1228027002a011c01380972296025400682f909c200fa023ce07013234e415d805f1c2901161938c7f0355007e00a804503d2196c2aa8669003a03dc026801f04f234140f780472516005c08b8891183a3e64211804b096a15fc1838459217a1e7c20a872b0d5e0a5c0358055019501ae08f811b18e9015605d8f2f0b19011e0f4865b003e07bc94583cc803f013407b8015008a07a432d801d003e011c4978116808f03dc5ae8669019e01dc34c84590841007e023804d01ee19a400a801d002e108c02a816f01be000432d806b086a0e748bc8153003e114403b406b912213740064055803a011c025928b009a03dc33480150c8203bc511894d088e125c5858c7f00ee1d4c1c9917911ce224460e8551011e2e8c065846316d62ecc08d8b450441012e0358174808f0054097802b0096013407b801d03d201543a0869922fa22449cb844708f2164421a90850a5500767c3818922de34740c68351019a044400e80890cd20054026804503d2196c051826d01a6012c023908501ee01fc00b40d3a2de34741a88f8722921a62051c12f02ba00ac3e8802d03e601da044c01d02220634066916f1a3a0d440c4812f1f0e018403c80d30056028c09680890651034e020826d129223da00ec111031a03348b78d1d06a206240978f870562034c11c809100c200ac025894904da0072088d16f1a3a0d440c4812f1f0e044415882390056034c048804b1efe4e8466240d39f0e45bc68e8351056208e41528015009614540694111831204440f4865b251631fa088c0610342196200fca9d279e007a069c091002a034c04b804d01ee4a2c00b828f012201fe03f84d72941034e00a941b01a61a52087c5731e060692086c09d244d03c6004802f1a4e2ba42fc846b038103a656286a481bb27140fc804d080600447d5804d031201340fc80f1013610da06dc5371205036686e819081a704bc01540879346021c4b5819714e5032614088d6818b2ef443740c3951e047c5a940c1813621ba059cbbd000e4c6a019c0331afe11ac785409782260042047ce53039a39aa039c00100c10046076801080db01b410c81a921d101b61f7834908f9004604b8189016619a4013806d00e61b140988011012608d43348525089612f40478c8d05661aa2059c32b0261025e0138189002a0184198407380b602f41d3406d9cc203b40c4806d0766167c2cb866b004e04c43628525191a02cc0398385012e36cc03040978b56165c129809280e704dc20d910d009501b61b4802680cf01846528fbf005d012603380e9199e050469d404781a60364024928b0136193c02680f7025e036c06680d9008e145463f838500fe056460688ee809303dc33480770892011e05e8072807b01b420290b6805b43c498c40078136001c0968f9705fa00b4003c2fd0012011c0178bbb03fe3dfc8f1866d007a0c7c00385250181011e04b82fd053607fc7bf91e302f601240f19367045608b4060831f02160a4c06e804700b503060138a23086d025e17e829b012e05ec8f19367045621ba04bc2fd00122eec0ff8f7f23c600bc00381e3007a0c7c475856b224500f600a830705360cbc01e810b29ce030c41e89fb12b2065404b40a783d2026a052c7bf145d028e003910d065101a65c4850d1861003e004800f00d2009c01580a3227244dc21f40a3841e03dc1fb83bd08624214052914d065209142d18bd1163e30e4051920915f902962e6843307520c7c25882fd22ea101c01281e3096501a6007812f086e0cc40688069227210fc842811080df03040628c7c801f026c4b6800f002a0182007c0a50012018407b802720060c9c06486c5001e10144d58625014e1b140688409046e10c403793630985032603080f701c2044a052c3710012038403080f7002a009c80182b10a72003c0cd409180c2002a045c39d01a2043c21f406781d2050c0ab8cc6808b07a432c402b804e01140458067051e0184082802f14f200ac00e827f0396137c469402b851e00ac0174067804e0c7c022806681170114168806780c20062022c027064a0a3c07b804500ce029401f807f802a07a402580931d220e44285916f15823a3a033c027008a019c00a804b0032013426386f70f92) (q (ReplayFast.packedGroup 6 0x63440e81e3016a23e40df8d10801b001406e80030002056c0ac86a5001a0044652847f0066010a006c00501ba000c0008159020e02dc26f892500190046001800102b2004400286a500263fec8b283b701ba4ffc01180931a3a3fec0018005000205740ac812f0d4a12ac2318f8700ae438c67c80f0802703744808159153a0dbc1b6913523bd0046002800127fe0374008800501ba000c000815b02ba05643528f87004604bca1680f10a92252402081b28023000c000815b1ad624040ae8159025e001435293d524023e1c2d085e90022114419a9389030215cc0788022802300047c38003021205740ac812f000a1a942078353033a008c01c80f080070624000c0050006001c00a86a500260004008801705c2035400540178002009c0028003002a1a940768190800300140098a0d0006005400084b500762c244ab803f142204d45044013802600140018015004e139ca734013800600040028015000e04bc015856900b6003c325840d0be22e3a007c0150d4a001c19984d90209000e002809b000a037406d8003002204bc00280dd0002048408183bd07b20f7c1f082030566043415788fb00d221644e08a61077203f408c805d1c6a37a41c181d5001e004c14380d11c7611a41e98b4d07ee01bc21e8e23005d004e097871919e628fc0b986bb00561b1c107940c801f0914007871919e628fc3d6400f850e098c71d802f006201bc81692ac8007001406e8001003a000c0138bb902fa1384121801b002610dc0c8861d015a022c007909113e5004e0768003803a001406e801302d2005c00d890304f6000c47c401780260074000916d0152117c075801d000a0374481828708fe0292009c0170002001406e801d0026006c48180ef027a007a00bc001000a037400e80130036240c23187a30952129c09781750056438c00b916d0041005e000800501ba240c0978175005619ac00f83291e9a0e3c14580768027000422f801d004a0914000800501ba016c00b83bd025e240c03487a307be045430c8a3f10b201642f580130032083c03e86c30d9615040878cf2804b000400280dd003a016c00b801921c6006c010c02111f20ca413d4021a182043c2b98f031c99006e22f8000802f11741ec890280270e5c2e2853b0a6a35f40954003867a03dc3da400180360014009800101ba00ec0268007013a03540834001800a0094001801700420002012c0a70d490086453939719f6001c9a093ce800300043529227114d004e00280250006006c00b800501ba283401d804d0cda001c085829b23be1a9498d8051160e0b3c06b80128007006c00b8005004200f401a802901ba00ec170810b06e6000c06b80b8805300a401ec0050042006c04e80e90076489c06d4035802e006c0b28029124a00ea014c005004b026c5864021800a030200dc017000a009c00d802110de03b435280151f5603ca010c027002e00740768437159e064200ec0050135006e00b8bb9004e0014292801b01362d0458784368037005c5dc8525004e001400d800b018a00a4003938101da02cc6269397075a214c02980511fbe04a42be80b08037005c00286a5002a2ef200bc011000a005c04d8080802f001400b809b0246002a00bc005002e0bf404d80dd114e04345864017825e00ac9db4005803a001400b8061055e115432c4005800a005c00e8061055e414a002c017003a0abc002806100e21962002c01d055e006c9168017003a0114097801b01de00d4040800500560bf40b7808100764b848a68f3d01f62c32002c16d25c2001479e80d68037018400bc02122a2005c022802122de03dc5608015003a024c01a803d0036011c311804f0b9a08640124047802a024c3348415054e0e1402d8f87152100f6334803d089608d201ec66908b20eea012c45707dd005e022802122de03dc5608d1d002a00740498669002e1734113802508fa0eac1d783bb22a200f47c390e8807b06a40f9402586a245aa00bc045004245bc07b8ac11a3a013400e8ac50cd200d400b859f0bde179c0738f87038a0a5405e85c7000a345c73f824904a2248200bc045004245bc07b8ac1003a2b143348691055e0aa411a865b031a14b4225844926b2033405e86eb002d00860228035004205bc00e82a301dd0086022804d01ee0074562803516ba008400285051575008601a8187008a03dc9458015003a024c0268ac5006a016c2e6802102d645f405f87b101dd00862e680f716ba4a2c5628669026200f42d0868f0bce00840128658807b173411f806d216e00f41118a90808b00d400840438826021a01ac01d055e00d402280150085011601a801d055e010c022801d01260aa401a82af0cd2196c20a8047009a03dc22c884308b6112422590e30b724d649918487031a1b2460e4047804e03b40c48fab064e0122022c01d055201143348415251611240894045803a0abc01a804380c2196201ac45f006a007424b8073159900d600e8499092e01c40778ac500e600d406c8026806b00ec01a810b01ad00d6159845f08c22b1407f82f30126010c01a8063279e02148cc89b5294e4582021c4c7098a03944c3814f00f500d64958563163a0fb200fc4cb0869007600e801f006a19b400a883501f206f422384a0806b007c158801d054a00d40488669082a010c2bc851508b2002c1b8853901ae) (ReplayFast.packedGroup 4 0x480050002000c00a80dd000e2b1400a8189013645bc68e809301ee43045608f870af6066487d8a311995001e00280030002001c0c4809b22de347407b815d00162b048608f870af64544061400780060014057400380064024000400380023e1c000916f001a001c00286a50032000c007816302c20ca40fd801122e2454404e81070472078c8d5802d018623f45334011800600040078163001a001c19480050d4a00640fd801302c2037400894e680270014006800701ba240400186a5000235ac2098fb727aa17c43eb8549018e016c432401192ee137c271914b010d003e002800d000e0374001800f11f250b42a184e329cd003e0008d1d001a001c00286a5003203745748ef71476443c01c8425084645c479a81e50885001e001812f000a1a94000800727ca00ac7c38445185a00ba006c003000a00040ad800d0cda001c14d800f22e23e1c653877b013a4e84033400f800200140068007263a1a94001815b0e3205740ac812f001e2834409803b08ce2c2401c93ff1a3a0d747a38e2f005e03c469380c90bf200dc763400f800600340858005000e00040ad815d02b204bc35293ff1a3a008c7a380f10072003c2f58f9e801b0004008916f00190046001800102b605740ac812f000a1a948b881a31f0e027400c8d1d22a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32149 : (runProg 6 (evenMask 217) (s32149,get4 s32149 0) p32149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h90 h91 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s32149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4372 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1059 117),(R (R Z5629 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u47 Z1995 47),Z6594,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2884 u64 64),Z7430,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z258,(R (R Z4985 u32 32) u96 96),Z258,Z258⟩,⟨Z1195,(R Z5733 u112 112),Z1195,Z1195⟩,⟨(R (R Z2241 u111 111) u123 123),Z6800,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3204,Z7621,Z3204,Z3204⟩⟩,⟨⟨(R u14 Z602 14),Z5227,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1535,Z6038,Z1535,Z1535⟩,⟨(R u47 Z2426 47),Z6978,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3531,(R Z7807 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z773 14),(R Z5494 u91 91),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1831 4),Z6334,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z7279,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4465 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1105,(R (R Z5645 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2033,Z6654,Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z7453,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z316,(R Z5022 u112 112),Z316,Z316⟩,⟨(R u90 Z1315 90),(R Z5817 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u47 Z2308 47),Z6842,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7666 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u14 Z661 14),Z5259,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1594,Z6170,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3582⟩,⟨⟨(R Z885 u26 26),(R Z5528 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R Z6398 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7316,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4608 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R Z5673 u112 112),Z1127,Z1127⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨Z3052,Z7477,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z346 4),(R Z5066 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1363,(R Z5846 u112 112),Z1363,Z1363⟩,⟨(R u14 Z2358 14),(R Z6880 u64 64),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨(R u47 Z714 47),(R Z5296 u112 112),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z1734 u42 42),(R Z6230 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z7198,Z2634,Z2634⟩,Z3641⟩,⟨⟨Z966,(R Z5571 u112 112),Z966,Z966⟩,⟨Z1937,Z6458,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z7360,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4924 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,Z5699,Z1164,Z1164⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6773,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7540,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z493,(R (R Z5125 u32 32) u96 96),Z493,Z493⟩,⟨Z1476,Z5970,Z1476,Z1476⟩,⟨(R u47 Z2408 47),Z6930,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3430,Z7755,Z3430,Z3430⟩⟩,⟨⟨Z737,(R (R (R Z5441 u32 32) u91 91) u96 96),Z737,Z737⟩,⟨Z1789,Z6278,Z1789,Z1789⟩,⟨Z2677,Z7243,Z2677,Z2677⟩,Z3730⟩,⟨⟨(R u68 Z1002 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z6518,Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z7402,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4428 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z6606,Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z7435,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z4989 u32 32) u96 96),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R Z1208 u32 32),(R Z5739 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2263 u42 42),Z6812,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3209 u122 122),Z7633,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z640,(R (R Z5236 u32 32) u96 96),Z640,Z640⟩,⟨Z1564,Z6054,Z1564,Z1564⟩,⟨(R u47 Z2458 47),Z6995,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3540,(R Z7822 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R (R Z5510 u32 32) u96 96),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z6348 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z7289 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨Z1113,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1113,Z1113⟩,⟨Z2052,(R Z6672 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z7457,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z327,(R Z5032 u120 120),Z327,Z327⟩,⟨(R u90 (R u74 Z1320 74) 90),Z5823,(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨Z2330,(R Z6847 u64 64),Z2330,Z2330⟩,⟨Z3319,Z7676,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z668 14),Z5265,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6186,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2576,Z7179,Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u90 Z895 90),(R Z5538 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1900 117),Z6414,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),Z7333,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4636 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,Z5682,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6748,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3075 u64 64),Z7484,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z5103,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5854,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u14 Z2368 14),Z6904,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3380,(R Z7726 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u47 Z718 47),(R Z5423 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u106 Z1743 106),Z6242,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z7206,Z2649,Z2649⟩,Z3647⟩,⟨⟨Z970,(R (R Z5589 u32 32) u96 96),Z970,Z970⟩,⟨Z1948,Z6474,Z1948,Z1948⟩,⟨(R u117 Z2787 117),Z7371,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4935,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1174,(R Z5718 u112 112),Z1174,Z1174⟩,⟨(R u47 Z2194 47),(R Z6778 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7568,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z517,Z5136,Z517,Z517⟩,⟨Z1495,Z5986,Z1495,Z1495⟩,⟨(R u47 Z2412 47),Z6936,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3472,(R Z7762 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z745,(R Z5452 u91 91),Z745,Z745⟩,⟨Z1805,Z6294,Z1805,Z1805⟩,⟨Z2694,Z7249,Z2694,Z2694⟩,Z3737⟩,⟨⟨(R u68 Z1010 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z6534,Z1970,Z1970⟩,⟨(R u117 Z2844 117),(R Z7410 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4440 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1077,Z1077⟩,⟨(R Z2024 u111 111),(R Z6626 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2926 57),Z7442,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z291,(R Z4998 u120 120),Z291,Z291⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5796 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2267,Z6821,Z2267,Z2267⟩,⟨(R (R Z3258 u111 111) u123 123),Z7647,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z5241 u32 32) u96 96),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨Z1568,Z6074,Z1568,Z1568⟩,⟨Z2465,(R Z7008 u64 64),Z2465,Z2465⟩,⟨Z3547,(R Z7836 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5515 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z6362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z7296,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4528 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,Z5654,Z1117,Z1117⟩,⟨Z2057,(R Z6688 u64 64),Z2057,Z2057⟩,⟨(R u57 Z3002 57),Z7462,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z332,(R (R Z5038 u112 112) u120 120),Z332,Z332⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5834 u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2346,(R Z6862 u64 64),Z2346,Z2346⟩,⟨Z3337,(R Z7681 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z706,(R Z5281 u120 120),Z706,Z706⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨Z2598,(R Z7187 u64 64),Z2598,Z2598⟩,Z3596⟩,⟨⟨(R Z913 u66 66),Z5558,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u117 Z1909 117),Z6428,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z7342 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4663 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5687 u112 112),Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3097,Z7495,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5116 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R u106 Z2391 106),Z6913,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,Z7737,Z3386,Z3386⟩⟩,⟨⟨Z722,(R (R (R Z5432 u32 32) u91 91) u96 96),Z722,Z722⟩,⟨Z1750,Z6256,Z1750,Z1750⟩,⟨(R Z2663 u123 123),Z7223,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3677⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1952,(R Z6490 u64 64),Z1952,Z1952⟩,⟨Z2806,Z7384,Z2806,Z2806⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4960 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,Z5723,Z1178,Z1178⟩,⟨Z2217,Z6784,Z2217,Z2217⟩,⟨(R Z3179 u64 64),Z7584,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z5174 u112 112) u120 120),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1499,Z6002,Z1499,Z1499⟩,⟨(R u47 Z2416 47),Z6944,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3495,Z7782,Z3495,Z3495⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5474 u91 91) u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1815,Z6310,Z1815,Z1815⟩,⟨Z2706,Z7253,Z2706,Z2706⟩,Z3750⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z6554,Z1974,Z1974⟩,⟨(R u117 Z2848 117),Z7414,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R (R Z5641 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z2028 u111 111),Z6638,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2939 121),Z7448,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z306,(R Z5005 u112 112),Z306,Z306⟩,⟨(R u57 Z1248 57),(R Z5801 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2282 106),Z6833,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7659 u64 64),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5245 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1572,Z6086,Z1572,Z1572⟩,⟨(R Z2480 u64 64),Z7025,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,(R Z7845 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5519 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),Z6382,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z7302,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4592,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z5658,Z1123,Z1123⟩,⟨(R Z2079 u120 120),(R Z6700 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3012 57),Z7470,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z339 4),Z5044,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,(R Z5841 u112 112),Z1346,Z1346⟩,⟨Z2351,(R Z6873 u64 64),Z2351,Z2351⟩,⟨Z3352,(R Z7696 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z710,Z5291,Z710,Z710⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u122 122),Z7192,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3632⟩,⟨⟨Z940,Z5565,Z940,Z940⟩,⟨(R u117 Z1917 117),Z6442,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z7353,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3861⟩⟩,⟨⟨⟨Z175,Z4704,Z175,Z175⟩,⟨Z1158,(R Z5692 u112 112),Z1158,Z1158⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6767,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R (R Z3101 u122 122) u123 123),Z7525,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5121 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1471,Z5867,Z1471,Z1471⟩,⟨(R u47 Z2404 47),Z6920,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3424,Z7744,Z3424,Z3424⟩⟩,⟨⟨Z732,(R (R (R Z5437 u32 32) u91 91) u96 96),Z732,Z732⟩,⟨Z1773,Z6269,Z1773,Z1773⟩,⟨Z2668,Z7234,Z2668,Z2668⟩,Z3696⟩,⟨⟨(R u4 Z987 4),(R (R Z5599 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨(R u53 Z2810 53),(R Z7391 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3930⟩⟩,⟨⟨⟨(R u14 Z243 14),(R (R Z4980 u32 32) u96 96),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1182,Z5729,Z1182,Z1182⟩,⟨(R (R Z2236 u111 111) u123 123),Z6789,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3183,Z7599,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z563 4),(R Z5214 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1510 14),Z6016,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u47 Z2420 47),Z6967,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3501,(R Z7790 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R Z5488 u91 91) u112 112),Z758,Z758⟩,⟨(R u4 Z1822 4),Z6318,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,Z7263,Z2716,Z2716⟩,Z3757⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,Z6570,Z1981,Z1981⟩,⟨Z2878,Z7424,Z2878,Z2878⟩,(R Z4228 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4396 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1062 117),(R (R Z5630 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,(R Z6598 u64 64),Z2004,Z2004⟩,⟨(R Z2885 u64 64),Z7432,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z264,(R (R Z4986 u32 32) u96 96),Z264,Z264⟩,⟨Z1198,(R (R Z5734 u112 112) u120 120),Z1198,Z1198⟩,⟨Z2242,Z6802,Z2242,Z2242⟩,⟨(R Z3205 u122 122),(R Z7622 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u14 Z603 14),(R Z5228 u112 112),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u90 Z1544 90),Z6042,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u47 Z2427 47),(R Z6981 u64 64),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3536,(R Z7814 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R Z783 u32 32),(R Z5500 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1833 4),Z6336,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z7281,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4467 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1107,(R (R Z5646 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2038,Z6658,Z2038,Z2038⟩,⟨(R u121 Z2944 121),Z7454,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z321,Z5028,Z321,Z321⟩,⟨(R u90 Z1316 90),(R (R Z5819 u112 112) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u47 Z2310 47),Z6843,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7672 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z662 14),Z5260,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1595,Z6174,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7173,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3583⟩,⟨⟨Z887,Z5533,Z887,Z887⟩,⟨(R u53 Z1874 53),Z6402,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7319 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4612,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,(R Z5676 u120 120),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6722,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3072,(R Z7478 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1367,(R (R Z5848 u112 112) u120 120),Z1367,Z1367⟩,⟨Z2362,(R Z6883 u64 64),Z2362,Z2362⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨(R u47 Z715 47),(R Z5297 u112 112),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1735,Z6234,Z1735,Z1735⟩,⟨Z2635,Z7200,Z2635,Z2635⟩,Z3642⟩,⟨⟨(R Z967 u91 91),Z5574,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1939,Z6462,Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z7361 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4930 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,Z5705,Z1165,Z1165⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6774,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7541,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z512,(R (R Z5126 u32 32) u96 96),Z512,Z512⟩,⟨Z1479,Z5974,Z1479,Z1479⟩,⟨(R u47 Z2409 47),(R Z6931 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩,⟨⟨Z739,(R (R (R Z5442 u32 32) u91 91) u96 96),Z739,Z739⟩,⟨Z1796,Z6280,Z1796,Z1796⟩,⟨Z2679,Z7244,Z2679,Z2679⟩,Z3732⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z6520,Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z7403,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4436 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z6610,Z2013,Z2013⟩,⟨(R u57 Z2918 57),Z7438,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4990 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1209,(R Z5789 u112 112),Z1209,Z1209⟩,⟨(R Z2264 u42 42),Z6816,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3211,(R Z7642 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z641,(R (R Z5238 u32 32) u96 96),Z641,Z641⟩,⟨Z1565,Z6058,Z1565,Z1565⟩,⟨(R u47 Z2459 47),Z6999,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3543,(R Z7826 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5512 u32 32) u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u4 Z1838 4),Z6350,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z7292 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4488 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R (R Z5650 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2053,Z6674,Z2053,Z2053⟩,⟨(R u57 Z2951 57),Z7459,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z328,Z5035,Z328,Z328⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5824 u120 120),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2342 u111 111),Z6850,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3325,(R Z7677 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z672 14),Z5267,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6190,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2581,Z7182,Z2581,Z2581⟩,Z3591⟩,⟨⟨(R u90 Z899 90),Z5541,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1903 117),Z6418,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z7334,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4651 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5683 u120 120),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6749,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3077 u64 64),(R Z7485 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z5107,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5855,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u106 Z2379 106),Z6905,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3382,(R Z7729 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z719,(R (R Z5424 u91 91) u112 112),Z719,Z719⟩,⟨Z1744,Z6246,Z1744,Z1744⟩,⟨Z2658,Z7217,Z2658,Z2658⟩,Z3651⟩,⟨⟨(R u4 Z973 4),(R (R Z5590 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1949,Z6478,Z1949,Z1949⟩,⟨(R u117 Z2788 117),Z7373,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1175,Z5719,Z1175,Z1175⟩,⟨(R u47 Z2196 47),Z6781,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7572,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z518,(R Z5141 u112 112),Z518,Z518⟩,⟨Z1496,Z5990,Z1496,Z1496⟩,⟨(R u47 Z2413 47),Z6937,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3488,Z7764,Z3488,Z3488⟩⟩,⟨⟨Z748,(R Z5455 u91 91),Z748,Z748⟩,⟨Z1808,Z6298,Z1808,Z1808⟩,⟨Z2696,Z7250,Z2696,Z2696⟩,Z3738⟩,⟨⟨(R u68 Z1012 68),(R (R Z5617 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6538,Z1971,Z1971⟩,⟨(R u117 Z2845 117),Z7411,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,(R (R Z5638 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z2025 u111 111),(R Z6628 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2927 57),(R Z7443 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z302,Z5000,Z302,Z302⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5797 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2268 u42 42),Z6823,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3259 u123 123),Z7648,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R Z648 u73 73) u78 78),(R (R Z5242 u32 32) u96 96),(R (R Z648 u73 73) u78 78),(R (R Z648 u73 73) u78 78)⟩,⟨Z1569,Z6078,Z1569,Z1569⟩,⟨Z2467,Z7018,Z2467,Z2467⟩,⟨Z3548,Z7838,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5516 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z6370,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z7297,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,Z5655,Z1118,Z1118⟩,⟨Z2060,Z6694,Z2060,Z2060⟩,⟨(R u57 Z3003 57),Z7464,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z333,(R Z5040 u112 112),Z333,Z333⟩,⟨(R u90 (R u74 Z1331 74) 90),Z5835,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R Z2347 u111 111),Z6865,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3339,(R Z7684 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z707,(R Z5285 u112 112),Z707,Z707⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7189,Z2602,Z2602⟩,Z3610⟩,⟨⟨Z917,(R Z5559 u112 112),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6430,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),Z7347,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4672 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R Z5688 u112 112),Z1153,Z1153⟩,⟨(R u106 Z2163 106),Z6759,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3098,Z7506,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5118 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,Z5861,Z1450,Z1450⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6916 u64 64),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3388,Z7739,Z3388,Z3388⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u106 Z1755 106),Z6258,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2665 u123 123),(R Z7226 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3689⟩,⟨⟨(R u4 Z982 4),(R (R Z5595 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z6492 u64 64),Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z7386,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3883⟩⟩,⟨⟨⟨Z225,(R (R Z4966 u32 32) u96 96),Z225,Z225⟩,⟨Z1179,Z5724,Z1179,Z1179⟩,⟨Z2219,Z6785,Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R Z7587 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5176 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z6006,Z1500,Z1500⟩,⟨(R u47 Z2417 47),(R Z6945 u64 64),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3496,Z7783,Z3496,Z3496⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z5481 u91 91) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1816,Z6312,Z1816,Z1816⟩,⟨(R Z2713 u120 120),Z7255,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3753⟩,⟨⟨Z1023,(R (R Z5622 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1975,Z6556,Z1975,Z1975⟩,⟨(R Z2857 u120 120),Z7417,(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z5642 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z2029 u111 111),Z6646,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2940 121),Z7449,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z310,(R Z5008 u120 120),Z310,Z310⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5802,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6835,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3291,Z7661,Z3291,Z3291⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z5246 u32 32) u96 96),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1573,Z6094,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,(R Z7848 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5520 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),Z6386,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z7303,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4596 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1124,Z5660,Z1124,Z1124⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6710 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),(R Z7473 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z340 4),Z5045,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1347,(R Z5842 u112 112),Z1347,Z1347⟩,⟨(R u14 Z2352 14),Z6874,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3353,Z7699,Z3353,Z3353⟩⟩,⟨⟨Z711,(R Z5292 u112 112),Z711,Z711⟩,⟨(R u65 Z1703 65),Z6218,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u122 122),Z7193,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3633⟩,⟨⟨Z941,(R Z5566 u112 112),Z941,Z941⟩,⟨Z1919,(R Z6446 u64 64),Z1919,Z1919⟩,⟨(R u53 Z2760 53),Z7356,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4727,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z5693,Z1160,Z1160⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6768,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7527,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5122 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1472,Z5954,Z1472,Z1472⟩,⟨(R u47 Z2405 47),Z6922,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3425,(R Z7747 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z733,(R (R (R Z5438 u32 32) u91 91) u96 96),Z733,Z733⟩,⟨Z1782,Z6270,Z1782,Z1782⟩,⟨Z2671,(R Z7237 u64 64),Z2671,Z2671⟩,Z3725⟩,⟨⟨(R u4 Z989 4),(R (R Z5600 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,Z6510,Z1962,Z1962⟩,⟨(R u53 Z2817 53),Z7393,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3950⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z4982 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1183,Z5730,Z1183,Z1183⟩,⟨(R (R Z2238 u111 111) u123 123),Z6791,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3198,Z7601,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5215 u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u14 Z1520 14),Z6022,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u47 Z2421 47),(R Z6970 u64 64),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3503,(R Z7793 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z759 14),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u4 Z1825 4),Z6322,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u120 120),(R Z7264 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3762⟩,⟨⟨(R u117 Z1053 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z1982 47),Z6578,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2880 u64 64),Z7425,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4411,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1064 117),(R (R Z5631 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2007,(R Z6600 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z7433 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z270,(R (R (R Z4987 u32 32) u96 96) u120 120),Z270,Z270⟩,⟨(R Z1203 u32 32),(R Z5736 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2248,(R Z6805 u64 64),Z2248,Z2248⟩,⟨(R Z3206 u122 122),(R Z7629 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u14 Z609 14),Z5234,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6046,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2455 47),(R Z6991 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3538,(R Z7817 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z5505 u91 91) u120 120),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u4 Z1834 4),Z6342,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z7282 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4468 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1108,Z1108⟩,⟨Z2044,Z6666,Z2044,Z2044⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7455,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z322,(R Z5029 u112 112),Z322,Z322⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5821 u112 112),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2320,Z6844,Z2320,Z2320⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7673,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z666 14),(R Z5261 u112 112),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1599,Z6178,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7176,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3585⟩,⟨⟨(R Z888 u26 26),Z5534,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 Z1879 53),Z6406,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z7323,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4620,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R Z5680 u112 112),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3073 u64 64),Z7479,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5095 u91 91) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,(R (R Z5849 u112 112) u120 120),Z1394,Z1394⟩,⟨(R u14 Z2363 14),Z6901,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3373,Z7721,Z3373,Z3373⟩⟩,⟨⟨Z716,Z5305,Z716,Z716⟩,⟨(R Z1736 u42 42),Z6236,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,(R Z7201 u64 64),Z2639,Z2639⟩,Z3644⟩,⟨⟨(R Z968 u91 91),(R Z5583 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1942,Z6466,Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z7364,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4932,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,Z5707,Z1169,Z1169⟩,⟨(R (R u106 Z2183 106) u122 122),Z6775,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7553,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z514,(R Z5131 u112 112),Z514,Z514⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨(R u47 Z2410 47),Z6933,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3469,(R Z7758 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z742,(R Z5443 u91 91),Z742,Z742⟩,⟨Z1802,Z6286,Z1802,Z1802⟩,⟨Z2681,(R Z7247 u64 64),Z2681,Z2681⟩,Z3733⟩,⟨⟨(R u68 Z1006 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z6526,Z1968,Z1968⟩,⟨(R u53 Z2822 53),Z7405,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4437 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1070,Z1070⟩,⟨Z2016,Z6614,Z2016,Z2016⟩,⟨(R u57 Z2920 57),Z7439,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z4991,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1211,(R Z5792 u120 120),Z1211,Z1211⟩,⟨(R Z2265 u42 42),Z6819,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3233 u64 64),Z7643,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z645,(R (R Z5239 u32 32) u96 96),Z645,Z645⟩,⟨Z1566,Z6062,Z1566,Z1566⟩,⟨(R u47 Z2461 47),(R Z7000 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3545,(R Z7832 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R Z5513 u32 32) u96 96),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),Z6354,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z7293,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4520,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R (R Z5651 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2055,Z6682,Z2055,Z2055⟩,⟨(R u57 Z3000 57),(R Z7460 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z329,(R Z5036 u112 112),Z329,Z329⟩,⟨(R u90 Z1325 90),Z5825,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2344 u111 111),Z6852,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3327,Z7678,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z676 14),Z5277,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1603 u96 96),Z6194,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2582,Z7184,Z2582,Z2582⟩,Z3594⟩,⟨⟨(R u90 Z901 90),Z5551,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1905 117),Z6422,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),Z7337,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4656 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1138,Z5684,Z1138,Z1138⟩,⟨(R u121 Z2121 121),Z6754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3095,(R Z7488 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z365 68),(R Z5108 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1435 90),Z5856,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u106 Z2380 106),Z6907,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3384,(R Z7732 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u47 Z720 47),(R Z5430 u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u106 Z1746 106),Z6250,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2660 u123 123),Z7218,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3672⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1950,Z6480,Z1950,Z1950⟩,⟨(R u117 Z2789 117),Z7379,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4954 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,Z5720,Z1176,Z1176⟩,⟨Z2198,Z6782,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7574,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z5158 u112 112),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1497,Z5994,Z1497,Z1497⟩,⟨(R u47 Z2414 47),Z6940,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3489,(R Z7765 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z752,(R Z5456 u91 91),Z752,Z752⟩,⟨Z1813,Z6302,Z1813,Z1813⟩,⟨Z2700,Z7251,Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,Z6546,Z1972,Z1972⟩,⟨(R u117 Z2846 117),Z7412,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1088,Z1088⟩,⟨Z2026,Z6630,Z2026,Z2026⟩,⟨(R u57 Z2928 57),Z7444,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z303,Z5003,Z303,Z303⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5798 u112 112) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2270 106),Z6825,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7651 u64 64),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R (R Z5243 u32 32) u96 96) u120 120),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨Z1570,Z6080,Z1570,Z1570⟩,⟨Z2469,(R Z7021 u64 64),Z2469,Z2469⟩,⟨Z3550,(R Z7839 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z6374,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z7298,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4543,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R Z5656 u112 112),Z1119,Z1119⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6697 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7467 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z334,(R Z5041 u112 112),Z334,Z334⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5838 u112 112),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,⟨Z3341,(R Z7687 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z708,(R Z5288 u120 120),Z708,Z708⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u122 122),Z7190,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3613⟩,⟨⟨Z935,(R Z5562 u120 120),Z935,Z935⟩,⟨(R u117 Z1913 117),Z6434,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z7349,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4676,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R (R Z5689 u112 112) u120 120),Z1155,Z1155⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6760,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7511 u64 64),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5119 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1469,(R Z5865 u120 120),Z1469,Z1469⟩,⟨(R u47 Z2402 47),Z6917,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3390,(R Z7740 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u47 Z724 47),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1761 u66 66),Z6262,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2666,Z7228,Z2666,Z2666⟩,Z3690⟩,⟨⟨(R u4 Z984 4),(R (R Z5596 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,Z6494,Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R Z7387 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3884⟩⟩,⟨⟨⟨Z228,(R Z4972 u112 112),Z228,Z228⟩,⟨Z1180,(R Z5725 u112 112),Z1180,Z1180⟩,⟨Z2224,Z6787,Z2224,Z2224⟩,⟨(R Z3181 u64 64),Z7588,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5177 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1508 14),Z6010,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u47 Z2418 47),Z6965,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3498,Z7785,Z3498,Z3498⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z5484 u91 91) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1817,Z6314,Z1817,Z1817⟩,⟨(R Z2714 u120 120),(R Z7256 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3754⟩,⟨⟨(R u53 Z1027 53),(R (R Z5623 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,Z6562,Z1976,Z1976⟩,⟨Z2865,(R Z7422 u64 64),Z2865,Z2865⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4459 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1101,Z1101⟩,⟨Z2030,(R Z6650 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z7451,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z311,Z5011,Z311,Z311⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5804,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2295,(R Z6838 u64 64),Z2295,Z2295⟩,⟨(R (R Z3311 u112 112) u120 120),Z7662,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z656 14),Z5247,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1578 u32 32),(R Z6098 u64 64),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R Z7851 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z859,Z5521,Z859,Z859⟩,⟨(R u68 Z1863 68),Z6388,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),Z7305,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4600,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,Z5661,Z1125,Z1125⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6712 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3014 57),Z7474,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z341 4),Z5048,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,(R (R Z5843 u112 112) u120 120),Z1349,Z1349⟩,⟨Z2356,(R Z6877 u64 64),Z2356,Z2356⟩,⟨Z3355,Z7701,Z3355,Z3355⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z5294 u112 112) u120 120),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1706,Z6220,Z1706,Z1706⟩,⟨Z2613,Z7196,Z2613,Z2613⟩,Z3635⟩,⟨⟨Z956,(R (R Z5568 u112 112) u120 120),Z956,Z956⟩,⟨Z1924,Z6450,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7357,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4908 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,Z5695,Z1161,Z1161⟩,⟨(R u106 Z2173 106),Z6769,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3103 u123 123),(R Z7530 u64 64),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1473,Z5962,Z1473,Z1473⟩,⟨(R u47 Z2406 47),Z6923,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3427,(R Z7753 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z734,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z734,Z734⟩,⟨Z1787,Z6272,Z1787,Z1787⟩,⟨Z2674,Z7238,Z2674,Z2674⟩,Z3727⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,Z6512,Z1963,Z1963⟩,⟨(R u53 Z2818 53),(R Z7394 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3954⟩⟩,⟨⟨⟨Z251,(R (R Z4983 u32 32) u96 96),Z251,Z251⟩,⟨Z1185,Z5731,Z1185,Z1185⟩,⟨(R Z2239 u123 123),(R Z6792 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3199,(R Z7604 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z566 4),(R Z5221 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1531 90),(R Z6028 u64 64),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2423 47),Z6973,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3505,(R Z7796 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z5492 u91 91) u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u4 Z1827 4),Z6326,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2718 u120 120),Z7272,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3763⟩,⟨⟨(R u117 Z1056 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z6580,Z1984,Z1984⟩,⟨(R Z2881 u64 64),Z7428,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4424 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2009,Z6602,Z2009,Z2009⟩,⟨(R u57 Z2916 57),Z7434,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4988 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1207 u32 32),(R Z5737 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2250,Z6809,Z2250,Z2250⟩,⟨(R Z3207 u122 122),(R Z7632 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z639,(R (R Z5235 u32 32) u96 96),Z639,Z639⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R u47 Z2456 47),Z6992,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3539,Z7819,Z3539,Z3539⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5509 u32 32) u96 96),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u4 Z1836 4),(R Z6346 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z7286 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4472,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1110,Z1110⟩,⟨Z2047,(R Z6670 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z7456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z323,Z5030,Z323,Z323⟩,⟨(R u90 Z1319 90),(R Z5822 u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2328,Z6846,Z2328,Z2328⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7674,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z667 14),Z5263,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6182,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2560,Z7178,Z2560,Z2560⟩,Z3586⟩,⟨⟨(R Z890 u26 26),(R Z5535 u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u53 Z1885 53),Z6410,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z7328,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4632,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,Z5681,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3074 u64 64),(R Z7482 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5102 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1404,(R Z5852 u112 112),Z1404,Z1404⟩,⟨(R u14 Z2364 14),Z6902,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3375,(R Z7722 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z717,(R (R (R Z5418 u32 32) u91 91) u96 96),Z717,Z717⟩,⟨(R Z1738 u42 42),Z6238,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2645,Z7205,Z2645,Z2645⟩,Z3645⟩,⟨⟨(R Z969 u91 91),(R (R Z5587 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1945,Z6470,Z1945,Z1945⟩,⟨(R u117 Z2786 117),Z7366,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4934,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,Z5717,Z1172,Z1172⟩,⟨Z2189,Z6777,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7563 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z515,(R Z5134 u120 120),Z515,Z515⟩,⟨Z1487,Z5982,Z1487,Z1487⟩,⟨(R u47 Z2411 47),Z6934,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3471,Z7759,Z3471,Z3471⟩⟩,⟨⟨Z743,(R (R Z5447 u91 91) u112 112),Z743,Z743⟩,⟨Z1803,(R Z6292 u64 64),Z1803,Z1803⟩,⟨Z2690,Z7248,Z2690,Z2690⟩,Z3735⟩,⟨⟨(R u68 Z1008 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z6530 u64 64),Z1969,Z1969⟩,⟨(R u117 Z2843 117),Z7407,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4439 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1076,Z1076⟩,⟨Z2022,Z6622,Z2022,Z2022⟩,⟨(R u57 Z2922 57),Z7440,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R Z4995 u112 112),Z281,Z281⟩,⟨(R (R Z1230 u96 96) u120 120),Z5795,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2266 u42 42),Z6820,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3246,Z7646,Z3246,Z3246⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1567,Z6070,Z1567,Z1567⟩,⟨(R u47 Z2463 47),Z7005,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3546,Z7833,Z3546,Z3546⟩⟩,⟨⟨Z811,(R (R (R Z5514 u32 32) u96 96) u112 112),Z811,Z811⟩,⟨(R u68 Z1851 68),Z6358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z7295,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4524,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,(R (R Z5652 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2056,(R Z6686 u64 64),Z2056,Z2056⟩,⟨(R u57 Z3001 57),Z7461,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z330,(R Z5037 u112 112),Z330,Z330⟩,⟨(R u90 (R u74 Z1326 74) 90),(R Z5833 u120 120),(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨(R Z2345 u111 111),Z6857,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3331,Z7680,Z3331,Z3331⟩⟩,⟨⟨Z705,(R Z5278 u112 112),Z705,Z705⟩,⟨(R (R Z1604 u91 91) u96 96),Z6196,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,Z7186,Z2585,Z2585⟩,Z3595⟩,⟨⟨(R u90 Z908 90),(R Z5552 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1907 117),Z6426,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z7339,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4660 u112 112) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,Z5685,Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z6755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3096,Z7490,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5115 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z5859 u120 120),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z2382,Z6908,Z2382,Z2382⟩,⟨Z3385,Z7733,Z3385,Z3385⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u106 Z1749 106),Z6254,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2661 u123 123),Z7220,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3675⟩,⟨⟨(R u4 Z978 4),(R (R Z5593 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1951,Z6486,Z1951,Z1951⟩,⟨(R Z2805 u120 120),Z7383,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4959 u91 91) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,(R Z5721 u120 120),Z1177,Z1177⟩,⟨(R u47 Z2207 47),Z6783,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3158,(R Z7577 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z5165 u112 112),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1498,Z5998,Z1498,Z1498⟩,⟨(R u47 Z2415 47),Z6942,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z5457 u91 91) u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1814,Z6306,Z1814,Z1814⟩,⟨Z2701,Z7252,Z2701,Z2701⟩,Z3741⟩,⟨⟨(R u68 Z1015 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6550,Z1973,Z1973⟩,⟨(R u117 Z2847 117),Z7413,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4452 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,(R (R Z5640 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2027 u111 111),Z6634,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2929 57),Z7447,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z304,Z5004,Z304,Z304⟩,⟨Z1235,(R Z5800 u112 112),Z1235,Z1235⟩,⟨(R u106 Z2271 106),(R Z6828 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3261 u111 111),Z7656,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z651 u73 73),(R (R Z5244 u32 32) u96 96),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1571,Z6082,Z1571,Z1571⟩,⟨Z2472,Z7023,Z2472,Z2472⟩,⟨Z3574,(R Z7842 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5518 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z6378,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z7301,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4552,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,Z5657,Z1120,Z1120⟩,⟨(R Z2078 u112 112),(R Z6698 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),Z7468,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z335 4),Z5042,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1344,(R (R Z5839 u112 112) u120 120),Z1344,Z1344⟩,⟨Z2350,Z6872,Z2350,Z2350⟩,⟨Z3351,Z7691,Z3351,Z3351⟩⟩,⟨⟨(R u47 Z709 47),Z5289,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),Z7191,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3620⟩,⟨⟨Z938,Z5564,Z938,Z938⟩,⟨(R u117 Z1914 117),Z6436,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z7352 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3860⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4699,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1157,(R Z5691 u112 112),Z1157,Z1157⟩,⟨(R u106 Z2167 106),Z6764,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3100 u122 122) u123 123),Z7522,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1470,Z5866,Z1470,Z1470⟩,⟨(R u47 Z2403 47),Z6919,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3422,Z7742,Z3422,Z3422⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1765,Z6266,Z1765,Z1765⟩,⟨Z2667,Z7229,Z2667,Z2667⟩,Z3691⟩,⟨⟨(R u4 Z986 4),(R (R Z5597 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,Z6498,Z1959,Z1959⟩,⟨(R u53 Z2809 53),Z7388,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u14 Z242 14),(R (R Z4979 u32 32) u96 96),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1181,(R Z5728 u120 120),Z1181,Z1181⟩,⟨Z2230,Z6788,Z2230,Z2230⟩,⟨(R Z3182 u64 64),Z7591,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,Z6014,Z1509,Z1509⟩,⟨(R u47 Z2419 47),Z6966,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3500,(R Z7786 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z757 u111 111),(R Z5487 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1818,Z6316,Z1818,Z1818⟩,⟨(R Z2715 u120 120),Z7261,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3756⟩,⟨⟨(R u53 Z1032 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z6568 u64 64),Z1977,Z1977⟩,⟨Z2869,Z7423,Z2869,Z2869⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4464 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R (R Z5644 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2032,(R Z6652 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z7452 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z315,Z5021,Z315,Z315⟩,⟨(R u121 Z1279 121),(R Z5807 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2299 47),Z6839,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7663,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u14 Z660 14),(R Z5251 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1593,(R Z6100 u64 64),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7033 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3581⟩,⟨⟨Z864,(R Z5525 u112 112),Z864,Z864⟩,⟨(R u68 Z1864 68),Z6394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z7306 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4604,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z5662,Z1126,Z1126⟩,⟨(R (R Z2082 u112 112) u120 120),Z6716,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3015 57),Z7475,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5060 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1358,(R Z5845 u112 112),Z1358,Z1358⟩,⟨(R u14 Z2357 14),Z6879,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3357,(R Z7704 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z713,(R Z5295 u112 112),Z713,Z713⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨Z2623,Z7197,Z2623,Z2623⟩,Z3639⟩,⟨⟨(R Z964 u91 91),(R Z5570 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1935,Z6454,Z1935,Z1935⟩,⟨(R u53 Z2762 53),Z7358,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4922 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,Z5696,Z1163,Z1163⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6770,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7533,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5124 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1474,Z5966,Z1474,Z1474⟩,⟨(R u47 Z2407 47),Z6928,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3428,Z7754,Z3428,Z3428⟩⟩,⟨⟨Z736,(R (R (R Z5440 u32 32) u91 91) u96 96),Z736,Z736⟩,⟨Z1788,Z6274,Z1788,Z1788⟩,⟨Z2675,Z7242,Z2675,Z2675⟩,Z3729⟩,⟨⟨(R u68 Z999 68),(R (R Z5602 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1964,Z6514,Z1964,Z1964⟩,⟨(R u53 Z2819 53),(R Z7397 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3958 u120 120)⟩⟩,⟨⟨⟨Z257,(R (R (R Z4984 u32 32) u96 96) u112 112),Z257,Z257⟩,⟨Z1186,(R Z5732 u112 112),Z1186,Z1186⟩,⟨(R (R Z2240 u111 111) u123 123),Z6798,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3200,Z7619,Z3200,Z3200⟩⟩,⟨⟨Z599,(R (R Z5222 u32 32) u96 96),Z599,Z599⟩,⟨(R u90 Z1533 90),Z6034,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u47 Z2425 47),Z6976,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3527,Z7797,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5493 u91 91) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u4 Z1828 4),Z6330,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z7277 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3775⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z1986 47),Z6588,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2883 u64 64),Z7429,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4359 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32149 ok32149)
