import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36906 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 68727329235005) (lf 936831191234068502) (lf 90119)) (node (lf 100616656707747) (lf 1135006071204577332) (lf 100616656707747) (lf 100616656707747)) (node (lf 68723570860077) (lf 8412634134196832010298) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 124806381666352) (lf 8523604055) (lf 8523604055))) (node (node (lf 1384593) (lf 3473695) (lf 999889283538255898) (lf 1384593)) (node (lf 103915728511141) (lf 17046741118) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834058006599) (lf 131956831289446) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803301) (lf 7674512144379207122956) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570256915) (lf 3293511) (lf 6789194542823244169252) (lf 5570256915)) (node (lf 1080961229026328720) (lf 102266124582956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1062963875027697804) (lf 9372081014206750490710) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735143) (lf 828740400520052750) (lf 8523735143) (lf 8523735143))) (node (node (lf 4228128795) (lf 3473779) (lf 882806688208945208) (lf 4228128795)) (node (lf 93694038668630720082395158) (lf 12080234548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 855766399216762902) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 972855591012335630) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597575) (lf 17114783983) (lf 6789194535126662774806) (lf 1597575)) (node (lf 3288670245) (lf 1080963975053443126) (lf 3288670245) (lf 3288670245)) (node (lf 1564735) (lf 9371972912422530613306) (lf 1564735) (lf 1564735)) (node (lf 1712289) (lf 891816086956720188) (lf 1712289) (lf 1712289))) (node (node (lf 1155085) (lf 3162411) (lf 999902477677985818) (lf 1155085)) (node (lf 34637904994343) (lf 125353251864654) (lf 34637904994343) (lf 34637904994343)) (node (lf 4899528773) (lf 963882476215369804) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 7674584201973245181964) (lf 909411) (lf 909411))) (node (node (lf 5838659603) (lf 3473749) (lf 8191291207615796346916) (lf 5838659603)) (node (lf 12550856883) (lf 9298077842039919706156) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 1022421578413490188) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171696) (lf 720654011879129102) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 6375858199) (lf 3473789) (lf 7969885255928744820796) (lf 6375858199)) (node (lf 135801968320663) (lf 981883680853704756) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 138001460477978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 882786895388688404) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1613957) (lf 3195139) (lf 7231979443291280621590) (lf 1613957)) (node (lf 3020251171) (lf 1089614) (lf 3020251171) (lf 3020251171)) (node (lf 1144019321196298414) (lf 15301640270) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130307766132933) (lf 127558584090686) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370723237347941498886) (lf 3522869) (lf 8191093047033168429088) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 1035945571099918422) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 139646433132622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 8191210129628363997196) (lf 1859787) (lf 1859787))) (node (node (lf 2214797333) (lf 3473755) (lf 999890383050342438) (lf 2214797333)) (node (lf 93089501971846011145191444) (lf 112161863598126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107586627) (lf 846754801915494414) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 792711605917188110) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8338730055520019054755) (lf 11543085061) (lf 1044957172092092478) (lf 8338730055520019054755)) (node (lf 101717107974313) (lf 8412553067204515938358) (lf 101717107974313) (lf 101717107974313)) (node (lf 1794139) (lf 1022435873407041568) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 7010555462912068419604) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 204817) (lf 3244301) (lf 8191291199919214952470) (lf 204817)) (node (lf 26941055131685) (lf 15301927012) (lf 26941055131685) (lf 26941055131685)) (node (lf 55530505183301) (lf 126458199326806) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1022439175163199568) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731956877) (lf 3244349) (lf 7969849211738563002400) (lf 9731956877)) (node (lf 62125695688745) (lf 1080990363466727526) (lf 62125695688745) (lf 62125695688745)) (node (lf 59929625501773) (lf 1026938369496236116) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315497005) (lf 8191020979543525720078) (lf 7315497005) (lf 7315497005))) (node (node (lf 3959644179) (lf 3424615) (lf 8191291214212866113584) (lf 3959644179)) (node (lf 103915996881045) (lf 1035923578652573742) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 1022418280415428628) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 7969849201842958352398) (lf 2007219) (lf 2007219))) (node (node (lf 99517413531813) (lf 11677319175) (lf 999907975236386886) (lf 99517413531813)) (node (lf 33539064422427) (lf 963870381587464246) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967331868874) (lf 1022420480646676518) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905641238713) (lf 882786896999645204) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 155659) (lf 14020088513050675216444) (lf 6493974572352735019030) (lf 155659)) (node (lf 127005338427555) (lf 12214255621) (lf 127005338427555) (lf 127005338427555)) (node (lf 1423205656064065580) (lf 981886979388588090) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 17114587351) (lf 855785090914435128) (lf 17114587351) (lf 17114587351))) (node (node (lf 1646761) (lf 3244321) (lf 936845484885409818) (lf 1646761)) (node (lf 103915460010125) (lf 112155823800327) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 136355548954736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 6789077436038792790028) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013723795) (lf 3490125) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 3691421747) (lf 11543412780) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784587) (lf 9372081016405773746266) (lf 52232238784587) (lf 52232238784587)) (node (lf 8523735087) (lf 936826793187557390) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375612439) (lf 3309943) (lf 936849883737489464) (lf 6375612439)) (node (lf 93696104730988573316399126) (lf 125356405981236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631495) (lf 1022431474689376278) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 127552879034382) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335443) (lf 17114718399) (lf 6936804516513626652694) (lf 1335443)) (node (lf 11879653543) (lf 12482723847) (lf 11879653543) (lf 11879653543)) (node (lf 4228341807) (lf 13690896460) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 972880880249536572) (lf 843875) (lf 843875))) (node (node (lf 11610988683) (lf 3440943) (lf 999903577189629978) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 139646433083399) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973286981) (lf 1080976068271833164) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 7231916387398939181068) (lf 811083) (lf 811083))) (node (node (lf 118209782161559) (lf 3424599) (lf 8191147093527231856678) (lf 118209782161559)) (node (lf 12550824083) (lf 1080958476085788716) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226405969936) (lf 1022435872064864268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194345) (lf 7674584203072756809742) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613441822734) (lf 3383707) (lf 999902477678247996) (lf 10551960982613441822734)) (node (lf 9076626847213796245654) (lf 1026919677798547508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 15234465818) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800631) (lf 6789122476433113088020) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 319495) (lf 3416479) (lf 8191210135125922136086) (lf 319495)) (node (lf 3154468875) (lf 1089620) (lf 3154468875) (lf 3154468875)) (node (lf 4765294659) (lf 16912449614) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 124807723843652) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95667109314694) (lf 3473719) (lf 7010555469509138186272) (lf 95667109314694)) (node (lf 131403384938639) (lf 1135024762902249558) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107553867) (lf 1144031961552699470) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 8191291194421656813580) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3277149) (lf 828759094633889840) (lf 5972959257)) (node (lf 93091568025198314593222676) (lf 119858445107246) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698569923) (lf 1022424877082640398) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 7305739393590442262542) (lf 958515) (lf 958515))) (node (node (lf 55528357437477) (lf 918828887084204039) (lf 936856480807256132) (lf 55528357437477)) (node (lf 136901614297241) (lf 117659958689846) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909905947) (lf 1022408385884373028) (lf 52232909905947) (lf 52232909905947)) (node (lf 1693419988264583256) (lf 7231952420594004721684) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 598041) (lf 3162383) (lf 127553415905302) (lf 598041)) (node (lf 33538124898317) (lf 16107044869) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1022439175700070488) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3350935) (lf 1044942876427452448) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1135039056419192944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344827939109294114947084) (lf 1117018059967332436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177901) (lf 6789077437138304417806) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805747853) (lf 3391851) (lf 127555160735792) (lf 10805747853)) (node (lf 9002857885867424759972) (lf 981880382318870574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 1022424877485293588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 7305793436785970806798) (lf 2023603) (lf 2023603))) (node (node (lf 6641602578041397330052) (lf 981880385204600878) (lf 1044953874765119568) (lf 6641602578041397330052)) (node (lf 94905178115550791936065562) (lf 9371972910223507357750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718556749) (lf 124805710577702) (lf 68725718556749) (lf 68725718556749)) (node (lf 16711884985) (lf 8191291198819703324692) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484285) (lf 7305631311597431685142) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 918834388467810358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685107373) (lf 1144016568389845050) (lf 12685107373) (lf 12685107373)) (node (lf 1827033) (lf 101161714286648) (lf 1827033) (lf 1827033))) (node (node (lf 1812045835) (lf 3227941) (lf 855785088431357978) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 1026932874287022156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 675616916093714444) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801122323) (lf 3490127) (lf 828752497564123172) (lf 46732801122323)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 52232104501263) (lf 124805576613924) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 127552878493710) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127759) (lf 3449251) (lf 999900278654992440) (lf 1812127759)) (node (lf 105015777091735) (lf 138550545711156) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1022439171270885398) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 6789077440436839301140) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1089541) (lf 17114800369) (lf 7969822184643240591382) (lf 1089541)) (node (lf 12416524453) (lf 1026922978548154426) (lf 12416524453) (lf 12416524453)) (node (lf 69823216672815) (lf 126457528238156) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 999902478013808700) (lf 1892579) (lf 1892579))) (node (node (lf 13758505101) (lf 3244337) (lf 999907975236206618) (lf 13758505101)) (node (lf 97318524510375) (lf 125353251864660) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270279) (lf 8412679180088710447180) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 7231952416195958210572) (lf 1958125) (lf 1958125))) (node (node (lf 7896026202252887867526) (lf 3211609) (lf 8191183122324250886182) (lf 7896026202252887867526)) (node (lf 31339638579221) (lf 8855464070661142249516) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 1022398488803180558) (lf 14027432081) (lf 14027432081)) (node (lf 132507057856689) (lf 7305658328797149446158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319057) (lf 3506559) (lf 8191246185913173721150) (lf 1319057)) (node (lf 31339772813353) (lf 8855401024664405458996) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601361141784) (lf 1022413883174158368) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 113039213253971785714155574) (lf 1044923084412551188) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1368199) (lf 3178761) (lf 882787996511272982) (lf 1368199)) (node (lf 12550774955) (lf 14362386518) (lf 12550774955) (lf 12550774955)) (node (lf 13624713411) (lf 15301640276) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 1022435875957178438) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473615) (lf 3309881) (lf 7010591498306157215776) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1080983766396960858) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1035953265466703950) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 5534689832924518449166) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416393367) (lf 3375461) (lf 8191201142220318539824) (lf 12416393367)) (node (lf 103915996995749) (lf 136351119769646) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369477) (lf 1022435872199081998) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 8191183109130111352846) (lf 811091) (lf 811091))) (node (node (lf 88255274378863047984037892) (lf 1080958477495304236) (lf 8191327254005001420868) (lf 88255274378863047984037892)) (node (lf 1116994424628740264) (lf 131953610063926) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 104576584825608357357895706) (lf 1022420480512458788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693419988130136120) (lf 7231970434992514236436) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 1253511) (lf 3227925) (lf 855771894291628058) (lf 1253511)) (node (lf 33538124849165) (lf 16643981317) (lf 33538124849165) (lf 33538124849165)) (node (lf 125907840311491) (lf 136354072559706) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 15571116124) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 3195205) (lf 1044949473497317408) (lf 14027071633)) (node (lf 97318524526737) (lf 1144052852877934716) (lf 97318524526737) (lf 97318524526737)) (node (lf 112713566560397) (lf 8412697199984778100822) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301))) (node (node (lf 103364831641740) (lf 3375473) (lf 1044938479991488568) (lf 103364831641740)) (node (lf 9002857885867424645268) (lf 9371927869829187059758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317923927) (lf 127558583746580) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859795) (lf 8191237152325639897102) (lf 1859795) (lf 1859795))) (node (node (lf 8412526040113757855876) (lf 12080021509) (lf 999917870841036888) (lf 8412526040113757855876)) (node (lf 9224227824150620029098) (lf 117660227125306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (node (lf 1040507) (lf 720658405899059222) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529086) (lf 8191075027137100775446) (lf 1597573)) (node (lf 1384489) (lf 981884783251111990) (lf 1384489) (lf 1384489)) (node (lf 139100905971885) (lf 8412679170193105797178) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826977) (lf 855787289937690684) (lf 1826977) (lf 1826977))) (node (node (lf 13624254603) (lf 3211559) (lf 999900278654697498) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1144026464598868044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 1026932871938031692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 6789122472035066576908) (lf 909421) (lf 909421))) (node (node (lf 12147925139) (lf 3260753) (lf 8191210142822503530532) (lf 12147925139)) (node (lf 12282405043) (lf 139649520484396) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644899552838074382) (lf 124803965206540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788341934) (lf 7231844330904412749838) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 6375563279) (lf 3375485) (lf 8191210156016643063868) (lf 6375563279)) (node (lf 105015642841239) (lf 9298077846437966217268) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 124805575901210) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 8191029990041315360788) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 565253) (lf 2072817) (lf 7305757412386998288406) (lf 565253)) (node (lf 15637881001) (lf 13691297868) (lf 15637881001) (lf 15637881001)) (node (lf 140200551866551) (lf 139651667968076) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134604257418382426180) (lf 1022424880303865918) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1171471) (lf 3277107) (lf 15570010138) (lf 1171471)) (node (lf 97318524477583) (lf 138547525812308) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012101) (lf 9298194953222417596492) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 828739303424589836) (lf 1941675) (lf 1941675))) (node (node (lf 1677910037) (lf 3342681) (lf 855775194840023078) (lf 1677910037)) (node (lf 33538930286613) (lf 8412526041208705155118) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 7010555459613533536270) (lf 16175145169) (lf 16175145169))) (node (node (lf 3422871587) (lf 138547525812229) (lf 8191327250706466537534) (lf 3422871587)) (node (lf 66524279119897) (lf 9298239976024551850036) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 1022421579755667488) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 747678908178284564) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204807) (lf 3293449) (lf 7969885235038023893014) (lf 204807)) (node (lf 11745452171) (lf 14630469639) (lf 11745452171) (lf 11745452171)) (node (lf 14161633475) (lf 16912449620) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 127558584156230) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 3473723) (lf 8191183119025716002848) (lf 5435957261)) (node (lf 1450033) (lf 1144034161180262490) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 1144046255204073550) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 6789068429939049660430) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877013) (lf 3506533) (lf 882802290162434096) (lf 14563877013)) (node (lf 134702859493557) (lf 8412634127599762243630) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076869) (lf 127558583697422) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 8191201123528620867598) (lf 2023669) (lf 2023669))) (node (node (lf 125905424130211) (lf 819750798618968110) (lf 8191291226307494019142) (lf 125905424130211)) (node (lf 1116994424494424216) (lf 8043699250522946633782) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1126021967331868874) (lf 1022435873675477028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905775456441) (lf 8191210134026410508308) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1253509) (lf 3162391) (lf 972865486348091418) (lf 1253509)) (node (lf 97318390292645) (lf 16912523388) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026930679425286276) (lf 131956697071716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 7305550241306580729868) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3162439) (lf 999887084515459104) (lf 1812111379)) (node (lf 132503030833297) (lf 810742496161595436) (lf 132503030833297) (lf 132503030833297)) (node (lf 130305886822541) (lf 9298194958719975735382) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 8191029986742780477454) (lf 7584211047) (lf 7584211047))) (node (node (lf 12617678988) (lf 3482023) (lf 8191210153817619808312) (lf 12617678988)) (node (lf 31339772796951) (lf 102266661453876) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151174) (lf 1022408384944848918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7969930266636251168782) (lf 2007157) (lf 2007157))) (node (node (lf 56628540203047) (lf 98965106884660) (lf 56628540203047) (lf 56628540203047)) (node (lf 1126004372998078634) (lf 131953878499386) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087631) (lf 936845486160740400) (lf 6376087631) (lf 6376087631)) (node (lf 2089211) (lf 846759197344481302) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 155655) (lf 68726792364093) (lf 82469546311702) (lf 155655)) (node (lf 100617059377319) (lf 1144013269854748677) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570810925) (lf 9298077849736501100602) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604047) (lf 127558583975984) (lf 8523604047) (lf 8523604047))) (node (node (lf 1646737) (lf 3490079) (lf 999890383049900058) (lf 1646737)) (node (lf 97318390243469) (lf 17046683655) (lf 97318390243469) (lf 97318390243469)) (node (lf 56630151012419) (lf 136354877866086) (lf 56630151012419) (lf 56630151012419)) (node (lf 132506789388489) (lf 7969660049559096819724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 3342663) (lf 6936768495413189017636) (lf 10134659219)) (node (lf 1080961229026295952) (lf 837764094328520748) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1062962225558880396) (lf 9150621008329054142554) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927759) (lf 855761998686928910) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375612443) (lf 3506547) (lf 7674737348549831868472) (lf 6375612443)) (node (lf 93696104730989123407855654) (lf 12080283700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 1022421579084578838) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 8191327224318187470862) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1204363) (lf 17114783967) (lf 7674638250666331865110) (lf 1204363)) (node (lf 3825541157) (lf 1135007170716205110) (lf 3825541157) (lf 3825541157)) (node (lf 34638576148527) (lf 9372026955618059157562) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060287901856) (lf 1022425979681292348) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 9887652990688889487364) (lf 3457325) (lf 936853181466918938) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 131950321729614) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416071) (lf 981896874993287244) (lf 5436416071) (lf 5436416071)) (node (lf 1007727) (lf 8191093036038052151308) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 3490133) (lf 8191327236412815376420) (lf 5838921751)) (node (lf 12282388643) (lf 9371864818334892130348) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434513) (lf 1022424876948422668) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 8191075022739054264334) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375858191) (lf 3506557) (lf 8191246184813662093372) (lf 6375858191)) (node (lf 7010591510958326464662) (lf 1135006070466002996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 124807723647002) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 81370034683924) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1105927) (lf 3227907) (lf 7674701301061115166742) (lf 1105927)) (node (lf 3959791659) (lf 638983) (lf 3959791659) (lf 3959791659)) (node (lf 139650796044470) (lf 15435874382) (lf 139650796044470) (lf 139650796044470)) (node (lf 130307766132901) (lf 1022425980218163268) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 783705509597364358) (lf 3359031) (lf 7231871362397781671968) (lf 783705509597364358)) (node (lf 96218744414351) (lf 1080981567239487574) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1026938369496236110) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 7969876222341210996748) (lf 1859755) (lf 1859755))) (node (node (lf 3825410069) (lf 3490139) (lf 6936804530807277813808) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 11677581358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1022420479036063758) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 8191147080333092323342) (lf 974965) (lf 974965))) (node (node (lf 1351717) (lf 11543814188) (lf 7674737355146901635140) (lf 1351717)) (node (lf 101717107974297) (lf 112162400469046) (lf 101717107974297) (lf 101717107974297)) (node (lf 52233044189211) (lf 124805307924512) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577650871) (lf 7674638249566820237332) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335889) (lf 3260685) (lf 8191327228716233981974) (lf 335889)) (node (lf 26941055131661) (lf 15435874309) (lf 26941055131661) (lf 26941055131661)) (node (lf 55531042054213) (lf 131955757547606) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 127558584238160) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715087) (lf 3277117) (lf 855771896305139744) (lf 10805715087)) (node (lf 62125695688721) (lf 1117019160485757030) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132727140365) (lf 1035945568885194836) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 675618011176157198) (lf 16175177957) (lf 16175177957))) (node (node (lf 6107127827) (lf 3457383) (lf 8191327243009885143088) (lf 6107127827)) (node (lf 134702859460773) (lf 1135002771931119662) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 846758100450377748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 855762000700489742) (lf 2056439) (lf 2056439))) (node (node (lf 125905692598437) (lf 11678048302) (lf 1044957172628963398) (lf 125905692598437)) (node (lf 94905178124558541550665770) (lf 1080963973643927606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 1022421580158320678) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905641107641) (lf 8191237155624174780436) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 548875) (lf 14020088513050138345532) (lf 6789122477532624715798) (lf 548875)) (node (lf 127005875298467) (lf 12214902838) (lf 127005875298467) (lf 127005875298467)) (node (lf 103916399665325) (lf 1026922976333381690) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 1022421581366280248) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7379454317793767374980) (lf 3277089) (lf 96763197653018) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 112159246417996) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821735768226848774) (lf 138554572243056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803241) (lf 7010438364923710062604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161207443) (lf 3408207) (lf 792723700545093668) (lf 14161207443)) (node (lf 3959857203) (lf 117659287601196) (lf 3959857203) (lf 3959857203)) (node (lf 52232238784583) (lf 9298194966416557129828) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 972855590743392270) (lf 7449731119) (lf 7449731119))) (node (node (lf 4228128783) (lf 3375481) (lf 8191291218610912624696) (lf 4228128783)) (node (lf 105015777091763) (lf 126455917625396) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631447) (lf 1022435872735952918) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 1044957168870866958) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597587) (lf 17114587327) (lf 7010591492808599076886) (lf 1597587)) (node (lf 12416524455) (lf 12483354682) (lf 12416524455) (lf 12416524455)) (node (lf 69823216705583) (lf 117661435084876) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1022435875286089788) (lf 811075) (lf 811075))) (node (node (lf 13758472331) (lf 3457327) (lf 127556100014106) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 139647037456462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973352521) (lf 1117004865827668044) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 7674638245168773726220) (lf 811051) (lf 811051))) (node (node (lf 118209782145171) (lf 3473751) (lf 1044931881713664038) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 1135001672419541036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432137) (lf 124803965747212) (lf 14027432137) (lf 14027432137)) (node (lf 16175194289) (lf 738668410388643854) (lf 16175194289) (lf 16175194289))) (node (node (lf 1318945) (lf 3408255) (lf 127555966042172) (lf 1318945)) (node (lf 9076653869361651826838) (lf 1116991671688134708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 124809468690458) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 581639) (lf 3514795) (lf 1044939577221431318) (lf 581639)) (node (lf 90067113590792198824411146) (lf 688135) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5033730115) (lf 17046683726) (lf 5033730115) (lf 5033730115)) (node (lf 134705543946405) (lf 1022439174357893188) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1187857) (lf 3211577) (lf 7674638256163890004000) (lf 1187857)) (node (lf 131404458745999) (lf 1144031962157006934) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107521091) (lf 1080983764853276750) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 972854491500707852) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3342685) (lf 8191183127821809025072) (lf 5973155865)) (node (lf 103916265447603) (lf 125356003328046) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 1022425976594284558) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7674674275065304383502) (lf 974947) (lf 974947))) (node (node (lf 55528894308389) (lf 1026915281966759980) (lf 8191291225207982391364) (lf 55528894308389)) (node (lf 136901614280873) (lf 119858981978166) (lf 136901614280873) (lf 136901614280873)) (node (lf 50033349713947) (lf 1022413883442593828) (lf 50033349713947) (lf 50033349713947)) (node (lf 1693419988264583224) (lf 7969822183543728963604) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 598057) (lf 3211535) (lf 1044957169407737878) (lf 598057)) (node (lf 33538393350181) (lf 16107217008) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115941660810297348) (lf 125358956118106) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8781695141208057757862) (lf 1130525566756962392) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 3547567) (lf 8191246169420499304480) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1135039056553410672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100344827939107644646129676) (lf 1135033558256894036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 6936651389728249266190) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894357) (lf 3457387) (lf 7010609525898806263864) (lf 12684894357)) (node (lf 9002857885867424759956) (lf 1080959575597416494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1022425976996937748) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 7674728318260832927758) (lf 2056419) (lf 2056419))) (node (node (lf 8412490009117514285188) (lf 1080959577141149742) (lf 999913472794525776) (lf 8412490009117514285188)) (node (lf 94905178124557991190806554) (lf 112162668904506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567303803656110156) (lf 999890383385903142) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 136904835801273) (lf 8191327227616722354196) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 7674566193072293806102) (lf 1138821)) (node (lf 8486322021408760414342) (lf 100064484245558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100906021037) (lf 963872580610719802) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967054497) (lf 124806918537272) (lf 14967054497) (lf 14967054497))) (node (node (lf 1812062219) (lf 3260709) (lf 936849882931986458) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1080976069815566412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023044291) (lf 139654889193596) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 8191029985643268849676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182836929063844724740) (lf 3178833) (lf 8191183121224739258404) (lf 10182836929063844724740)) (node (lf 3691405347) (lf 131952938975276) (lf 3691405347) (lf 3691405347)) (node (lf 100949364644900102929465414) (lf 138001326563388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 6493974567954688507918) (lf 17114718439) (lf 17114718439))) (node (node (lf 4228079639) (lf 3473785) (lf 127555697606712) (lf 4228079639)) (node (lf 135802505339063) (lf 139650057355316) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068439) (lf 1130525562327777302) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114357) (lf 7010438369321756573716) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 106501) (lf 2089209) (lf 828744800982728726) (lf 106501)) (node (lf 15637749925) (lf 1080966174076698682) (lf 15637749925) (lf 15637749925)) (node (lf 8523341879) (lf 131955086458956) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 1022439173821022268) (lf 1859779) (lf 1859779))) (node (node (lf 112711552868493) (lf 3260721) (lf 999913472794427418) (lf 112711552868493)) (node (lf 105015240155307) (lf 126452897726548) (lf 105015240155307) (lf 105015240155307)) (node (lf 15638012103) (lf 9371909871923351961676) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 7305739392490930634764) (lf 1941731) (lf 1941731))) (node (node (lf 963870386017198214) (lf 3227993) (lf 1044936279760240678) (lf 963870386017198214)) (node (lf 33538661834773) (lf 9371972904725949218860) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948553) (lf 1022399588314824718) (lf 16174948553) (lf 16174948553)) (node (lf 16175177937) (lf 747675609643401230) (lf 16175177937) (lf 16175177937))) (node (node (lf 2617548835) (lf 3539327) (lf 936853182272372798) (lf 2617548835)) (node (lf 66524279136309) (lf 9150611980239078457396) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 1022418281220735008) (lf 14564384969) (lf 14564384969)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1630343) (lf 3211529) (lf 8191237156723686408214) (lf 1630343)) (node (lf 11611234443) (lf 14362402902) (lf 11611234443) (lf 11611234443)) (node (lf 14161584323) (lf 15435874388) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 124807858061382) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957263) (lf 3359035) (lf 7674674284960909033504) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1117012563281772634) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698504387) (lf 1144039658134208590) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 666610811921399822) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877015) (lf 3391845) (lf 7969849220534656024624) (lf 14563877015)) (node (lf 103915996995733) (lf 138550143057966) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369429) (lf 124804099964942) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 1044936278149627918) (lf 811059) (lf 811059))) (node (node (lf 88255274414891845003001860) (lf 1116987274514333740) (lf 1044953873959813188) (lf 88255274414891845003001860)) (node (lf 1116994424628740248) (lf 136351656640566) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 104576584816600607743361050) (lf 1022421580024102948) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130793) (lf 7969840197942238478356) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1384583) (lf 3277077) (lf 882793492458504218) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 16644087928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 138553095848026) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 127558584352862) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 3227973) (lf 972865486616985632) (lf 14027202705)) (node (lf 132503030849709) (lf 95669054717996) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323589) (lf 8855419057754612645974) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269))) (node (node (lf 10738630796) (lf 3408241) (lf 7674701319752812838968) (lf 10738630796)) (node (lf 1499191) (lf 9371972905825460846638) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 124804636295190) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 891790797719519246) (lf 1859763) (lf 1859763))) (node (node (lf 1368103) (lf 12080685108) (lf 127557845090392) (lf 1368103)) (node (lf 1126004373065261234) (lf 119859250413626) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451415) (lf 846773493613166640) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007707) (lf 738672804676976662) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 1044923084546768918) (lf 1138823)) (node (lf 2751782949) (lf 1026920777309929477) (lf 2751782949) (lf 2751782949)) (node (lf 16980091061) (lf 8855401027962940342330) (lf 16980091061) (lf 16980091061)) (node (lf 1777873) (lf 1022421581634715708) (lf 1777873) (lf 1777873))) (node (node (lf 11476787339) (lf 3227943) (lf 127555697311770) (lf 11476787339)) (node (lf 1433647) (lf 117656670355534) (lf 1433647) (lf 1433647)) (node (lf 1035945575462789254) (lf 1035940071326990412) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 7674566187574735667212) (lf 893027) (lf 893027))) (node (node (lf 12147957909) (lf 3342673) (lf 7674728330355460833316) (lf 12147957909)) (node (lf 12550840499) (lf 918828887621337132) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1022405085738827788) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7305631307199385174030) (lf 1974385) (lf 1974385))) (node (node (lf 6375858203) (lf 3391869) (lf 1044939579771568188) (lf 6375858203)) (node (lf 100617327796375) (lf 9371864822732938641460) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 103360737280026) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 1044917586854330388) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1155205) (lf 2040049) (lf 7969840199041750106134) (lf 1155205)) (node (lf 8560118009301034123428) (lf 13690830855) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200551866543) (lf 688206) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134604257418382426148) (lf 1022431477373730878) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3154255887) (lf 3309875) (lf 127558247759898) (lf 3154255887)) (node (lf 131403519221927) (lf 139646433132551) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564335817) (lf 9371981929517390020684) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 8191183108030599725068) (lf 1958115) (lf 1958115))) (node (node (lf 2214797335) (lf 3359067) (lf 8191210143922015158310) (lf 2214797335)) (node (lf 31339638464533) (lf 8855247898978539700270) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1022407284896333838) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 7305703364793423233038) (lf 16175145137) (lf 16175145137))) (node (node (lf 11208532131) (lf 783720902088310828) (lf 1044953873557159998) (lf 11208532131)) (node (lf 11511025036863824265240) (lf 9372026952319524274228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711885001) (lf 1022424878290599968) (lf 16711885001) (lf 16711885001)) (node (lf 17114783959) (lf 8191102047635353419796) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335879) (lf 3326217) (lf 8191246163922941165590) (lf 335879)) (node (lf 12550758563) (lf 14630838362) (lf 12550758563) (lf 12550758563)) (node (lf 8338874188302428700867) (lf 17046683732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 1022435876628267088) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 3506491) (lf 846764697050382368) (lf 3288604689)) (node (lf 26941189365801) (lf 1035953267681312868) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388921869) (lf 1135043453861691470) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 7231790287708884205582) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458905) (lf 3539301) (lf 7674737344151785357360) (lf 12416458905)) (node (lf 101716973625493) (lf 963865983540903982) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 1022405086275698708) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 1044938477172916238) (lf 2056437) (lf 2056437))) (node (node (lf 99517413499043) (lf 837765197128482862) (lf 1044949476047454278) (lf 99517413499043)) (node (lf 1531963) (lf 8412634131997808754742) (lf 1531963) (lf 1531963)) (node (lf 137453853434066) (lf 124805576359972) (lf 137453853434066) (lf 137453853434066)) (node (lf 16712114409) (lf 7305793440084505690132) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1384581) (lf 3211543) (lf 87967104499738) (lf 1384581)) (node (lf 103915460059301) (lf 16912449543) (lf 103915460059301) (lf 103915460059301)) (node (lf 1026932878448541828) (lf 136354743648356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 7674485122781442850828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812127763) (lf 3211591) (lf 127554086993952) (lf 1812127763)) (node (lf 797232803100295312) (lf 810742496564248620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1062963875027697860) (lf 9371981935014948159574) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523751535) (lf 1044917586451677198) (lf 8523751535) (lf 8523751535))) (node (node (lf 103364831641740) (lf 3359091) (lf 1044939579503132728) (lf 103364831641740)) (node (lf 34638441930791) (lf 837768491972378676) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 1022413882503069718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389599349) (lf 936826793993306126) (lf 8389599349) (lf 8389599349))) (node (node (lf 88858040197222780681601030) (lf 1026919680013271092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (node (lf 8523604059) (lf 1022431476434206768) (lf 8523604059) (lf 8523604059)) (node (lf 2056411) (lf 855766396733440022) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 286727) (lf 14020088513050675347548) (lf 999881586956779542) (lf 286727)) (node (lf 127005875314855) (lf 1144013269854748679) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423171021246464044) (lf 9371864826031473524794) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14967070935) (lf 846777891659677752) (lf 14967070935) (lf 14967070935))) (node (node (lf 1384601) (lf 3178785) (lf 828759092217905178) (lf 1384601)) (node (lf 130304007577765) (lf 17046757502) (lf 130304007577765) (lf 130304007577765)) (node (lf 56630687948871) (lf 138553901154406) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 666609716838957068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 3375437) (lf 7010555471708161441828) (lf 12013707411)) (node (lf 1080961228892078224) (lf 112161729380396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1062963875027648652) (lf 9371981937213971415130) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927727) (lf 882783596853805070) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214780943) (lf 3539315) (lf 7969885253729721565240) (lf 2214780943)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1022424877619511318) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 1044953870335934478) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335435) (lf 17114783935) (lf 792716003963699222) (lf 1335435)) (node (lf 3825606697) (lf 12482723845) (lf 3825606697) (lf 3825606697)) (node (lf 4228341815) (lf 9298276008120105762874) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 936852083230507068) (lf 1859683) (lf 1859683))) (node (node (lf 9887797105876965343236) (lf 3359023) (lf 972881979022753818) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 131950455947342) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973286983) (lf 1026932871938080844) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 7674593209172499939340) (lf 909387) (lf 909387))) (node (node (lf 84023517546404981246148614) (lf 3359063) (lf 999889283538714660) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 1026915279751987244) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 1022425976460066828) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510795824) (lf 1044923084009897998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10551960982613844508686) (lf 3539325) (lf 972880879779774524) (lf 10551960982613844508686)) (node (lf 9076653869361651925158) (lf 963869282075836468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 124808529051674) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 999880487445151764) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 122887) (lf 3260675) (lf 7969849206241004863510) (lf 122887)) (node (lf 3154468899) (lf 1105998) (lf 3154468899) (lf 3154468899)) (node (lf 139650796044462) (lf 16107044942) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644037) (lf 1022431477776384068) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 79174434898054) (lf 3408183) (lf 8191102054232423186464) (lf 79174434898054)) (node (lf 105015105904783) (lf 1080981567373705302) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302231115) (lf 1080981565829988430) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 8191237151226128269324) (lf 2056395) (lf 2056395))) (node (node (lf 5972893717) (lf 3539291) (lf 7010591507102250238000) (lf 5972893717)) (node (lf 93091568025198314593337364) (lf 11677630510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 855762001170251790) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 6936804512115580141582) (lf 958563) (lf 958563))) (node (node (lf 29140078338083) (lf 11543830572) (lf 8191246189211708604484) (lf 29140078338083)) (node (lf 136901614297269) (lf 12214452278) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398278219) (lf 1022439171941974048) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 792714904452071444) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598033) (lf 3293453) (lf 1044953870872805398) (lf 598033)) (node (lf 33538124898341) (lf 15436128358) (lf 33538124898341) (lf 33538124898341)) (node (lf 55531042086981) (lf 136353804124246) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 118753900331096) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 3309885) (lf 8191210140623480274976) (lf 11879456911)) (node (lf 62125695672361) (lf 1135033558861054054) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132458639373) (lf 1135024762163740756) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 5903633721598635327502) (lf 16980517101) (lf 16980517101))) (node (node (lf 6107127819) (lf 3506535) (lf 1044953872617635888) (lf 6107127819)) (node (lf 134702859460757) (lf 1144009971320078382) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632852) (lf 1022420479438716948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 8191210130727875624974) (lf 2023651) (lf 2023651))) (node (node (lf 125906229469349) (lf 95666437783598) (lf 972891874896052304) (lf 125906229469349)) (node (lf 94905178124558541550665754) (lf 9150548930943806783542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 1022424878693253158) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712016089) (lf 8191246162823429537812) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 548883) (lf 114852565098911132447113276) (lf 7010483406417541988374) (lf 548883)) (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685107381) (lf 1080966172667134010) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790294) (lf 1022424879901212728) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1138699) (lf 3178789) (lf 999895880608120858) (lf 1138699)) (node (lf 130304812884109) (lf 963882479503720524) (lf 130304812884109) (lf 130304812884109)) (node (lf 118210990497987) (lf 139654083887216) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052579048063176) (lf 7231799293808627335180) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 945853788350218387) (lf 3440975) (lf 1044931881579446308) (lf 945853788350218387)) (node (lf 3557187619) (lf 119858310889516) (lf 3557187619) (lf 3557187619)) (node (lf 44535523106831) (lf 9372081023002843512934) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 78071499800590) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375612431) (lf 3408249) (lf 972878680756518968) (lf 6375612431)) (node (lf 101717107957911) (lf 131953475846196) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 82470016614422) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 675621309711040532) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597603) (lf 9408965512754617893054) (lf 7305739397988488773654) (lf 1597603)) (node (lf 15637749927) (lf 918836587491065914) (lf 15637749927) (lf 15637749927)) (node (lf 8523341883) (lf 119860458373196) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 103360737542204) (lf 811043) (lf 811043))) (node (node (lf 112711552835723) (lf 3522863) (lf 972885277557686298) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 117656804573268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512069) (lf 1135019264605585484) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 792710506405560332) (lf 614443) (lf 614443))) (node (node (lf 819738705199775878) (lf 3490135) (lf 7231952430489609371686) (lf 819738705199775878)) (node (lf 1482805) (lf 8412679162496524402732) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 1022439170599796748) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177961) (lf 8191093037137563779086) (lf 16175177961) (lf 16175177961))) (node (node (lf 158331889188880) (lf 3441023) (lf 8191237178713918963774) (lf 158331889188880)) (node (lf 9076653868811560468630) (lf 1135006070466052148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048106303450790821912) (lf 15571116058) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798647) (lf 720657310414012436) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1171591) (lf 3547567) (lf 7674728322658879438870) (lf 1171591)) (node (lf 11745468587) (lf 1106004) (lf 11745468587) (lf 11745468587)) (node (lf 97322144410151951708749891) (lf 14362001492) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229124) (lf 127558584139844) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140973581) (lf 3227961) (lf 8191147090228696973344) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1035947770123173978) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980291) (lf 1135026961187029070) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 8191327223218675843084) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3318163) (lf 1044936280431329328) (lf 10268893333)) (node (lf 101716973740197) (lf 126455514972206) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 936826794463068174) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 7969822180245194080270) (lf 974931) (lf 974931))) (node (node (lf 55528894341157) (lf 1035922481221517356) (lf 1044949475913236548) (lf 55528894341157)) (node (lf 136901614280857) (lf 125356540198966) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357961290) (lf 1022418281489170468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466033208) (lf 828743701471100948) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605869320014184452) (lf 3178773) (lf 792721498568917018) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 16107044871) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713432342723) (lf 126458467762266) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076843046387410583718) (lf 127558584303704) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3359043) (lf 1044943975939096608) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 1144046255808168048) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912724082885) (lf 1144046255204073556) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 7010438366023221690382) (lf 15906676941) (lf 15906676941))) (node (node (lf 12684894349) (lf 3539307) (lf 846777891189915704) (lf 12684894349)) (node (lf 9002839869819446395028) (lf 9371909855430677545006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 1022435872601735188) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 7969876223440722624526) (lf 2056403) (lf 2056403))) (node (node (lf 8412526037914533249156) (lf 819754097153851444) (lf 127557308219472) (lf 8412526037914533249156)) (node (lf 105016045559987) (lf 12482887738) (lf 105016045559987) (lf 105016045559987)) (node (lf 1567320846287716428) (lf 999890384996515878) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9187586568371679461560) (lf 999880487445692436) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 7969714098252183502870) (lf 1204357)) (node (lf 8486322024707362447494) (lf 100064484294710) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16980091067) (lf 1080966172667183162) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 101163324899384) (lf 1827025) (lf 1827025))) (node (node (lf 9597722763) (lf 3309861) (lf 972878680487821338) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 1117004866700378188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 963880284776317062) (lf 112155823816780) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579047833768) (lf 828739301008424972) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182981044251920580612) (lf 3211601) (lf 846766896073637924) (lf 10182981044251920580612)) (node (lf 3691405331) (lf 136350985551916) (lf 3691405331) (lf 3691405331)) (node (lf 100949364581849158054887438) (lf 1022395190134030348) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911023) (lf 6789122473134578204686) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375563287) (lf 3187075) (lf 1044957171689439288) (lf 6375563287)) (node (lf 101717107859607) (lf 918833285667848244) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 127558583762966) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 7231799298206673846292) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 172037) (lf 2089201) (lf 8191183113528157863958) (lf 172037)) (node (lf 12416589993) (lf 1144016568389681159) (lf 12416589993) (lf 12416589993)) (node (lf 8523341871) (lf 136353133035596) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 127555966099516) (lf 1859747) (lf 1859747))) (node (node (lf 13758734477) (lf 3309873) (lf 999917870841004058) (lf 13758734477)) (node (lf 97318524510351) (lf 131950455947348) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399365) (lf 8486484170782192386124) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 7674674273965792755724) (lf 2056429) (lf 2056429))) (node (node (lf 963870385950048390) (lf 3277145) (lf 846767995585265702) (lf 963870385950048390)) (node (lf 29140480991253) (lf 98967723868206) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 124804099424270) (lf 16174948497) (lf 16174948497)) (node (lf 16175177905) (lf 8191102044336818536462) (lf 16175177905) (lf 16175177905))) (node (node (lf 2885984291) (lf 100064484048903) (lf 8191291221909447508030) (lf 2885984291)) (node (lf 66524279136297) (lf 9298185932829023305780) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 846764697520144416) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 7231862348601457147924) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 57349) (lf 3227913) (lf 1044942875756363798) (lf 57349)) (node (lf 11745452195) (lf 14630469637) (lf 11745452195) (lf 11745452195)) (node (lf 13624729795) (lf 16107044948) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1022439174492110918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3391803) (lf 7969822190140798730272) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1135026961925505114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698504331) (lf 1135033558256894030) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 5903624714399380570126) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780629) (lf 3424613) (lf 855780692398161968) (lf 10805780629)) (node (lf 103916265447589) (lf 139649654702126) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995625029) (lf 999877189246369806) (lf 51132995625029) (lf 51132995625029)) (node (lf 679987) (lf 7010609502809062080526) (lf 679987) (lf 679987))) (node (node (lf 95119098552483) (lf 1135001673023848492) (lf 999906875724759108) (lf 95119098552483)) (node (lf 9150418326558640242840) (lf 138550679928886) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 104576584825607806998102042) (lf 1022424878559035428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130745) (lf 846758099980615700) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1646727) (lf 3293461) (lf 891800691847462938) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 16644104312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 918844288368394372) (lf 139652607492186) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 639588114645499916) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 3260741) (lf 8191327234213792120864) (lf 1204243)) (node (lf 132503030849705) (lf 783720898397323308) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912724033677) (lf 9298140915524447191126) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 7969669057857863204878) (lf 15906480301) (lf 15906480301))) (node (node (lf 12617777300) (lf 3441009) (lf 7969849224932702535736) (lf 12617777300)) (node (lf 34638441930803) (lf 8855473078959908634670) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106488855) (lf 1022405086409916438) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 8191246159524894654478) (lf 1728691) (lf 1728691))) (node (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (node (lf 1126004373065261226) (lf 125356808634426) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6376087639) (lf 1022424879364341808) (lf 6376087639) (lf 6376087639)) (node (lf 1007675) (lf 792716001010728982) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 8191093041535610290198) (lf 1204359)) (node (lf 3288670247) (lf 1026920779524898870) (lf 3288670247) (lf 3288670247)) (node (lf 16980091053) (lf 8412697184591615311930) (lf 16980091053) (lf 16980091053)) (node (lf 14564335777) (lf 882808887701962812) (lf 14564335777) (lf 14564335777))) (node (node (lf 13624270987) (lf 3309863) (lf 855787287454646298) (lf 13624270987)) (node (lf 26941189349415) (lf 117656804573262) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035945575395639430) (lf 1135019264605536332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 8191075021639542636556) (lf 893003) (lf 893003))) (node (node (lf 810731505810817156) (lf 3375445) (lf 8191246171619522560036) (lf 810731505810817156)) (node (lf 12148170915) (lf 8412634126500250615852) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 1022413881831981068) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 7674566188674247294990) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4228046863) (lf 3416479) (lf 7969876248729490063420) (lf 4228046863)) (node (lf 105015642742935) (lf 98961684283444) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 124807186710554) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 720657306387431444) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1220741) (lf 139654890193136) (lf 846759199492243478) (lf 1220741)) (node (lf 1400875) (lf 13691314252) (lf 1400875) (lf 1400875)) (node (lf 140200551833775) (lf 14362001486) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604253569890156580) (lf 1022435875420307518) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5301739535) (lf 3424565) (lf 6493992592248802672672) (lf 5301739535)) (node (lf 105015240155279) (lf 139647037456468) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638077641) (lf 117653516222542) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 7674701295563557027852) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 3391835) (lf 8191246172719034187814) (lf 3825410071)) (node (lf 33538661720085) (lf 100067235512366) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 1022408384407977998) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 7674638246268285353998) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476967587) (lf 810742499852582956) (lf 999903577189875774) (lf 11476967587)) (node (lf 94300641405253634983526424) (lf 9372062981116543303732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711884953) (lf 1022425977802244128) (lf 16711884953) (lf 16711884953)) (node (lf 17114783927) (lf 6789194534027151147028) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598023) (lf 3178765) (lf 7969930271034297679894) (lf 598023)) (node (lf 12550758539) (lf 15301640197) (lf 12550758539) (lf 12550758539)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 124808529150032) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436088337) (lf 3522875) (lf 8191201133424225517600) (lf 5436088337)) (node (lf 26941189365777) (lf 1080989263955099748) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132727140421) (lf 1144052852273938510) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 7674512145478718750734) (lf 8389501005) (lf 8389501005))) (node (node (lf 14564139161) (lf 3359079) (lf 8191246178216592326704) (lf 14564139161)) (node (lf 134702591025317) (lf 981880382318821422) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 1022407285298987028) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 7305766415188206534670) (lf 2007267) (lf 2007267))) (node (node (lf 125905692565667) (lf 11677319173) (lf 8191327255104513048646) (lf 125905692565667)) (node (lf 34638710399003) (lf 1026920777310126134) (lf 34638710399003) (lf 34638710399003)) (node (lf 137453853434058) (lf 127558583877668) (lf 137453853434058) (lf 137453853434058)) (node (lf 16712114361) (lf 7674728321559367811092) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1646725) (lf 3277079) (lf 999887084514967578) (lf 1646725)) (node (lf 95119232770189) (lf 16912539772) (lf 95119232770189) (lf 95119232770189)) (node (lf 1026932878649892996) (lf 138553766936676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915977) (lf 639588119074684940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422740499) (lf 3227975) (lf 1044957170078826528) (lf 3422740499)) (node (lf 1080961229026328744) (lf 100067101294636) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 936861435992506508) (lf 9298239994716249522262) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211023) (lf 720654007852548110) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214813719) (lf 3391859) (lf 7674728341350577111096) (lf 2214813719)) (node (lf 31339772698647) (lf 837768492375031860) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 846759199962005526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131109) (lf 8191291195521168441358) (lf 8121131109) (lf 8121131109))) (node (node (lf 88859811084653856798556166) (lf 1035926879268028468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064504365) (lf 138550948364346) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 936845487771353136) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056379) (lf 882787994900316182) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 548871) (lf 14020088513050675347516) (lf 127553415364630) (lf 548871)) (node (lf 100617059360931) (lf 837769595174993974) (lf 100617059360931) (lf 100617059360931)) (node (lf 1423205656064114732) (lf 102260219166778) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 17114587355) (lf 1022420481854636088) (lf 17114587355) (lf 17114587355))) (node (node (lf 1646745) (lf 3211553) (lf 855780690384781338) (lf 1646745)) (node (lf 103915728511117) (lf 112159246368844) (lf 103915728511117) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 139653412798566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 8191020978444014092300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3457357) (lf 7231916400593078714404) (lf 14161191059)) (node (lf 1466419) (lf 11543363628) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 9372026973210245202010) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735119) (lf 891790796242763790) (lf 8523735119) (lf 8523735119))) (node (node (lf 4228128791) (lf 3252619) (lf 8191246182614638837816) (lf 4228128791)) (node (lf 93696104730989123407757334) (lf 119858847760436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1022425977131155478) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 999877188910809102) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 17114718431) (lf 8191147084731138834454) (lf 1597579)) (node (lf 11342766245) (lf 12483338298) (lf 11342766245) (lf 11342766245)) (node (lf 69823216705591) (lf 13690847308) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 1022431477239513148) (lf 827491) (lf 827491))) (node (node (lf 9887797121270329483268) (lf 3408175) (lf 104459779162138) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 138547525812302) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416069) (lf 1035940071327039564) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 8191102043237306908684) (lf 909355) (lf 909355))) (node (node (lf 118207768879251) (lf 3408215) (lf 792724800056721446) (lf 118207768879251)) (node (lf 12550824099) (lf 1135001672419491884) (lf 12550824099) (lf 12550824099)) (node (lf 12396716465226540187664) (lf 1022431474018287628) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792527724592) (lf 6493992582353198022670) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10551960982613844475918) (lf 3359103) (lf 8191327249606954909756) (lf 10551960982613844475918)) (node (lf 9076653869361651925142) (lf 981883680853753908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 124809065988122) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 6493974571253223391252) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 188423) (lf 3293443) (lf 855766398747000854) (lf 188423)) (node (lf 3959808043) (lf 688133) (lf 3959808043) (lf 3959808043)) (node (lf 139650796011694) (lf 16643981390) (lf 139650796011694) (lf 139650796011694)) (node (lf 134705812644005) (lf 1022435875822960708) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 95667176464518) (lf 3424567) (lf 6789194540624220913696) (lf 95667176464518)) (node (lf 105015105872015) (lf 1117010364392734806) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107537483) (lf 1135024762163740750) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 8191246158425383026700) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3244381) (lf 7231952435987167510576) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1022421578547707918) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 7010591488410552565774) (lf 958547) (lf 958547))) (node (node (lf 55528894275619) (lf 918828890909671468) (lf 7969930296323065118788) (lf 55528894275619)) (node (lf 136901614297257) (lf 12214501430) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278171) (lf 127558583844896) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440164409) (lf 7010591491709087449108) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 335897) (lf 3326221) (lf 999881586957320214) (lf 335897)) (node (lf 24741897609229) (lf 15436144742) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926090784102505085681668) (lf 138552827412566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 124809066020952) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940559) (lf 3326269) (lf 1044939577892519968) (lf 14026940559)) (node (lf 62125695672337) (lf 1135033558995271782) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827939109294114947140) (lf 1135026961187029076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 6493929531958414721038) (lf 16175177933) (lf 16175177933))) (node (node (lf 6107389979) (lf 3359083) (lf 999895880608481328) (lf 6107389979)) (node (lf 6936804533563976614036) (lf 963865983540953134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 1022421578950361108) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 1044939576684560398) (lf 2023635) (lf 2023635))) (node (node (lf 125906229502117) (lf 95666572001326) (lf 8191327260602071187536) (lf 125906229502117)) (node (lf 94905178124558541550600218) (lf 9371927874227233570870) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1022425978204897318) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712016057) (lf 936830092528189460) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 548899) (lf 16980549821) (lf 7231844335302459260950) (lf 548899)) (node (lf 6715398561535624495238) (lf 12214919222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100906021045) (lf 1135009369000886330) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967054545) (lf 1022435875017654328) (lf 14967054545) (lf 14967054545))) (node (node (lf 1006739467) (lf 3195173) (lf 846777889042399258) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1026932874152804428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127007083520195) (lf 138555109113976) (lf 127007083520195) (lf 127007083520195)) (node (lf 9150666052579048063144) (lf 7674521151578461880332) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3457359) (lf 7231952429390097743908) (lf 1220629)) (node (lf 3557187603) (lf 125355869110316) (lf 3557187603) (lf 3557187603)) (node (lf 52232238784527) (lf 9372081028500401651824) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 999877188910268430) (lf 17114734831) (lf 17114734831))) (node (node (lf 6375858209) (lf 3424633) (lf 8191327247407931654200) (lf 6375858209)) (node (lf 105015777091751) (lf 136351522422836) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 124804636835862) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980582645) (lf 5903633724897170210836) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 7158066364012550996100) (lf 2089213) (lf 7674674279463350894614) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 102263507501114) (lf 11879653541) (lf 11879653541)) (node (lf 4228309039) (lf 125358016593996) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 124807186972732) (lf 1876195) (lf 1876195))) (node (node (lf 11611021453) (lf 3211569) (lf 107758314094618) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 119855827861588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399367) (lf 1144026463994544204) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 7010591487311040937996) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 3178841) (lf 828753597075750950) (lf 963853893275631750)) (node (lf 31339638579237) (lf 8412697176895033917484) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 127558583681036) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 7231871352502177021966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1319065) (lf 3473791) (lf 7674737351848366751806) (lf 1319065)) (node (lf 1515577) (lf 1144013269855010868) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 1022407286104293408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 8191075026037589147668) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1237127) (lf 3383707) (lf 7969876227838769135638) (lf 1237127)) (node (lf 11611234467) (lf 14362001413) (lf 11611234467) (lf 11611234467)) (node (lf 13356277955) (lf 14630469716) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1022431477910601798) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731791) (lf 3277113) (lf 6936804522011184791584) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1080983766262743130) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698520779) (lf 1144034160575987790) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 999876089399181324) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780631) (lf 3514795) (lf 846773493143404592) (lf 10805780631)) (node (lf 101716973740181) (lf 131953073193006) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076883) (lf 1022431474152505358) (lf 51133264076883) (lf 51133264076883)) (node (lf 974899) (lf 828740402936217614) (lf 974899) (lf 974899))) (node (node (lf 88253503491431971867082756) (lf 1035922479140667399) (lf 972885277826285636) (lf 88253503491431971867082756)) (node (lf 833265998702641304) (lf 126456051843126) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608357357961242) (lf 846766896543399972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466033208) (lf 8191183112428646236180) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1187975) (lf 3195157) (lf 828750296124751898) (lf 1187975)) (node (lf 33538393350157) (lf 16107233392) (lf 33538393350157) (lf 33538393350157)) (node (lf 125907571876035) (lf 131956025983066) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 124809468690524) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3490115) (lf 8191291205416773091360) (lf 11879587985)) (node (lf 97318524526761) (lf 1135043454599921784) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912724082829) (lf 1144050653250650196) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7231799294908138962958) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684796045) (lf 3285391) (lf 8191201146618365050936) (lf 12684796045)) (node (lf 9002857884217955877012) (lf 9150566940944269787182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 124804502618132) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 882783598464761870) (lf 2056371) (lf 2056371))) (node (node (lf 8412526040113556504708) (lf 837768495663366196) (lf 1044957173300052048) (lf 8412526040113556504708)) (node (lf 105016045559979) (lf 12482936890) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 127558583894054) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 127553281687572) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 720658409925640214) (lf 1335429)) (node (lf 8486322024707295297670) (lf 100064618512438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058221) (lf 1144016568389894202) (lf 12685058221) (lf 12685058221)) (node (lf 14966988961) (lf 127558584041528) (lf 14966988961) (lf 14966988961))) (node (node (lf 11476770955) (lf 3162407) (lf 101161244229658) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1144026464464650316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035937878814244998) (lf 981896874993238092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052578913616040) (lf 6493974566855176880140) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981059645284720644) (lf 3244369) (lf 855774095328395300) (lf 10182981059645284720644)) (node (lf 92484965266054652776169490) (lf 138550008840236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465358) (lf 1022399588180606988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 7010483402019495477262) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228079631) (lf 3219847) (lf 855787289467928636) (lf 4228079631)) (node (lf 135802102669463) (lf 8043699249423435006004) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 124805307432986) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 7969669061156398088212) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 303109) (lf 2072825) (lf 7010609507207108591638) (lf 303109)) (node (lf 15637815465) (lf 13690830853) (lf 15637815465) (lf 15637815465)) (node (lf 105015911309487) (lf 138552156323916) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 127558584074300) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3162419) (lf 122052099670042) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 136348502523988) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564270277) (lf 9371927886321861476428) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 7969822179145682452492) (lf 1941707) (lf 1941707))) (node (node (lf 1253401) (lf 3293529) (lf 8191201136722760400934) (lf 1253401)) (node (lf 33538930286629) (lf 810743595673223214) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823225868432) (lf 720654012348891150) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057660081) (lf 6789194530728616263694) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422855203) (lf 1105925) (lf 972881979291402302) (lf 3422855203)) (node (lf 66524279136281) (lf 9371972909123995729972) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384921) (lf 1022420480244023328) (lf 14564384921) (lf 14564384921)) (node (lf 16712130743) (lf 738671708923527188) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 139271) (lf 3260681) (lf 7674737329858134196246) (lf 139271)) (node (lf 12550791339) (lf 14630821978) (lf 12550791339) (lf 12550791339)) (node (lf 14161600707) (lf 16643981396) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130525565549002822) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3440955) (lf 828750298540867616) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1144034160575987719) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981896882577490058) (lf 1144040757645852750) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501029) (lf 6493920524759159963662) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393365) (lf 3457381) (lf 7674728336952530599984) (lf 12416393365)) (node (lf 103916265447573) (lf 918829987132964910) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1022439170734014478) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 846754801445732366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99517145063587) (lf 1144008871808172039) (lf 936857580318883910) (lf 99517145063587)) (node (lf 1116994424628641944) (lf 139650191573046) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 122610245066955) (lf 1022425978070679588) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905775456473) (lf 8191201126827155750932) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1187973) (lf 3326229) (lf 936836688792256538) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 16912449541) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412634141899923931268) (lf 126459138850916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 6789041407241773760524) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1543675923) (lf 3342661) (lf 1044953871543894048) (lf 1543675923)) (node (lf 132503030833321) (lf 98967589650476) (lf 132503030833321) (lf 132503030833321)) (node (lf 130306155323533) (lf 9371927891819419615318) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 675618015605342222) (lf 1957999) (lf 1957999))) (node (node (lf 12617777292) (lf 3457393) (lf 855785090444673080) (lf 12617777292)) (node (lf 31339772796967) (lf 100067638165556) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 1022407285433204758) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 1044943974731137038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (node (lf 1126003273486450858) (lf 126456320278586) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825364451407) (lf 1022425978875985968) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072827) (lf 828744798566563862) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 8191102048734865047574) (lf 1335431)) (node (lf 3825541159) (lf 1026920779659116598) (lf 3825541159) (lf 3825541159)) (node (lf 1135011022429913260) (lf 8486529196882861523002) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777825) (lf 1022424880169648188) (lf 1777825) (lf 1777825))) (node (node (lf 909820592747806859) (lf 3326247) (lf 103360267517978) (lf 909820592747806859)) (node (lf 34637904994347) (lf 119855827861582) (lf 34637904994347) (lf 34637904994347)) (node (lf 1646665) (lf 1144026463994495052) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1044923083875680268) (lf 892971) (lf 892971))) (node (node (lf 1237015) (lf 3424597) (lf 936838888621211684) (lf 1237015)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 44535523155985) (lf 846753702403866636) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657386792662171728) (lf 7969714093854136991758) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 6375530511) (lf 3441021) (lf 882808887232200764) (lf 6375530511)) (node (lf 135802505322647) (lf 963869282075787316) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 124807320944666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 828743699054936084) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1351813) (lf 3162371) (lf 8191201127926667378710) (lf 1351813)) (node (lf 3154485291) (lf 638981) (lf 3154485291) (lf 3154485291)) (node (lf 105015844192430) (lf 14630469710) (lf 105015844192430) (lf 105015844192430)) (node (lf 107598678076771388835266596) (lf 1022439173955239998) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5301985295) (lf 3473717) (lf 738678305993293856) (lf 5301985295)) (node (lf 131404458762415) (lf 1026938371845161046) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638143177) (lf 138546787287118) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 855760901188861964) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 3440987) (lf 1044953871946547238) (lf 5972893719)) (node (lf 64324987297813) (lf 102266258800686) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 1022413881966198798) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 7969786151448175050766) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013838499) (lf 837764097616855084) (lf 127556100259902) (lf 12013838499)) (node (lf 11511308765289616048152) (lf 102266795671606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 1022431475360464928) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 6936768486617095995412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204805) (lf 3195149) (lf 936831192039817238) (lf 204805)) (node (lf 1417261) (lf 15301910628) (lf 1417261) (lf 1417261)) (node (lf 55531042021443) (lf 125358687682646) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 999913473130086480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 3195197) (lf 1044938478380875808) (lf 5436219409)) (node (lf 62125695688749) (lf 1117018060839911524) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388872717) (lf 981902372551442516) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 666610816350584846) (lf 8389500973) (lf 8389500973))) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 936845485690978352) (lf 7969822190145161576596)) (node (lf 134702591025301) (lf 1026916379263615022) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 1022413882368851988) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 7674701296663068655630) (lf 2007251) (lf 2007251))) (node (node (lf 125906229436579) (lf 11678031918) (lf 1044953874094030918) (lf 125906229436579)) (node (lf 33539064487963) (lf 1144014369366589494) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453652033738) (lf 846767996055027750) (lf 137453652033738) (lf 137453652033738)) (node (lf 136905641238745) (lf 7969876226739257507860) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253521) (lf 3359007) (lf 127554086502426) (lf 1253521)) (node (lf 103915460059277) (lf 17046683653) (lf 103915460059277) (lf 103915460059277)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8190993956846249820172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422773267) (lf 3260743) (lf 8191102056431446442020) (lf 3422773267)) (node (lf 8855234388183685070992) (lf 8412535047308448284716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8707800064226900869260) (lf 9372026971011221946454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 792711602964217870) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214813711) (lf 3424627) (lf 7969876246530466807864) (lf 2214813711)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 1022420479572934678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 1044949472289357838) (lf 8121131093) (lf 8121131093))) (node (node (lf 88859811120682653817520134) (lf 1116991672560844852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376054863) (lf 1022435874480783408) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 891795194289274902) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p36906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d669ac8b0107fe2bda9acc40108062de242bc85700d94d5e9a9811526ab24c4437c99710dd4d4e25485b0a6a34cc442949339266261c9a7c889035949f60a9812c90bf49f442f534d8a6a022a9a5cc9308562d4a463c991118d4d263c5897f932225fc3ab5347930e24ca434c99510d14d1622182ce99eb33d46848cdd0be234029a1c7ab0af24a8c32c5341922a4cc64cb885e99eb33d42f9933099eb33d42fe8ccca67f03bc04549bd88020ffc4de533d81e2022a99dc88f10a5215e42b811512de21ca943c06d250e24d299cc06d0a524cde42a8987122d4cd617c808a9123261c448533381ce022a998c5f7198d4cbe36f8b0ea65b090c20083e6a6570bcc994c71105a54c9e90387850d3a201246ec3e711ba1752992c54308ae1252988c7fb0bba176c35e9310a6474c242ef86cb0a961524129824f005d483e208920ea6430ca419392c891bb23744758944a63f1fd421392e0a60f1ebc9834929932224a298ec94f12214c6e079808aa63323ac46e48c99192258e4bc8962a53b1fd4213929ca62f1fd4188842507c5269e4d388d310331fc440c874f07c5167e28d859ea62b48c44cc53138e420b6416753118ece20b2952c62925494c3e3d28701102d4c3610682d0a617039406253098d821dc42ef530782460e22982c4850cb14c0e3479301846a0f6297fc4b901154b363fe91fd07ee47fc193832925994bf6943806ca3fb1ff4364825b04ba47f2466c889130e2332468c94d11a14bee29f857aa5f3198c34952f78df6205a4b5c96b0d5d4b2e38882ce8bc31ff43ba832706524b2c2f052f58ffa17742ed86c90eea0fe24cdc78517552126424899aa5e7147439252f18dd214bc28052b18fe6131c36e92b0909f213c4cc8806a5df095c36552eda5921b2a975c7fd04ae10ec38b882d0ed20fe296dd2db12514ba63fe825708761c5c1f8876910594b9637a92e4a5cf094420892e5816a0a5249dc9a9127520763f8881ca5c71c1c40e52e18f52206a96fc0bf1f0d0c0694a88a485fb0c0404082fc8b3f0b6439245998b3e1d9c2cc52dd8e121fc43d4843110314b6e4c889aca5b31fc440292d7915a4b563f887a50e02206232ec6290cb94b4e11682270c9d4b4631886350421259e42789670d5d250e35789991352259a425c84b1285488e36e85e70e8f17dc3f88747100a2664427893b134e488a3a3c5f709921c1c3f887430e8e205c91785cca59f267449e52cd89aa4b2e269802ea5931344266802ea58f205c917d22f12794b1620986f305214b0e95489aca58318cc31a802ea57f1e9c2fe8816a57b2684483c979120d4aee39092b9933626744b952b7a40625c2953c6d5254e4ad639088a5135225c2959c53d0bc61732958c9ab109224f44d3884f1332179c40287470b994abe37d92ad8fe22062955c25705a5498631786ef24c122b694a89a6909b213445652a993222582953c23f05be0aa21e9c3d30d5d4a96242865ca547258c4bc892aa54303ac181529f816a0a5a94ec31107c54a6e29d8578902f1fc440b49058b9a13a449d89a912094a662a185a0a52f24ec94ac9a9133122ae4bc88aaa5271fc4123842b055e207c948c8ab12f226ba947c0c9018e008c03f812ea51b083c38a8212a517040c08e528980da233c943c96f10ad4a16192877702160e9a330c44f092d0aee028866105760842941c03f044e06ec0f6437187220f3a1b3c3670ec20dc2940c05104520adc107527f90de49f64cb8886a4f7150c2ed4105820e04143bb527986360fc293bc12d0f8604ba93ac319074d47e63e091f8a4e712bc29b52718ed21dd42cb526fa1ee12ac878526d807a055c045458f8cc612cc2c746658c621994365526b837607ac0f4879906d549a60dd81eaa4cb014c93252678452089c148526588aa1252931c4ad095e13ea930c7fd04a21b2a92bc24d24ad163e028858ea4bf0144115808aa4bb08941dd525b849a1bd492cc4cf0d95491e92382e88b1f084c01684988b13163c2c48776a4af1c54168525580a612cc0455253850e0c12928c3d7079e1e4c1b7524f8dea0a42926c16902da0dba925c7e70e760f5c0438694a49312f43f387390d29491e457888f932e223a91fc051247d491611380510376084a921d08f248305b474a523f8426005c04548f9932a23e291ec52b011548ee3f788d311b6213c42589991286173c2e887470d3a20320d2c429017e069291cc7f10f5210cc40f5237897a022a91ad235101a266442788d312f60f8c3558756a46b1a6c34f875707c648ce4bf899111ad48c64d488d2a45f21244d551fba3f6178290ac6270f161b6c90a522d86360dba915c62f0c9948a63e18776a44f0b6413a52258ff6133c2ef52238fe21c1c26488170e9a1732910c16707d5487e3c386df0806201a90ec4cf0a05486e3f8881b103a1d0c34c8806a43326ac46ac99d11a9485e18583e2a42b073431f521389721a52908c7f1127624f44278849133226ac4028699102d483e12883f4a41b059c12385cf0eaa0faa905c7f10e1208fc40c89698d5e26ac1e9c99d12d10f461e9808507a148263bd86dd100d481e3f9853d0bca1732902c7f302ce0f9a901c9a9134d480642589b0a3ff177c3ba83f6a3fb177c8fdc5490a9600ba8fcc6310e2a083433751f788aa12728fac7bd10591a3e03f808506091a3634680890d1d) (ReplayFast.packedGroup 6 0x263e3849292931308d492549878ffa47fa4c2c7f52441260e314920093031fd490b497b8c524d8a4bcc05126b925de11a933e92df1fd4996437182a20dc24b6c04f251d25ae37a929e92bb1fc497049558fe64aca4a9c0eb24a518e63138638822700d408946598c5219620e8c03703a1074e01b81d2839f00dc0e74469807211a2233c03908cd11ae01c846a814700cc05140a580660292053c033014d049602381248183011406041fd809207f20ffc04903fd07ee02481fa822f00d408b4115806a0452244c04b0911121e02584868917012c245481b8fe2206a4a7c99d12a522de4d488b6914326a445049259352257248cc9a91249230e4d488c290ff26a443f401192de004247ac96f11e9224e4b7889290c725bc43148b392de22ca47fc96f123123f64b788fe9087261c42148f3930e23ca44dc987113521c64c3887091d7261c47e48c191d62302226c94f089924b64a7892c9247253c4914909929e2422441c94f110525364bc896a929725e44bb49399322263a45ec9911179247e4c8891e923726444aa48e991d2252a47bc8e911ed240e474893891e323a448d48ef91d2240a3d8c94d0f6121664a6885891cb253447248b5929a22d244ec94d113922564a688949083265c42048ed932e23c246fc99711bd216e4ca885a84972654125483f932a20fa44bc995112d1ec64c487b08eaf26143ab48bb93061d5a45cc9810ead22de4bd87568d5f25b4357444d91de1132450c8ed08990c5e45c831690b722dc18b485991760c5a125c8a1049501b642d806c90a72164036485190a601b2422c85100d900464228010908f211c008484390860042420c84100214f1e23286d90f1213ac0508297278b070c31f53c39366207a9e0c6f90cb718a432d43e78bf610b40b383e50eaa1fc41f386ad0e9e1a9c40f893d9356267449e85d4a5c71fc497143e38fea0f8a1f5c7f507d50f963fa83e487d31fd41f448058fde2012406c7ef1019202e3f7880aa4131fbc904481f8fe2207a2e8c7f30ba117563f985d48b9b1fcc2e645cf8fe6173a2e9c7f30ba518ee313863a8c7b189c31e463f8c4e18fa9d6c05327594eae02693aaa4fb013c93e530b809a4c2a9b6c63126d94b9e37a92e6a7171b9c9c5532580a64c92907c7fd241d4cae126932aa4ef013c93b42bb84520aea946c05125194b4e31792d2a51700f4945466180a61982962c25125894afe38392bea4f71fec93d52798ffa49e2934c22724d1163e116858ea49308e4924420f80a2083a108c0510421084e0288212842f014410b449980a6126224ec0530939125e0298496892b014c24a449b80a6126a8fbc05323ed20b63fc882ca3eb1fe48fa421580a208520f5c03f03d517763fd85dc8bb71fec2ed43f98ffa0fe22ecc7fb0bb1177e3fd85de838318d40e0445b8c66116a064c04d019119be318866e825f013c0974131809e04c209ac04f026904ce0278132818f013406340c3809a030a062c04d018902de01d80b6823b00f408e412d809e04b2327c62f0c9d194e31786528cdb18c4336466b8c6219aa334c6310cd1199e318866683d300fc0f441f1807e07c20f6c03f03d907be01f81ee88ef010423b4475808211d223dc04108f511e6020847888fb010423e43f18ffa0fc21f9c7fd07e50fd63fe83f487ef1ff41fb521f8fde487a328c62f0ca11956317865490271fdc40953af809a4eba9d1c7ef27451936371864ca6fb1ba49be53098ff64c22968c05125a148ee20081672476481241fc83f00214efe061809b277b027436553bb99162d4c16f8b16a773126431984570eed4ede361825d04b61ddc9dac5450a8e00ba9d9c6c327654d5e0a2803926ad4ece360809f2581135e015802309ad4ec622c84d700461532900c7010cb524463f887070a2e207c9008910a75f039c9d553ad88aa125a9d5c09d01890ac615982b107494ea6026805105a14e9e3018601198d4e9636d81cd04e54e8e3f987f11a114e860298598a73f18d436181ed05254e761e4939ca6b716ec9ad539d878e022a9cdcc85090a319a7d7d0c11f5e0cec86c53999fd23b842868fe4a0e73d948da850d2361403e027805107593c6678c900f032241ca9cbd07b202e0644790484f8fde213a9cad20312a14e4631487050f5a4e429c9c247271f10ac9c7539183f2196a9c7c709134f1fbc4d3538d8f061b5c403c7ef100d228e4bc88a2a71700ec020852f0a094e262649206a70f10349c2c03d007e1e4c91648098fde202290bc247242d4e0e0f982d905514a563018a40934f201c94a89a6921f25e448748d38be6205a427c84f11a54b5e3f792d7100d4d5e2ae9356a7030cac3bb53798f264de29bfc7f5048e108c1f14957807a00fc18d840d06dd22fe1a1895712f222fa9bec03b007e0bcc1268292a6f722ac46c5233a4661d5a9bcc03d007e0c649bc48a5935222929bcc3c506d94dde0e68dd0a6eb086c6f75351a6a201b29b9c06d26a2029a9b8c71104ae10dc16b536f80ee01ec17d536d8e1a19a2326c62f0c9925864b0899112194dae19083a48c9b1e44340864ca6d325e44ab53678ff21ff415e8444a6cb10cc5df53638e02196242ac98710aa01b299bc527266e01b299dc06d2676073a9b0c9551322267a9afc15101154d7615b821090f3265443c535b8b7a022a99fc15b267d25f64ce897d0ead)) (q (ReplayFast.packedGroup 6 0xa4227bc6f309df1e5c40943ab89de13dc36543a387561da41d15579828a03dc2ba8124aaef225c0fe553f81c254faabac0f7022955ce0df81ecaae3191c0f6556f8b0a04baab6c397071a1ddaab5c861014555a6a7b8114aacf192423c556581f20452ab1c591092955864378114aabf074caaec1ff112e2232aadc89510e9556604780c08a2b12842538514aaaf025407080c4aaab1dcc3b283a890331fd4aa9894d11b226bc40c55538e961d4caa8d2ad2a9f48641f1554d845e07b2aa5d2bb100955261b5836f2a8f08c40f555458f6e0e9297fc04125fd550e3fe87f72a834d645c88b1707fa2ff2a9fc095016d54f649c87ca97571e243c5877d175554ee58a840117f5339e29f853b19cd54e634c92acaa6f22dc4c5553586224882a99d3610c7154c63a783e2aa5f034406790caaa5b055c1ab83d8aa5703740698f129f6b00d401c80371f6954a62558e62aa4f055c1b755258ab604529b3c0e5057a4d9c9005523872204caa90c39102a20f5a677c6df0f0a201a5ded521177a1e3467755218efe1e045d7551fa7e22022a8ed3b50b35546e3b487750b355466086802eaa2f091c1555515810e0f5a929c4ad24a5544e49c89acaa2306cc0e7550f850607aaa86c2bd01ca0bea596c6d70dbe2cb2a85c7fd064248a2a84c25107e9541e3b083f6a9e70c84a795505829e04caa81c0e3018d54060c88f16a9ff0c841d354fd84ae5292a7dc77b1011523e29d948ea7ab1e149ea54f98db252b2a7bc86310e553d603f8302a9e710dca78c25707f153be26384eaa9db1e7440d54eb841a0eb2a74c6dd1015539e35285cca9cb0c241c254e3847e51eaa70c25108220fc2a6fc1230709537635f83f8a9b710b45fc54d98f3a527aa65c94510964c644d894caa9af070c31d54cd8f3a5332a6ac4bf0d2d534e0e6878b0c755346219895ca99f1ab41f554cd886a206aa65c42d103a206c353874f07d5532621a94c2a98f1d3c40f54c587fe2602a61c709103953063c28808a97f1e7c4bf54bd8852091c4c254bb86320f141b454b9849a0a52a5bc24d05a552d606a80a6a967059c1f44b1f8dba2c7a598c6d70dbe2cc2a58c53d0b9d52be38b843b105952b6232863ea957079c1b754a9881a529e18d944b294552962069278a9471034a4054a1845e0c0a426c4c90e161462357c84d0d5d4f763cc93dca93f2014456881aa93b4edc1fb54258f225092a4dc6a90b9952163c386df2909526604a802ea92f1b7c40254958e02520c4d6923896eb1c245ba549386121e1ca4154918e0e48e2a47c123291b16942bd548b824612142bf5489829a04b2a43c1e70c9d2c7e36f8b1e91931efc334438391920e0aa42c4031019520e31487ad12fd520618d83f2a8ff1094611526b8e1649aaa3ec24308024c5aa3dc0bf0e160aaa470c8e110e2044aa3cc8b7133151de1889306a8eb048c97d54738d920a52a38c4c9017e1c2c28b546f82a604caa36c8c10ead51ae3508816a8d314dc3115467a52e1742a32c15b07ad518e18d836aa7d310449f45461829e04b2a01c53b2805517e0f3945d8dde1952a2dc69d100951662078812a8af133ca17545584860c2c1f454538de6514620e8812a89f14ec2b1544d86361ddaa25c3f704ae111aa24c84b1362206a908c79d0ef64842a23c9ab288b212440254438dae1e0c4025441816a140aa1fc09b019150f61289278a877076c14854398a7a509aa1bc4cf0bb150d623f8596a84b1ecca1254338ada25faa18c45308e950be37a80b50a01484690885cd0d3a1a9440288ad102d50b63c6897ea84f1e142f289a9242217344d59426a5b74b6c2bd542b91d6245aa14c8050d32205aa13c6a5102d5096339941d8cce19b4358871525a650741075423915a201aa10c1bf03d1507e49189a2a83b06ec327541b889e1252a0cc17d0af50f96403931507c9505e4838920a82b1dec3d085a5240e4fec49f54138e261ee425884bf0ccd50463a98984a81f1b5c3a3540d825a008c064540b845a083aa04c9a31009501e96785cca80b119c47b806ca80716942bc54018efa18e29ffc9910f924ff6492898aa7f724e43e453f98dda11cc91553f78fe210b4185881f27eb25f44d553f3875e0da29e7c6eb279d4fc6424898ca7df054409653ed84721a429f5c77d0f954fa612883f6a7cf08e434a531d881a0fda4b2c235079d24b6264853f12be2594967931d125a175428c81910afd4f96429889d03f54f8e45a8852a7c3095c1f851bba7ae174287bd0f720ca061c8dd53df90a622d4176529f8db24a7a9eec1e706d14f6e4d592cf12a94f664768466a7af4a5c40653d58dbe20324d4d2cf109226a29e9c415087d4f46092887910894f3e3ca922aa79b18e42b1892312b14f2e36e8804a7931dec9dfc6dd0bce4d749cfd29710094dce07380c6a6c7243c4a0535d8a7e179c9a1c4c70b994cfe23f8658a65b08dc34853278a7a4c8e26485cca60b131c2e852e18356069a959c5990b2e151c09652a78c0a150c2ec529f88ca18e2949c24707d54a3e07280c6a4d708fc4a65253889e1262925c5a50f9125562638954a47700cc9b952358ff64c8a46ec7f511b924163f98904a41b10a490652218fde48d290bc2432475480602693bea3ff18bc9cf51fb8c524d0a4d4c7ef264d267616f92a6932f1fec8fd4995807e49aa4c8c7ab2609) (q (ReplayFast.packedGroup 6 0xa3e14786b9053155e62c28494aac306bc0af487d8aba1124abc887d08d516b62d6956112615bee3248692ac8b59142d556f982ba1fac1ea528d84264a3433356f7897211e2b7ac4b309315bce0ae87eb097e16fab78c4b309295bbe22784ad08e95bb606c84df01495bae04880a48017245c48a88eb2662002c243c4a3090d5ba611583ceadcf038c06256e5ab4e04bab71c153025d5b862588494adbf221c0d656dd820604ba1c9c39307161ddab6dc23324a95b6611c83d88017002c05256d7802a0074045435d8026006c045434d86ba0d343bb56d58946142c29256d389ca0292a7ac45108ed5016025844928091a3e347824d29e95b461a681ec86bf08e4349434f823a0d3c1af877681330504ab24097812e02643654889806a06b4443888910de21540018114ad9f192423b55678972559ab1fc2272c7d4a061ce928090af00d442b44f7883213dab66c45308f50ad615a82c10d95560e07c85612b055b2e07c833b02255b26259866327595b1e3239282ad8b054c2c1812ead870124b60c85311a20eeab5fc02d03d95af607c81450ab64d5608a93550b555aee2c5810b025d5ae610d81b303a55ade11c82310c9d5ad63738502ad67026c15a80c2ad6312b4a0d523781e648dab57c03909524bf2b56c5751b29499e9338979074e084ab51c6c32d455aae1e288f4ad53013c0289554ad4f4d945ff842517ad4d9621693649ac335746e68e07067a3582b52c0cf1a9d5a8e14b968f05295a866ad81451b815146379875d28a1029e06c80a6ad3f0a84174569d9c9a129c7315375a6ea3772b4dc33d2a215a6639d868cad2f05240a08d6cad070384b415695807e00ec14b569381aa5a4604880a2ad1f18bc31a954cad1b037c0688d4e9abb5a346b283371ab95a3619c833b1ba150ae224942aaa4f0f44a9383d6ad1700e401b8dd4a67706cc99d568981aa0374693568781ca0af4181568586b623d269ec049008a34f2b41c09501855a06701821d1bdd59fe07c9356acfb020403f83d8acf7021c04483d8ab5b1b3cad656798a1615bc65e565980ee5962a15c56f285559de2518850acbf18bc31882390d26021c1ec48f58c5e18d4b2f487d91ea21f2b3ac04b008e361ab39c7650ee218c431984970b3959c635685d2acdf18bc31a823303d94f3636c8465279959b66dd855d1b8159ae317863308f147fe03b808101da03cc8ff56698bbe31c2b33cddd1ae20cec70b56658c5e18c403a80730d21598e10982cea7c74f8c1745661a5060b3ab2fc23103d939a672a8e690aea3642b2ec239079d596e3178631010e02143485659810203bc07491feacaf1074b2ac7951025594e37d879d2559521e3cc9486a5f312cc97c5287a50e16aaa15c4ab0a16121ca158524aca3214c468925cac9f1bbc915564d82a61614098564b820604b2b24c4b10b7d4be611692f8ac8f113c23c564591ea24d22cac58d0b2a1ddab21d5a70269115e22b849cac8308ac109528b829a4a2ab1fc1bb03d12ce63c38783167158f60f69283046619a2a05c66f2816199ab1dc655046648aab1cc6ed08e21952b1bc6f5052d58d63ea87dd0eed58ce26785dc8bc31dd42f049978d92096c12e8996ac6314fc2ea562f887247d2af3c4652bcd509e29e85f7284d58b63d492acab6f56dc4c5562b846207c2b14c98b0f99589e36f9625a846205a4c8c6291321588e0a7812eac431dd48fe83f8ac3f201494b9322ac3b2014b0dd3f10f91586618487af116d502642586d12811585e32c87c908fe168c2cb56158c1620b29ffc6fd0c524ffab09c151026558464928998ac1f2684b06c94b0e3d17862ec84d50bc1582e2a1859691a71e9c469534f90aa4d3ab04c6ef0529581e19b863aac0b17943a3560388ba18e2b00d3fb135957fe98c89b3255957f6302927aabf7571431d55f9845e0beaafbc0d705d2028c99888aeabeb57143e453fd8f924ff432c55f3a55a1a9c1f14553917a24e44bf83450aa61f32af8c7cb127225d2af7c32107e122e64a688b8abdb50c423a844f0b2d57ae9b48940abd3242427555e78c72139c484c90912b1579611981f0abc712e423e55e18ce61fb2aefc485257e17f44d7890f0a25577622e84e6abb71fe43de95d986321ddaaebc24307c5575616c8720ab5b1bec3ce95ad25594fce4d789ad26d224e431d87cb03864fcaae9d5bd135d57463028596ab9f079c3778290ab9b253c4b955cbaa7a26b2ae4c63b2b8f1f2cae2c94f1319535e9b494d6ab87480c95655c1863e04641b555bf85320a540ed8253005d56f64a58720ab771d9c3f655b98f6e0f1493a55b7a406205aadac78707fe201aad9d2b7102d56c622e93c4ab5f150c91254878dde521aad6d2b70e3d1f7e3c288048faf042408587df0fae1ddaad5c2a703f556a609895a7821604243bb556f82a655ba282c5050d6e13f2ad2c31d06460f3aad1c32704b60fdaad0c1130776234443a55838942112408a958308cd567e377864eab3b00cc06c8844ab37190427984768cbf197c24b55998d721b24280559786b60472acac7990ca9564e2598663092d5646025804720b5563e389882caaef55dc446558d88ce562e47b8866a9eb0214a7a5589ab060452ac3c2350605561635886bd0a01560e47b8876aa971b44aa5558181120c0aabfc3192a8955f63e08715041a19a2abdc6b70d92) (ReplayFast.packedGroup 6 0x1ac435e84fab00f114423d5805846a0f5ac01c4b708f160063c486cf0a7a119426386392bd6174ab97d72f07ed5ffe37f8720affb19ccbfdc7b30cd15fe67ab90db030a40f2bfbc1df005d5c9621b9724afeb114423a544ba8960fcabf9c06d11e21492bf8c7910ce650943278653095a113c3768474afdf45547e0855b22a55fb63d085a50f995fae0ac811cafd3014c249802eafcf08ac10857e5ab9a534abf1c51b0a0953ae11b8304a30b1f04a754e159c2a384445b5031a31e40c42bb9184a31b46347e6855d23015f8629e85d29f3f03cc1824d0788b2153267fd0970ab63e7a66cccd91a0e17c467f57df8eea177abeec2cf26160b5a938d27124fa1682bedc02701895f6610382d0afaf1a54327563bac761a5491557d5af96022425c97d4a5a74b4c10857d583d2193abe9c5050a02010496457d1931a5f3e3f9853d12f9484e969864f24261952be6c3d706d94ffe3bf93feaf971954b1d81e8a80f234c29f85f3280e26aaa6bc77d0d9e574cb2982d9135e535c14857c9847212cc34b53838e1a1d049c1936ca877093ca1d57c7a6d2252c31d826b0e415f1618c81db2f755f0e106978f075a0e9401597c182a204babdfc20d0f820e941d787caa6271c54989527984ae49e2bdec0c901360fdabddc255040e0702bdcd57d23f212cc99292650bbd5ede35392acaf6b1b5c3c1863aaf675ec4127831d03b6070415b957b0bb95ec6bd685db0bba152c26a802eaf5f082c0e057ad8a92134c2ec57ab899e5ea605a86f50a055e9e01f807b007a01e49288366a8cf131c2f394672885549ea938368af4b076c0e057a386364fa2ad8c52f016a566428295b112d548f6298923caf431b3c9b4894b2f02137438f579f89a61354017811902e94c5e4039315262d1abe26486af28f55e76374979b84a20a42bccd5cb2ca55e5ead193e903d5574e37d86cf2ba6594abcac715041a4c4abc9d3912ee326643539770af23093437486ca91bb17ec0b3881d10361a9c352874d11b95e3e8fc96f12af95e3640388ad29a15e2e90f88ad29915e263c59784abe30c841fb554d8dea58dcaa68294a377131c2f391baab8b57c439054238db61e2cbc295c529a54e46a1192aca69b14cc9a643838f5a07e41c19390af0f56d498a94c4abaf0c2c1fe95d6af0b0ecc3d187caaec30c84bb0488982822222a4ec7fd2939511e3689446aeef1b44bbb564589525912005c0d90015506e256941a8b5b05142d65405894250121a7c157069d56860a195a0925b17e449654958fe252529dbc7fd276d4ee602993b8920b131c482520d8fea4832affc7a92bfd58e620b9638a89f1e14a27487d894a21f2b8dc79d2e35577e38395deaaa71a84aa9548f8f5e523a4cec6ff133926561138994aefb0c44bbe562d8df658b299ec04f26795b2e0a196caad37086cb4d49a98bca26a2bc1c79f27d5228631588a0889b18ac22656578dda595abb5c0eb2ed55d9e0a99766adf708ccb7d575184665d42acdc4bd2b3513be20d84eeae63103cb985571846655c2b68c2312da15b760a696dcadf308e4b7c56cf89725b3aa88c21b2a2159663599658a3ff1acc8ff57818d9e5002bbfc6eb2cad5a8e35996a2ab2f055cacb465f8966197aabfc3c52afd26463818990aac712bcab15559819a5562a87c22f2a1d54be069952eaa57037ca95552382a2548a58fc6d1163d2cc63688b30a923180ca4849838f4a260a4bdc7a512f525e6114897892a708d44a956b381ca5acab23c4ad2c8d563e3dc958ea8bf1e64a2f53ad895e4eb2330c4ad0cc149a601f9268abff109caff929caefb090c21383e2aef706140c48f50a88f511cb165745863e5d12bbcd32107ed5ddea11962ca5234a44a3d5355828a4d5291ac4cf24695dd617994b8a8e317e4a385773a63226944045771a4620f8ab1cc79903ce25acb1c8253049e00bc18f811906dd5dbe34c869f2aa15db63e0866eaed708bc1418304aed308bc0f457678b0e04c2bb2c4752e0a11e2bb1c4ab01be2112bb0c4372ebf4fa417d575d8de2204ab7dc4b92df55d6e3df866caeb3011c09f885483a306cc0e857578f22193aac5d58b08d15d5612c82c927795d4e2da8598aea319240f6552581f20514a92574f8dd21d02ba6c03911e62154003846690bf217c0d6574b8d621afc14857499166222ab85c0ed2e1548de11b9236ae8f13d4b775745863a00ba99ec14f26795d0e253855909ba5916b228466a89b1ff4a265741856a5cfe0729200a89f17a4a2744e7898a139ab9ed2b90e495cee31986310ee21d942cb9739895e125a16ac2d5199217e467b42d58bfe17d466742cd85aa1afc16657378dfe0aaab9ac6290df2259ab99c6732af959563759654ae6349e43cb972f8d72204ab96c9b310395cae7c185751ee95ca60ee81c089fb13f428086ed2c8d5c9e4d093690c7d5c9619093e0ae475aec2ef57218a86182c2ec571f8ec20e9a9ffc7ab0b4a4ffab8ec6d12b695c6e3bd9624ae333e0c8f3850d23b95c5e3868666a3f712148fd5575827255d2a0dc58928355c5693b96bb0eed5c4e2c8812e80175b54285800aae2305441c8812cae1f4bf449a85aeae1b03749a7570b89ea02dab84c4e32e0f023c06680a4ae0b1bb4327427d84fa1b2ab81c50b090d5c060d981faadff12d427a8474aaf300acabc56fd8046031214cc0e70189)))) (q (q (ReplayFast.packedGroup 6 0x10a4bc359658e261b2acb1c24308520b7ca3d59618bd24f2ac41c3233105657eaab82d092bb26b44ae595d849a0bcc99595570529656eaf1847d096a1d02cacc6c909a61354b4a802eb2af1eec3bb5955a62a25babfbd8352fed654e36485deb2a300fc01e836e90331c1c2628818ac2b1eecb0a594fa7b6206aca6c3f90ed220b2ca5c9a3279561763df949ca78f241c9b486270db261749e352c7a58e2552ca4d653272a61f2446c83f111a073a2e7c1670bf6532c2e759478bee4c9aca2c97f259e526a3abc7f10ead63463fa88d531a1650e2f99438b2831c24956536d8f824db2c9fd7810ab21f22ae1d5c3133164f646b993c8eaf554c3ab897f263264f64d695f2b2774b54c3189aaaaa71aacaa95939881a5c92c9bc1672996625abb9d773130164d638892eeb267591c2cb59318bf650e2bc8c7112f2164be11482fab25b24e4925558181065602c95c7f90e2e496a2a9c553133d4e7e2f2939f31656346c68897cb25319c43a05927817e17fc7c15925882e647ac47c4cf244a4c242a4854b311e1b2ac91c31b081a6432c90cf63208e0614871591f85e6647612692e4b233047cc8c591b82ce6052c8cc3af24e9645e011807f016d645620a9724b2276134281591185b2070c147590f849a25aac86c43b27c1642e18c811b07860daac84c7130ccd641e3d09905aa6e492ac81c4b708f964063ca86eb0ca960d6020803f0ca95fdebfb9834b1ff1eec2cb58fd81c64802c7dc54b244963e62979456a91b14eca4658f78a5e63d637398f3899e1402a56d361295963b6c76899eb1e3055c08e58ef84ae4c72c76c9392fd963ae3e485590c7163a6314870309922532c73c12b0a8e04328c6c0b52b324632c72c6712af952fe31494beb1c71c4422353b78f864edac70c151260152aea43873b2955637e2f485e5196d63762809839b072140ac6dc6c10eed63663da879306364edc98e58d7882e4f72c6ad7450eed634e30a942eb1a31aac3a983e2b19f146c31158cda352186486d57bb804a0c8cbdd8207037a1af4bee531384124c4ac65c25707f20c9c19497df0d7a135426997dd00a200bac64c5e529615f862f297e0ab771d7cadd531d86364c72c63c4a92e1d63163d986668acb050c2b258c3898a2532c60c1911f0d62fe2a787ccb17b1c2c4a658bb8f921544bc058b980a2014c33758b78d920a4ac5ac6f90e4154d63d19534b1671794c5558b181120842c57d8a9133e2022c56c7bb0c1252bac55c5f9264d62a63d198a889d3131c27458a98612154a9a0d3410a49629e20892ccb14b06ec10858a38df21e7c32d58a1881a4b32c4fc45d2fc56276104843eb1170c24c45485b90b62232c4dc0f9022523ce01a80390ad111a648b88f308d162663cf87caa9bb0c8421c94dd2c5d625e0b3981eb12b1bf439058938c2a14acbd68478b0cf18a4c33589186465eea9c0c02b005a4e02c47c25904aa00ba273c51d09cd603e3c486d3301e4a7aa5dc79329754e0e3e09382b11b1b6c31c54ef882e02d4acc92e492132424a7757d18c4e5f4245dc563124622eac45c77f117a24e42a983450f9a156c70858898a861ddab05c6052c15621e3818966a9df178ca7754ab882e1e64a2f948703ce52ac9ee96b709720a3c057926cb10b00b423897cab1070c94017524b8efe492ac40c7c10cd95fb63bf97ecb0c71dfcc31587f8dfa61bac3ec4652f0161ee23c8504b0f308341d258778f8208341d457c9aafa5f248fc58758de213bac39c4df1fcd3b2e8f284df1d95492e3d0924ab0e33ad426e8eb0b0df147438f586d8dfa1b3c232851d2f0261aeae6871eb0d354fc0b945d391ae174cb14c6a912fd385670a9628b0cf1eac4bf533f92c64cfac29d45f30a658e412796ef281561960f983af0749614605a909530a1618e314879f2f9d5e9618e97a4b0c30f4c4b98720b0bf1c4c3dc8668b0bb08f44a649458fea24fc4a2897f26321aac1f545538efe154ac2dc4b708e961660ee8290b0af4644c2ac1991e9d60562f19814925b12144968990b0a758e4c0558258c0e5ec28c6c4170dea02d44b5969502ee05e40f381db0c420464a178505099a4b2403a8478a12b105c0d7811b30493f2684a8fc92319614637a86bf2b0a58dcb4a984f83c248f2bd2c24f2f49613635b86c9052d612ec08984988ba1412c23c453306d602e31786ef28be602cc1b5845aaae05dac21c2550412070227ec505095a13f2c20c03f00760a3ac1fc717087a47d226dc4db0e4960f63039632b06b5654c1a864eb077114cc1a548d8f425232c1cc52b08f160dea2f9487306b12e423a54ab8f3252aac19c46530213ae68c484df1d7149663739258b0630634868582f817e17e47a8582d898a13aac15d47b303e4b3c45358298dc22532c13c23505f545fe0ed8296a12b46342ad856122fd33fe67f9094aef73c8480b819f21f13f2ebbd98269f933f242ac8fcab04f4364805819f1e295deebbd9035031a3ba2c12c0b502f5608e83790d9032a402aa1ec40b287960860be902ab03f14f42fc84c90ba94bce37e92f2b03b17e44aa581b810201fc1eb581984ae0fd2c0bc5db0bba1dd436483f689e313c427c86caa9e310eca7858158a7a6052ae4c6cf2b91605626385d2b0270e14461898ab0231b3cc079780b003178cc00580fab9a1c82c06c8b712a1602e22886cab013) (ReplayFast.packedGroup 6 0x1ba4d00844332ba2d1291ac77b135621244d68939084e1e8c18887990dde60d43e583af246a4f742e495c3149a58e461452358eae48d29eec7990dde60d46278a5b32c258e46165235a7ba1dd491a9225306d48d626985de97636834aff83ff0ef626ac42489af12961d5c21387a3062227cc4fb8b832b8665845c38b7f099e515c37a95390a3648d440186bf0dee4b94ad7852f05b21c945d85a0f889e11daa67c8d5259e533ad06da0d0f4631643bf99a6b41b6834633895d18b16836afe8c72b4171bec38f4b218da62c82d04c26f2bed681e3839828b2531c34c945539884e0c44a9c5603ac0613eaa9cd5390a72177acd7c4cf28ae5eac25a847908a6177a1c4c049008e0e22aead5d52b9d25263bd99af2ca626b449c89af26d21bec3d195d32f3256b4bc095532f42037c1db83b52d5e25242f55a05884e594c4d68939135e4da43d183110fea189c3be95d32f3256b4bc0955312fe037c1db83b5095214fc94354cfa99e1752d01c6d70c7d630e36e98c2af6f189c36c99f48b931b742f3949f279654e42e48999240648c4bdb5a01b3ea130c2ef59ff880257fabbec77d084e594c4d588d5135e1bec36a977cb3eb1fd43848247129964f63fa82430daa2532bbed7c72ef9554e3be87c8a7b74f6c40f475787f61d5caff9553327a67d45c8593d87f6109c18887a3327a67f649c97858f025e1246ec3e724322372aa9c3fb2bfe1d5caa959fb849a1c4417982ceb3f34c644d988db109614fc2f9881f0d4a1752cfbcc4933e231cacfac417162d67be38882d0abff1e8c3bd929caaef06ccabb81d28eaf106caff87570f0267baaffc7570f020fec12195ff0e0e106c5c059ef883a2bda3abd9ef08361d5c5c159ef87f61e8c2138311327a24e4bc25553848657fc40cc70718911d5ecfa83fb0efe67bc3d18311084e1d5c29e8c730a76554c5c8841718ce56bc61b83fb0622109cbb78b170486206462459f588360fecaa9841d07f62bdc12195ff0e0e2e02cf9c5fd18b967c638385f7103d67be3d1929cb3db1c1c2fe881eb3d7037c42859c382b205ca5b1c70916c54a7618884272ede201c94e99d2850b0934168427984f20a143654b638e0e2d8abdbd7b707d533f6390871f2ec61f225dcc70d0cd5124633c87bf0e1a12443334bb1884e0c443f887a30efe2ec45dc8cfd076614ecbf6898d131625f490186a125592ec621399c3176122ee3138465117562fe1d998beb3d322c4174495d88662572ae6c77f327e5734c6743138c5a0c4c45b58cf8f921c7c2d198cea9c70b7ca7159e78156134428059e18dda4b24cf0802eb0271e8c1d98309302558261289608976325745d859e5829a04c2cf1c0bf0c063d92cf0c47109f50f7e424945b07be2022cefc0bf109953961d994e4b3bb094417d59b78efe189ccdb59dbaa6e5e22cecc6e333af1e64bfb57e592721dfc31397e4b3ab0f44aeb988b11ad674ebb79390ab8714f4ae1529d93321a9c918929cb3a31d642cd59cf915a510acdfc31107d564fe3bf993eace30074cdf45d386221fcc0b399a50ba659c2ce6c1090269672e200947d262a2032ce4d9a5312d48ce2fa9232ab871794a9cd5390d361a84ae18804b027604cbf659c78efe1194cd5548f8d7a0b424aed48f0c0224a44ae58a98fde1dfc1d983ff2b6a4c5c4cf86ab315162ee36887ef0efe2014a3c89a1133e4da449c98bab2eb65d491a59c58df65ddac7dd8fb0269670e1ff9552afd35fa4337588b8f460eccc4559c18da22012cdfc071023966f60e695c888db14b423684faa8f3189ca3c9442b377010401d8502b37310c4ca059058efe6412cdbd80d30f9661ecc39652aaa70ecc21383110f3a1fd4c9e955331516626cc49652b36b090caff448791f2121aa47c601291d526e4cf899912fe24eca4d59b38c52641acd8d3cb115a4afa989c25526255116a22898cb35f1beca235985848e6612b38d67107d562ee3bf98ba8aab1554cd559ad84861004677931507c566aeafa9780b0531314c1459a98efe4a7acd3c5fb2467109418887f50a7a059ccd285d50d531ab43549233130954e63f7897d12fe26ac4cf9538b34b109418881671289668e3838816b3431e7497b599f8df6234aca2c7f3102e26b4ca289aab33b1084b2959078efe14ecc83599ba4d20ea2cccc30b068d665e4c5924ab32b036c9a75993886a4ab2cc8c42d2bad50663009418b31f0c2c3ce955188561c241239550b31b1b3c3ce877f135e26b4cc4936912720cbe31d832f0f95662e38485fb258d17364bf893f0b996626313879d0fe21dfc4d789ad26d224e4bf2d8bb12fd5c8637f97e50e4158a60b387f5297a251446b96290ba95856b0a86bd2e41661e4d588d52bad661638584c512cd623e38887fb0dce623a902c40132aa4f524d2c1670bca481446d931910962694cc258bd899262f2cc2c80d0d3a5f82cc1c6bf05296606384971ab2ff1b8c915597d8dd20a4aa9cd53910090ee63bf85a907721f32af9d203246257cacbdc4d50bb165e610397dcb2ef1c1c3018816b10f18a4c4359758d7e4b9232ec7010cb94e3e20082430dbe4e3aa2dd2cf1092516cbf0579386165dbcbc995b4b2e710acca05971844a5942677c40119dd5dce1ff9772b2df0c2ca3c95b4b2db1b3c4a6596b88f61302cb4c0f92b415f5e91894b2afab07a4bea97d6b2cf)) (q (ReplayFast.packedGroup 6 0x94014831d03be52b4bfb86b9313a0702a56c7f9099e1bb43658255087d4bce1c4838518d214eca9b85d30f461f1418887f525e6324c41e85e9187214bc267942f295a2c62979c32d083620e497955378712174c45dcc750bca178c64998751871174ea9b85d30a760e1445d8b84aa6f54dc2e987510efe1fd41d983ff315d22ee2e9853b0a7a0e1462e95370a7222ec3d1831114a629447328607317650dccbd97b12f5a176462f80290d6e675aa9bc3851176174c29d94169b1b20bc41a8c8a8ba71dfc6c687a30fea0c44a3c88bb0ba6267c41a977c8ba71dfc2e987a327f5174e45d88350efe363418887a3070a22ec2d295370d3620144d0894b0d4218a43fa94790ff21f141b98c6318be29445298c610e261ee4ce58b0b0ba60f44c688b848ba7105c2e955378fea51e44bf899f27962024a4b83ff18be29445298b85185658e45854e65906a318a6c6c8bb32ba20bc3fa83110f4654dccd98c85070a1f14c828e65282616fc0a981231b1965762d2953791760e14a0bc82f18cd22ee1c48385117614ec6344e15a82e13aa45dce15070a1dfc1c487a306221fd46348c390b4a22eca9b995d192554de1c4838518d2547e3bf997532c13856cd78389070a669c1888e1509b21dfc3d187f5192651e4a8f9537336f65d467759af87120e1463459a78b4a31a270ac77f0f461f141b9987518d20f445c985a51c2915f602580470af965d6c96899eb2bb0e241c28c690a761e8c3e283110fea0dcc375990509de0f445c998d187663842bd9c3fb2f6562fe305927ab0a71bacc1a57d180f600fc01e807907ae0d9aa56c425335948d6c209974870b57f41c245c9acaa10942e44b338d6e204a2e4c3fb29590e16599883516660e14be886090bd217243dd831107b60dcc52d8c6f185a1b4491a8b4908465e1ccd68b87161a105cc28843f105948d6be88b330b9231bc36883850bd230b452b8a5b0c121eec3d183110fea1c5c4168421315266b45c38b0d049a105cb1c92e5187e31ac16c86fd0aaa1564c0845558efe155491a57d196661724639882f166554d605a828e870b54d429c8b330b9231bc3bf87a3062218244178c7331765df44d0899f120e258c4638939070a31b437c86590f9211fc2d198fe870b2ccc2e487a3062262ec63586d10f761dfcac78421335a2c343e4853914ae296c3d185a30aa2166c61f811f09ce0e1461683b32c722e1aa9acb330b9231bc52b8a5b0f761fe43bf87a306221fd41b98609105e31cca3c86d118d65df44d0899f129625fca4186a118da1c4cac78421335a54d458683fb07fe2e1c2e9d5d5049a614a2e4c77f0f4614f42e485e50ba55df640288092796525c36883ff14de29ac63c8b8d162658e461945c98efe1e8c41785c9189157fe5c68b3505be2bdaa9cc3b31669547e3d183b307fe547c3e64b3387122ccc63a8389263e14f43bf87a30ba554de5408a8518fe30e45c996391631174e21285d2a6ff0c449bf531f8bca324a45dcc7f117630e270ac3b31c2948d631395372aa52cce41c84250efe1e8c1888b33295a4c7c29e98d1131a48d2a56c3890f8a1fd41b9841d08362e4ccea8b18a46b1dfc1c487a306221fd497983b30f952cce1fd923516664c7e1c48c7496670fecb2a877f07121e8c18887f50a7a4bcc1d983fd0f965f4459952f397265954c3a8c7f191a66dc61c5235acaa1dfc1c487a306221fd427b8c7f18ea2e4c313853d33b51d5e12383e28d331b4c97945c98a7a67221c4c5c91072109c3d18389255a1c1cb298c448b93109c3d18389255a1a64cdc96530eae0c4491a877f0b926834aff99ff07fe570c5868b4918de2e1c12699250dd20bcc61682912b9e65840e194ad18d517261c4931f0bde1774d0699ff07124c7c2f784270f464ab438399b92ca61d5c35b8b07188a29145208b430b920bcca1d97b0a46b0e2421387a3255a1c1c61d4bb185e65d3a2e4c4270f460e24956870718922e041ff95fe87132ec43be87450ef217241c489af0eae1fd4bae9655161e30bc1219a0718812ec691a8bb1071226ac4d68757084e1e8c188965509de1adc37295392efa189ccc497cf18dd5df6cd38c6aaa731e8c18887f5254e177c29c897f0c4e4f76c968c5ea46b0e245d885c90eae595427786e516123144bbe8c54976317241c489ab11aa1d5c21383111762595491a998910722c4caeb8b8ca46b2c3caeb8b8897632c24aeb8b82929318142a199d1102517261c484f707121bcc3ab85c90ef2204a2e4c389135a24e43ab84270f460c443fa96550b9220e44a48bb10c4e66244bf98bf17192ec61b9881507b6110c3e283d1084e1e8c5c48c7918820ecc37d86030f9a38242a793f692932e0cbc48c508b930e243ab96550f8a0dcc1e88427102a0c441ed8839088645dc1d98b83171266245c643899356212421387a3062268343bd99ff07122c24ae19961161a2c14ad7895d16150e26d06877b06221e8c21389ad118e0e244d793690eae2ec491a89490b92570c5238c2918a21b5cd0295b118a9252691a877b135621244d793690eae109c188894918d6313c36b998932c231bcad88c2c929348d4cd792350ef626b43d183110fea25246178c290c4e25fc29d95fd185525263bd83110f46109c4d688c7071226ac42489af0eae20543fa83db06e61b74cb08c510c4e25244bf8c550a72) (q (ReplayFast.packedGroup 6 0x308636781a897d31e74ae599a091032fa41c28c2083531c84c0889750ab224e4aa941a58f321e4c3bc875f0eb266cc0d48515034a17a42f286d1187e31c46358c2d0dfa22049258c5d0c12563c4168c6d0d621af43cf95cd0c42187cc9984fa91031b444c9898d12962124390880705b266ba0d2c7970f261e64cd981a90a2a31f46478c4918e6189c36786fd09921fcc0d28609282e492c4c9898d129a4b3c11e9897294a2ff20d2d9b30f2e31cc3f9875918921b3c53d8a770ef220b435f8717294a2d4c0d28bfc8a2b20d46c685e518dd06a661d99b3106a1e643c9879718aa314462b8c59189e1b4437e86270fde13240d48bef287a5294c918b09047a2d1416f9860835317e426486fd1496291c3ac87790ec2059c0d28b450e2e20b43048c4d0a7e1e842ea892d334a314cbe18bc6834b059c2fc84c90c4e1bf412380bf085262f44b383d30d5e22044a8890b05c60b840d281a90c72145409d934eb3671d7c3ac86070bb21af441659af92961c7c28d8c6b185a5f1ca778b0c86f71b443bc88052c220deacd6c83d1786286e2e98bca86f71e7c37c865931461e6432b87930e361a343688779100a552c4d0899f26d2252c49c871f0f961f2406f84a30b52286c1bd91be943708740248799065a5b0cbda8a1b32e1099e13384eab2eb6634cd059658f3a64facb0c9552bd653e2c49d4572f5658e4c49595fb0a2496acaec6fb0c021e9c40b591189621262393c6d12f6a64443935909a7be08943e558cb81de0c12c45c023025d617630192e2afbf1e9c97b53bf8be24efab8ec5f3277d537e3ce8816a9370c243c6897ca88b20744d489aaa67722b4b6852f18efe1b442f294452495495e925951311a546ee10d933a9c1304cc09687b52b4d1f8e3f185810eed261e0ca903292130ca41fc47cf81d60c12372c6e70a5e1d022a0d29f08ca24221a2c1f9190d0406bbe8bff0202324c20a87a32caa31fc3be8345263a0fdcb8e8b930ec2204c37286f3191a66f458c43458202324cbbe8bff082a595463f877d0f461ae412884ef16325c745c981cd2b92071641c8c8c822b47f44c34101aefa2ffc3e2837329520f44b8e810118ea312cbbe8bff038a04545aa41c5aefa2ffc0808c7515021e8cc778b9306120d144cf88c7319657f40e24345820231d4bbe8bff31de2e4c5428a81314e487c58c41c598d21084a6f411586e60a6c05f842f3116111c7a3825d013a5f7c1fc410198964bc461c84c50dba1fbcbbe8bff0f8a0dcc2f3985d07a25c745c9810116aa10bc223920f1c122c6493589a129090406c2e8b9306125c749788c390bce1b74625877b150629fcbbe8bff24ae0fec208880d1632267c45e8345068607143bd86dd0bce20344cc893b133e24e43f787a30bf260748dd949b020205942a0801110e604540a287cea4af312c2fc977d17fe095cc2e8b932e3a0dcc3e283d125e230e42f3916d2322100c58c995d0dd20bcc14a979d24ae1c44922995ea4af0bccbce86e904ae0a54c8495572506495acaec7ff32971f1441e59098dde1c5417986710c2a1d02c2ed2f11872312cbbe8bff06e6652cc77831b081a179c26286dd0ef61fbc5aa9935163249ac31386290ea231fc643879932122a1454093230be26174634594ba5e230e42f3877b13424f2ac45c37316aa111c06480bf085e3d1a978d2f116321b7c3bd8a8515025df45ff994b18ea4b34c4583fb133e201aca5d94b0bca316aca5cc5b18964bc458c877b292e267cc458c75133224ecc59588b8fde2a14540977d17fe1f141b992cd31420fec62d83d131162e4a978ca8515025df45ff841104a202d43ff87c52ef24bc441e5935888e5382c94c5f5277d6426425994ab20b5ed49b09442b1db0bcc14952278142489aae7c24d05e6105cae758d1898e2532c5dcc7f315f106cb2a58a987fe2e4a9f8d3f12719237621688dcaaef086cabb446d899a11b2c4ec7fd3269496e3fd925ab10b1bb4c4252598ff64962c09c6e332515ebe3d399eca9f31e24a7c465d8f4a1972b68c78532c14a7e3c4929ea9a70c8cbd74b338db6534a0dfc1bf2da1261e20a83f70ec22ccc4c353f38efa4fcab61c0372d8522fe36d94d3039a22fabfbc6e70e2202d4179824d05261414b7d974eaefb0e241c28c5aae3b0ecc5c955378f726422a56c8a7055d4bce36f99ca8ba7181ca1b45c98d3656d21c2c3850ba64bcc2e495370aaa20d4bbe85e916fe52b46195537985617a4a0b52f38b921fe42aa83110fea5fdc26786070bb21dc4b8e9537084a4bcccd689f713e62bdcc1299b30dea093ccb28b8aaa6f5c742aa83851cca54dc5c257f78b9220d42aa85d3070a5df42f28b8718ba52b4637577d8b925c764178555070a505c9798b90aa6f1b44c5454ad876663b4b8e52f3884a048cc0945c98aaa0e143bf83890f460c443fa8c69172614ec1d997ed131a21244be86270d3631fcada85c9192548cea0b8c688aab174c91985e90bca4bcc1c287a306221fd441a94ad147228f46168c2b1866609430385a5336615540168c31185e60dcac78b05084266b2a56d2f3106a174c91983850f460c44c1e85e50fea295c52d8c5d18de16942aa8c6b2c7266dc5865233a5e6174c1c2877f0f460c443fa83db06e6505c41a882f0b4a29e453e8c8b336615546428c7d0c621c4c3cc923318e6181cc12958f2f5a) (ReplayFast.packedGroup 6 0x66be3848627335e4f1a133c37b19621b5c2f4846526d253e431387ef04ce4f72cd7c40b33ea2fea133c907098a099cd03595f847e0f4a60eccb106f626ac4249443165a1e4c3bc995f183a26ac42496d1271a0fec4d793690dae31c453a8a73186a6284ad88bfb19de2c52a98c81d10361a9ca985993848e62f2cafc793196265562f28c56af2f548c09996dd010a5e5c1b35943906a2cb2c99d3890bca4f5a4a2c9450ba95ede26286032f6e64664d794c8b1df14f423285e30ad161e62fb92e2a98f1fc438384c5129a23644d794c707c55f263c98c7089cf1b3c2f4846509ce5b42596cb2d102a5e9e3c9879710795cdea648b50ab971e9cca154b18c4e1004c9e89a127194f763c98c46a6bb17dcc9b533f8df62072596c793165a311a98bc2df2e6d4bc629e85e52c3d302e3af85d29803090c2009316965b0dec65886d7181630043c98779183a4e7c3af8b2c998717e4b0f4cb18f261e5c647492d8f5624b2605c7970f26302c6474c99b2326072605cc0b1839307e30394ae983b1e4c62b4c198bea4d72605c37b0f261de460586d7186a311c2f484652796139e95e84e698171e4c6444c018f2632425acc5e9253e4d844064b2f8fde189c2f298bd1342510a596c5d318e10dee3c9879906f631ea592c7a932612c763d4929c952324ec918920c86f70dec3cc8c50951f267c49c89a112c61e7c3bc87610eb2196cc3287ca8af31c4492c437b86f626649018579165a1e743cc8b4b0c171c24cc9437bab962cb4b68857906f61e643ac860b164a2a4420b8a8e95232c943058b2d2b961e6454895af1816572c3cc8cc295235b446008cef16392a3e3ce8b2f16b2326405f8603299226b449c8a8f25e23002547ca8f15225e94bd88605249632c2597d4572f56425429585310082591c23c802130a2022c337822d0ccd2c96ae58b2d0f3a1e6460f879918d5182ebd187790f32572c596840d2da21e743af860b18d648945488a8f2599182e2f29427292e2c922bccb2d0f3a572c1bd87990ec21d6438a98b90c162bfc20697a7259a15e257fc4372e4a0d661ac933e8c170dec596879d0f321de43b08b2f0bde2bfc4cf89991272480c40b881b0e0e1084bdf860a95ff2cb43ce95cb165e17bca1c87992da22bfc6008c1d2b5e302e60c8cf118152bfeae58b2d2da21e7459785ef28721e646778afe99e34afc5e0d92d13592cbe596879d2b960dec3cc87930ef21d845fa8bc1041a2cbcbdf933f131a5f2442499fb198733bc5874b2f8f3a1de43af8421326231aca1b8c2f0dba17a4a4f860318812cb6ae58779335e1e6441a8c790da22cb463585e5100a266449d98b318812cb6cd7837b165a1e6441a8a5f0eb21c4cc5c87930ec21d7c5978bc12f62176410586c90cde19a40e08bdd896608cc34b4b2f8f3266bc1bd8a5f0eb21c4cc5c98a0965b66bcae587990c0e4f745ee99af0c0e1824ae587990ef22cb46788c1d325a267ca4b97a3165d2cb65ee99af0c1217bcae587990ef214f4a588c191986587cbd18b2ca9631de4a0a992d0d3a267c4024bddb35e181c30485ef0f322f74cd786072b961e649eec5e518d52f76635816729624f7449f460b98160e145ee43df8c160f7aa2dd815286b4a5cb68533f8ec21d64c3c500fb2aa33ba265c5e528b50dee1bd84cb0e121e7480789992406664a807c7990996572c3af96d1185e403c9128c6aa5e307cc4c7500f8f3a307ea138c408997307ccd744878e0a1e7c31485e50a7a1fbc36896112c3a2014aa592f1009207dc2d489a1133e0a744b1894b317a253448f89390cb21c7c26588f3090e33f2668c93b3191307e1bd95cb0f3231dc382879f0ef21d7c3ac8c1f18d6179441a8cd118f2168c2d286d118be20143048597267e2682668c8352c3a31e260fc79f0ef21d7c3ac86070ba630bc41a85e92da231e44d0961d12c6168c2d28659286a317a5edc6bf1059287ea51882b07bf1d843af840d07ee1b242ec437b8f322d2c3cc837b07be60fc41a8609188231dc63c93ff18bd0f7e1ef99ae91031b9cc4e437b943e0f7c3cc837b29fa22021bdd5cb0f3220d40d28c7706f631e250fc3df0f32287c5e08799087a31fa5e0d93317e9287e21d8c7e87bf66cc50f98ef07bd15e6c988c6a87bf10843ce95cb0f321d7c63b92d5135a26ac49488492da20f7c6008bc1183a56bca1b8c190bde14ec2d28579090a302a5e0d4390bee302a1efc84908421e74ae5877917820f7cae14bc1ab9633bcb68879915ff1d746178a61161e657c6354a1fb36666e450f99bd0f3a572c3cc875f29fa307c60e92d5135a26ac42496d1180256bca1b8c190bde14ec2d2895d0af62f0250fc799337a33443cc8c6b2b9626ac4248cef2da20e143cc875d201e2f6c50f995f15fd403eae589ab109233bcb6887990ec21d6480799c92b5e18145478b1d2f8a5ec2ce4c7590ec2403cae589ab109233bc3cc875d3392657c58759c9ab9626ac42496d1135a1e743cc8cb10a761694300857ab2bf105ccaf4cd18f3a4b54956870719a10f7e2f283deb37b1e74c9895cab37366cca7e8799336f10b45fa59b38f322d2acd7c79918fd64ce1c28bccac3b1e7c368961cac231b44c519611100964669b194708af71de43ac8929127215ecc8c87ccb0c3038c06155cd8e0e17dc40b55cb8f321e5c63e5417935e26b49b4893932c9))))) (q (q (q (ReplayFast.packedGroup 6 0x25a6615885918c523a63cb8c6690b717dc5f64859b0fa4d84b6842778bf6180466f427384ee035c139469d84465ed21acd7a1280d099636d926a814f029c34e826510b626ac967932706b21e5c624484790b2211a42dc85b11d11a761ac87970d3a31ca42dc35904ce1e743cb930f102e1c246428b5329a22bfc5ea469d919a23a231ec5a50a7647ea07fc81918e5029e4b4835904ce1e7447480a7261e205c383879716c62bfc66a40a786b223a43af84090f2e31cc3bc837b04ce09944d689af26d224e43ce80a70db663aa053c2650ef20cb41bd8267014e25a41b9879d1356189cbe7853d259e26b449c89af26d21f243e598eb0ab21a7431e85d5044606dc0e780ff10b525a640a94a911d30d64053879717f9239ea0b99a091c71e5c63988cd8ebe1022225c6d70f3a4c3c4d789ad13564da449c884907e363aca21435986b20dec133879d10361de413286d7119a527a1acc35904ce1e741f889ad102e1c1c2198bc487e30d6413282670f3a50e41f884332bfa2f2a1f8c433325a2f221acc0a704ca1d7c1ac844b11c6099c1bd86d70f3a1de498783f1135e26b42109369127263aca4f48e388122fda225c26504ce1e741bd86d70ef2112ca4f881b119b26bc4d69369127263aa225c35904ca099c3ce9439084231b41f8d30f089626b21acc26504ce1e74a1c837b0dae029c313877906b21084a4f881b0bd2505c4d789ad13564da4424938d07f623346378c2d07e21b9c29795b1161a482c2619602919b099c3af840917d656bcc968bf08813654c98e435984ce1e74053837b0ec20d644cf89ad271a205c1fd87070e122d0c9f08bec87e32fcc57f8b4886b31d8413282670f3a50e41bd86d7014e1de448d893908125efc1ac9625102e0fec4d588492da2510ca0b88cd17e631bc61683f10dce14bc3649602919b0fcc5f895af17d50d6638387091685029e133879d06f6029c9ee8358903330dcad78c6686b31e5c1338265014e0d6449c891b085a1e741bd881b13562354cd4924b186e319c1f395af18e517b63af87592ba115ee94f8cb8889724e4954826706f61d843ac898330ca5e0a1acc42d135a53b2090c147035a23341dd40a784ce0e24132879d06f60cb43bc80a706b21b5ca1c8401161a10b4a4f881b0bd226bc4d69417160a4da448f892912722c4c373852f099e56bc27d8b0b08ba1694a46853b2fda18fc2b38121044656821acc42d0ef20cb43cb837b04ce099405383590f3a1fc43138b170db6090c2258951253e623461b845d0dce14bc27d84c3099e3124cfb870712d1112e9018819103d029e133826506f61e5c19687790896029c1acc3890f3a29dc53d8c8b085a453cae997992b5a169c2d483588813099c2d2853b0af5029e225825f07f6099c132879d06f61e5c196842d0812238c473886311d2029c2f68c3718921c1c40f89af1d7f4da494f45ed89b24d742f640a78f2e10b412f83db102a4f6461b852f323e02d422291b3014e3afa9ecc37b0f2e4f645a997b718914f6623286d90dd21d743ad979105e60934261957b052a070c05095e929f14d769ae8c4888970fec13382650f3a0dec3bc86d7089610b4a4f881b0bd226bc9b4826504ce1e74a1c837b0dae0e2431387790ebe56c45e18a3d147230b49ec9a0116814f663ae875b2f225f14bcf86192f61112e216826504ce1e74a1c837b0dae1de43af949f103617a4a0b8c33244a31ba132c2670f3a0dec19687791962503c13293dd27b2315421686fb0f3a206c4d793690dae527c1c48627229e574cbcc95ad2f425e040a5822501be12acba6844b33d14f663bc837b04ce32c4132960527b24da4a0786d70f3a1fc4313875d0eb60fec5848a49149a1ba4ad8842d287630a440d92b1189e5ec461d87073186091c5a297910c325e7a9ecc79d27b1581613282670f3a58149ecc9af27b15816a078b0905b2099417988ab168a10b4123947b1875544e37a84faa81f09941338cb106f61e7420093dda71a266490193d9885a206a132c26517dd4a7617382e52d810d6611280df2ca109963cb8c59253a0dec36b8779081a0d644d789ab10924e345248a4d259a313c2f397a316124f641328c550df65f1a132cc2926d20dec36b87f10c4e1d74373989d098630ec383894d04ca5ed29ecc37b0dae1fc43138b45047e62f461d435984ce1e74987881b299253442108358a713108421a94fd16894a76133879d06f61de436b9443293e266421084350866480c9878359968a1d849f08bc706b2314a8a7c79d3342544caa9444bb3ea0eec22593d9119532c63cb8c58983b22b440e4267b2861e4c1338c90965b17e4c994267983a099c8a78b2c9907100494e4b2da7ba0dec65886d70fde189c3c98779165a5ebc62b8b1518ca56bc63884c90bee67c4c9993890f521e94200894117a6320c5fd926b15fe2d42596ccb10f262cb4be49955281d2cb659686e70f261d74267842d086a2fecc4e8b50a81f0deca078cb0a29f099c60e8b2d0f26453c210943d17f610acc928b50a29f1e4c6238c5706f632c436b97af18ca56bcb028c70a26b453c7ab82a322694f1e2638707328e4f1c4a042678f26315c13389a10f2632c4b688c3484cf1e4c61a8cb1165a0dec3c9826726d253e40e184650bd2241c36b87ef0c4e311c58a8707098a1ba4c6184eb335e08f405098ed16a1) (ReplayFast.packedGroup 6 0x254448d936910fe25d44c9871f0e421f4414e8121027a259c28481a699af06ccaae9510999f1c2c313879f2aa64ff46108993053a252c4a685070e3d330e133837b0dae171419687792886513caa589a1133e0b8c9b4891f12722f9cbc0863b0072304465985a906c61d34aa94c1192c622ac1bd82670b8a216418b875f31460abc608824707be32ee2e98bf2996701248dd4cb1980a20d442c8b4e995f179429e86d719852c8e1238b2e87e303fc18b80a7087a099c18b85c506f61de43af8b2310b2290c5a18c270dfe174c61f853d0bca46cc4d0899f26d2252c48f893906c60fc2602cb410ba62d22591c317106a311207fc317014e10f421c82670b8a0dec313879717fa2d4c41a8c8b18921b3cc3680ff151f1fd459140a784ce171418b80a706f6189c3cb81a5151e48cc6248d8d0c121bf4367986d307e563c40c8b53190a31cc3cf87f3180a258c4a598bd27820a743904c058b8a2504c554a8f862e099c2e281a5106a0dec3af9443180a18248fa958f0dee2a3c6408c4310b230c465785d318d932be1bd9443133224ecc5585c4951f2a3c1334c1197ee091c5a64c05862e099c2e281a506f6510c4cf893913424da43bc875f1cca30f437e8a8f287631842e9958f18ba17bc3ad4be788c618e25b3c6e709f525be20b95348e4f14fc0b385d48b8b30ec1bd8cb10dae1fbc2e282670c4e1de45f78b67189e13244b78b450e16664c12389a112ce25444b89443271a179c1fd840118522c2405a95b118aa5e04c4f872692df2d9c6278c3b062e17e42e28bef02ce13241bd8cb10dae099c3bc896f0c1231343d0853f0baa587ccd28bc7087a06924b7c5c517de2d9c6278759062e059c1bd8cb1187617e4a338c290e2e293452486d704ce1de4c1f882d178e20d4210831118aa25bc1f286fd16120fec05a9095049a643c97281e105b248f4c254b67949a29242e28bef18760dec65886d7062e1d7c3ac85d30c0e20d46148c550a3a131437e8b6729621c7c5a28b0912e61c5c424882d2f664e324b7c40112de2da698a938c964717e45914b678c4e15945abc97130fd2c8e0b384c9332623644a094bd0eaa175250fc7a1090a1c0c9fe45c5862e287c18b8b5708721084133837b164632c436b87ef3246189c3bc8c4f168a2f1c37f87a316ce5e8c584823f05be267439095c512ea25cc1bb83d30b8a25fa5b3c3171646648c5a28cb10ef2513cbd18b0896af2c8c18b8cb13246099c1bd87790eb250f4a5281a50d721afc3649443105a26844cc86090c2a4da449d978108ba13ec5ab944f16112d5e5b48b6718322d5a591cc55153320d418bc0a7062e316a54bc4011631196e259849684cb189c13245ed8dd25dd22b2c7f5330906d61108261036a073a1f8c6d70e421c7c06f97b5044218e423180371d7e5fca1b1c5a90aca1f4218bc3632f4d00460088377062d0d8e1bd95ad1d7e0decad686d706c6029c1338779119a32ec3cf85ed12a2262c4cc83f08bdb249413380a706c6233465d879f17ce0decad686d70ef21d7c6088cb30cb6510c4cf89390f92168c2f6847f0cb21c0c64f465b8c0a249454c8a970fde32bcbd892a7180a327c2618703310e196c12181f32f4a2c8a608c991193d2f9ead68363014e0decc6f9443134226649b4893b253e32dcc598c9e86cb1e64b2399030bd90d8e1b1875f24490d8e0538c7506c61b24373837b0ef214bc1b24bdf8dae54cc8d94365ab5a1b5c1b291b28eb71b5c978436593424da4b0143638dce029c133837b0ef21d843af875d0eb61d641b183652b5a2f7c66785e5236626844cf899912c624e449d924b19922f9cbf098c909861a942f786cb0e1a335c3cf961697cf059c1fb8c1097bf0decad686d70ef2029c1b2939f18e918f6c3b844486cb1d7492c86f70e1a029c133837b0f2e1de43af95af286e57a42f7845d06ca1b5c31c93691326492c67d879f334e1f221b2ccdd1a1a18f468043638f2e029c649877906f6029c37386d707f64e344d093690c721174297979f2f321c6c9c584fb06f61b5c3bc83fb271a26849b4863908ba1414aab899f12720d9426c826717be1e8c1b14bdf8dae18e423197b5006e1f243e585a90aba1a747f38edf008a034c99c43638d7a099c1bd83fb271a267c49c924b133224ec36b836506c6029c3b087590f3e335cc5c8be717be34146644be78eb21af4c5c87790ec262ac67b8be71a0b534cc7392c899af335cc558d04af3f133c27d57998bca31d2ba6cebf1871581636484faa8071e84a0155e9899e1b9c29784faaba3039415c992eab5b029c3cb8c9299ef0b549788cf6a55317fc62541a98dae1bfca2782df035123360538c3907bf0dec46687590e2662e41ef82670f261e5c3af8c29255230b4303883518662fac51c8385335a60fc5a086ff2f62176410584c32f4a52c458252a998524aa4466c797186d0f7e3cb8c3707be233461485e5185932be657840931bd513e37f82df2a950f7e0538c3907be30a4954c37b0dae1de49cf8c2687bf30a4133837b07be510c4d0899f26d224e4a1d43df87be30b2053c0a70bde4aa43af85da9d7f5b4475f89a0a8774a7c9258c2aa81f30f48fd8c26a80f10ac2188bbea7c30fec9c653dd885a10049c853d98c0630fa9aec43317954aa605386030bf630fa8fdc5a515fd46ce2f2944295ff1194b68941f289d)) (q (ReplayFast.packedGroup 6 0x5db207fc5490a961adc07f4797abae4864bd747938a7a50b22e8c5f90ba11a76313996c8ba702ac28145c5909e0fa22bec7510e8a1d2c3a992208aab18c4317869289d31b742f384e88a435b449b094f88a13269c28487492a9d14269568743134d121e213962c88bf1b4440344098db21e0c2f3880c855319bc33484552de107e6211937f03f24dec15443d584720f521f8c23303d50f7e193825b07f10ed6053836f06d608c4a32437b8e064a921bad36929f10d96a2485d086c71fecc444317885a180c40f4315aede674cbb8880684cf029c01f803d06d9092605395c10232551c916410182022f5a0dbc0a700f600fc01e80792f9903fe26a84cf33ad03f63378bdd0cd1029e3bc837b04ce029c2e287a10b4a03fc07e961b236503f654c80ff04ce1714053837b0f2e1de4196853b0b4a1e843e4898b123215f44c99369131a4b3c31387f3320e29dc64585f528ea1b3ccd592fb0c76117c07e81b70492607c624424982ca059c42341a5b25a24fa07fc0ff034a092413385c5014e16942b587a106f61e5c3bc940f193a57d4cd4424998160c5a0d2cc3f01ff099c2e280a70b4a1e843bc93fb06f6099c2e280a70b4a09243bc8aff143e0c5c3af80ff0ba60f7c61840ff8b8a1de413380a70b4a287c636837b04921b5c3bc82670b8a029c4cf8805062e069440383fb0bfe169457f856b0f321d843af80ff08725e5cc868bcb180a5ef409180bf1df2184477a40ff86f6092436b877904ce1714053899f100a0c5c0d284210eb21c4cc5c85a5143e2bfc07f88a90ebe295c5f9855519de2f2c586843d212a301438580bf2a2e0b64a77984f12dd0c4e7e985612339092618b88350ef20dec13385c5014e169450f83170f2e1d7c645986d06ca1e5c4668cb8848b21c44218059022506a61c28bec81ff0c5c1ef8cb4814f06a405385c504ce1e5c0b0824503520c5c41a80ff014e1714133837b0ef21d7c156885904920e145fb8beb090e32ea124c37b04ce171405381a9062e20d41568859048a03fc3bc875f179e2f0c2438a1a848b06a418b883501fe029c2e2826706f61e4c3cb87790ebe0ab436786ff02c2216418988cd05c2174c1228bbf335a2c8c5e242458fde1bfc36787a3070a28a45128bf317da14f42f291b3165e2f7ca3c89a1133e0914124845f062a252c48f8939107e0d8c67e43138d9e1c844b988493066510c8d98c210f4666b20d4c317106a17141bd875f03520c4ca21899912760dd462298b3081231ba1bac1a906261de41bd82670b8a1b5ca2189a126d22f9c4cc893b01fe0c5c196875f0dfe2164a27954b2f6a0b6417181c306ea0fc446685d3076a2c34c558b0687e330c458883b584a2102c9274375806e5844b0e85a919650d962e98c72862706a418b83650c1220d407f80a70b8a099c1bd8797065a1de46458a7b17aa29dc36786ff0f46142463987f30a7a0fc4c0887212b8a117c4ba8971076a246cbf288a5062618ec18a837706ea0aa44ce824911190fc63cb829b07e24eea284c81930da31221f8c79708160a6c3b08c492f7a17e496f41a9862e20d407f829b014e1714133837b0f2e06a41f885c10a2a2f5437f87a32f464eec61043f191c606a618b883501fe029c2e2826706f61e4c3cb87790ebe17a42f299ad0f4610242f2851503525e8c5864365862e20d41b280a70b8a073c133436591d203fc05385c504ce0dec3bc97a31792318c58587a303510ab61568bd0839f073c5f840ff81fe029c2e2831704ce20d47328bd1169e62b4156c38517f1073e1c28bc881ff029c2e2831704ce1e5c07f8b5302c262b4633416197fa0e145ea40ff81fe0dec13385c510b21c6c05385c5062e099c1bd87930f2e1d7ccd68cb1070a058462e98ad17e5058618b875f0eb2174c60f8bea81ff0dec36785c50c4e0cb43bc85e5236626849b4863b02c20c5c07f80a70b8a099c0e783851789073e18b8759168652bc5f641b584420ba4458889110aa00140e7416192961fbc37e84c92a961c7c4a682610442148c92381b481ff182461e40a787e203fc18b80a7087a099c2e2837b0ef21d7c6578cb102c231742e9883512d1058618b843d02c20c5c41a860906f617143af8c6f017e174c1b28c3332f611942f480c91edd05861bd870b0dae10840b094e305be4ad20b0c2670b8a108418b8439087a1c2c05f8cc306f6182436b87ef06e60cb43bc8cf702c20ab466785090e4225d448d89390c761f441118cd68a13012438586d70fde189c17082e3053a335cbda895112364da44b389751326130c38f87d1254e148492e8a5525110ab605f826706f60c5c304870b0b8a189c3af87590b4615642cd97813022047c4a8891b053a21fc4ba89670e3e146c28492e10c4505862e2826708420c5c21c843d198618241b9837b0f320cb43af875918222364490899313424e340b085a30ab2166cc7f9811073a0e44b2382e105c63cbc8968121018e038c861416186f6099c2e288590dae1fbc3bc95530fa21d343a781610d3a0b844a888a5055905862e2837b0c4e0cb43bc875f0776232c46f8405048e4a4c0b082af2b42229c2ed856707a630b4586845d09865ea267bc5c504ce1c2c05f8cc306f6216419687790ebe33dc60889a1271a0fec2ed8c2d161a463405a862102ed33de2d4806100ce02fc38586d70fde189c6678cd72f6a) (q (ReplayFast.packedGroup 6 0xa6c17991f52e4a2a04045934d2526127c69e8e371ba2381c6f08d431c4e12fc01b8223036607ec0698e2b112e052c422522d81de1dcc3ae816d02d60db4bb0922d083d4a26361877305ea08dc22283f7263a05ac8ced667172516ee231883b0d661184361919d0522118c3b2877325124a941d283a925aa155404092df0b76478296fc6bb0d861dccb118023018a0fdc1688444a5ab188436086b3010612cc25c91e109f6588cb6e8023256b02dc0bc52a58c321b043b885d908c64a2435984610d864674148875d0ee60da431786310c6a4be411691e104225c9416a8e3325274d64649519d8c421b0431786b302da14046498e0b98b65d3463f4e039c02376c1368d2a9b97088c1128dca9ba7374c705833b1acd11862318e032d1e59bc23045d189921742701c1c30d821dc43178c7f19265ed448d899f2886177c8ce44618d7618bc35986331c2e1d0470186e50a66089423b92890c3631fc5418a7f187239346e38e6d08c20524cca52898d761acc3108740a4e31d943ae87390fd9491e36186b305222e4c9238b18a4cf18bc31a803f045e4cd40f552538c6218cc2c28498a49f1d943b982f305ee0a1c968922d0749491e201937692f31d943b986310c6a0e9c4bc9554a45b1b0c359829305e611128ffc6c30d660a4c17982f725a1399619d95a08cb700dc111934e8ba71b0435985d28243036c090446388c60ebc646862f0c6218d432d83c507821a3441e8c9128a207ac6ee9451163218c4643879f0c5e31fc3be86f90d9e5714135841b1c6d196e6468a7f15062a14540862f18fe118c47a8b9324525144649883d078e1f9c3f48ddd1cda072c9238e650cb64e748ff9529245939963b2877123c216746e383711cc9196e3178c7f0d9e12b432d52478c6218bc63f86cf248e3964929865aa48f31a43189233990e1214625522d819659646e38149269d48a65c988f50c5e31fc3188b19039a3774910c7e70d193f4e7e98b92a367357c2ae8df4a25b1acc3ae816d10253f4e0e68ddc9e5f073458c45b38c5e18c404180810d21118e231862f0b6618c441b868c8b6718bc2318c8d0ee618d43ae85b307e2324c5988c7f16321e0c32d845d0c72246c4cf921f271a2e4c1fd83688cb718c464386f90c5e31fc36087710d66316c75f8c3909f6146c30a871f0bb225cc63a8849236516ce6498c8d08c616cc31786c10d661b4463f865b18b63afca208c388cb71e0c361862f0d6618c432d4c218c62321a32dc45d097218e4348891b0466267c9f082908b7718c4319865a8b6718c43178463191a1b043598237265a020c25e84b9060a51447974463991a118c2d983730c6216ec7e9912d1c2e37747368c211c0639c462d814b04461b3c3c48559190e2c6464886390f3e0b9c0e685a712a25b0c49293c098430b643188c8d0b7644b47388c8719221be43cf8c2118b53f4e2d9846306e6187c30d861124423f4c7318e731ab2143c62552219b8e44b470b8ddd1cc6380c11280dd1632073409045bb991a20dc2dd51a5896e59aa8cfcb5505be2c62896c62f18fd3f4e8fa82fc8b7720f43b286c10c5e1acc3ae87ed0b76186cb358f2f89f631fc6498c4b1872139c62d45b38eca1d748d294511079118e3b287730c5e18d4231928303de0ea4a2885b3025620f43b2875d0d821dc48cf87ec8b6718d4317846303de51443b2877325060ea40f68085025e20f43b2875d0b6a1fb2231c03f2d521dcc31786350eba44b4797836b08c608bc0f594511fa6053491082f101161d943ae96dd107a16cc3f652218eca1dcc31886350422486622283a49fa71d9436187730d6618c431a8fd2a3eb1d943b982bd05720e92231c7730eba3cbc1b5832d007e0dcc361862f0d6618d431995c123ea07ac14a92e502d202a423d802f08c60144b4051f58ee61d7479795c132160cb41b9876501120864113966b075247d4231c62f18fe2a0c53f8c5b1c2e380c6e38e4d028e036c2319650a3eb18c4319812f092e47863b287710c32187c2cb51bb8c5e18d4140822f03d53cbe79787650eba46963f686c10ee216d48cfc6110bb20b54739519d9176316a896c40d222b1dcc36183f6a1871dcc9f44fd3a4ce5552797c41b10793af6360862f0d6618cc25a8eb58a0211ea752d5c101524b02732ce41030236b2686c33906764452682c4bd0aa933f6077982699f712ec9994cf788be54f44cf4cd78da21d1a32ed30f25861972667cb4905be2c32661c02d0416125a65dc6ef0ce65d5a65cc357079d32c6c4192288d171b743bd960f27951a26344868b011532be8f58f870a1a478260fc77b2c3930462a1943698171c1ca6f4c058e261ee4c5c4c018dbe657a5efc03f2db52f7625895792c992f3e7528ebd1d6a0e3c115820e954b013c02985a095472a94551802e965f1da49384b23988a17fc57fd5fd18c529265248a4d01152a660819488943f1b2435c99ba94371bcc40949a7a33e3f542ae91a492d314fcc3341f98e0a07e249fc7090a11246649d8751264523a6379841304a2541c40948e38bce4f2a40fc42528ed1a9e0bf8f6487d717cc29f99f9299e0fac4d586a7103d237e96a92c3130523362578498914f1e9c300881e914b1d24403437b8f560dea446c0b90a3121fe05387fb0d821354c6a484f8ff6636c2ec48478f4a207a40cc6df18011f4638987998416) (ReplayFast.packedGroup 6 0x18bc31887e72d31262631889891c99390606c80cd1c8a352402692369c6f01246ea968b03664f9270bd2531c85381e3b9875d23760dacb474409881239326f7c61f1c8d10263e284089bc31b043598ddd89f654fa6ecc2370e761a426e9d3b91c85085e318863505360a9c10b8de49abb385c6ee83371c6d308606780db1a7d1eb636186b323e91a4e52f8b3313850d163d6817d02fe34ca138c345084209c43618773084a0fe45ff462584da57da2abc7212572117a138c27117ad0d16138834517ad153e39d85b2868b0d145aa85570a9e30843178c7f19261b5c138821323760b641fd938d1342252c3128c8d0e760bcc34982710ee618bc3ae8e171bba37bc6ae837d06da2a646ca46258c6262d464342138c6218d411482128aaf09c43128dd30886155c610840d17251eb66ba81911a71155e2a78c930f5a0cb43c387ef061230841fd862f0c62321c63f8bff0dae4e3420889a1133e35749b488bd290618fc1a3855718b5374e35d86c3059e34d47204d11812257da3d6c3db065a1b0c312854f18421a4c13886b3083e1eb4149816f0886374a3d6c6bb0d8618c492293448c4b0d145aa454f9842106c2a745b38b6653aa2a7c631190e1eb45c9863528a218bc0f782710c4a0c2463f8dd1163235743c58d111bb6377459987e512a2376445b854f18b534d63188635045a084a610cc211a6a386a6aecb931e5e31fa69ac69304e21dcc3ae8d5d1afe34d454c836a9a6b34d45c94d5d8d26381c13886310c6a0df46f08213045a38da69ac69304e218c431a8d351bc2084c10b82c7248a02146a18d612c9635fc0c88d9c9a6b1a4c703832d04e218bc31a837d1afe34d40968085029a07b46ae4d35865a1a4c70381031aba59bc71b4c21984234d4a288b9316320ff488a8bfe9a6b46746494c2198420d1434986c30ee618bc35986350eba0da41b581c316aa31fc75283f128a2324c36b8d352f6a0a542f6891b05b232344ba98b49d4b09c46e886930eba1d9435987ed234a204c34987730eba0dac62d862f18fe0da40e186c10d66324c2908d350a0630e2713c77304ce1d747524de388860b5a1a2c29b04e218c41a286310c6a09c414d8217088e378a664c08701120f5a349c2711fa61a4c8d993751c4e1d943b8862f234a59acb23849f096a37bc6ee8e6d1cb2398c0248037249e165c739856f0a163322927c6191b8e0524b865247810e02241e7519fa33e323291dc4a51cd948b625a966aa45309b491d51b3846218d431781eb2366389a8ffc6d70f065c9ca2151b38d8218bc319966b08f612d4a1750c39baa5ae46f24cb982ae32e27e9c6310c6a59027cfc4971c85389e713827110763742713ce270d661d7440986931f3d389e3498e271f3f20f43f48e4d1cda39c42ac8c5a9c4f106ca2892289c1708d47cf4e03acda356a6e8c10119210d161a28b548d271f9c34948bb8f1222ea6ccd1b31bfd0d161a28bd696b30544b6b971091eb2ffc2118bd68d2718c413882390c5e545434944639a46138c72244619b6209ac6db427184e220e423144098c5e18c4b4c4271881211843f3827088c3324c317840904e208e436086b31a0a2d6427d8e0a84e3324c23084090c5e31fc58c827111ea3f4a138c631190e18bc63f846104e210241d787730c6a1d741e283c1192207ac1b7978307f64fc2230c77327d209c420483af0ee618bc318875d18fe321c23083c519225e0c4c9898d26d22124bda938d03860fec1b744619b5a2ffcc548e3708c636646e3816d08c13666204818102fa39041c88d9484e33664204827106ae23d46ee862f18fe2e4c0e690c316313666204827106ae118c0b7846190761182138c6c30ee638dc13883f71aef324c6b9d8a917fd09c671b84090d861acc1ad8c931bba34d4697829704e22c6269aca85007a1b0c3b986350c660fdc5ff840116320464054802e96b318bc318823909721a4a45dc6d716b1118620484630eca1b0c3b986b311ea597c230829323fe4c041798151088a0eb2230c41f19264d6471b440988c2374471387730eba10241b6841702de2c6462d93091176380a4b4cd731a6a06146cb45bb845a0842204cb93150218bc63f84610b76374471396a9081225a458c81cd1b5e35dc0be8d9892d31dc436187730d6618d4319829302de02a4a8c44099726324c3f7862f18fe1e0c5408631190e11846e88e2707f65aa436186b30c6a18cc9168293016a10440548c3917fe4c24017830b18ea04ac2048c6912d2267a916cb93192618bc63f8b1924332ccc48d899f243d389e3b9862f0eba0da463f92471925374623096a90d861dcc31786b30eba25e4713836918fe324c5408b931ac2040c960919d1ba2073458c91f581520a5a8cecb930ee662a42018bff27d22c62713ce270822118c7138461249d389e23096a90eca1dcc3ae8e27083e099c1b6811902de4ecc8fa95d12431389ea79936f12f216ec23096a90d861dcc20683f91c4e0beca8680eb2766040c0b94e27846e4a2c8ce45bb88c2118c31886350b76389c114821105e648b4a7987730eba107c0b5836ca45b118c2dd8e270c6218d4114821105e625e494084610d861dcc3ae83692bde324c9ac873b1c6d389e2dd80ef08c2118c3b28773074a4a24713975f0889389e3ae84610ee6118c2dd8765074a5aa44bc814f251248b41b480ef06e6)))) (q (q (ReplayFast.packedGroup 6 0x60c8fa817f0302392c6c28d491c72558c0a68103251604b4b88839d26e6390c1b083731c1a379414d84a5042e38da24fcda3093236ec06684990c4617bc6dd8e4501ba391c25581491c9202ec6b48d2302ee118c04880a523ea060443088671b0a38e4448934711e20534081928b2dba04b41ce882b0a520cb41b0856b218609c499f85af282e16aa24cce49017635a436087710d6605a42ef85031b46188423186191c96170c61644098eca1dc41bfc04f00a61672176c04d2931084e08192c08367040cb6241258c6218cc46640bb824a02ec706810f044a088c6fa8e071ba904961768e45017638340a181b31b0a03dc1bf8d230812044c43981251126037c2dc8df51bca25e41094409817638343178635065a0cec19c8dd51c3e0a240f7437f8366361407b82ed1c8a02ec706814301b20494089832d06fd049607b80471c8a02ec7068143006a18c4319886d10e621e497e849f2d3a128c72184990ad604941b9837d1a6a37920d9c40910e602ec7068143106237546d180f902260cb40d94831881221cc05d8e0d2d96368a204c2ed1c8a224c20480df01a616e46fa8d491bca1a2611482b925a1102601a82ed1c8a102405d8e0d02864bf40248de5000602ec706862f0d124a0c6ea833b13e91a2608787730c621d74196836d2b420dcc9224409893e12ac2518e171c8d0bb68d98da301f202ec70682ed065a043c3b9875d06da050c089886f110e381c6fa83bf81b606b2176cda301f202ec7068217028600d43198689022621cc45986211b760efc6fa80db2b420dcc0c1817d02fe392c6c28d492ac64dcc07380c51c860a6c011804b05da04b493e92fd0e36596c91d43bf8176368c07c8e0d02861a24089887511a2085c20483be8fd709b43b5c09101ae028a344c0bb1c1a0dfe19d81b31ba9085e3178631043208947268df50e7a12f434841b3acde393205dd1bb0175023e04780a2819b555c0bf8d48817702ec4478035019a379402485b9042e37d410e837f1b7605040d9829b05463524b418688836748840d993de86ff02ec4378da31c9254946f742178d12085c6a4837f1b4605b40bf8dba86ff18d4317950f1baa085c11a80cd1bca02ec447886f021e1aec36187730eba387c1b7833d2d36097c6d180f90226050409c8dbb1b0a33f41b882d6842f02ec44780cd1bca16e4437804d0ed6375410b8dbb02820dfc01d8095258203d43f58e1f067a044a3f5c6c10d660a1c6ee437f819a379405d888f0b721dac0d982171b7605049988d2306fe097ca5a84631c910dfe6ea821b01ca08d417d950d060a0a6c71c8e3706e60dfc6c28151300a20c421982708ed708d405d93310c5e18d40f5950f04be348cb488da2842f02ec44780cd1bca375410b86899a4602ec44780cd1bca16e49988da31c92118cb75421782da378410b8e1e8b733914317863501be034c06c80dd1bea35246918dbb02da543c6f08e1f1baa085e12f969a8367127c0d940bb817603367e98395071e361471c81931b4502ee4578de5019a361409c8ea5006a012410b88510536032c05d80c71a91085e24f81b3042e393411c87eb1a09085e24f87650ee61dac318875d1c8e1294b398dd2836718bc31892491c8903360d9886b02a2085c71c8989249e37d47cf85b91a4603346a482bd0186008c09645b990d6085c71c8989249e37d45ac807d1f3e08d40a881b3300a013c08787730c5e18d4a87925112a61a2472640cd90d6085c71c8989249e37d45ac849f02a206ccc028de5009200d406681330b72391c0a28f2e96b33e7c11a8b589f3f18c4319808301ca03cc0758d491c8a348caac850d1f3d493e0a881b31bca012401a86bb0d8618c431982d9043a493c168812d0046499c940808301c6039c24b8dbb1c8a390c0a09676a50305440d986c30d760b6492782d12dfa04b2933c0cb0189493e92787e71c99493e10b8e3903661b0c21f931d07a126260a881b31bca012401a862f0c620a6c4c48df5043a0a8c6a4812d0046030c04180cb01c6039c6dd8e4502822144924c4ab2d3a391c3f5835e842f05440d98de5115e0a6c10b82a11a9237d4072924904e208d414d8421304e0f3ca1e9406a49308d4c028831060522be6f288af131237d410e91bb1c8a037c17692218c5e18c438d92211c9946ee31892491c9946ce3108dba9e5f3a9442849898366262243dc6310c665ce20d9cde510f60e440d98e4d1c9638e43b286bb1bca1dc4361862f0c621f9c924835f2d32391425984bf1bea0b3c72185971c8e0a842b7850b16b506ce0d98141028a36ec3098e46836700d475281b31c9939062c8849c83673cbc1c88e3902a2013c1b98049113208e48d98dd5036656ac0fd8d4905360a840618df5002602541ae8d23093e390442851b3847218bc31a803f2d56022c682849f1c8a214406c80df1a46543c6fa4ea5843a37d47528e4c9e5f0544027862f0c62020c797821b043a37546fa8e4d24ce4fb2797c0cb01060e4471c837300922264317863110a239341af96ab0fd6375472381b3095656ac72280e71a9121ee1b98de5009221ec01a87650ee636141d6813901ee04947978df5043a46ec72591b31b7647d60be8da2a37715ac31886330ae615dc72399111c8546ce30986171c8e391425599ea9e5f3cbc6a4919d857a4a3a797c185033e36ec30c8e4a9d4b) (q (ReplayFast.packedGroup 6 0x41aa5bec04900961972595c049203e2df4ac842c9a0a60b0e2569a0e842b011477c8049203e56446c98d91042a0b0c16486cb2d9241aa10acb2b0102012480f9591172a2df410a4b95965602040418049203e5644661821116fb198c8354b2b808a3be4024901f2b22364c59580c3004e009404d809d0cca62c424b4b2b808a3be4024901f1b263644baa80c49637556cb654b0396aa2bee2168b3e93f31b7c9ee4121844a04823adc5f70eb521b637d86d70f3a4bdc4d7971b17d24da4b0346138db2579a230c461239614348e244618a22143c8e1406591221dc43b9861300ca35d40b4810d05da34cc6ca806501a603446c488791af5019630988910176117436087710d861dcc359875d00ca05a40b78d971b86204c2ef8db707ee11844fc8dbf09f6034c26e8d3905da046457d8c0307ba21b257dcdb715f60ffc5f54afb972e17945ca49f98c260194448846102d23452230c61300ca22440b487730d8605bc1fb86b30eba204c6e180bb1b62034406f8d391b7e0bb408c84610ab2186c6e044619b6e1b0c35989f9052236bc2308afb16560ffc58149f9acde371a032c61311221dc43b9810d05da346c3b88773021a019430989f901a6187469249f98ee61b0c0b683f70ee21b042ef82ed0c5e18d469889f92a1e34fc30e968c93f302ec1768d530ac205b46a1912d00761dcc31a86330eba49344fc8d3a80cb184c01d80bb0d821dc436187730c5e18d4319875d00ca543c68c810d1a3a05b4896924d0bbe0fdc68b8d511a62354c6a18d3b0aba27e619e89f916fa2e9c5d6802f0802179c05480ab1635345e03280d31a4a21e468b8e6c9a4b06446d24d17909e049443c8d711cb203dc68b4d1d9122346e1a28d969a33184c3b88773021a0bb268bc5751a31019630987710ee6043417680651a3635442ba8d169a3715ac06980d11bf637fc09285751bed345e69f8d4b1a3a5a32032c0651a2e034469880f71a323542176c03b0c6a18cc1764d1980ca02ec2ae93549a2f02ec22e8dff1abe366407b9354909f1d943b88d1b0b39184e30980d71122213c68c861d1a2d346606c88910c3e36fa427c61301b222443b28771109e16742cd887b0c3236fa427c6131a32213a690c6c10d66140a68cc0d71122188468bcdb11a2b21e46e3484f9a2a184c06c80bb08ba1b0435984ff1b12393c72d85751cb602ec72e84e50ab23282309cd170c2634944278d189a3b049468dc4af2ce5345631886330939245e2588496909f032c0c981911a42345443d8d27018e037c15e8d1c8c27345c4488d1b109e15dc2ba86131a59213e05d84491a2e213c6938d19122e065469649179122346c03080bb1a565d0c309c6131a51213e4488d1b08fe1d943b887730eba346430b8d2d0b42213c05d8d2b0c3a170c694855919bd224606a8891122e5a2443c8d2e9123245c06e80cb1a6a224404a8da51842060471d4d35819e34d448b88791ab134d604a930b122d308615e80c290f312f443c4917922e555c610409981aa0264a7b96ea9a47128c97e4d05822e21bcb6f4b7b8c5e18d4b40950f26e92d6606688312ce92be607c8856842718bc31882130aa9262611c92fe842749c434840c1809e084a05dc0bb0c5e18ccb7b80c085d306b4ba482e8922f036c06a8d1c9227052409d8d8a919b15d494348b3a952110a066c04b0092379a060c0cd018122be0a38e0e90d7086496893748183030405d966b1ab205fc435489181ba5a92066c0cd0175127e73696ad1cb1030605d80c1019b0334b354499812a05e2060c891018202ec6a988af1a621d943b886210c3e18646a7849f1aa2355c2cb84991a9522be91688ae912302ec31786332dee371a443c62f0c623762436cdb9057a5a0a23bc23924d9085e1b0966e819b555c75e40c1817618c4060866108ee59ac25a80cd0c32085a434ce630a1a396223bc6310cc236f42868886818302ec31880c108ee19846de4477817648b405d86310cc202ec44886c10c5e18cc25c84770d861dcc31a875d115e50bc4348d6b07e205b48968dd7249a388c1fb886c9123127c72c40c18176030444848af82d221a2448c891245a398a448c62f0c665bda43cc62f0c6221e2443d22d1b7d21e639e932c90630e547e940c18182370c0608831017521d6200880c8ad314ec2b448318a3621a436086c30ee618bc31a875d225a05b40b483f71c5e35bc418942f2a9218bc31a81ef10da376a060c0bb018221acb35486d867a2dec5d1840115f121ae25c8dac90d31b0431786b30c663ad2418c62f0c6611ea060c62f0c66030426c847a81831dc436085df09461b0c3b9819701820fec1fb8bed02ce30fa060c0d301261494489886901820a6c0cc8191122e21c428d86c30ee6469441883f71c6635fc70d8e2b088a549430496dd1ac920c6360862f0d6618cc75a816d1b8254940b78d5a8b731b5c3c192d6893f18c433044998ab659e2231c0cd042f39842868e54836739a40d9856f0ae6361a0d9ce510aee362a066c50f0a22393a05dcda3019a184405d8d490332392a05dc0bb093e361205dc2171c8a013405d8d69019a392401e810303664b04725808d012a348c23180d9014a219c47896d51c8612c492942178c36033624c8dbb1b46033410b449f9b4612640be8dba842f12646dd8d2301aa05dc6d1849f1c8e052405d8d690c66) (ReplayFast.packedGroup 6 0x163e2a9841307ae00544fe921913d9154e5288a7307122a7400a8a7314a21e7420986270fe20f5c4f9921f08060ecc1848552882727ec4cf8939002a29cc3bd8a510f3a1f2c209858f13e627ec4cf89391342252c209801507ae1b7c5288a730ef61e7401f8041065a27f44ff95950dc61bb43e587c9142a28cc51686fb0e3e14745174a15829600c41c48a15136a28842d386fb253a1c824ffcab1143a0e1451849fb802a0f5c36f8a730ef6201c1fd8c03002a0f5c4e9d21f13e5104e528807900ee01ec03e82c911722664901930f11722664901841313a6639453249d394e6294403d807900ee01f416488b91332480c6058aa0917300541eb86df14e61dec40383fb2e4a272468e441380f601e403b807d0592294453999a114d50f5e4e1937d14d60934528801514e61dec01d803f0df61b441eb82932d2a0b641fd855687af1cc400a8a730dea1bbc52f8859147106de37d86d12c49005653c801513ae270a00aca79002a28e41eb8a570de2294400a8b9514e61e740db878b0db6189c01d80410826090c185850309861fc403c807700f601f45248a410a7a1c1c45c4413802a2e5453981b70826289cb9294231415104e68d8a26836f06dc54a987513fd0f5e378803b008248720dbc1b7180627ca0dbca39036e61d420a89ee836f01e403b807b00fa27cc5248a51082606dc13383af07ad104e1c4831914150f5e3be8a510f3a01e403b807b00fa0b241eb87cd1316480c6058a4087af00ec02085050c2a34b200aca79153e297c539873108ca01ec03c801507ae01dc4e98a0b070a104c12f830513f60ecc4f98a9d93fa289a4fdc03b007e01048878eb104da451a209ca5108ca00ec01f838508261becc0889c305b209343798292882728cc20989d093a74df44e1873100f601e400a83d7007a00fc4e9841b06cd274e232807b00f20f5c4f9803f00820734887858f8766282a00ac73100f601e403b807d05922a7c00a8a9d0b1e295c52f807b00f201dc03e82c912aa25049b499a88b1f2a7c56f89ff15a665840e689d713a5005654e807b00f201dc03e82c9153e005400c89fb0c0a04bc2df978f0b1e20e426c807700fa14dc693458f80fa2a7c03c85bf09b201dc41c85371a6201ec03e807714e634942ae85a50b1d34c601e803b00823a14c398fe09a4f00f401d8d271a6213942ac8e829a6301f400c849500ee00f4020807b1fbe3f6c7ca85750b1d349e01d80410ac2156c76184e3238d27ee54f8d2d00f201ec1ec8d27007a00fc02091251fda47548c88465067627ea693c03b008234c42b08ec523a2138c6934d31807a00ec0208fe309ca3a1a696c03d008234b42ac855b1fc534b601e80411fda15748ea4d278c3618448e54d25807601048f891cf0c2a3b2a68ed21f100e10044f74ae5808e4f424fec31b036d273657289cd13fa0734c824d1b882a29e268cc7072c49345e313934890171b444054d158332064480c4cc39e4606547724c0393925f425d3d0712a024032528ca5110662a025cbc79128b929465408a5114e52cc6242929a94a320d45358b310e6200645138385141660fc3048a512f1e29049ff8a64972b2a7c52f4b3196621cc603e807900f601dc524441388261cc2598cb95082a29e454087170876095cca6860715022e5412b8717087665341fc876108222cc25caca8108766062598c8351661272e36b86df13952cc63c285ef166229049788a56966300fc02086cd0caa2cc25bed23f059d2a6e20593848d231e249e6458f9536136402085370d222b0c28e91cc85930b2404592950b1d2cae3e180a706320d8a56cc6d125b12a7e3ca9852953b106c4e449d7883a1cc24e7c42d06160ffcce949c9814e0c64ca84731849a1bccb4a458f8bde60fc54042c98bde60fc2c78aab0bde60fc2c782c88e5f014402686c90d7a0b5a2c7c58f0b4318043018a9c8b1f014c02785ef0f8616842a185fb0c062a7a164c053009e17bc2fc85ff15b22b2c3e19298842b5c1c286934080ab0124ac8901f042a015437386ed139d015610a959100aa1b8c164872f20c2012480f89d7042a01543719269203a163c74984df139209b4813873120d51cbe10a80550e5e41aa02ac0451df2564402a906101ce49ca02ad06b1656275c2c78e9300aa08540228ef90092407c11686410c86414c80e84df139209b481380e505fd2cae024901f139e56424ebc2150092407cac886e90dde273e27c906a8b1f015402296831df113e611684b30cc61a4202ac05509f23a4a02ac58f04be273c02a8373008a3be4024901f0572409c001805b04da4074b1f832d06aa0d8481a95a11f3113e62c7825f139e011477c821500ae017402d953f02da05bc27c906720323e6482985611111273e81f8049203e011477c82b9204e163c10a80451df2012480f825f04d609bc80e8e9324d21bb4a9f458f808a3be4024901f0572409c14d800100b657dcaab8e9280ab011477c8049203e0b1c82482b9204e0a6c02a805700b201745959245203a163c12f89d7207e0a3c0da833d1f3205a44e749d78b1e08541468e9304be011477c8049203e0ae4813829b0002016cafb458f8092407c5959245203a011477c82c720920ae4813858f04da09ac749903f02da273e80281812031163e59580451df2012480f82c7042a1ac4ac889cf16fa275c41687bb0b1e))) (q (ReplayFast.packedGroup 6 0x4de45058551008200f401f836707f62da49bf40778076289a020c03b144e004c020807728be297a03bc013007e010403b959514bd01de4e180770aa2100403c8551080226d42a88013014e297c53986e30ef629ac40386ff05be19344d0407980264de401d80a7007e010452f86530dc619cc0fc8a6a80ef1544009803f00821b34aca89ca80771a4c009c9bd14d626d400989f308161bfc53c8a390f0e1b4401d89c308060b7c2ab403b802a01dc03d89bd060600ec01f86f5143e0a4a009ca41136a004c14f40198a22456a009c9bd00261474535401380ee26f400a807b00320bfc03e84d90a6e004c06189f300760cfc4eb826d00f239ea19fc6e1047e01dc4de801500f6006417f870b098a01f426c853713e6102c01e803f1bfa3f0c8848df9067e0cf41e9982912e62684392880715d10a7e00c89bd081627444e489d480f3005401e803b002e00fc7408ea11d560cec15282a3179d006623089f3137a102c4e98ae90f0e01e414f8421017e0064304860715864efc567401980ee01f44de84d90a6e11840098015018600ec00c80412b1e125c20c84df1cfe142c73c429f93a626f42058ae90dba27ccbc38a3300ee00544de807b06061d6a03cc9bd0816274c57486dd13e61e1c3f7870b00ee01f426c853708c2004c00a80c300f200f403d89d7017e3b746a689cd06764f2c7a589a11332630c2b28303079e28cc79e8439053e3d7a4ebc9bd00ee01f426c853700260054061803f017e3ca24e9c55113931474369807700fa26f426c853713e600f401f80410f0e2724403880513a6139488d833d1fb9274e01e803b007e3a0419e8ea0939b00ec0208f6b09ca39ea4e4c51d0da61c2cb0749c78da2659a4dfc33b217926f613988351501255e00a842913bd24fe3de843926d515462058a7883f300544ef89c305be00544ef8a65144e282c12381f888c309cc540441988c23dac7b8850b1ed1102e139882f150109ce20c883714e61e7449f89af1296005403b807b04e60c0c20c8a9f136a1c2401f8a6b14be1b3c39082df1386102cc2092c513e6289c1fd8550927f182c4da464d929660d436687208aa7138c8ab427384e620e453c45518616554220cc27314f1102e00a807700f61064181984084e726d42a9855104e610344e44273937a102c37d864d05be1b4401d80410a0a146c392827312e51936205871b137a15444e389c28aa3154c4de855108161b4432689b512ae273449f89be939b102c36889b5139a26ec51349cd937a1bd42a989b512ae102c368803b007e01044f788b907f6644a4ddc3ff1171193620586d10df6005432689db0802090c21685088c9b154c4de855108161b4437d82df12ae4aec68e4553937a154420589cd137619349c782df0aa6281a326c9bb139a26f42a8801513b619344ec49bb939a26f42a880150082274c4f289db13b226ec18887a9084e570cbd589e893a7282c4de855108161bec01d803f0862154cbbb82d907f60a3c4e149cd937a102c38d89c7139a270a2a8c7790f0a1e0c2a88ab0939b102c4da82df1416154e4de840b0da21bec01d804125ba154c4d749c7802a01dc01d803f00f61bd41288303052526f64da8435147201e403b807b00fa26f44d588492da229224dec40b252a4cfa4abc40b0da227241fd8a27117310ac45c493f937a4e4a45cc247127d1cc6200850888171cc453589571416005420589c726f222e44cc923113be289c4e689f2938f1e1400a8a7313be289c3ce938f0856270cca089ab11aa53144f984171391102e41d89c71392102c1fd8785002a29cc4ef89c30f3a1c2436f84352721271e1908a7313e6274c90f89c693a71e7400a89df1332480c30549c7ada24e2c9f489c6939b10aca62495794d600544ab89de936b00544ef4957a5ba26ac42488b9ada24e2c51c475b88226102349c0a712ad163e1848d1689cf50d44aa44138df610cca2342c988ca17a420940318f22194a00ac4e7002a0b240188a9b26fa09349bc873114a2282c5358a2714f2121c456858f007600fc22f96d107f658dc51c4031802a0b249bc873114a2270c505858f09ce29e4018864d8f52320a2c7c7890f0a297c54f8a788aa300fc02086ed0ca9112e37d872085931cc400a8a5100f201dc01f804100f601f44f9878d0896270c2a88a5f153e19343c886530caa1bb43398a7914d60c1435886b90d9a28e453284030bd21bec3d28ad92c4a10841648b7c8aa315442738a788aa3270c31b8403271a26849b4869289cf20dc00a444b802a294401d8017007e09349be8a6b0aa2297c2258a390dea553414983fb05b2139c36786fb007601049c689a10aa7252cbf187248aa300fc0208b9688974df4535844b09cf275c53c444b8e62139c5204413a90a4d8490a43d7849a5e52139c84913a500c69c38a26802b1cc4528801514e601ec03c807700fa00c4164879d11722664901881b0842267c49c89a126d2104c3bd844b0c4e0f5c12f87ff0fe262343e587c9075e15442ac897f060e5efc13389cc8063104c00a83d70dbe2944539877b0f3a0a6c0188553136a163c5038401048633bc4d0899f26d2228c49c8be704e627b4508875b14421beccb295530f96552c0a5929c93db189c3f89a0714251d6e3bd804114261d6caf48a1884e72f9c49c82430f3a1fc418581cd274a0ee4bf282733211) (q (ReplayFast.packedGroup 6 0x1732699d407167a109c59f4d31adda137cac64d2d98660b7c5a04d2780a206ec6004b2d8c5e1e443bb4a7f8dde5d5a538c31906d1211601a814101b62112531d49b1355211e38088468c7f189c19e8333301a18fa52ec2c32d9a640c2cb4a55934a17dc64349a58bf226946214a3f82965b024d2c9a50bf220bc62449a58bde1c4cb17958f147e10846028631307e17d42fc8167187a2d0c4198835048e311c622877b0dfe1b44bc38b81140e30ec2a385450bca2694807945b33820fec5838c2713421bd405a95bd05b22cb251fc5f917d928de08783af06d5282611398a493f3046c1b64097812e02da4f8c2050cf64db24e0c2df2ffd26de3f998d0924302d4c26942e8ad335245388569148e1e142f28d33123e267c41d99c114d113ae36e84ea923b1b5c69348f38f0a1794479941f338121d625a85368e0708c41e7456994e2352453189f9136e291c52a87850ad227c443a8a2515f628fc1fd8d2d0e0628da43ac78507fe34c445e899f298115a64db8c21144a15a452787b50a86181495397ad10fd15a63c287ef0c5200dc01c80350f5614ec2b48921123a247c9b488b7133e0c1c1888875141227041e298d7340629724fcca630c52352c4db8a4714aa1e142f48a372b5e293c3d5853b0e0628946a689f11066349453f89c10e0227e26a6c7ef1a620c2ca364703ab5e293c3d589b7196628fcc1e89c10e0617fcb138a7e9a970fec4db8a4714aa17a457d8a37144a0ffc20089f11a4a2702696c6dd1a5a4af44064d4994ee20dc5384d43806600e42f184c70da638544794d3f93224b0c95f4d358c02048c96d8d349a770414bf54d398f6a582a69ac601247113ae0198039098e179c2754d338bca23ca698c037006a0ffcccc48f38a7a23ca696c033007260b2693c7830c7d1dae5f583ff16fd044e06b821d26a21daa060d69b067a224c43981128027004c0604cfb802633ea43fc01310fd32c60098cb09a4b004cc49411580260452691c0132fd1347600999e09a37004cc414d0380264eda67bc013311d32ce00998a69907004cc6c4c218026628260ec0133049300e009923c9803004cbd84be780264d325e7c01326792e5e0099778972b004cb1c4b7d80265d124cbc013132d2da60099236965f004cb104b2d802656fa2f0c0130bc12bee00992cc95d3004ca4e4adf8026547256cc01327692b4e009939c959f004c9ad4977802625da561c01326412ac600991fc9543004c9644a9f80264b0254ec01324bd2a6e0099254805f004c017408b8026022a466c13f1199154e54d855322be137c8ac455389ca154a54dcead1d5613747544a9589be3a42540cad515922a9c36c8ae68e1f1c3cc714a798ff2655a1bdc37b25865eba539c6270f160c244be476d8ee21d9c3b6875f2c8529ae60e845e94cb004c25d931a848b00d412247e38f6a1f8a4dec04b13791e4e3f9879280f3035403c4a5f882e389a52bc7ef18010fae3d383ea94a31dd45974a49806e32ca520c6cf30fd28e63c28b2c849300a41244a338df6495a518c7f3332528be3c292f0945b1e14c9942a18a3a0a82513c43515f5084e25e821290eb1b7c43a42a98d7a0aa218bc707062d24b63c498ee8db31c0c49645418db21502510c77b2c21132e3c284ca822704e40894a1f81ca308250ec21b2e0111b6373846c94330c94c734a15814e642a509c0a728c52846053944c9417029cae04a07814e576a1b4c0a706d10dae053836a8f37029c3cd4055808e0152357c7f30d5d27fe05393f293fb10a4b1449fb8dda48d24f9c7a7283126963c289a493df1b8ca5549ed8f825f0a4f4c7ef318527963f89a06917f1e2c45f49df886a678a4edc7872ee5276635b995893af1fccc5e49d58efa57224e9c41730a1274601c9404822703dc08949cd9392272e33193b89393029cb6349c3872a4fba4dec0dd1a450d9e26f83669257212446a830b2b6a1a7c1f1484d8a7e15fc426890f125526d61d683a502165f024cdc40f2e49204e3c7881292c305fc77b49578f7e62e242fd9a1272a5e023adc4152ca91a4e3ac875f0b39147e2079654817b131428f80bd0a2d194e74684e32099193682d850d20c1191e029804d21de3c8c28690ea8b272554af5929e86db029c1b645658b0651ba2abc7dd014e0e441e8455182a25aecab6812d0266164cad3451380264a1497643bb82860cec1dd446184621ddc1a695710c8e1a5c1af870d0f31108e1e3954488171e8437e84850cb2258428943d3ab32561428282930c925d3a1c1c79d0f4a340a1b7c77b0f0e266a1b3c0d52dd50cfe2fe914e859f5ccca1242a58dfa252cc3742a1898a1bf4289429f8296037c9434273854a0a8c89c42679e823ccc1508f6283f3004c3b7932125dd01f606880d71cf901ee053831f06dd01e642f969280ef10dc3888257059d0106009923d285d00fe38a97332ffa58fcbf8403d8026013c9af403b8f0a17949eb97e0802f51c49b1981e802b009c268983933cd004e01d8013002a277c513801704ce0c1c18c803d0846282a00bc03b144e005c3a789570079005e1d780170026300c1fd8a730aa201043c189bd19ee29aa01ec0170026300c1fd803b144e00544ef82470aa201045b483e2802f004c1398015002e01ec9bc820f00ee2a044ef8a0b0622108c01e83af070629943f3985e807b01dc00a89df0026) (ReplayFast.packedGroup 6 0x3ec487890fb1ed243a2328c82f10661e6c308861f2aae3dac32881531da119467c68ba688a320cc30f87f90ca212dc23a85bf08a2054c6ec882909af555c5d3427b810601fc2df400b906620bc30f861b0016135c13d84bf1fa5135e3cd86ef2b321414239864b0b7e0a4c0ac8ea484f720bc419800b0f361bbc308875f0bb6029c30f87f902e60564945811d0b7e008c04184b70ca209ec7cf882909ae1b2a7cfc61f018a2e9a005c8330e363e7c3dc8fc300153f4ece185be9f8712fc34a8fbf810a16fa005c8330c22187c30d841702e6056494596491da2002a7cfc61f0ff2105c69d81729f3b365c8014d8b846e362a7cbd4d3087d3e4680b90e3032641ea139c27304cd3e363fc812f28de1ef4ad34e9f8d6e51ca005d0fd1d3e43c487d800b21d93a0e358998293eb3a0c4fa44b18962126a7c2c1531c453dae83f8f25033243f27b4c4dd21da560c83f46658ff2617ca9b92650cc93cde04e80c89e633cc458a4f338d9e1df4afd9552969709845a54f3195fa5df45804e559caa2c52797d10322860cec7df4f29804a026cb314f11887253fa74bd0891d2e3cf2145cb7708062bf213ec28b04f93c1635b98b69dcb452c84281991e6d3b76054841e9dab4e6c62442e9894e0ba2769c33b23113a960b9828702e926fe7d389bf218d2c8636886d516413a6e368960f1d352be60a08af89d371e1c22f4e8d809601240228f308017406c271800a9c2b385400640d79d1a035a70dc04b1c3527d67528f8f027a3ea2005c57700150ba6174934f145227d4bc38a7a9d1b036c74640d79d1a037c06b8e9a9da33b440be818320d53b468038189217538566618e149a633c9480d819d21cd2e9e6988ba69d971ae4b024ebd8c664e0270ace151e213aae75e817d03064182754cf05030a3ff208bcfcb19863a047428eab1d52045a761c18d1dc53af68598189200139fe28891829a2b036c73f4ba7974e345477e819d1fe139167228e7e9d6b05f40c3818921513ac61c583d09d5b40d40c18ff685d3036c1744eab82fa06246c9908d022e3e92754c33b1fe53a0e0a08e829c8b037c7224ea1911e074a724cea11c913a960a181410272402a751c4a708d5362e0268d8a9d433a840bf817d1da13a867c781911da934c668a8d310316061c7714e978322408a748c0a707961fb2746ce8d01aa03747554e8d9d2e03648654e8599863922741c14702763e42070c04d01c2022a740ccc31b4539fea97952b1e790d7625a835c9cf72fdc5f6899117e139e60d781b1011539a695c880686bb03b41ae4e659c963932730d38d0f0654ca696cd2d1609395616f8b509c9b278c16f89c49c971c54c5c4e0f8282383a724ced31f3a06147c64e4784b24ef41684e4581a23c72721c695180a022a71dc4f52d9d38e625191de9c6f014c256808a9c4f06148004e238ff204bc41295a69c3f06147c24e1b808a3bc2466c0471199385e58782df169538560c6818520d5383e0a281392029383609d81491f2d381e0c2818b20950d761ae970a9bff05f481741178282045c93f83be9a0b05046824dfd89ea21d26fdc591026937e66998b549bef1bbc6fac791245537be6f78df5043a44ca6fad14d1bdf087c112912a9bcf0eac05b458b8b161db232dc1470cb5340e1908d029a6b1e9c69a4de58f7e1672698cffb20e206147814d159a2a065c0c081931dc934565d3817f02fa3bb2661c00d1a2a05f40c18ef8801b003468a8cc2801b3bf47f8819f20f900269ab855d001200346984de189c6137c7b748a5915a525a1f1c40104861b7c45283e29bbb09346ecc62f0dde1b2a0fcc77303f1375e2fd8dd70bca14f44d494c11356266440e893b29cd375e2fd85e5086610b421a94c1133224ec9938dd596862f14a798bec9ba71794c64929727a91cc6121873099f7013467d4dbf845e0a041824469894e11a42924dbd83760aec02884b90c9249a413c8aa129e936eead396228b5b15d407b85ac9b6f1fbccb74db1814e51626d7c7152ff934560bf8d149b4b22aca714da39dfe41b40c28ff49b3314ec3d7948a924f12144be892725350cae012832a9b2f047c9cb817d030a3c326c9d0991f4a0cec84045b1895616c26c5c0e5011536266c48d8b1b260cec7f484e31fd9364e8c884e32315362e89084e3224936267438ebb06763a8a6c3c04f00a20e8a195c02306553616028822d011535ee12199be9ad71bfc37e86f916c135a63c4878d176d357e05f8910930b0c4412189849ab71e2431d4d518286052c7f54d4fa00a06147874d4d814e0c6c207972e963b1e1c1ff8b1c9a972ac41fc420f8192031c0128081041d326628e8c989a9308949a7487f89a621fa1e7c07f079d33a63be891b127218ec3e581c3075e0da25d9c3b30f461f321b6c23304720db25d5c30b1a2d2dd6338997e93bb2eac5d9878d19d124ae4958c4f0bce30a2495c5e50bd230b2352c7010df62dd2350c24f2e5118e625c852388a611e2083c5df020e0472122c0f91cc90016003800500060004122956a89b71b4c4a584db12990cfe1ff892a84c31b3c3be862713c227745a186fd105e2d543f8879d067e2d2426495cd0bee26bc8a78be926d2252c4a6814b0c7218ecd05844b09520884130852327c50cfe5a2882f16aa2d0cc368b412b5e2d1c2d2833e86b3131c37d88d306b226ba2e6c6a50d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c7eb40979f7a025cc904313862615642ad8fd0a02f11f423d80892d7d4026014811c8edf41f40c990188ec71d8c3b783a68fb7402480b47d38fb61f4c3bb5017a8fe2f4280ac0a72bb1404619183a8a01310cc5e84f819f02062c87950018f0a1e0c3c38ba8903f07cc40f4e1f9c3e4192795c6df1e553ffe3bd94d89ffb1e74adb87ca97571fd45d54ff588863de618c83c529761edcccd4185830a3de27f9cb0908022fba1f1c9ab11aa21241f14fe3849e00ba7f0c4c9127a67c27efcb8708062c327eecfd922f20cec88c4fdb87120e146764fd5855a32227e6cc8917a20ecc5c64fcb8176117405a8d20855b0ab462a4fc3a0ce630485b4de781da379a7dfc2c3302619827dbcff71e02061483745c58dbe090c2e24f919f6e3e427decfbd030e06147b14fbda08e062c77b4fb79f6e061c0be90a69f6f400c0c09046897712dc25d4fb58176128472c4fb397f25df45e84f9f978a0ecc5c04f9d8f021dfc5d64f8d935620727c2d3192e593dee7c3817f216d3dae17b82f901153da636b8a389e8310b45fe4f3d8fe21e949fa930e9e5f56143a04f2b8dae2c3a78dc7070dc2090caeb94c726321d2c9e14f17a32604f483442b581ca4eac15a4f079e2e1402353c6a703163c1a353c6a721513a96752986885830b049474f17899a61ea783c1811e1d0afe15982bf0d953b4ebbd8ed320ce06147c3480b8da25cf44054df983323c5a47acd3311ea37e2761c449094212226a7cd4f1e3640440c890749a9f353c78381851ffd353e0bf817d1de10036661800d1a9e06247614a6b9a360e9a4dac6fb14d50056055801488a31dd44da421589460852114c22908a13ca63f998e89cc31b5c7304f258bf2677a4c2c4251309001606a800493831b544e04f1d8bee67ca1ddc2230775092620682489e231ef47884e0d828238320e8c21b03a134e62da8d3894ff1a1c53f45139b0e144a78cc7f1278d06d601b81b49ddf246cbf246af8e161aba1e9c6ef07a5085606c8214939f1e1c4e7486d8f0221b2345c6f90d15348e3df8d22972f1b245cb4ee7a08e429c0ca91bc9da706240c68ef69da31b445164ecf830606347864b039606289c2148bfe9d93452419d910a9d8b3d3c19d8f2a9d574eac2ee4ea9b0d618ea722ce4523d63b3c26f91d49d0b117405d82cb058a13c2740d2af256e112a73ed87109c613948be4e459c8a3b1426e8ec89c8b138c27291ca874b58fca1083a49c4f57c422342ef85e20bbc0454e23863a0da219bcfd51f9a0cdc7db4e1b82823f3253fc1e314fd3766ad987249b5b1b3c36a8b0e86a736b41a981830312400a6d6d07b202e065487c4da39b46475a3cdced10f35368e2888f7a897712ec2824d979bc239f24b4c9691e5d1536229854c9abb5b745d349699ed23ef419b8fb2868b0d144b44d3b8dea0a5268acd151c8919063208d3b02fe389a69dcf0902fa3bca651cf2520fe064480d4c959e8240940c8908a93eb555c0b9492b9256316461b85e318e526f66518c9519421b6465349619e323aa40bf817d1ddd135e26b81728e2f447c7698fe68cff368c33f817f02fa3b9a33fcf1303224022320d0131e3a064483b42a79f3a365c4b0939684e719fc045426784e6099c153915486a742dc0be9066812f405c0ce8f208017002c308861f106609fc146827b012e05640459413097e5b747da96dd0e360c1441787f902ee385476880c7275603146e392eb307e1c5c2ee802700463ca420f854d104a029c1a98776812f20cc146827f04f6025c0a9808b096e20bc30f861b0c22002c097813329ba008c0858641016e05d43288a07083d190630f8172822f2de45c18b77070a2e3a04bc61f0c221c6c41981732aae002c13d828d060a186c69d84bf2de63f0c34b855513ea1c4c04b86ed19863a14740800d1f9600d41128d151d5606b444589bd022e5ac493284fa822f42c40c48ffe812f05cc3fc80970c8619046618e851f3a003408b85611d5134ee30f86111f691346268809e8033006479e46518d661b0427d42a7854e449a005c651016a002a0b0c16118b12df65be836a8f37406c87e819520fd002e41986110c3e194470d81590b7e12fca09828d1f7e3e14aab8f6b105e168c6ec8f9f1b5a070c00595211da1002e308882502b216fca09882f0f3612fc00587f91a760da43b98e231da134ee0ac85bf097e0a3469d8f8d0c6a07b46ae4fd3820667927dfc6110c3e521c9458fb5aaae38527c6cb8b17023e345c74f9f8f421e7c6304f9797023e365c293ff1705386e30f8e1a9f0b5b7426b4f699e5e0cf419c91009c37002c0ba4651801619426eccc8f18ae30d475f8c7a9b5b3ccc63e8c5f18a2547c61746518c3e05da228c2b70605002e38d800b0c6211443f28fc288a3002c308861f1ce6371c0c18dac85d3011c70d428d81123efa13fc07500e216fa005c00b016a1c6c4198451097e16fc04294d50c223f0cac78421001609fc3fc828d0e261b2c0a98159026e5bcc1448287105e187c30d825f30161044bfa8fb50ca2555c68a8fcb19863a047558ea90e3a08941744651906612fc2df81530ca11996c218f968ca3184430f95570019114600580b500160a3413f8289082e05bc2289903105e20cc3cd86110ca23e147b4808702ba3b4430f861b0cca126c6ec4f698c22187c30d85bf2c9259ec7688dd993ea) (ReplayFast.packedGroup 6 0x4d3c49a8dc11c064d4a066c95310d64224419883b0ee603342d9841727d24a2c4bc827108864d946dc8d9f02fa360a066c95310d6422410b883b115e36cc41987c50c5e035c3119309019a13e4306856b09fe0d9c6ab8dcb0442373227fc0bb0096001c7298e4f2e8639421b3ce5b017600e41b340cd92a636cc43590890c46035c10b883b2cb620dc6e480cd15324c2405d845d0d821acc27f8d79925637c2066c8af1cb61f1405d80392aaa040cb6e97130ad603341b3486b9b66254c41d88370fce055c1ab928b10d608d44b28d750d120d126bac7650ee60eb4b4383449227244c6ba486b86ae4a2c03296850d861acc31886350526371c20f891310d632e4b2082191af121ae48986c30ee60fe403294f3071e21ac6bccd791cb602ec01c934e9b6705bc4a948af9b6622bc6e051d18c5e18d4b37841707e10d9ec6383671b81396e05d84a70952396a6b3cd6704e1473e05d845d0d821acc27d91cc92a702ec22e86c10d6613ec41b87c512a64736984892a9acf11046998d66a39311148e451cb8d861dcc20883f92a7e0e441a251c99606359a694d6972d410d9e05d803910a2631c9988e5b1b4e0d9c69440098f8a02ec7338e5d1ade00246954e03817611747014e3d9612485c5f74d678f8a02ec71e8d672cfe367a8e3c23306d137266e48d569be3370c6d4817d1b1d36ce0a581491b65355e6e58df088c7118c78e8d569aeb370409f8d749af301240238d789b93088410e8dc885070a0cafc41b584da06d28e1c07500e615520d4c1a9188d46ce25591b2a0171b7c7ff4f379e6e1b2a7fbcff70326061c8374ff7a01606047fb51b7a87e2e9a7dbcfb7236e3c540c8900aa36f05fc0be8ee8a197432c1d34ff18ffa3fc439a86caa1cf0a9c4b084dd0c813d9e7b38e0721cd06fe3b0964f037d128625084a91ca138e62558e38a3131f0c1d45145a4c6125a7d3c14502923e9a882d62b038142ce7078dd09f8346245bf4fad88622d12458cc8f17220ecc5ea489b913622c2155c7090555198e7e09145067644122ddc6630b75386e7d681471c353eb686b81431f592b0e2cd8fe70eea2ba2280d5990a022b0c1fc4e0f8f3a1ea45e94e0d9c1a383a812ce5519112b7e2cc805315bd3f9e3ac875f0b353eae61d8c2918b6313c9118c589f1f47947f3855d23912cf681291f28f9f2cf4a9c8b50895b014cb7784ad089e38dc33084791a3a19dc3e74f739f1e44aa4a9c0bb1ade36a4b3f8e668f9f0764b824287850e254c85987ce9b473dcc6d14f8f9f3e17dc6e84f738a16143c7b94e0f9c1e3eac09f8f8e8a4b149425591b6a3772fb4623977d17893cee287850b1e7546de25391d2a367129425491c2a2cb09ccbfd513fa2ca087489f4229aed608a40e051a58ce637d2139c67d04e533ce6798b18a34308cc0f45189986a0ecc5e1518389564a1a7cfcf9f188d45f68d38575207d0f3e04083cea207440cca34b318f562cc28afc48518a51d5e2158f850ead449e8938c9297671e045d94ccf999e31ba81dc7910d0a4fe22bbc56f0aee40ea754c6cf1d51456e61999a1186945665c18c5707662f1a8abcc3f0a3a30b2679cafd08622bca665c2df1689331666585f70be63312665cccb0bfa33ca8a7d14f228531de9098c76a29f17dc8a6c5f31879451e72a97811c2d450ecf98c3e953b0eb41d3967b15391c163148705136d44ce4a589c0a2572e1c5e583b318e12f963d38be4a24f2d4c2188bd4a2431b7c935511f8dba2c1288dc5d5245e4b8a88cc71531892f963d48be4a2031bec88041cf989a073c63243859796313c1c28c70a21f2d2c5a7510985be2d1a5a5cb4b16a1440e42589b1181509d636a82df047e09d279ec6291e7944063d385f327b543f6114823730bd43d66148385178543ce0a895a897cb1e745f250f1a68e16ba877c7a70f56321a876c427179505860b08c8e915b302c45694faa1d31e74ca05039a34646842b99038a18719cc861942499771c54104866e83cf079c65d4d178f0a1e1c5c1432f92721e04367832f1a2d438e0f9976ca1c3212c4d194e8a1975f9c1d6472f89aa134c397802e854b1b4c15243eb86160faa863d38d265e201a6dbc7871b6d430eb588df6a17f1ecc3c895e09fe3095ccee47af8f5e0c444bf43278f0e671212dc25b064e07023f0d01b26511dbe3b787e121c936ae806907103423fc26c8cdab02fa3642535cd8714d53eae7068e0f1f552cbe59785dea17b435c7d6833b217d42ce11b87eca11b319c5f883ff17093fce7f98c58a0db41b482981931df137766ee824d2cc1422e11295f6a1131d743b287eca0f32c0c8295019a0323c524d3c9a720f24382840c4b5286141fe25a97f4a0f3269c83c81971e3d41de027815115a604ca83ad0f5030246e2836c19720a5418e35b86bd0e81416e04a9683040e00ba3b7c7e10edd414e7b290a903224122825d1b920c6064c85a5047ad624994b5a4f2f8dce3cba813c7b72029409625591eca03f0c641b54f819f0246da80ec42d17d50afe15f84449ec301240228f34942f285c0918aac8fc33d8475a9005031e3fea3ecc7e10fb21dda80dc6b90d7e1d02806c1950336403280cd06f032e43427ebc109073204d27e8c7d50fba0544b724f61830205f482441d583aa07024d3c9a7214a05fc7b049a78302062c78543138626269a7ded1a9234e)) (q (ReplayFast.packedGroup 6 0x399c25480090c5e18c434680650e3639740ab8d2b09be03642948915266203320abc6310176399c25480130c6605a46b78da90aba03e49aa856b2dea394c2b786191cdd049600980bb08ba188432841218c3e004a066d6ed012236a2032c621002700243b2877100260484032860f154a09fa032c1250012470c0298051009e02ec22e80cd1a422dec7da8065017600e47368d9505263962092c009238639c2090c0130176117432880cd0242013402980bb08ba194400491c31cc6356426e8869150d004e004862f0c62004c41c882f0d1a09c409286150c3606cc05d8e6d0ab221ec73986c10ee217643b2859704ed0496009883902ae184409280090c6218bc34680bb08ba194473186310c66245c05d84dd001218c4317868d1ce639642858c26824b0024318862f107204920abc0bb08ba194400980090c6218bc41c868d036639b4731855909ba30a2009c0130c36004c30881570d821dc42ec80bb08ba19444954157802604866e18e71017639742538891001200e431786310d1a12fc38d883506be155430882711c2608641168e6f028e37a40248603266d004e360877102ae004c09086150a5e084a090d1cf0027055c41a82710d821dc400986150bb239bcb9d914e8027370c31886330c46004c0908e411b1d04860be8da88027188c6e18e67029202ec2548157106a05bc10b8a9925160dcc1968e711122002431786312d3238040908e1300265a144188e2f1bb637a41358a48842f4c243b287710b3a18320b7c0bb08ba19440ab86bb0d6605bc3a08dc31b523a940bf8d5282df399c05d8d6f0aba394c02584a9001218bc31896991c0235bc6e1889102ea36a48e88af90442376a0abc21710f6085c30a81b302ae02ec22e86c10c5e1acc31982ed31ba3f2c2e9816f153e046425042ed801218c4317868d017639b42ac82ec842f06cc00486310c5e1a3405d845d0ca25a7410b847f1b8e39b473188910ab213746568ca5194e32a45448cab0ef61e7c37c865912be258c4a789932f6a196cc4c4217817606cc00486310c5e1a346e38e6d1cc6396410b855902921374224856b2c89085e05d845d2d3a19443188dc71cda398c72c88910ab213742248ca71942119c24288ed122a14920abc0090c6218bc34680bb1a5206cc0ab8e6d042e1854739887b1cb20bb4224856f09b25912176ce730d821dc42ec8e6d0eca165c72c856f1942337c2f38ce4842f0024318862f0d1a06cc0ab8d711b8e224405d845d0ca2188c73185ef09ba32b46528cab19524c2410b82710c1226f210bc86d1a0906ce00486310c5e04963468e70819b013c02980092386102424f80cc802708e4a9640098026187c004840900a6013c00980bb08ba188430c865103660332004c0090c42004a004c0130c3e085c8448009222a4c2409288870966004c2a780bb08ba194435988130ee620cc30c91e104e20bb4b51836b2dba019449580bb1cce39747298e6f1a56137ca1542ed8c5e18d4a87816914be555c6b0846305da2e7c5ce95cb1741049635988132112004c36187730c3204941b5966f052255046ce8d6501f213fa092c6c30c5e1acc31a8169052a0fc409242ed817618bc5d68b9908ca2ed210bc00926121acc3f380bb08ba194440982168527156446640098526004c310801302d6004c0b680bb08ba194472d80130d821dc441b8619042600220abc1570175004e00982938176117436087710fca186c41b86110ca2176410bc92b1ce1084e2ec892a82af15642b08d6c821b164409940cd817618bc5468aad08ca2afa009c0cd0176117436086b3021a004c844821324e220dc30a84bd10f20204119812502de140c29b41258d861dcc359829106d21282009c10d02ae004c0bb8357023a4a2c011812526160d12092c0cd0c2a0434009817706ae4a2c427812503661f9c7da8b59122601943b886c10bb220dcb4287c5017600e436186b30526107c6e3821704325c3c62e83531b22170c6d34217821a004c0bb83572516055c08e8023197253cc06483448027033430a8833107620dc08696850d8605bc1768e0b12d61eb400982170d12046454f42ed8d861dcc0b783f704e25a1435d86b30c6218d414884a1078a0464b2082ed05a234cc2208d471c7e06346dc44a18d861dcc1fb928b2a8236746bf81951c65085e0268344821b03343608771021a422410988330c2a086411682710bb205ccaab887b2e7634f42508217229e22446e2410d82e618c431a810d078a59041e583cd019a1d9435d86c30eba4c740ba8417107620cc1438d6727520b44601953e821b05cc066887b2aae1dc43b988371076033430a81750b66043441880230eca165c3ae828701da1aec36182d110d614ac83b486b819a05d441980ed016e10448e445b3819a02ec22e86350c660bb42d985d3005e013c1a245b381da14dc03a9247153e472c76e44a1894202ea066c86b211220ecb3280cd0ee618bc31a85b306d20fc452f81768b6716cc41b80bb08ba1944984928b1af121ae0668177019a16cc05d845d0ca220ec34483c502320bb454c83448d135a140ab86c30d664a2c08e80230d120f3c4b28291016d1a2636186b3078e21ac1a2953f0d120a42435c6c30d6635d4148953f068916ce066817489ff1f1405d8e2b26ae35921b3ca2b13ee0ffc53e42179a521f1405d803925fa) (q (ReplayFast.packedGroup 6 0x1ba4179828503760a42345c68b194a2e045c8954119462e1c34598f90ed61b743018b79085a20ec5c78fff0bd22e0a392c9c90c651a2e6518b8716f22e444fb954107f62e34368868b31521bec68b8b83170210b430192e3135e26ac9b4894b10925b445bf97ab016a515c22e851b0e4a0b644fd828f278a2e22345cb8119462e1c5c6860710662e3cbd689f7183a2e4469795af0ed6147469e8b8b170617a43454d3d9722328c5c395af0ed62e3441989f7183a55045c78b83022e2164191820b0d422e22697cb8f0c0e2e1400585ff1a5e32ec8ee85a5170532eeb1984950ed612bc259851d23dd1ee63dc8cba9a5f11fc2428b8b1a571ee4ac78cbb99761f4421f4ca3970234ac5c9883519462e42695cb910bf22de42168707288a2e0a60ccc190bce4382694c4cf31a650da691c14701b63522690c19b032a40da676d08f032a40a266fcc7b17120ecc5e6479f8f860dfc3cf4be3a1923ce40bf90868013002443480c48d675184a8287bb0d65161e5f1858728dd336635985812dc5124ebca820d23f21c5498982590926348c68d812b230932e608181312ece32e266ac4ab0296214a0acc1592dba2a64081928b24ee160443d4cc5851e3a0c74f8ddc8b5b16b463a4cb98b020d3a65ac4bd1b0932c6ab49708995b07945384cab865a4a2a654cca91ea2462c2869186995332a47a4850b1e9532a62878e7e8ae715cc818464d8c9a3be210ad18b1d763d4410a9186830b061482e4ca786524fa24b5c411172e09444b592e7045e02d402081af02ed329641a8b9299472e345c187850bca67044cc893b31562e02650c5f51855308e20c93990aba5c62141c0eb050530567f28e871fd2085477045ab8ab616aa5f1c6b324f92f663f791209783013c9d04bbb8a2e243cc8c4bb582ce14f42fd94ce976330ac5da883917612ed62fe8c26976330a441b8c2b186a2f048ad4bad9c4e0fd25d0c9ff2ca52e7e219929129212afe09a8109157d0026a1f8008973b05dc0ba968315320a9a543c31d150d2e6636f880696f710b4cc349f3998a33624b3c6fd12cd13ce49489f284a7094c7f144ed89e613b431a45738aea15cc8c34b6184e250341f84b5997e610045864b578dbe447a54bca9717fd2cf62018b18965b33b4611803b1775245646389bc8edf1edc053886b2b711026a188b2c84e31dbc20482709227245448942d585aa450c16a8f1d22992cae1ff8b8695f3029ca934abf9532584c1b54aa59f5a2f1a54fd1b9235a15747ec4a8da1da2fca544c6d316a632146248bfd048e5cd45ab4385870a2fca543c1db06d129e61fe8f1a885710ac5a44a5f8ef6315a524cbd90ba632d251fc40d142528662fa85f91979284621a8b4886cb10b42fd85cf02ce131c3a68364940f00bc56f81031431264e2068992937b1e8ca72480d8bf626f44aa403b82ce1e1418583ff101a00ec4cc86ad2fad273621a8b40937b212c4d8933e9327029c18d8ae892f31beca22495f92be2faa281c5031911257e87a8c3492a72fb428e8bf8929f2d3cb928bd08aef40e42bb917c926b048c5ea4917886a357a48ac6010c0630f2489d2a918d1057e1d4815f1b0900260048f36919b0024c7e48af80123fc2448c00921e51f6600487d8857f002415f488780123f42440c009204d15e600485788fa700243e9487b8012405243cc0092c6921b60048de690d70024b72427d801209f2434c0091c8d213e0048dba909b00246de455180121542278c00909e1144e0048512906300244404279801209e2230c00908c11f8e0048a788faf002459547ad80125d023cfc00919610d8e00483628eef0024704477380121f8a3b8c00931391d96004925a8ebb0024c95475780124962398c0092f211c0600497548d970024b9f46c380122842360c00928350d36004834c872700241c9434f80120d3a35dc0092e29165600485948d670024ad346a78012281a351c0090fad1a26004950a8cb700249b343ab80120eaa328c0092401041600481048c7f002494245898012162231ac0090d9518ce00487768c63211c66a442f885e2f5a317c5f9145d183e2fb91028ba702ec951899086ef24e436887850df262d45108c1f313252fc10e80490b4e1c7c1bb85d2835306a45e245d381be28fa2e8ce1f194517368db83f88b671c445d845ad969210c45e5459d991e2f54bbe8bfc8aab1b8c3a0454f8e0e1c045b044a78f3e129a29bd4090ba114966408b4f2e6631e215ad28f00120ad2281cbe31fb6305227fc0c50019129e37c865889435b44619449faafa2fda233c39d050a1112231c43317a911468848b0a84e31dbc1388dab1d6a3fea224d2b930fd10260c78daa87e30fc4204819b031e068c77e440987e21a9c83e81971e450fc61f884091bf241c2204c183031a3c0a1f8c6a721c90b2e165844486bf12cc9924345885a2fba176c08121f90a4e384875684ff013482d42778a362cf20e2c82f038909c60c1900c84d71d9c22842458ef63e7210bc4ed20fd084e3c5863e822700cc08941b38bc63c620b7d9450d4617320abc5f11099049625989cc8243129446640cd8dbe1cc205dc5ff1b31019625285ac8027088c12240098026187c0328125017600247368559019a34bc2728c28819b004c89680cc801301940929309001218bc318868d107224aa066c125239a01960908e710176) (ReplayFast.packedGroup 6 0x7a660286091581057e20c86190c2220bc5428a530bde302c4d592cf135a24e44d793690f3a014c028807300ea1814526801f0d2e5d6c5668adb0a7a64fc991401f80de01cc029804f0d26514c1828071003e008403a86eb315e59543ad97cb2faa59c40f483d92eca37944ab87bf0eea1c54732815f1a664f4cbf7441980a60144026804f00e601d45628ae119121824302975b12ae2bb456886970e2a1e7455a89eb326202fc21a8aeb1dda1d6c222440b94ea007420585ef083117c6029804d009e417477a850d20b1106654292bf135a24a4a468a4c88173014533401d803a2914038806f00e620d403a88331c861d74038806f00e6007441a80751066390c5228419033e0134029801d148a01c40378073106a01d44198e430816142c7bb4419809a013c83584190a22142c779441980a6013402790570a1e3bc200ec01d0832191c5228053009a013c2f88a5317825d4c2d185ed0bca2af455b85f70ef61e74b008c0a8be310645228053009a013c2f8864d0ed62a12323ca4500a601340278af10bee193455c853d0f720134029804f0bee19342648bc12ea6187c5778647181605f449e47b995921dae2fb84c900a6013402792bf0a7e26ac96785d51986064430f972a8833007420c8ad515e2291455c805300a2013402786030c9a57f456492bf024626b451189290f721dac2d187e51662620457347b995922ae40388053009a01d457785bf0b4a5c6220cc7b9083257f45574419948a1ee420c45fd885a617220cc053004201340278075157a2abc55685fd0bda193450b963308ea2a2c20c84c509ba577c2cf8ab323f2279a3dcca4514b62a14029804d0bda17a4afe804f0c06193451e94370eea1d9c3b5807100a2013c03a85bf0fd20ea45298123141d1dae029804d0bda008403a86232e3215642ad8419273211e423a81690dda63ca3aec053009a478c7c5850d23dd16863d98e4a8817014c02691db0a223dfa00ec04d00a6013c41b8839105e00742d1861f150a291430186470c9a29bc53a8a4d030e1dfc20543b38766457200ec053009e188c2cc801d0b422aac2ff8aca803b014c027859914a600743ae8a44803b0134029801d0036007c0108aa319125c642d28ab48ebb014c026804f00e601d42f697190c9a15d48ec851d0eba595434b91e28ebb014c8ec804d1eea04fc0b6816b182a3b1c07b855b1961199602980510e1a5db230bc053009a013c6a743d58fb20f522f6cda3195d12be30185f91a11102e3ce96012ca50626c118ead031205f484c43b39e8614348b0437b81da02da176d84728bd0b5e1768302857f2e145e483b318c9055641a8833020e322c5c881610c0e0554c1e8c3682ab3124c1f8b530dfe2ff43fa86d30a3a1314544958f08422604b0688d8820f055430b82d719160d9c0838c1d0c0e0afc3fa9541186e0dec9539615098620cc6248c8f049e31640b0986d307e0c8c63e8a8903ba19921bdc61702aa2e4418582bf186e0b5c6458367020e307430397ad0fea423462485ff06f620cc647437b898a147400580290f021e842058c852b1e1ee423f84950542021c257890d025e397c8f3943320c10b5e41a810782aa0d9caa083fb020e35dc21084450886093416b8c8b0e2217b41799557189227ec1688c0103e608343028c8506f6423216bc1551aee1bec0838443088a108415f8c490c0630dcafe908d114e26bc48782a108fe47e476a42bf82aa0d9caa083fb31f20b5c15f81068d331c24453468baae61f4a30bcbfd02ab05546b9868b07fe185c41a8bf88c2f05546b983672a820fec38d861705ae1daa30bc68b07fe185c5f642d785ae093c60e46178a3a13140aa8d730d160ffc1b3954107f63074303802d0c2e42342ff883317f632ec2058d2b17ed185e95386b70d32185c4b94699849e1a6452082d930b22fd216bc75d05ad145e37e84c50a3a145a16bc0b528ae14c497294a12c6d055634583ff05ae1dac0aa86171355055634583ff17da0b5c3b5815517f2180c48582a108fe5f7c605908d1a722fea485c68b07fe0b5c3b5890b0c2f2124b688bee8b3f180c38380bf177505565f6881506ce055459f84451a7a277a0aac3fb2a8205545f6881506ce1fec39885ed05e61c444fd957b2aae0a14a5b8c0103e64a0c221860531ca42341bd8bf682ab1084513815526550b5e34583ff2a820b5cc7c8bf885af550434583ff28ae133c5f68707102a0d9c1fd86d1254e0afc846995d135e252c16b8b3f0c2a277a16bd4570b3e6472083d54117fa185c12683fb14fa324c7a0815518924cac3018c8b020e42342a195af254e1814cbd8c370d7a3004bee851d32f208248da859d275a34e2083c1552656322c6248603049a15acbd789af135a243c4638107186e0a8423f8ed50e2a47e416b881f17a9041e0aa84cf016a041a30bcbfd269655041fd8d7714fa2d4c62489df0c0a4234bd787a7135e351453e8b5313be18143018ca51a5e185ca2b49df980200944ef42bf888a1fec26786f5057e6472083cd2f020e05e20aac7fb2aae3314178930b275612640bb810782aa041a69ed54107f634f412682f30bda555c9944d3d87f634f46a2d5572a0605da69ec60507f618646974ca597fa30dc5a984c5017e32924efc0c913bd27ee12785ed0e22555c4fd4d2f9aba05d2652cf631222351427099f493f7)))) (q (q (ReplayFast.packedGroup 6 0x26bc9b4929f1869007e14f81cb28a61e543af8d29185e514c3ca829f03663104369851d003e17bccd089af1296682a00fc1b30396514c3ca829f18821474369875f0f3a1f1420c85d9049e130c35e8bf5336e0e24301859f179a007c4888b4b05b202e4bec429f8396514c3af81b3053e0ab4232885f0bde176a156d4530ebe06cc694841d0de62ec495386c9203a535a14fc1cb28a61d7c0d98d2918520a7c1a29652853f26bc4a58a411875072e0d982ad189e12343ce8bef1496291c5c181cb2b9a30ea0e5c77d0d9e1e744d789ad26d2252c49c8bab2f0218ecd05844b2aa64fac29f84a903960a7a246c2ad2efe3142156c1b3055a12345f9830b09ee30b4281977f18d5140ec368c3e89ef1e740d987f1083a595c63599891dde1b3c215897508960b64c8e448d970e0ab60d9853d055a2de4bbf8b89074f17ec47385ce855b0ab442d879d03661bec963997517d6595c5fa42ad83665dfc2fd99a132ea26ac9679897188106ce41c81c50366045462a94db055a0ade3018c44855b20e420e883719120714a7689ad125213dc41781b3022a0ab450d875f1a521de43b087592efe1bcc24683af056e047ca468afe856f0ea41d39283088a093415b8290891b53b44d689390f3a1f34bf685a318c618144a48a5d25163f241c88a9e855b32245e883d10886140c3ed8fdb1f9a25745918c1b0c0a45e20d9c839106e32240e2879d03662f442468c5518de0ab44b5843312fb653c61941b3838a20e40d9848d8bf631ba0d9c3731072107441b8c89038a1e7450d87792efe13dc3798c5518de2e3429e81b3186602d44b581ed17f22d3c18589fc836714f463c8c890f3a662c2f181b3129e173c60642978ebe1d64246859683db0934a5c8297045e07b4014817712fa05e2435c7590ec22a721b5c319014e5b74435839706d526e61d483a7040e11124cbc3c103c229c24c9c7c310f526265e38bef2efa315a4c0cbb1187125f60d7811c83cb1a1c0f2975692f712ac8ed46518d7e1ae407386508ebb054c3ae4493820a63c2008c011092525ae008896a92ef00444c942538022094a4abc011140d24f600891648a0300442804273802209ca485c011158523660088b2e90ff00447b542ef80220bba3ffc0112fa51ee60088b7c8f3f004473c47838022352a3b5c01113110106008804083f300440fc475d8022299223bc01108ed1ac60088c1c8d4b004443f40ff802203fa34bc0111a49045600881148d2b004468e469380226762335c0111a35199600889d88c8f00446814617802233da2f8c01113dd17860088cb28b430044641456d80223082241c011180510c600889d288330044600440b80222f9a1bfc011172d0dee0088b9486f300444cb436780222da2181c0110bc107a60088afa8373004497f416580222ba20afc01115b1022e0088ad280eb00445674073802225da038c011156101be0088aa080a70044936402f802200ba028c0110115013e3529624809b0674802401f8df63762008c0110c2a013c026801f0019010e1bd8172804322c48ac85e52255007e3108010803b36944d7401b847e1c12008c01102be29bc41c8a7c8023057c00e801f00ea07a42f7930f135a24e4308807100e629d4008804307b2006c69f8a4480371fdc4fb805300a2006c010804f2f0a294c507869323121dd43cf4043a61e26b449c89af12c601440278aa7140226443c0978515922fa451183af23121f0c3ba837e802317bc98789af12c6628c4bd89ab259e252c021832d00de26e455c8aa706064ffc2418be91592181456a9897303e618c0b2816303720042037c71b00de0144026807309ee62bc27783051b5a1ac435c98b505a239320afca45003a007c03a83670bde4c3c0af89aa86cf07a41b38a5b0c0a294a1b3ca75090a17bc98789ad1252500c52641e98c3220dc53e85ef261e26ac0af8a5b0c0a291452984850c2d057e4d48a4c80eb01d44198a8480eb007400f8075150a195c41786070c122a0203ac01f003a057c30c861103d220ac30480730cae01d434a8a5300a6013402790f71a62381c77d85751eed07a63ff883d02bf20d4542401f948a007c533801d180a17bc0298051009e057c5428a75106e20ec2d087b314fa29bc337866d0da21af433987e714c21e0c0f48a0f1b0e0ea4210831906420d9c4da41e993c61ea421892dd1d0226bc726894b285e61fc51e415f980a17bc0f48a850f8a057c039807500a60144c40869723f2302c4d7894b06f21e54a298a6f13c627044e243798f8a301441e41e98bde057c3e28c0500a60144039807503d21a5c33586b1141e2a142f78c0b135a24e4bc2994b09de27da0f4c5ef02be30140f443038ef61dfc55c41e98f8a20f4507875b2efa28aa0afc7c5180a014c02888390cca2ee43868a8514fa283c859867112ae1fc438388170ef6298452989ad13563ff4313893906f21f242b6897c803f007430885f1003e20ec533870d12ae294c53a85a51499007e00f883702be299c00e86110be21864037805300a2010c010804f00e601d42d087b3060619bc33686730fce11e48d99809147a14748099023205e413401c8d2282bf014c028802100ea2b845758ab50f6619bc336867308f22b74c048ebf1525007e00e840b03d2106430c861100a601440398075150a20f40af8ac715c62adcbad801f0d2d) (q (ReplayFast.packedGroup 6 0x158471641378302366a07dcd13043e088c6ef8e351b9e0e6c1d08724814b017cab24069aaca366a033c62b0c4e3a8c0fe40619a26056202fc62d0c52019c02f8db50282051c09d8d631c0a35f40308373072a4a2c6ef955d0295018602f8db5027635f40a08d63028e38140a48e29026e344c65c405f80d2017c7028143027a358c54c8d7c80bf366c02f8d63027235f40a28e2900d2344c03080a70b0d01860348d9b00be358c0a28e292df238d202fc06900c2017c02c862d0c5605a47168d1f01222a646be813f01f638a441f885d014a138c0fec61d1c49052e316862703f901a603080670c5a18a41b980691c52051409f814b1ac635f47028103072a0e5c6cd8ddf03fe2264998833483fb0cb41ad81fc866b344c0b48e2d1a3e024405296d309b2138c70e8e2521020d3a034c37300be0164033862d0c5618a40348d7d0272358c1a18ddf03fe0cd444c434380d235f409e8e05071e38640c98d9a866b366c07d8841012205a468f41fd83a6373a034c37300be0164033862d0c5618a40fe8d4100d203d40818d9b1ac6024c0a188411c0a22641ca81ff1bbd01a61b9806900ce04dc689862d0c5618a4b11956f24ee15ac2c08e2110f61224480889d03fe0cd20fec06900ce04dc689862b0c52038cb7e96232ade49dc2b585811c4221ec2448901113a07f419acddf072a381494581431ac507f6316862903fa07fc14d83730186008c93e43339fb23e940c98f988663466481b819f1ea90c368bc819f1e8d0bbe82982c9859206640ca8eec85933c0c0cf8ffa84d340640c0818b1e01092e04e85d884271bec37e8c4a81670bbc12686f51a760a4405981e100a107de36984492da107d62168a78839310a426485f902ce2a3c3a887450e961d4c4a241c78d9e27fa0e2c42d0199003e007803b18b620e40e381c4801f003c01d86e70c6e00542978c5b003e25ac05a85051e0e324c6259647010635dc36b85e5145a03146d141c799262cf45c941c599263da4625403b838a00ec007896b17fd07160e3883717262c640e28c5b05fa467c98f81cd0c6e442caf29168838f20f40e28b93191a1b3c00f8637221e467cb908b18838b07140e381c9322a37420e4c1c5038e167c00741c780762ffa0e2c03b17fe003c4b58c4b1726316c64986d7167a28e201dc03b172504463f984c912cd00ee185803b16320ff41218b332fae254201dc01f07b6316c08886cf1726324c2f2803a8223316c68786d70bca2cb2007c00f1871043e2fa8726801f316c2c985f50fe607240e28c5b0a7a15042c985e30d221e2c263861301b212ac94f8951127660544ac8923125a158c23282c9022202444ad88c1124a14746a186cf03ea043cb48886110ca217447588e53236071c003800f114221542459735314607dc12541c7838e1d3c19a8212838f1e2c31388b70f8e101c5418343038e210a087cc5b0a824a7c4ac8923125a043c050826907f605e2134cc5b0bc614f40e4929f12b2248c34881c503ea25443f9892d04d21e2c31388bf0f8e22da134c1cd0e9e084e19889d483eb1fcc29e85410b26178c348878b098e184c06c84ab253e254449d981512b2248c496856308ca0444048851d1a86189c2d78937125e24c448188f92662028c0cd819503ea084c45b830d04d2122c2268aa9107d09a694f89510d9e09a2109d29f0b5e24dc4a886cf0e9e22fc10987b104d31be4b9a8263301d084e1d88a832e1d07d647c88c30d9e09a4109833306725cd43d8848b07021134024883f03ea01b2164c4650d9e0b2442c88bb2d22084c430857121e1149e208979c838b316c61c81c9253e15044a8893b302a178c29e8691098e1e2c30984ab01b20714b48886711e2149a0e2c1c90bc64a7c4a8891b133e52143d581c519b91eae49d981c839318dc5cd8a0514062ebc26384650bc635a429e87ab0bde150494f86910c2603644a889590b4612ac28d893b1246605449685630122626c43988ff10c64bf4051821904be07240f887cd0a4f607429347cd84be086438d82e50c46632c88695e3220d158e29e85e308ca24b40a285628f57164c5d7478fb1221112379c7c302c90986130883918a9098600f82610eb63142130c261105e316a340cccb1611167e3c784152eb909863678c4f106e315c3ce877d04c2112c4ba891b0c76167c5c181cd1611167e207831b19d1098662b879d0d9e291c5258b0905ca0b7c17382610b3e2e0c207831b24f227fccce459f8efa1e7437d81cd166627547998ea912a2052c2559203333e4a1a2aac77f0f021df45d44503b32210b47c244f78d021552246c4e717dd11ce241979f31e611cc0588050840317943ef41d58402075220ec42d17f50ab65de8bff1896321c5c98c5b192231a448987f50616169429d86290f56249a14fc7592e3d07b6127917e803f1bcc27788e9003d06ce36986cf185d007ebbf801f105e0a7c00f882f03da316c0d98c7518fe514c625875f30da34a461c41ed905e007c62d81ed105e007c14fc41d0de6204c64841ed905e007c0d981ed2efe2ffc63f8167300107b63e2882f003e06cc38d841d0de62ffcbbf8c3918fe02d431386cf189607b4547910e839717f461f401f883a1bcc409801f17f6007c5c7830b039606cc37d842d18e2315c2fd8bb51f19072e00f94530ebe1e3c3ca8d2918f62fec62b8c470bfa) (ReplayFast.packedGroup 6 0x38a42558039153201ac7148d631b365af4716406b8ad65ac2034c03900d238a493e8a9900565bfc0bc4069896a018c6f9805f00d636d4034806d011a05447028091012a5d1c710409581b6012c2528d48812301ac01c8a9902f5023601c8a9900a203b40b8406d806a00cc6b18d1f029a03b40284069810a02040318df3007201a4096406b896a018c6f98039029e2f3c078946100d32a64034808d1c0901a66b180230c52189c71a8233196a373c6ef833b2aee0a6c15180c31a81018e03480631b6a053c048406380d201ac702803900c63f4c6b180951c521d7410c822f1b3601b46e7409580d200e40318fd31ac638b42ad809509b213d468f80991b35025603480f30e7e21d2031c06900d6381404a80631c5102560a9809080d708d407d406380d202546b1856b00c6029471a8367024e01aa052c05f0b5638b2035c0690072344c2528e211bf6113c32f8e312b36063410b87ad1a81018e2d18069012a358c2b58d13126e24bc44a88f91c6a0d9c39e806300d612940498e211b9e113c32f96cf0d1e13b2031cd63035601a43158629014a122403180d51c42024c68f844f1c76373a04ac14d01230d9c71a406980d2024404a856b1b6a389471484ab01ba00e454c80a59c5236d402f8d631c5a24cc2d5409580d236d404a8d4102fe366a04ac0a51a3e01a46da8095143e04da052c0391fa601a40508170812301a46da80391a26054c25b8e351b16350404881310d4616fa048c583031a38c2036cb1b012501a6077814f00d2014411b8e3480d312e471a40619532358a01cc0391bbe02440a883911c3201a470e80610432087471a8df3037203bc07280cb1b6901860368d63006a01a470e80910072377c02480611c520dcc02f862d0c5207fc44b889d014a08c40708df301f63894255959d10a6347c06995571a8103ee25a80f30079038604880a504620dcc31686290072377c0ff889700da358c01a80691c3a0e4470c804900c238a402f97631c4a12d45e7803d1b6a039c065c18b1a8102961b9862d0c5200e46ef81ff1132223c0348e1d012205440308e290c4e373c0e8825f014a12ac7128e3506ce08e46f9835d04da347a052c3730c5a18a401c8ddf03fe0244036889d1ac600d40348e1d02a2012402f8853019602363b58e3480db024401c8ddf06e618b4314862702064a2cacb832d1b9e086caaf4069812200e46ef80691ac6040c046821b2b2e373a034c0611c5212a402f855d00da23dc43b8068812300e46ef80611c520dcc31686291c0a087c0ff889911da02446b180a51c3a033e254806c814b381401c8ddf043e0dcc316862903fe226444780911ac6024c6e7901f1c6a12e43249751005a11e2049c62d0c4e0cec0e940919c0a0dcc31686290072377c10f81ff1c6a225c4428899266205340468e1d097202446da81691b36347c0198093046e08cc6f987eb1b9d024e1b9862d0c5200e46ef821f03fe227402480611c5201445e780cb19aa3892048c05f077e06b46f980cb046e06e2046c3730c5a18a401c8ddf03fe226447680611c5218ac31384a908d615647164039807238d2036c62b0c4e15742354039872a38141d0839b06e6344c3168627011a033c1d0839b1a261d7c048809300da37cc046822d072a38140308e2906e6017c02584a5014a389406f80391c3a114cab38a711b9e4a2c01b8d63067665c2052c0611c521294025805f097a2f3c6da80db00723874c1d84532ace136427a8dcf2452347a048c06d1be6023411683951c0a0184714837300be18ac314856b0b1a388402584a50912240447c88d124ba0cb49458d63006a2114bb18db51c4a12f45e7406d812204ac09483671c4a02942c685451c4201b406980d91a8209fc68f40a5812202341ca8e0507420e6c1b98d130c5a189c4c980a50c65024604683951c0a0e841cd83731a2618b43138091019f18cc43d80a593924a2c6e78d630676074c44788cb077502461d0839b1a261d7c085809100da024e71084b3139502461d08d130122389406e884f1b69024611684bd179e36d406a80cf1a3e350415c968280db018471484a5009602341ca8e0500be344c3168627007238744268a711b9e4a2c01b8d6310a20cec750403980c238a4252804b06e6017c31586290c4e00e4b57806d119e23bc47b848908d616942ae83bd1956358a046c22d072a38141d0839d0736344c03180fb044608943af810b1b9e37cc0dd884d057638740498125012238844ca83a503d60534321808d01061a0c17f82b10a2618d407f93b081270184714805f0c5615ac09483671c4a5d0c716409184f21994683408d8c56189c1b38d8b00a238946a080eb0a1a347c26f846880c3344c0a98061011a02446ef83951c0a407c07d8223044a1d7c08585811c6a373c6f984bf1b0a4a0cb1f81bb109a16fc1788643234a4b4a048c08d1a26087c10d80911c0a373c71a87c30b0216141c68773097e1182048c21f1c0a5bcc71a408d811a01840ba408d86e618b431481391bbe07fc44f88ef0c5602342b585830b0a38c4710970303f902361b9862d0c5204e46ef81ff113221bc02480611ac600d40a98d130c56366c07c8841011a024c0488d411a3e038c06196e31c5a029401583250ac2387425b985b0b7e03847428422827304ec30f8db480cf04e4033413b873a04de09b8e188273))) (q (ReplayFast.packedGroup 6 0xfdc11e86b91d96451422e83811dca4eec8128ccf0222191446481f3028a08b6340919519fe1794c2a414597a231143d183870bf260bc46289a916d504468128f2b03de044462285f9305e45bc7e781452225044670b8111045a1e8c5e2436b8da20df2088ce17228e189c088895083fb25acb19843b087207f40b6816912160dac1e8839704290dae18d83b4842b0bf47728ccf01de17d484c8f51032240d20fec96b05fa58cc26c81b1035e56642688505263a0f441d8836b1dca4eec66785e503fa00a456f96b101de17d410a41fd87a2141426c81fc8763566498e9633072f07ac0108fc287033f3489588b10da23e7c0f5837d945e45621b6c83322b220cc41788b128b63f020fec36d0b3207f410a436dad623f9c256436b9e9e46440cf9032824b0f440928ca9170230f46138c49188e1e04c9443678d0231521aec15507a224ac1ae8c5911623f221aec36f279626844cf8907118e13a46388bcb137a2e1a1add27b0bb64dcc3b6800c869f615c84b434d81fe17721a1d097130e464219ec4ab2eb10cd63d9866c865f16044c943258fce5b62104c67d010e020c38a9119127a123c104802e861b10d421742ff8fae0daa178cf29135e4c3a169cf511dc20cec79642c98e5e176215dc4d5005d0adea1780b51e090ac65aa985d16850a56044808106da014423b91c684ff24d463342798c2a1884399873904f209fc50996dd1c2a0a3e9d780e70ee2031a13fc5350a66092441a94a684f320d413c827d86360fda13cc0a70c8e095c223948084b30974017424f879a046c509424987820f0c028406182a20182119c37b18a108b6ae39400845326945174225933e26b4a1442238e7e36fa10fc50f0a163d7210ec25910d21c04169421b8bf217ec62541ff859206840d1819b1dc5078e24b85ec83a33c340cf90028373102423e41ad886a32320a5c24d052a1ad4662410b9a1a444419e916c81ef3f147dc82a31dbd030612883f702965e8c3b4816906520c843ba98172a12097ca30801f25ce042c07b8eb102b65ba4b2e861f0b3620cc16a892b20d244948d48fed0182450207bc1ad02165e6c377974b0a4e568c12883f70652052c054802f25ce007c19094612f461da40b48775302e0f6c12f883d0c3e4ba42cd9683125603dca05844f03fe3f0a0d6c10b2f361bbcabd85272b4609441fb8329029602a401792e7003e0c84a3087610ed205a43ba98170c3e166c3f695e308b613e441982d51256464449582d5224a42dc7f681d1002504968958ca9187d042e0d7825107ee0c84194821f14a25e8c10e95a3029602a401792e7003e51843b0876902d21dd4c0b80e907b6187c310810b024a06b480b81e308de1e7a0d6c25f08b6593c35e90632c7a03da092c21d0eea08cc0dc879f2ae6116c33a8637248a4eac0ff821b024a40d40c89098824b22c48ac81251f85042e30f87ed035a08cc0dc810a843f5e8c12883f7064208740a595a3065202a4017801f0ed21d84a8480e90ffa115413e870f105220f40d7861f17be1fb210ec15b0e05086e7708ef91f063dc479a8f511eea0df443e41ff83d63f240feca19189d07ae7cf85f922550746833914106fa46420a6c1d1235101960a685ed0c9a4e64b8c84e300ca3b1a0eac5fb1859074e2f485e7189d07467f68339232106b611987fd0d861a2a0c2cc7113fe31aa0b8c2b7191904e609c8ca1196d051e59189f281ef1a344958fef1e2e46ac8349193067203dc0a3414b84a25824147814b07ed05668958f9f0bce17b20aacc291f823f220a6cfe920c2479c03291d882970ca418d9573010a04740bc414999da45ba0a3c8e10809051619e8b3a828730ac2ff8c9e82830c843c1413dabba3e3a09dc30d205504e63008c2a826f1274cb541318726111a093d3a7026226bc423812719f104c69b489631306342c2bd8cea825b13043cf4127af5e18c2092c5e90bca30ac5248c9682271fc43d48a63247104361b58abe821729fc6fb86850f3d040e93780dd1c72061207dc66f2de219a207cc7f50f5d03c6376847281df114463140ed905e0552075c11f0ae503863fc86b281bb12944bd40db8d8e194206ac24f03a9034e2aa89dc819f329c12440cb92360cba052c0eb045102660248112812b4e241a24093812640fc85081932331024e690909d03423fe2048c1a103463baa046c12d0266151c08487e280db17dc546406b85724a3a034c21d2d3d019e27180d926825baa031c4992dcd01862a880a70ec21d64b5d83950456270c08683d500524a3202fc04b094a348a01cc05f1b6a00e46be8d9b032a1864718405f807235f40be8d9a807300e4030803900d2366c07c80631c3a017c31495050ad6019c47d8ec31c421614714855d2b12033a033c06900c6387447680cf00ce38a2034c039153205d2031c0391532018c6f98069029e5414a30810900da224c71a8023005200ac6b18d1300d638143dc822501265d446e7406d807201a4a308109004600a40159505029e366c54c8d631a2621cc71a806b1c0a1ee4ba896cb1b9d01ae2a387d907aa01ec1a687bf2df501a60318df300be36d4034888b077d01a60348e25007218ac47e806b28de15942b585851c625c0c710406b91fa00e454c8d631b6a00d40348e2500c637cc02f862b0c5238a4255806b1c4202542448e050ad6584a035c0691c4a) (q (ReplayFast.packedGroup 6 0x15140848c2d306e21646354141938e1fd42f2853d099623ccce08973133e26641bb89a5152104f65a88b49168a1dec0b385e50a6e2d0a092c609307e2ff45fc8bfb167e1bfc5f78125027a2fccad787d7020e2fac2f48953101504f63bd8609307e2cfc37f85e52a9504965fe877b0c1260fc59f86ff0da228a451282e305c204f45fb812517e61794ce08c1f144226842d485a7053a252c79487052fe61c7a092d5af024a2fb209ecbfd0da2195c5f6822917e656bc092c1f717d5042637a80b5090607b43ff40c1841603ea030c99117ed00f66428c6d1886314c3688a55145d00860108321018253840a0803d075e24fc788811f106a20cc41780610cae563c10686150c32182417e896d2dba345451f963f0212055459a8b8d17022e1c5c886d1017e08a47898d051dad04269dd8ccf204a03bc3f787a12bfe04246228b13169e29a453684c9017e055c90f86df047e1c2c24089a1129a348c69b4109a04a195c3688109160e08a43404109a43e267cc96868080c320d4010803d075e3c44084860906420304a70813d12da0bf449f96dd147e58fc30c8125028a01840aac3af0cc626fc0c58f2706763b5a0a2c83500420c8406094e105fa00f41d7893f147e58fc419882f19122e3c64786d112d20dbc0a283fb1cd105166448d6b0e4104960108125027b0c84a784125807a0ebc0108f1102121824b6e8a3f0c32184419080c129c2050441a8833105e25b49dd8ccf204a03bc09286810bca16947c04109a9ba008206dc5ff174901865c58f9717190086030803d018220bc41980db02123e44010831b29e21732084c60725e9036e01e8835105e20cc06d85ef1046181c2c586c31f9a22c47cf836b2255036e01e80c1106a20bc41992f501b60fe41fa831b07f63f344588f9f225607ac768915881b74bac03080c10ff21afc41687590b0e188c06d83f080c3030430c81090182186401e883325ea0184a5181eb009b41b4177804d1e1d00f606094a3007a1864a6e803d0c32030409e8109a8c2541408487bb17b60fe209ec03d10660f4406086190c3e20d497592f500c204f435f882107f21dd42cd920f042904f697a92eb105a65343dd8251042901869759502807b018401e80c101eb4064134909102fe3d1a030c03d018203d409e860912da018209ec0f5018253749b98623027a16dc5b0413da8de09c2075c0eb206240d42b7902c822312fc25e862281eb62b401e80c129e253ccce680619fee4244c1090d0807b044441983d12cfa0c8401e94f1018d00f60888833106a0514981813d104e0f4419080c125560f7c01e85cd0ff20544030832530bd00f641988352606181c30486150c220f443de967d2cf64f9c24d90cb2fce054401e96dd1d1a04bc10c80f5024a269c06e81551caa03bc2d2868082ab34545f18fa702aa43ec7d8855b10ad05560c581811dfd049641a8d8d18de2d3c622870b02490516419811107a20c8406094e0827b044441994dd07a104963f98b4f190231145898b8d0c52132411f86df1286487a088d4a3018320ac21c843b0182044409e840d024904f641983d1027a2a640b99683028a3c0484c818d20dd05160a28f1503063d420a2c17f0332436209ec83307a20622088c0c1087610e44158111082204960bb812502e904461d780c1087610e44158111081a28fc0bb812595325a0c0064111818210ec21c8835105e20cc7e688b10da2044400598bf22b200848958b9d07f628e47cf4111906620bc21c83af018210ec414882b08421fe4311851b06b6044408f8a9902e605d405083ef10da0eac01396ff06b904469b9800c818310eca8180c081c342148a581952041030630f8621087610e4412882b106a20bc4198111027a030409280a706361034361856d263a03841da81652b46097408c8169005e114c41a82fd105e051461b8d2d18523a5c64a85150bca455a0a2c2fd0aa6391466785f501dd049617e83d11dca4eec696834f0bd20d9a060c1b1087610e4bd185e1194e1044a30890b0182560416b849b024904f608881b10c3e188421d8439104a20ac41a882f106604f4bd185e1194e1044458946112160304ac082d7093605647e0413d875e044430f8621087220ac41a882f106605140aa822d0ada07a42ee88b107f605ac7cf84c322b20dbc7e08fcd0bd22c8440389a1120e147409e422d906a10ec17e882f199e24ac64a4155887610e441a950502aa62fc66741458c3e04440d881af0c4210ec21c8825105620d44178833028a4eec8128d2d163e1dec26385e7279664a44d0899901de241c49d92b312ee3f3411694611532008c34096ef016e516c4aa813d0332365a116cfc306da07f60ca81991ded05161d78111028a055641a843b05fa06c40d7861f0c4210e4412882b10665184a828a9900464acc51f80b72dde154c0aa4145906a10ec17e8c950b820444417892a822306bc30f8621087610e441288291056108441a882f106658cc4b581fd023e5184a828a9901c200ac014810925661de4053855708fe04441fd816d0a0a19840a28fcd225622c47cf845f1342243c79287ce828b1414053877905fa3b949dd9025199e05145e8822d218e267ccfe8b8c845b1e8c3bc8645119207cc1c388c5109253ec5cc85e51651051622e877908be26849b491470c8a08b2088c0a70ef225ac17e963306fe) (ReplayFast.packedGroup 6 0x32c8598433255d050608b80cb027a01b400588371ba242cc08a89ad127224a44d7894b26d226ac36787f102821df4bc097890c76112cd0593eb170e2e1411080df076e0b5429f83591466048c4e8857e82832e3c6328c710a7e29ca08bcd4d00d9032e0368837001642cc6e8883917a22f4c0a0800b106e374441c8bd10df604f45e48bd300da1fc48598b77022e2f3408a8bcb11a614fc06589ac827b01b409e81550eb62f320aac13d001620dc6e890b300da20e45e88bd302822ddcafe8bcb02aa17eccd04155b31a09820a0c01f081e5cc418d851f1b5a10845d08bcc827b01b46a6806d082a002c41b8dd10866045cafe90b31072098409e975d02824abc0a2880d185e30d4cc68b7e828b31ac638998d170d0506637817112f904f63b0944a822f1d6c036c8370016374441c81170dd659541fd813d1f6605041c4806d135a24e4277978516f101b66e883893342594c8dd92bf00da57f45f84141822e0504c578b76828320dc0058839022e59541fd813d1f66007c5df8f3116f6374209ecdd117f62f4c64486fb336a051208bc00b106e374441c811717f62f4c63d8c89084e121c31386fb135e26ac46a813d0282051600f8b14828314e4c9e8d7b0986172cb34413d801620dc6e8811717f620e46448bd3090e26b463d862706221fc4859897f0f12262208bc00b106e2624005813d10723ecc41b8dd126ca594cca4998d12be61d408b413d97ea5df45e64125895e33342fd8cdc80330ecc79d8018821f002c41e410983ba1a843b0959e81fb1e349fb40ed885a059c1f5401d886a007434c408d80163742042c00b187100f60d48c3a80431f0c1b1401786161e044bf400b8016005c5e3802117de0c44417883302c220d47ea86d1007a1dec212808517060ffc07e83e50246059c0e798bf0709021600b8021001620bc419816117de2f1c01e877b106a3f5440c8b09082e043c35881251416021408481610ef62fbc1c28167125614dc61d4085802e0084005882f106605845f78bc7007a1dec40c8b09082e04943f787a3021e1ac41c280ed039e1eec30480a7010a078404683690eea166c30d861f124224ac1a941259066002c010882f02c200f43bd8017178e2fbc40c8b09082e043c358838502ce04941188239046a25bc49590b8824b20cc005981b1992014e3cf805302e9043e18e97a503b60da41158af881db0c4421280ec81fb0cfc46289bc81db14fc354810f0a7e669201ec0171066315a00bc00b004220cc0d48833001600844178161106a3f5400b803d03ee257a01ec6d1145e60f41c240178042002c41981a90bde17fc2fc81cf24f60e12005c021105e002c5fe8d8d1066323c00b8c67007a31cc62c860718ce5eb462493ff0306321201ecc5918920694c4b400b802e00844178833024a1b44005843d307e17bc30380c1007a2fbc62b8c3b189e059c3bd86fd099258c44a0884b12c6252c4d1899108be314c1eb8ff2807b1b44060878501da2fcc6388c3f27fe00f44f6992d0632267c595845e81db1e1436885e5145e67045f6899902ce3342060c0ed1899002e0928017004220cc0058bf118ca2d1c62689c70ef62e1435380c10bde03f462e834d2c66317c42c8c2a81fb059c0a040c1802e002c62681250da2030430380ed987a28bc62e40c1802e002c62680c10bca17a462e96331855030600b800b168e04940108bf1138e2e143538539189a20cc632877b0852293c3f787bd237a670441489a1133e26644a583771522318462e97ad01821ac2005c125004220d4417883302aa002c076813d167d03b636880ed02ae03f40a28c3e81fb1b440ab80ed0dfe1ef405f8a2f27fe2fcc01e8247138e10a4389992d170e22a4486931728f60abc28b8b0d05b207cc616837b01fa25ba0abc15717dd002e0aa8125002e1ef401088330c0e5eb40c6800b17de30ec21480bf0d6200940648f6510520724060849c83931f448af8f7480170634303800b188e02fc358802501923e1c2f496331869002e303800b0b4a47c42f486b1004a0324c939633184d060e30387bd0305063630397ad0f7a2d145a18b5127fe2d340c1c71301f6082c20c41558bfe30ec2fa85ff187e17fc5a185ff024a005c0058021106a20cc5f68c47138e10a42d28b810d4e1ac42a580250192055417e8b07201e0b7c0cc8f3e82ab05641768c2723f63102092c017106a318c09285ff1889049641a812518aa20cc644801718c6051463786b10052009430385a502aa17a4b198c3282ab005c41991f10c3e09ecb7180c31da505162fa89a9131a492a092c833106a322400b8c6318aa60fc2f78607188a31bc264941481db31c40aa8bfa802f20cc417883500420494304983f002e36345a78c55085249ec637851502ce516c4ed920518662e3458986a70a8e056200bc1250c1260fc0a28b53002e31cc3eb80ec802f10a41238c5902ce31240e4982b0e3a005a0a2c1450f0a297a0a2c1250c1260fcc5f813d138e1bfc21482470fea05140b38c71170e313c3538547030624ac61699c110b2268463588a305da2c345ac8ccf04ea15f426d4183987e05645868b5917320c04a714159882e265c084d09502110516304983f027a1b440a28157989e072461d41458c1260fc09e86d1028a31c40aac1c9188d0516214900f138e05045868b87082e265c3538a150a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x31ca10ac01f191d035619180d483f703ac2cc8c2a83eb15b45a441ed86161fbc4d689ab12fe21242e4410b82160cda0f5ca15014e1bb407896b71959078626494851342266448c8bd883b7007c7f941cf803e2a5c64941c9803e16720d4c01f18cd06961039010831b007c0878443088a5e3cc48820707520b443f383c701160c140ee8136830b0e440a8877680371b8400d41838c9e195434197f482e348cc63441618d921af426a84d332f219ac397854b0c65057629d878901f10556839821f1ebe14448d7414587be09641fc400f801e31d208bc3210de504563f8920328d622da088c42b17e5005600a802e81971e04afa8b3280db0a7c0ae886a801f003c63f40618c0607d201dce7d1d724602010c49f167d007e41c883700da032c08b802100c200ec0889655003e04540a2816102e205545bc8b870a7a0e9a0aad98d02a905c65fa8b89336e661a0b0cb0f15ee2c3409e9974828b1e7400f9915221e182c0a285fb02c22c3ccba8af682c31e7430589af115610d416f94e32ba6310208ac8390222595406581170042007c6d68837007601b46388b1518f6189c08a8bfb322a2d448128435047e1abc623411598e204545c74111882a00ec08883fb0042007c586814191ba2c0209ec5f7160d044609e8837022210545fd4111807605842fd813d01961b5437d806100da1dfccd089af129605c4c8a8111030608f4356824108420504bca98b517ed060e01d81610bf6032c030879d02e21dfc09e86d500da6454088823d0d5a09047408141944a28a414d99a1135a24e44d7894b12c6243c3ce86d50df60dcc16c82e505ce05045fb98a331321f24d0581fb113a33520a0c71523f24c3423f888d17d9044603080cb00761bec0b085fb0f3a4b1c09e817100da64545f5825f022e203c5bc997517ea6214cd089ad12720ee45128a29135e252c3bf86d5102220e441b87f702820b6417282e703062fdc088871523f255f4c968869096619dc5f8866b0f3e1624c674183b34226b449c89af1296258c3ce82f1094e1f24d0584a52fe505c601d80cb334226bc09e86fb082a2cfc16f814082c304f4010841517e504f61fd803b0042032c41b813d263226cc21688dd2ca631c20abc29316a104f608b83fb0076008446e9991170d00ee41c8117004201840058c75007631fcb2a801f07f61d6c5ff8b9306162c64121813c82831b54ade413d801652cc46d884b312e312a030c02104c2018208ac3fd11b90446b1f820d18ed01865f7800b0196007c08b883700c1008608b80cb001620dc00f811500422fbc030cc5b18ae2e0c5848345330d00860108115003e045c065800b106e01840888c1116fe30e461a8b0517d64074cc3411180c200840059633130101860108115003e045c065806d1072002c41b85ef0c2a184430289810de2133c27d96b1022205044d789ad12c624e40308b8f18ca2c545fd841d0f2e311a030c13d085a289c5f88bed23f2018209ed24b170a2c2ccc38bf0822332441568c6923f2169417e8b03088a467c8a94021822a007c08b80cb1072002c41b86d302c20084302821302221c7c4ba89711272480c0a0813d18b5050699f99a1083904f6648924b18d104464a9851d18962e042818b068043136408a811700da002c41b97ad08320c8c088847b08ea1e54010813d0ece176a088c419004a058400f811109b218840d880b71c89044641b800b107201b4065814108320c8c26c801f022e57f42ee85db02ae1d7c3b381108283106408a8207160605020b0c5ef24f6002c48941118d921adc41c883703820aa40f893cf022258ea0abc08901020a34a344141803e07cc6939901221e267458a8b19161e6524584413d864600a4043967b025e26e208bc06d0016007c05380cb107220dc08b813d081e147c4cd975d18fe2d2c8cf8c390dfe603c62d413db0ea002c08b813d18d220dc6488c5b0b4a1e840658085338e62ea09ec11700162ffc05380cb2bfa316c63a816708365954bae8c7f3002021208bc1170282106c0658d4d02aa007c053806d106e1fdcb2a975d1b5a04f20aac79d255e65dc2168bec827b1e7418c89ff17ea317c61789932bfa14e4628813d0309050608b8d4d014e032c41b8bfb18ca1074afe8c5718e2237440683fb2eba30d208bc0cb0df601b418c801f106e1e9c3008817135e22ac08b840f2e6236c428f899b08421b345a5814113fe2c3ca718c4082831e9c37d8601102e26bc4558b1529c6311a08bc1170ad6029c005841b2eba260208bc7a701961bec3008817135a20dc08b8bfb325a2fba08bc0cb0da601b418c8837022e1e9c06586fb0c02205c4d789ad003e20dcc968b15048662bc63d862713ca311a08bc7a70df6180440b8c57083662bc4ff8c50819701b441c800b106e1fdc6448c8d0f3a032c5fc8117063213bc20d98af30ea1b3463c8c33085a0504631860113fe53b20a0c9930fae14e462a8c6f027b178c2e7411790722e3441c801f1626032c5fc800b191a10b4cc893191366617462240cb9072002c646883719121e740368373003e105408a875b1626253c6378c790c1608fc31386db135e275c622406d9072002c41b8dd100da04f406581171912318c6a68b8d02e210cca688123122a26b208bc06d0eb620dc08b800b216605544d68141127231ec66f85550f95055600588371ba2) (ReplayFast.packedGroup 6 0x38c0618027004605141909460870f0b1cc0c4339ad0605da0dac05700b2017474e90cd1f5e06d486041cd815a09840e68274854745d4255917281ef44d407b83391e9e44bc151914885df0e1c17741438c02050a081c2df0205052e0a5829e8713191caf742ad855a05e21c3c65309ca137474742eb91360baa1c0c7c10ccd0df6364948e86ef17dc60543718802171200fc2df2bfa007a1b6c42129f90dae40e9445256230a21b3d0d31bfe424a14ac2951d2102c629880b10ffd0cde22e833686c75b444718c4e85ff1fec50a82fe85cb0b945c3435db11603121adc62106b107f60fe8f0d03363d8a0fec1a30332429a0e8cfc303fa07421acc35720f63c840cc90f886af3b3c7bd434f85c210d41a6d4f304950d165a394f317910cfe29d87a70c0203f20aec62702b90cde2d297ed0a7628dc2b34335867e26ac1ff9531262a486a195c71b021d037671c80dd23d10c9611f8a5729590c8e83a90b4860b00643f641d98d0e0764bab4301b3ce1a5217ec02b004604ac53542f1adce026c965950285df417c54a905085db0c841f942e9a0121062145c28b04a1085e0f4810684131c6c3e2810e825b1bf49b4894b0c761c7cc4a81c30a360b6415b40ffae16085c3988dfc815f1034c0b40198fba1f5400c80af078a1fecafe889100161f9c2b680ff08865a9caab8f6681ff05dc1ab8172815f1f5400c82e90d4a133c07f98070bae152c2a184d50ff60f341e287dd0eee04b499291f7041215b421f80ae825b18841e587e90fce04b2174c6190bb904963f79492803f007c092427f803e09fa093c01f024d0b9e00f8d76820f007c08342e5803e328a171c01f11610b8600f846285bf007c9d342d7803e3d02164c01f19e90aee00f8faa855b007c9a542a9803e449a14fc01f2a81091600f8244853b007c76a4293803e24aa144c01f16c50a1e00f8ce6850b007c9dd427b803e4e8a087c01f021d09d600f8c7c84d3007c53b4261803e2c5a12cc01f186d094e00f8a7a84a3007c5ea424b803e2d4a115c01f181d088600f8cc6840f007c5d141bb803e336a0dcc01f1849061600f8c8482f3007c5fe415b803e3122084c01f1a01041600f8c928207007c66e40ef803e322a074c01f083d02b600f8b908157007c64e40a9803e2c9a045c01f18b1019600f8ce4809f007c65f40198032022c027882b02c1013e3ee87fb0032154404580e90b821f543f487e70f8a01941f683ef10f2152c2a485d7092620ec30c86151c1a013c0548173050e555c1538e49015a02ac01780ef020625842b085eb128e21c4aba8250820700d43208d150ff61704360810305d25d94b1f81050ab61742082c5eb128e4d1c42a85b1227d03be923903b071e4412056c2892a2602b4bb2802f248e0e3c0e040a9809e00643ee87d5011603a403283ed0c3220ec3fd849310f21f9c4fa8c290ff6124c2eb8551054e39242b089610d8206e4b668083248e53cc1c79587066a19fc38c92611a59013e00f80190fba1f5404580e900ca0fb41b186150c3220ec3fd849310f2175c2a885ef07f61fa43f384d902e60a1caab82a70cfe190487384e10d8206e4b66924729e60e3c19a871924c203bcaff919f27761e9c3c3804e80cb0584045401981161fec3ee80a9030a0064082800c8033022cb1980e908221f743ea87fb01520fb4249836310f25eb40c283ef0fd21f9c3e2815b02da10642ee8105031a1adc35e94f329ba0e3c67e81c12ff658ac8fb922b0372420412589131f8605e400c810900ca34b20bcc01f18962d0c5c08c492f162c1a084d3990ab65c62082c5dd09aa032406294f3079d02a697a808b8ff61f543ee810507920f1c04580a908320094ad2887906c6221c1358207015f4c4458180c905dd02a63ee87fb0aa2022c3ea80e9092602a40b684d681531f743ea87fb092605e2045c01f020a03a43ee87d50ff6107c249808b015e06c40b9408b8fba1fec1c985490faa0e2c1b1838f0fd21f9c04581bb0c4202a400586192c66042422297b9026d06ee2a4854b04a602a40e0828902e5041600f87dd0faa1fec0748493083e04140dd87750a96094c110818d015108860ad87fb0376150c44387dd0faa124c0df84d683770f3c3fd8879065606ec0ad815104422e9c9d585de8443110c41584fe837f002c22141bb803e03a420f87e70fba1f5492387fb10f206ec0df83cf0eee5ba44b285df0d7a3c149d5828502da10fc5d341bb820a489423a418d8e065ba40e040a98a92152c20c802f015205e630c817282c301c41ef88d907f2134c26a8329005d03a600580e8820b1fec2a48ebc81d31f743ea87fb092620ec08281e90fd257f40bc817501d218640ad8621109e3aacbd685db0bba58cc20c87750d6e1b2435e84d5016e07040c6829104565ba40b092a0820b1f543ee81bb04421fec0829596844318640ba41bb8faa1f9c93d85db0bba58cc3ba854b04421adc35e84d52b2e06ec33491f7001609640ee8df52862020c95a4259803e08c40f481070ff61f543f4901706260964443801f0aee0eb46348ce5174a304c58e8be084b3007c21083710aee31a46728ce10b72338a128d0071f364154b3f906484971d0427b86e7026d090609585430bb25eec164423992da03242a1824a845b1f0418c901f2dba18f493a4229aa465b7480f422188b2152c15d421f803e)) (q (ReplayFast.packedGroup 6 0x411c02a43d7a0c601521eacf2f00a90f4e80d8054879f15e402a43cb9f7e01521e4c87f00a90f1e4f8805487872dd402a43c187a601521dfd36d00a90ef6387805480ef01dc02a43bb892201521dbd5e900a90ed637280548767573c02a43b1b02601521d6d7f700a90eae3498054874f11b402a43a1b2b601521cdc61700a90e5e2f880548727639402a438bb24a01521b0c75700a90d76205805486ab5d3c02a42858e360a121a8d37100a90d2e9958054867719c402a432f8cf60152192c67900a90c8e41d8054863f1cec02a43018e72015217ec73700a90be639a805485ef1cb402a42f58e560152179c72900a90b963888054855f1c3402a42998dd20152136c6e700a9098e3718054849f0be402a424185e6015211cc73f00a908b62978054845314d402a422785ee0152111c2f500a908462968054841f14cc02a420d8e820152102c2053101080e5aa8b491686488c5a041f596723cac863962513421c1c9b48af5166e2ccc5af41ed84961b445a287df0bca07d20dac5f71fc106b63c381ec83071b8c0c1414f8c06245a0a3c00b18fd05160058c68821f002c6254109820e0b9207cc229157d03ce005810481df103412740b981e6088a000c0011ec1028e2338442810307fc83c406f86420fe2004c2b5001101ae3e1895680ab015462a405d8dda077c180405bac32266202cc42d066901560058c8d00ba1e9c02a80ef326231ba02ac00b00aa01640a3805b191a03bc3c281e90bc20fec58986df2f1a2f44a798b4e80b32fe40058c8d00ba1e9c300842d01de016458983e3103501660058c8d00ba1e9c300805b169e002c646842d01de0cd440d8b8d13562124b6880591865016e622806b0016323402d805d01de10d434c89ab11aa53144d788ab135a14ec1238709053601543c280bf055e07cc1ed8445171a01bc5e898fb00f3048c6c080f880df55fc087406b8016323402e84350d3226ac42484a101dd017602a8c6280b7002c6468055028e03bc5fc856d0bc22e34bc58b1280b310c43b24057878a08b202ac0552bfa31ba02ac057171a002c646805506e603bc6eb85fb07f60ffc2018bf91626253c4b581ad0e120daa02bc00b191a015407795fd18de179429e8dd70bf60fec9088c892976070cc9889a9320a1e944d594c90a49015600580ef17a257f46378b25191900c633994252ffa430cb58963f0061012e3ce87a718c90126a9d8214802736044bf400780de20c2002c0e902ed000e2ff81088003012402a8001041e0e740648025018e0204108958f073650fc1fc896d0096000c2c68b032361000e02480550002083c1ce80c9004a031c04082112b1e0e6ca1f83f9074225b400285a30b2e16ec1cb4001800a168c02b807900ba012416380550742000417e8007307e08341cd8027028a09040019593072610b456b81672175000e02583a721610006024805d041a080c02a83a106e60b1c14d807900d6555c001800100b6012cb6e8059004e12748ae8fe51d8e461c84595a10026097c19683a480b3001c024805d041a012c06296e70106126c858818121d5001e024805d041a0b1c02591b1000e126c24e80832fb5001e024805d041a012c16391b10cc215ac00380272b264702003d1ad000a001c02c8299236a5d0c8de405d80aa2a64aab805d013b51840b9405d800a168c02e4079800a168c0248055138601760118057818a5b9c0738622800b012402a800500f20dcc1ce839b072a0e8404e928b00ae161425889ed12d9015e02a804b1cae3f948c3805719b218ca02bc04b2aae3b1c02a81530092001c001800100ae017402d95a106764474113963f250633ec12f86370c96476405191c509be562a04ec055000a4a2c024805500f20e548c795571d9a01ac8b1839d06e60014001800100b63facad0833b224658fc12f95f70536540c1914079800a0124035955700aa000402d804b041e0a6c03c8bdd22c63b3404e86252245027602a804b00b60004024955700d60014107829b00f22f748b18ecd2c7e097cafb4079a2ba3b1cafb825f04da58fc88e4005809201acaab80550096029c04e80b9041e0a6c16380051cae161c8ee4005814e0cb402a800100b62f748b18feb1d9a68248d3814f00f20c7c1a8834b28c206d4891826d0009053ea8283228173029c024805500960e741cd8395074202e403c896d041a115c2588e6b10f502e60538e5723ba18fc19796e2813b029c54c96dd073601e472b832f23b901e62c28e6b0b29012604e95030092420c02490c5013a5a0c7538055017208e40c080491bd601644f08253148601e452c870b09920c9204ec04900aa027413196e701c6053c011908306ba518412094f3074d098e02490c5013a44ec0c09082813b0124aab8ea7057a44a404e90c506aa012421b800b053637ac6f6800100b62a0c5068a43341257dc383949104c626bc1c598292c6628ea1aac049057a44a4aab8ea70756420c024829b00b6344412f826f04da44dc87f8a2904a603a4b19832d06aa0d8451d8a4b22623eec3c285e925e665a21d5c049074e420a04ec049009644f402a96e701c6053c011809d21060d74a30858d086e17641d34013a162461c7f2801322390e9e514816714b10e5e58191c0872701240258bf70cba28d21c5c055153201247dd800b00ae017402d8a5904a62a0c6eb88888187) (q (ReplayFast.packedGroup 6 0x12c4cf8999240665dc61d8043188d02060408083986a5b4462b4081a41230a403acc2719e230aa02fc0250006181419185ef00be019e04581a902b633c410a405f8096017c6148c3518561dfcc96822480bf012c02f8c65188e315c3c299b080bf1dec11293cb1332480ccbb8c3b008764b461e402580061814303832301e605140428c912a3e316a006d6d11332480cbef8c2b03ee30f2001d5fd2c66000c310861f083200a4b11805f0086002c01296e72f5a00341d580671a4e06f40eb879f00ea1114040407585ca378cbc78055063e04da033c04d0f1e22ca006c0030c3e1064014962300be002c00680252dce5eb40d78107023a019c07485db009a1d9c2218445034a03541ec40678122110c222978f093a15dc62689131f79017e006800308320094b738029035e06c4afe85e1015e58cc18183792c4602dc0e882e90c3e188402f81ad031a037cb588ca901d607ec11085e91979017e0018419035e009400580430bc24bd405796330bba176c3af86210d7a1adc3b381e907f610840d880b7005257f4b118303001a53cc02f81f31a4e082cc9781830742034c033804b1226049c46f8e4503ea3cac9c8870b1935019e042810f028a17fc722405f84b60ea41ec96b72c55010e195800d8016000c20c8029001a49ecb11400d883200340f480030086041c18e80252dce0064543836903be3fd40264043801a07a40018419004a5b9c0488443088a1edc00c81a4801b000c20c80252dce00a4bd683fb02da05acb1995fd0bb61774b1186b70646188400c80432d9a019c006805f05de067c0ca8e751bc23c22033d6e106be56ea021c1b103b21e7c03a86852b750036026842103a206ccb668e45185630a430f808500ce308c37d87a70abe4e440554003abfa1064012800300860034062808301ce188c2df87e50f35021ec2d80f13005017e0a18c2a801b000c00640438832009403f84fe80075b74081841900525b8c311800b0006111420c80250bc258cc021400388320094014812f00fe0314b718623020604d41ce9891000602e41be85dc8007106412a8029026a040c21b8025025e01fc06297ad010e1254b7196dd0c460e747eb95230ff603e40bd810701fe0c4c00180a50471000ebd6978f0016188c28d82d100aa1bdc19587c50ad2000c8a890dd234e45bc02f91a28007000c2128e9b01b5040e20c8029025e009403f80c507e1038e1b7880881bf3f2401d8c2881b30ffc0844005aa7e0012033c06701b2156c82890af03223dba06cd04f1eda064485640679db63e540c88fa0808f0fecc0c814a8067013402390a90066555c0814033808e09c402680e30c3e412c8248ee70c4246d40338575236242a40d7803301b2138cb758861067a086454d91c080cf09c430f904b0956412409f90a92d7a0ccc0b48ec101b2138cb75886110ce4d1c47885af041214a2023c271009a038c023832b00ce06546d090ab063e0bcc17b821c80cf013413880e300163aac310861f1dce3fec8229043033612ac63a86010c065af47c9816900ce3a2a023c04d04e2038c0058eab0c42187c77383630ad65d4c0238ffb208a410c0cd84ab189e5af42ac8f93208205a40d096ee808f0134005827101c6187c1b197530ad61f140d78621008e065485290ab214604fc1398a9b095615a410c82372e1e037c843436381c63aac16a421d818e0874b7342d3880a031a0cdc19b0b863b9a081ce9303263b02001c10305be000a0d0d3ab09f9030e06194f304ae0682119c2bb04662c22144cd931fba065c16941ff9ea245e40cb9098809b07fc02641a382b6147412c418f8646040209dc13b0342063cc188f46831f068c0c78f1483432424a30413b8bde04ec0d181a11dd10916278979f0c190406bd1800b087204042f08245042a315c63890b3326109164b5836304b20d8c080879d08220914b9282e1051217ecca7808a8513178410f424586c604042f08439326a0c1c154821f05120f440d6879d048a4ab44d5808b0bc63844be7436382021e7412285e1082210ec1b18999240610f421f843132ee182c2fd8b5c887f0d8c4cc92030dba11245528c4f0bce10fa224c6dd0f3a17a421f99310b5910fe3ce949f21d2067221ec24506c6267c49c9725035a1f2a21dc5e112d630a44b581010f3a64c461641019922040421cc32127d110c619094e108421044b92881529920ac2198c24b299a0852164c58f04e904e6164914f0272179c63a419d833a180c30085fb16ba57f45ad419d96ca17fc2fc8b6d2bfa2dc2048c331012240fc0ce8f58885f1114221839d00a910ae814908f03223d12214cec91f89109665e86011981108ea7e82d6883f2fcc2f28bee883701747118694882b1bb40f28482881f04544c542e3878a103451f8a7114165b7402e8f78857f31d45f98b1d179506b60058415081e45646e88f9f171e0b8cafe82bf17ca14ec95f81ad1356212490f8bfb0bc22c5220ad0b3081e37448ac82e306de3e7cafe82bf257e1694b00421787f6085a207cdd122b20b8c89590b31ee650e202ad9ef00a9001e003805485e30bc402a440ba7060152204c7e100a9101e5b38054880b16cc02a41838306015213cc27900a90a3e147805487fb63dc02a43f7b2fa01521f9d8f900a90fb6965805487d763d402a43e5915e0152052c71b01490f8eb8b805487bf) (ReplayFast.packedGroup 6 0x8f45aa96370166070c29598491239021e3f789a113321a7449d83e12fc101a662580690039018600e806118960f6c0e7806998b61b4451c4061803a1b4446e8401160e17dc5178b08801b002c006405dab6a266490181ca801b017400682ba80bb004c00e805d0436139a02ec01d0da2004c2f487df1332480c0068c7500ba317416a97de80bb007436880130bd21f7c0068c7527b21bec4cc92031342252c006801d0da24cfc97b930f08421ea46368bcb00222842018cbc5090e2fb2006c013003a57f404280030bde003461d933b00610036009805d2bfa0034626995d054a26ba006c013003a017400185ef2bfa003202ec0851896316c0fb801c8063312cbef8c3c803b01741958069043e00c400e86270c5209d40c287910dda469433987b308e25ac4055941d040a16f4043401d806201a410f808f015a056c005810500ba06a408386fb017a17840308261003a092a05ec179067e022a030d225011653cc29c811304a100c60ad800b020a01740d480130346131401895df030900c60d1800b020a01740d487a702b6004c262814f0496023c05686fb06561c5405e826100c205e4a7981270062229c13a81cd135e0dd404540bd80d2087c0d1800b020a01740d487a702b6004c262814f04961c5419587b3020e1bec2f080bd02f2229c4d789ad121e231c15097b908fe094440f866e811f01a410f815b0016041402e81a9020e1e9c195856d02f2022c18b89af26d2243c04782610d2e004c150829d03ce4a7c13a408f80d2087c005810500ba06a43d3815b0ada05e418b89ad125226bc4b1808b0a761fec083832b003a090c12580eb002603b413a8991011e0614128978f0a922202076c1a90dda079407883cd0b7a046cab090bf023e0a742bf40eb921e056c005810500ba06a408386fb0fe20cac26282a10d3a11fc14e82cf04e901a6005810500ba06a408387a70df60cac075808b00d203b43fe80ef026e004c9ed84210ede0b8209bc40d0636512c097c0ef081a1ff40868f79082a0b8a076c05d035214fc00581050f4e05e416b8167036a056a020c417142a265c02040eb80ba06a40058105015a03b40bc80eb12d6004c9f4832105c2440404540eb8016041402e81a9020e02b4130800b020a01740d480ed02f214fc3d386fb0fe20cac0ad801d049653cc12882e104fe0c2491c89ad118e24a416493070afe07cc6d7829c811f26b402e81a902ba022a02ec00b020a0174afe85fb043d01760478261026e04fc0bc82432bfa087c19585b5025e1b543da800b020a1bec99f88dd135e26ac1fd829f26d2235450a83c5063252ec14a80eb0116282c0e180131ab6120c02e8274827f04dc097808f04c2002c082933f135e22ac0ad94e3069904de04782610016041437d8251247226ac46a95fd043e26140bc813702731684195413784a202b418495fd043e002c08286fb247226b43d4808f0fe20cac045853d0f1a1e4c16494950d56061401f815b04960a145cf412f80160414093c34f05ad02f6210920f05ad023e03495fd043d01a600581050bf6022c034896b02b664dc0bc40698116002c08285fb0df6004c4aa884b136248e412889411296258c48786d30b820a4c29e825f02b6068c05e8c990542145c482824b08fe023c8fc8865030a22d44c1884700d21c8a083c5ef0be6000c10f4103945e316a07fcc3b2b96312a055c791015503aea0889b681cf059c0bc40858c0e000a009c013010903865ab80748027038412c80130bca30a2009c0e104b2004c5ab8747184d038607080251859004e070818f0025038600980e108662734a798bc281c330a412c86fb01c217bc02b80031859038612c8785002625e44da83fb03d230b202bc5fb2889004e02b8b410e12289c12c8013185a17ec1b5401381c2015c5a08815088a004c5f582590ff60094afe86d1138e22e45bf83fb142a1dba070cc3501c230b4195802481c3096402b8b410e12289c87489ab259e23540708c2b0c020daa070c05716822facafe8c2d052617ec906405780ae17bc00181d480af2fac12c805702ce532cc648c2880af2fac12c805900262fac12c8815185a2dfc3eb8025063230ac37d86d132ba309c3d381c5135e2c144b1894b082e0934aea8c2f038e264461a80571861004e5e18beb04b2004c58e8b7e80272f0c009832312bd004e5f5842706221ea40708259102a1fc495786d1135a26ac61488490f0a1f7c14995fd1856110c55f853b0246004a070c417160a2fac5e1842704b20fec36f82430a121c1c61340db84ba2eb206ac0d300160a7c06a809bb0c2026c5d640d58672034e0039844817307bc8d082630419026617c82b4800f0a7cb9283d1035a002ca25838730320ca4a3082172b460af4194832b0c32187c31080070686546ca9f813901c242648c5918f206a44c475d826f027e12ac04c40b7a1ae45dc0c39032815f2cd4125840315e502ae3d98304814b002c13682448147012ccd14083879e0092040c3eb004901d61b7880680bf0abc383890f0a3211fc45587f1086a017c080826104ca08fc13a82ab05b20ec202fc1790392438c4c7404385ca0904051834a804b009400186050646019c02f832300060094302800b008602041fd821703d2020c40183fb009601d461d8c4d1312076c95f8319135a0e5c048cce918a101d62f480748087)))) (q (q (ReplayFast.packedGroup 6 0x341918c7102ba04f43bd879d00820694b9281b3161a2d645cc89992406015a0d9c00d027a010414c838b04820ecc12680130522070c627852118d5069609e81b7001a0c8c1c240418ef604f402081b3031e06940dbc31b020d06ce006815d06460e145e58b4900324b744528b0c808300340ae8a110f3a0c64020818f072e2d2463599cf32810106006813d034a0c64bde8279161a0574508879d169230fc020800d328226bc05f8603047e1c2436f80c11aaa3df490589e90986141c00984072d623dd20d2cb0d0dbe0574508879d0ef62d649c887091691067e2f28078827b105c0cf813d034702ac36f8079028628bc087413d801a067c20b832303462c543ce813d28722c220d1c19f081a0fec0d1877b17322664901837717da0fec46e819e834700340cf840d07f60c8c46e8bfa8343275c087419f801a105c586815d07f60c8c638879d0ef62e644cc920300ae057207dc0f329da4b8c0dd4041814e191c13e4015801a09b415780fb0416010400a40a98456081ccc880a880cb1704143853d00c90676505841a831f063c0cd84d90525066e0068013045a46320c7c18f03230034012418f801a0fca088c81d2986153a06dc11102b9002e00580da8137002c04d405f8016017a021c00b0085063600582028307002c0ce417b801610ba00fc00b003d05c600582ac82bb002c63a41598016073a0a7c00b2d4d052e005830c8287002c10d4131801604c209fc00b056104e60058988826f002c173412f80160b2a096c00b2165049e0058cf2824b002c2d6412380160aa208fc00b11e9046e0058b028227002ca5441078016512a082c00b05a9040e005827a81ff002c55d40f18016321a077c00b088d03b6005844081d7002c22240cd80163242060c00b0c1902ee0058bfe8167002c5c940ab80162c62047c00b19a5021e0058b72810b002c5db40798016316a034c00b182d01760058b071702056cbc58c4a80b7002c5aa401d843e0074595810117e5010619d83c32d620f8a01fd0df1eb6062c8cd4031ad620f7c1088504803b3f7c10f4019801a063a008c3410e920d22007c7690eea1a942ef400d807e002c007801d0da2010400c800d18ea2c345c386fb243e26844cc894b2406657462e803108422844008805c8063003c006801d001631d401f8b0d00822e1c90f89992406617461f400d80320074007803f008200c40058061001a133cb1988d91a2e53cc2f7842108be26d44d08b1922662d5200cc01d001e00fc020803100160184195800d00d2133cad792252c66236400c8d170bde184421095bb136a2f5c02d8c5b028a312c2e98673190d01a600e800f007e0104005806118ea2e1c5e5935d064d018610b8fde80b740043f78c7516322e4c5eb8c7f2b5e489410b8b990c4e051429c805a80bb31b43d28057b2ee30fa020c031001652a4018800d007e0cac2d0812e807f00c44b5800c806300fc0058031001a0074afe800304261854a2b804118962c6402b89a1133222ac4b1923132c62d5402e947d17ad017663497b902e2321c877865880af003401f800b00061854a2b8041163200c400e8cef18b50106006803f0016000c30a94570bde084cafe832b003200c400e81c5085a016457b8b0b160e61744d689ab161221243c2853b08be0fec02087b7063252ec17f81eb33350106afe98fb15fa06fc03c403f801600c4007800d003a1b4463a86fb065630fc01f8a8d17960afc0668487170e2c344d78c4f06f61e140968c6a807f003c00e800d0df630fc368805d170e0f1462787850bfa26ac42481c508be2c341fd8a0b02b100c60078bf3010a2fbc0188bf10a76003c5f987fb00c2003400e86d10fde2ffc37d87a700062fb42f792bf2c4a26b44d58217125221240538805007e2efcb53844331f6257405d81231a6a2fec5fb8d810b46156400c87b3217e25fc82087ed060e18e43e9403f803a1b440308bff00622fc40078bf317da4afc4d58849100a1bec3d380030bde589410b83fb17de003426782ff03d601045fa8f79282e2fea018c00f2bfa2fca007c031001e00743688bef0c5e2fb2007c03f003a345c006896b001e1bec36885fb00d217946eb805708260fec21082ed051501a668b8b831612100cbc5978d168a53cc5e3403f827201a2007c32b001e1684034400f801600344b58b19003a2e4c90f800b1726021c006801d001e53cc6e8400f933e17040078b9312d600fc62d8c870a7a53cc0928bd6810f002c006896b163200745aa921f22662682034c00b00d2312c2e082d5003a1b4408140698016170416a8213001a007436880690182572c46980ff135e26ac4b588ab10922c2498e94a304ae1084a7181ec80d3007403495cb17060074005821311a626ac42495cb001a25ac90f8b0880d300344b5801d0016170416a8c3d16162e142648787243e100c4d081b70e961ea45ec834480c300743c28bee8063002c1ed800d003a1b44109806100d2023c05580d906f630ec6208201010e26642619203008200c2055c8dd00d1023e03488dd003a01a40478cd70da217dc517806104be0f6c2e0800d01b220040968232811f17dc2648941134226bcae698790e9a1d0c2ea83dd08bd01a600e8c4b18b601a44a098b280d3003403083db00d20b9c1bd8c7f0c4e007484a83fb1896132405a82130da21fbc9b4869d1462) (q (ReplayFast.packedGroup 6 0x314013847a810b27d4023407b801a010400b832d01da10140744047865a06b41e88017008e3d4a026ced92d7a3d32023d09b03324652019c00d00820cb40d683d1002e00cc02384090109011e0068017008200cc001832d035a0f44aab83d5002600ec1e5804d2dce540c30f82f100461014023963f00f6024c2cc816b020a3622026c271007b2a640b94033865a010401e804d001a0394aab93ab26160b049478023044601ec01983e5029d01ee54c809c809b000c0d683d107e207fc026861f03fa04ec0828a99029e01ea01ec00d00820cb40d683d1002e0f4cb59803d04ae021600183f103fe013430f81fd0306041454c814b00f715ac7e3909122ea0a8cb5e403dad66053c0d683d122f245cc7a3850f0079010630a800d000608b4009832d035a0f4400b801f03a6464a018d03321ae05f484b40178062005c0798145021e57f40ae807b00261b74020407b801a005c079832d045a01ec0558019016a04dc282845d1cc2051c18f83c080f7005c0878031028a57f40ae80f30dbe01063178078802f00340188067065a005c0d48c3d0e0e01ec62e80250006085c1f985ef00825c6a03dc1a90f3a509c6264017abfa007cafe803100ce1e7400b8c3f0e0e01ec4e78bf280f71c1c19695fd0f8a00743ce878102022c3436f86032c49005e01880670f3a005cc988c3a802f1e743f887810f8a1c1c1bb94270bee26b44d588d5109201ec04288ad2c4a1a7c34d8bef0616005c2e383e8810b0ffc5f7407ba43e509c0808b0880cf019c3f8807118ca085462395fd0f0e1c1c63884c90bee01ec0808b150dbe100c90f962513421d2c707926b29e62d4203dd5fd18e217dc10a8bfb083a0cd2038c00d0645019e0068323019901460c6824a806300c400683230ad60cb40098025003e1e1c36e80670f4e5c740288bf301b2041468c8c3e80cf0034012801f00260c8c2b580cd02ba04149e4405182021b742b5971d1fbe01d44cc80512406028c61f4031801a0bcc2b5832d006203cc00f82df0f4e0fcc10b836100e20b5c074881b007226ac46a80a90e0e02f2018c00d063e0c04191856b006203343d0810f00be03040ae853f0db203c4197832507621e7c0a386230c4e1b5c2d18db7019602ec4b580aa80bf00341f9805e8063003430080590f4e0c8c2b58065135e26b44d5936912c624e4424921f0062195c69f8e7b12d62c1a018c00d0f0e0c7c18082f306460cb4033896b056e02d45fb8bfb0a0a00c43e581ad0f325d42033c00d243e1e1c58a8b110f960ec458790c71e56581a032c0a30c1653446ea405f801a0c8c06680ab243e267c49c924b00f10146300815c809f179c0ae401b81560574078801b00b5010636f8b0a806f28244fc402f811e02140f08b0e802300d401b8010803f0034079800b064602b410a821f003e09442fd94d133fa26b200fc01f0116087c00580ad005e0c2c18781790032098400680f30bf60dcc19182150f3a09a412994f304960cc40ad8435047e02fc4d789ad1362132448888ab121e24e4441947b1e4a0ee416d82dd09465c3457281a6805f003410f808b0a7a03cc19182150f3a002c0568781005e17ec79e816f030a0a4ca79822d02b6092c19884c9017e017c4d7402f801a007c0d4821f011614f40798323042a1e7400580ad0f02040c0bc802f052608b4020804f030a0eb479e94bf053e09842e188d728a9013e006853d01e60e4c0ad85fb04ea1c1c31380fc808300341368179011603cc3ce80ad049605c4cc7870932e6091cc9d83fb053e26bc0c280b5124222ac1dd85051e0e0774ba8840a805f0034191821501e6183c0ad401f801a087c045853d01e60c8c10a879d001602b43c085f30b4a00bc128999701e617cc9018115003e0c2c0bc402f8f3a1e04184840f1765007e07985f3102e1c241a6400b8016087c033800b003e026c017401f803e002c073402f81e6056c2fb84c92235007e0068041052608b40899939003e00343b3840d063609b4053931d02ca1afcacc8ecb08a61534046811900f5007e00680a70016010403383230526044c02880f3003e02444d592cf135a24e448f826d045a679cc9c80c9081a285418d87fd0d120304086804f20da568c098819d005d013e00680f3009609b42ea81b5098606ec027822109f61dfc19b40518a721a24032402f801a033c2068a1504da08b4cf380a7016200bc1bf87ff074e13ec291824900a21a2451f828d018205a4311409b8a7a022a046c00d0506559c1064067801a002c19180490842002c07984230842029c0b88123081a0e22024c06701e5010600580a70082012418d840d011a044ca5194f301f2025404d8338812b0a9c30c81d0812303cca64824b06da03ea046c117020d012600680f30a7a173c19181b90c1e08aa020c08b00170034020812d0bf6023409e832302720124c9c800b0122025429e89a9242226acb9b4095812a315c8058b088123003402482790bf60c642f28293012a315c584879d29da1b7c4d68159033a02420acd939168a1c243bd83af1ff9012602485e5083e076c46e40498bf605646eb853d242201220acc5fb012a38f209cc041025a17ec00c818f03360d94246412d808204b405d816700f2516c0cd80ab02b2050c6e9412d808200640d1408d801a0c8c046800d008217ec09e8323025a50e40db81388083) (ReplayFast.packedGroup 6 0xa60068007000a00041c88011072a008c1f6937304ce05441ae823104320e341b9832d07f2046c07491552272445c7b1825f143a03441754023801a00040088005000e0e441ca801707a60fb41c683f900450006002832d251600040028007005200aca79800d065a03a402195570c4205ca015c0010c4205d2014c0010c2a4dcc1ad400180220004014800d002e0f4c003832d080a0fb4b1f810b29e603a2014c00d002e004400083d3000e01bc00080170047046c8df401babde00f2000c00d002e004419183d3000a001c196839d004605ec02a8101000203dc05791aa8003003400b801106460f4c002801b004605ec08087fd000e0e7402a81c31bde0efc1cc842107ae0fec0008d151c3605cc1ac80a10bde18440148013080e00acafe8049001a57f4191832d01c62664901811100be0512015c00d08ba17bc0e18323000a001c196801f0182038c8ff81290256266435d92030c9604440ae802f010d00a60068323065a1364012801f00761e1c07186dd1342267c4cc8907117a24ec90180330f0e005c274934309ce058c13b874d0eaa206c1a380ff10ad000600683fb002e004419183d3000a006c011817b0202001c1ce8def077e0e7c210832d0c32187c0b6800307aa007c009878701c61b744d08999120e24ec01486f7005613ac2638c19028646448b391eb23e23544000920700fa460a015c00d003e0c8c0ae8383272100a6006801700220f5400986190006187c002832d041a02e4131802d005207c4b1180892bda078c7228143187d008e0068007073a27d40d88063004601dc0634023801a005c196802a8037003400b801107a60014196810b0e2e006c011817b005703a409783548047003485e801108520014003839d002e01dc0b9968306ae184413b8041008a05fc84b8fa3006a348a00dc00d002e001c1ce823b07a60e640e0839f07ae0cb40d886190c3e05b43cf83d507ee004c0748d890ffa01dc0638003013e0414035815f052e18ca008c0310022188400d4011806206c400b800500460044196804701d2001ca79816b05f608bc063861903fa0a2200dc00d002e00140188011065a011c07484210362001ca79992f05f608bc12d83c7011205b403883fb05f2186404080c7003e038c4d08999240604fc00d802b0256078c082805c8037003409f80812c461ffc2b58067002643a400d4047802e00140188023002206c40d78007065a011c085822f2ed20bec30c80292e4a053493b829f074a427c15e81991ead011e655800480833b1476f403d823603ac8cb4011801a06c40d780190482089c008811b06ba0b4c30c81fd237900ee00f87870dba4f2c4cc893b260a00ce0ae8383293d00c600b90fb002e00c47c4801702fe42e2018c00d251e0904003832d29e603a4c224023801a0cb419198e0800b003401980050046001c1968323260259f40d78097071e0044c138351006100ce0068033000a005c07282d3000a008c196803b01d20a7c006919d232e40f40c390db035e0c8c980403b801a1ff404c4033801a008c0028235065a08a410782fd00664dcc147824101d2014a019c00d000a008c1078073054d001604a800d002e00cc0024023801a0254003803300460be417a865b07463e443b182b9119900ce30a862106a5008e0068095002e0016196955707aa0014a8180c9018e05cc011807f023900160068095000e005c196840529e603a414f8005207a427c0d58195319900c6074829f2ff100460068019048203aa003c00d0646001c30c803100660044080832d035a0f4401d916b01aa03d201dc03302020cb4018803b035a0f4400b81270246100c8b84031807600440198041065a06b41e88031002600f40b6968301e900c601d8011006605840188123024a0cb40d683d1002e179c8c9403180220cb40d683d1006100f6006826d0a0100ee006801100660404020832d035a0f441728257009a606401e917722e600ec023801280771364271803b1d5d0136019825700220fec1fa403d801a00cc12b82e5002204040038041065a06b41e8803d008f09b40fc83f8807b6064009803b008e013403d803d016d01ee03d8f4f0186425c0c9903280f7065c84b404d89c6186486981812125011e0238e77009a3a64061924303263a22026c1811d29011e0cb818b24823a6201dd53f02da03d2019c00d0022010419681ad07a2005c0198405053e03a40a7916a80670cb40d683d10022047c018c01722f500460068041002e0044202801901d9004600880ee804f100c2f28b08802300341968011053e0fec12b80d32a860b94019800680230034172800700820cb40d683d1002e009c16282bd058e0ed41068def0c32020c30880132a7e098c00f803b02e6035c16180e11532267c1b38031117a138c2f480111d6e3acc0908e88804f003419683d1035a001c172802700f60fbc3fe80338c32001c020832d035a0f4400b8fb7153215940b980470ad6164406e804d0066435c8378fa92d7a4352026cf4f009a3c02023c00d026604d4052991680670cb41e881ad002e05fc84d40279e8a423c0df8107085605fc1949461219d001e0238033065a06b41e88027000e4a2c0c44007835a0f440b581bf01de2a640a48101000d009e00680470066010419681ad07a2005c04281b101de0ef415e9557076a083430f80df04c6))) (q (ReplayFast.packedGroup 5 0x50e45c1400180020034002832d042e007c191800702020082000c00d000200141968217003e0c8c013801c800f00141ff801e800b00341918007002e0cb4002801100060024116942f016a0f5c2668505003e093c3c380130036188c25d817707920a042db81532eca012c03684212f260034002800100220c8c001801f0202107a00dc00d000a005c004822d285e0f5c113824f05321af420286c50d960044001801f000202d42828323020206bc08d80eb1c6e055400d8c090bca301a00dc00d000e0014004822d285e1af400b83d7049e089c05a8505035e38dc1c084050646040408d80130022000c00f8787061623741c183148027000400880030046007a004c011000600040098009009e03ca004c00d002600440018001064600140808007002e0cb400d830b00521e1c2f386dd137601d44cc80092afa0e0c216831480130034191800916de1e74af940298022000c00f401b8022000c00f800d00020c8c00281010026004400185e717e5004600680010646001408080170bde185420280110036004c012801f0012179c36e815d33020cd459f401b800a18540009457003e006c011c19f02b9006e0068615000a515c00f83230202006c010c41f0001006e00680050c2a515c00f8017080a17bc191810102360cd2008c00d000a005c30a84050bde0c8c08080cd00220c2c0ab4011801a0c8c5fd400982e2179c06d4005801a001c00b832d000a000c012861907fa555c00482e5010653cc1da82b301d200fa004c00d000a00941fe95570006184430c85ef2bfa0c8c00480ab04c2012c02c8b0915e6019458a8b071616169429d80bf135a3c7c2798f0a8013003401280030bde57f4191801b0f0e1b7c90f89a1133e228c494800906c21bdc1578011019a051408780f1090a500c03c401b801a57f419180488023012cb124009801a08b400b823d2b32489c1e94005800a000400f832d01d2002400394f30bca2c24008807880130034586921f1332480c0ae832318e21e7402b4005803e001c004972500362c3490f89992406001200dc0390002179458486df243e2684008805b047e0682008c00d243e266490183230bf65e2c5a88377168500260088009028202aa004c01f001200042f280690f0e0c2c0b383708013487c4cc9203000e005c00d829b001200842fd930e8037487c4cc923107ce17ecbc58b3e8023007c586815d17e6002690f899924626642002c15d187e2844c2e4001801a0044002800700020e441ca8023045a08a400d86b90d8e1afc0048025059a099c028401b801a0014003800100460e541c8822d00220cb41f6937304ce00a400d821700a1) (q (ReplayFast.packedGroup 2 0x1d9c229854b174e162cb91855104d6005401b4005800206440054001801a00040048005003204245bc80b3004a001a004c00d0002001400c810916f202cc1169457000f23745c34005801a000405980ad15ee1b7c0028323171e01d43ce8999240665dc5c040058002003405980ad00c217ec1918b8f0f3a) (ReplayFast.packedGroup 1 0x68005045a0004053800b01021fec2b695fd0006133c1db95570c320e6c007922501d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36906 : (runProg 6 (evenMask 217) (s36906,get4 s36906 0) p36906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h77 h78 h79 h96 h103 h106 h110 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36906 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3177,(R Z7182 u77 77),(R u1 Z8 1)⟩,⟨Z945,Z4308,Z945,Z945⟩,⟨Z1509,Z5526,Z1509,Z1509⟩,⟨(R u15 Z2420 15),(R Z6478 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u68 Z169 68),Z3464,(R Z7317 u77 77),(R u68 Z169 68)⟩,⟨Z1113,(R (R Z4466 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1770,(R (R Z5643 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2703,Z6742,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z405 1),Z3649,Z7501,(R u1 Z405 1)⟩,⟨(R Z1232 u96 96),(R (R Z5102 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z1974 u110 110),Z5816,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2817 53),(R Z6921 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z708 15),Z3839,(R Z7708 u110 110),(R u15 Z708 15)⟩,⟨Z1362,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1362,Z1362⟩,⟨Z2219,Z6197,Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R Z7027 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3242 128),Z7227,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4354,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6541,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨Z228,Z3517,(R Z7359 u77 77),Z228⟩,⟨Z1134,(R Z4530 u103 103),Z1134,Z1134⟩,⟨(R u4 Z1822 4),(R Z5663 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6800,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z506 15),Z3712,Z7554,(R u15 Z506 15)⟩,⟨(R u121 Z1274 121),Z5136,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2036,Z5994,Z2036,Z2036⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6942 u110 110),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z3877,Z7749,(R u15 Z724 15)⟩,⟨Z1387,(R Z5365 u103 103),Z1387,Z1387⟩,⟨Z2241,(R Z6260 u77 77),Z2241,Z2241⟩,⟨(R u57 Z3002 57),(R Z7060 u77 77),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3319,Z7257,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1601 u96 96),(R (R (R Z5602 u32 32) u96 96) u103 103),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2598,(R Z6594 u52 52),Z2598,Z2598⟩⟩,⟨⟨Z304,Z3570,Z7408,Z304⟩,⟨Z1165,Z4604,Z1165,Z1165⟩,⟨Z1865,(R (R Z5716 u103 103) u106 106),Z1865,Z1865⟩,⟨(R u117 Z2747 117),Z6853,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3738,(R Z7627 u110 110),(R u4 Z557 4)⟩,⟨Z1309,(R (R Z5235 u32 32) u96 96),Z1309,Z1309⟩,⟨(R u57 Z2100 57),Z6061,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,(R Z6978 u110 110),Z2908,Z2908⟩⟩,⟨⟨Z859,(R (R Z4137 u32 32) u96 96),(R Z7794 u52 52),Z859⟩,⟨Z1422,Z5425,Z1422,Z1422⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨(R u121 Z3040 121),Z7109,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3375,Z7280,(R u4 Z152 4)⟩,⟨Z1077,(R (R Z4448 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1724,(R (R Z5620 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2646,Z6662,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z361 68),Z3601,Z7456,(R u68 Z361 68)⟩,⟨Z1189,Z4696,Z1189,Z1189⟩,⟨Z1938,(R Z5755 u106 106),Z1938,Z1938⟩,⟨(R u53 Z2763 53),Z6898,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z611 15),Z3787,Z7675,(R u15 Z611 15)⟩,⟨Z1331,(R Z5263 u103 103),Z1331,Z1331⟩,⟨Z2154,Z6126,Z2154,Z2154⟩,⟨(R u121 Z2934 121),Z7004,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z901,(R (R Z4203 u32 32) u96 96),(R Z7827 u110 110),Z901⟩,⟨Z1455,(R Z5464 u106 106),Z1455,Z1455⟩,⟨(R Z2347 u77 77),Z6410,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3093,(R Z7148 u110 110),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3181 u64 64),Z7190,(R u1 Z12 1)⟩,⟨Z956,(R (R Z4317 u32 32) u96 96),Z956,Z956⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5534 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u112 Z2433 112),Z6497,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3471,(R Z7337 u77 77),(R u68 Z173 68)⟩,⟨Z1119,(R Z4475 u106 106),Z1119,Z1119⟩,⟨Z1789,(R (R Z5647 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2709,Z6753,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z427 65),Z3677,Z7506,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1979,Z5837,Z1979,Z1979⟩,⟨(R u53 Z2821 53),(R Z6926 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z712 15),Z3856,(R Z7719 u110 110),(R u15 Z712 15)⟩,⟨Z1367,(R (R Z5346 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2226,Z6210,Z2226,Z2226⟩,⟨(R u57 Z2954 57),(R (R Z7032 u52 52) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3246 128),Z7238,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z4371 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u15 Z1567 15),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6549,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3539,(R Z7367 u77 77),(R u78 Z262 78)⟩,⟨Z1151,(R Z4551 u103 103),Z1151,Z1151⟩,⟨(R u4 Z1833 4),(R Z5668 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z6821,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z529,Z3719,Z7575,Z529⟩,⟨(R u121 Z1280 121),(R Z5153 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u48 48),Z6010,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u128 Z2890 128),Z6953,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u15 Z731 15),Z3881,(R Z7763 u110 110),(R u15 Z731 15)⟩,⟨Z1391,(R Z5376 u106 106),Z1391,Z1391⟩,⟨Z2258,(R (R Z6278 u77 77) u110 110),Z2258,Z2258⟩,⟨(R u57 Z3012 57),Z7071,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3331,Z7262,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u1 Z1663 1),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6614 u110 110),Z2602,Z2602⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3577,Z7425,(R (R Z333 u79 79) u103 103)⟩,⟨Z1174,Z4616,Z1174,Z1174⟩,⟨(R u53 Z1885 53),(R Z5724 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),Z6871,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3746,(R Z7639 u110 110),(R u4 Z564 4)⟩,⟨Z1314,(R (R Z5239 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),Z6985,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z877,Z4143,(R Z7804 u110 110),Z877⟩,⟨Z1430,(R (R Z5434 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2308,Z6350,Z2308,Z2308⟩,⟨(R (R Z3073 u52 52) u64 64),Z7120,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3382,(R (R Z7288 u52 52) u110 110),(R u4 Z156 4)⟩,⟨Z1084,(R (R Z4453 u32 32) u96 96),Z1084,Z1084⟩,⟨Z1735,(R (R Z5624 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2661,Z6678,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z371 68),Z3613,(R Z7466 u52 52),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),Z4714,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1948,(R Z5776 u106 106),Z1948,Z1948⟩,⟨(R u117 Z2783 117),Z6906,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3803,(R (R Z7683 u52 52) u110 110),(R u78 Z689 78)⟩,⟨Z1336,(R Z5269 u106 106),Z1336,Z1336⟩,⟨Z2161,Z6138,Z2161,Z2161⟩,⟨(R u121 Z2938 121),Z7009,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z911,Z4222,(R Z7835 u52 52),Z911⟩,⟨Z1472,Z5498,Z1472,Z1472⟩,⟨Z2365,(R Z6434 u110 110),Z2365,Z2365⟩,⟨(R u128 Z3097 128),Z7160,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3199 128),Z7195,(R u1 Z18 1)⟩,⟨Z966,Z4322,Z966,Z966⟩,⟨(R u78 Z1534 78),(R Z5541 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z6517 u110 110),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3491,(R Z7344 u77 77),(R u1 Z180 1)⟩,⟨Z1124,Z4492,Z1124,Z1124⟩,⟨Z1799,(R (R Z5651 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2715,(R Z6760 u110 110),Z2715,Z2715⟩⟩,⟨⟨Z450,Z3686,(R Z7518 u110 110),Z450⟩,⟨(R u57 Z1248 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1995,Z5899,Z1995,Z1995⟩,⟨(R u117 Z2836 117),(R (R Z6930 u52 52) u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z716 15),Z3861,(R Z7727 u110 110),(R u15 Z716 15)⟩,⟨Z1373,(R (R Z5350 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2233,Z6222,Z2233,Z2233⟩,⟨(R u121 Z2974 121),Z7042,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3295 128),Z7243,Z35⟩,⟨(R u68 Z1010 68),Z4398,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1571,(R (R Z5593 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6557,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3547,(R Z7380 u77 77),(R u78 Z269 78)⟩,⟨Z1156,(R Z4566 u106 106),Z1156,Z1156⟩,⟨(R u68 Z1853 68),Z5674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z6831,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z543,Z3726,Z7585,Z543⟩,⟨Z1291,Z5179,Z1291,Z1291⟩,⟨(R u112 Z2071 112),Z6030,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2898,Z6964,Z2898,Z2898⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z3885,Z7779,(R u112 (R u78 Z799 78) 112)⟩,⟨Z1396,Z5386,Z1396,Z1396⟩,⟨(R Z2268 u48 48),Z6302,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3024,(R Z7080 u52 52),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3351,(R Z7268 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4434 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1692 65),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z6634,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z340 4),Z3586,Z7435,(R u4 Z340 4)⟩,⟨Z1178,Z4636,Z1178,Z1178⟩,⟨(R u117 Z1907 117),(R Z5738 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6884,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3775,Z7649,(R u68 Z580 68)⟩,⟨Z1319,(R (R Z5244 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2138,Z6082,Z2138,Z2138⟩,⟨(R u57 Z2926 57),Z6989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z887,Z4174,Z7809,Z887⟩,⟨(R Z1442 u96 96),(R (R Z5439 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2319,Z6362,Z2319,Z2319⟩,⟨(R (R Z3078 u52 52) u64 64),Z7129,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3415,(R Z7298 u77 77),(R u68 Z161 68)⟩,⟨Z1093,(R (R Z4457 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1744,(R (R Z5629 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2693,(R (R Z6694 u52 52) u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z378 68),Z3633,(R Z7477 u52 52),(R u68 Z378 68)⟩,⟨Z1211,Z4732,Z1211,Z1211⟩,⟨Z1957,Z5790,Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z3826,(R Z7695 u52 52),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1340,Z5291,Z1340,Z1340⟩,⟨Z2195,(R Z6162 u52 52),Z2195,Z2195⟩,⟨(R u121 Z2942 121),Z7013,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z916,(R (R Z4261 u32 32) u96 96),(R Z7843 u110 110),Z916⟩,⟨Z1495,(R (R Z5512 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7173 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3233 u64 64),Z7199,(R u65 Z23 65)⟩,⟨Z970,Z4338,Z970,Z970⟩,⟨Z1544,Z5553,Z1544,Z1544⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6533,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3500,(R Z7350 u77 77),(R u65 Z208 65)⟩,⟨Z1128,Z4512,Z1128,Z1128⟩,⟨Z1815,(R Z5657 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6782,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3692,Z7536,(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2003,(R Z5966 u77 77),Z2003,Z2003⟩,⟨(R Z2857 u103 103),Z6938,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u15 Z720 15),Z3873,Z7738,(R u15 Z720 15)⟩,⟨Z1379,Z5361,Z1379,Z1379⟩,⟨Z2237,(R Z6238 u77 77),Z2237,Z2237⟩,⟨(R u121 Z2981 121),Z7050,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 (R u112 Z3304 112) 128),Z7250,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4422 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1592,(R (R Z5597 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2581 u52 52),Z6570,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z281,Z3559,(R (R (R Z7393 u52 52) u77 77) u110 110),Z281⟩,⟨Z1161,(R Z4584 u106 106),Z1161,Z1161⟩,⟨(R u68 Z1860 68),Z5700,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R Z6835 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3732,(R Z7601 u110 110),(R u4 Z548 4)⟩,⟨Z1300,Z5202,Z1300,Z1300⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u128 Z2902 128),Z6973,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u1 Z825 1),Z3966,Z7788,(R u1 Z825 1)⟩,⟨Z1410,Z5413,Z1410,Z1410⟩,⟨Z2276,Z6314,Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R Z7103 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3357,Z7273,(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R (R Z4439 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u65 Z1703 65),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z6646 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3594,Z7441,(R u4 Z347 4)⟩,⟨Z1182,Z4648,Z1182,Z1182⟩,⟨Z1924,(R Z5749 u103 103),Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6890,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3782,(R Z7663 u110 110),(R u68 Z587 68)⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨Z2147,(R Z6094 u52 52),Z2147,Z2147⟩,⟨(R u121 Z2930 121),Z6998,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z894,Z4194,Z7820,Z894⟩,⟨(R Z1446 u96 96),Z5446,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2342 u110 110),Z6382,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3087,Z7142,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3422,(R Z7302 u77 77),(R u68 Z165 68)⟩,⟨Z1103,(R (R Z4462 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z1762 u106 106),(R (R Z5639 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2698,Z6724,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z3642,(R Z7483 u110 110),(R u1 Z392 1)⟩,⟨Z1224,(R Z5077 u103 103),Z1224,Z1224⟩,⟨Z1969,Z5809,Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z6914,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 (R Z703 u77 77) 78) u110 110),Z3830,Z7702,(R (R u78 (R Z703 u77 77) 78) u110 110)⟩,⟨Z1344,(R (R Z5327 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨Z2946,Z7022,Z2946,Z2946⟩⟩,⟨⟨Z935,(R Z4276 u106 106),Z935,Z935⟩,⟨(R Z1499 u77 77),(R (R Z5517 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u15 Z2416 15),Z6469,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7178 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3178,(R (R Z7184 u77 77) u110 110),(R u1 Z9 1)⟩,⟨Z948,Z4309,Z948,Z948⟩,⟨Z1518,Z5530,Z1518,Z1518⟩,⟨(R u15 Z2421 15),(R Z6486 u52 52),(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u68 Z170 68),Z3465,(R Z7329 u77 77),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z4467 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1777,(R (R Z5644 u32 32) u96 96),Z1777,Z1777⟩,⟨Z2704,Z6743,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z415 65),Z3651,Z7502,(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),(R Z5105 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z1975 u110 110),Z5829,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2818 53),(R Z6923 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z709 15),Z3840,Z7712,(R u15 Z709 15)⟩,⟨Z1363,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1363,Z1363⟩,⟨Z2222,Z6198,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7028,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3243 128),Z7232,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4364,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1564,Z5583,Z1564,Z1564⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6542,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3531,(R Z7364 u77 77),(R Z249 u14 14)⟩,⟨Z1135,(R Z4538 u103 103),Z1135,Z1135⟩,⟨(R u4 Z1825 4),(R Z5664 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2727 53),Z6803,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3713,Z7558,(R u15 Z512 15)⟩,⟨(R u121 Z1276 121),Z5137,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2040,Z5998,Z2040,Z2040⟩,⟨(R Z2882 u52 52),Z6943,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u15 Z725 15),Z3878,Z7751,(R u15 Z725 15)⟩,⟨Z1388,(R Z5371 u103 103),Z1388,Z1388⟩,⟨Z2242,(R Z6262 u77 77),Z2242,Z2242⟩,⟨(R u57 Z3003 57),(R (R Z7064 u77 77) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨Z88,Z3321,Z7259,Z88⟩,⟨(R u53 Z1032 53),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z5603 u32 32) u96 96) u103 103),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2599,Z6602,Z2599,Z2599⟩⟩,⟨⟨(R Z328 u79 79),Z3572,Z7415,(R Z328 u79 79)⟩,⟨Z1167,Z4606,Z1167,Z1167⟩,⟨Z1871,(R Z5719 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6858,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3739,Z7633,(R u4 Z560 4)⟩,⟨Z1310,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1310,Z1310⟩,⟨(R u121 Z2121 121),Z6062,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),Z6979,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z864,(R (R Z4138 u32 32) u96 96),Z7797,Z864⟩,⟨Z1423,(R (R Z5431 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2299,(R Z6334 u110 110),Z2299,Z2299⟩,⟨(R u121 Z3041 121),Z7112,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3376,Z7284,(R u4 Z153 4)⟩,⟨Z1079,(R (R Z4449 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1726,(R (R Z5621 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2649,(R Z6666 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z365 68),Z3602,(R Z7457 u110 110),(R u68 Z365 68)⟩,⟨Z1192,Z4700,Z1192,Z1192⟩,⟨Z1939,(R Z5756 u106 106),Z1939,Z1939⟩,⟨(R u117 Z2780 117),(R Z6901 u77 77),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z612 15),Z3789,Z7679,(R u15 Z612 15)⟩,⟨Z1332,(R Z5266 u103 103),Z1332,Z1332⟩,⟨Z2157,Z6129,Z2157,Z2157⟩,⟨(R u121 Z2935 121),(R Z7005 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z903,(R (R Z4204 u32 32) u96 96),(R Z7830 u52 52),Z903⟩,⟨Z1469,(R Z5469 u106 106),Z1469,Z1469⟩,⟨Z2353,Z6414,Z2353,Z2353⟩,⟨Z3094,Z7149,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3182 u64 64),Z7191,(R u1 Z14 1)⟩,⟨Z958,(R (R Z4318 u32 32) u96 96),Z958,Z958⟩,⟨Z1531,(R Z5536 u103 103),Z1531,Z1531⟩,⟨Z2439,Z6498,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z174 68),Z3472,(R (R Z7339 u77 77) u110 110),(R u68 Z174 68)⟩,⟨Z1121,(R Z4476 u106 106),Z1121,Z1121⟩,⟨Z1790,(R (R Z5648 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2710,Z6755,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z428 65),Z3682,(R Z7508 u110 110),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5118 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1982,Z5855,Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R Z6927 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z713 15),Z3858,Z7720,(R u15 Z713 15)⟩,⟨Z1368,(R (R Z5347 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2228,Z6214,Z2228,Z2228⟩,⟨(R u57 Z2955 57),(R Z7034 u52 52),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3247 128),Z7239,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4372 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1568,(R (R Z5589 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6550,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3540,(R (R Z7368 u52 52) u77 77),(R u78 Z263 78)⟩,⟨Z1153,(R Z4552 u103 103),Z1153,Z1153⟩,⟨(R u4 Z1836 4),(R Z5669 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z6823,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z535,Z3721,(R Z7576 u52 52),Z535⟩,⟨Z1282,(R Z5155 u106 106),Z1282,Z1282⟩,⟨(R u112 Z2067 112),(R Z6014 u110 110),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u128 Z2894 128),(R Z6955 u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z758,Z3882,(R (R Z7764 u52 52) u110 110),Z758⟩,⟨Z1392,(R Z5379 u106 106),Z1392,Z1392⟩,⟨(R Z2264 u48 48),(R Z6282 u77 77),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3013 57),Z7077,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3337,(R Z7263 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1044,(R (R (R Z4431 u32 32) u96 96) u106 106),Z1044,Z1044⟩,⟨(R u1 Z1666 1),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2606,Z6618,Z2606,Z2606⟩⟩,⟨⟨Z334,Z3582,Z7428,Z334⟩,⟨Z1175,Z4620,Z1175,Z1175⟩,⟨(R u53 Z1888 53),(R Z5728 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),(R Z6874 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3749,Z7640,(R u4 Z566 4)⟩,⟨Z1315,(R (R Z5241 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z6986,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z879,Z4166,Z7805,Z879⟩,⟨Z1435,(R (R Z5435 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2313,Z6354,Z2313,Z2313⟩,⟨(R (R Z3074 u52 52) u64 64),Z7123,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3384,(R Z7290 u52 52),(R u4 Z157 4)⟩,⟨Z1087,(R (R Z4454 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1736,(R (R Z5626 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2662,Z6680,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z372 68),Z3620,Z7471,(R u68 Z372 68)⟩,⟨Z1205,Z4716,Z1205,Z1205⟩,⟨Z1949,(R Z5781 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2784 117),Z6907,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3806,Z7688,(R u78 Z690 78)⟩,⟨Z1337,(R Z5273 u106 106),Z1337,Z1337⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z7010,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z913,Z4240,(R Z7837 u110 110),Z913⟩,⟨Z1473,(R (R Z5509 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2370 u14 14) u48 48),Z6437,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3098,Z7164,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u110 110),Z7196,(R u65 Z20 65)⟩,⟨Z967,(R Z4326 u103 103),Z967,Z967⟩,⟨Z1535,(R Z5542 u106 106),Z1535,Z1535⟩,⟨(R u112 Z2487 112),(R Z6518 u110 110),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3493,(R Z7347 u77 77),(R u1 Z186 1)⟩,⟨Z1125,Z4500,Z1125,Z1125⟩,⟨Z1805,(R (R Z5652 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2716,Z6761,Z2716,Z2716⟩⟩,⟨⟨(R Z461 u14 14),Z3689,Z7519,(R Z461 u14 14)⟩,⟨(R u57 Z1250 57),(R (R Z5123 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1998,Z5914,Z1998,Z1998⟩,⟨(R u117 Z2843 117),Z6934,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z717 15),Z3862,(R (R Z7728 u52 52) u110 110),(R u15 Z717 15)⟩,⟨Z1374,(R (R Z5351 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2234,Z6224,Z2234,Z2234⟩,⟨(R u121 Z2976 121),Z7044,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 (R u112 Z3296 112) 128),(R Z7244 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4406,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u15 Z1572 15),(R (R Z5594 u32 32) u96 96),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6558,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z270,Z3548,(R Z7385 u77 77),Z270⟩,⟨Z1157,(R Z4572 u106 106),Z1157,Z1157⟩,⟨(R u68 Z1854 68),Z5679,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z6832,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3727,(R Z7586 u52 52),(R Z544 u79 79)⟩,⟨Z1294,Z5182,Z1294,Z1294⟩,⟨(R u112 Z2073 112),Z6034,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u128 Z2899 128),(R Z6967 u110 110),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z814 1),Z3886,(R Z7783 u110 110),(R u1 Z814 1)⟩,⟨Z1398,Z5405,Z1398,Z1398⟩,⟨(R u112 Z2273 112),Z6306,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3027 121),Z7083,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3352,Z7269,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4436 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1694 65),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z6638 u110 110),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z341 4),Z3589,Z7438,(R u4 Z341 4)⟩,⟨Z1179,Z4638,Z1179,Z1179⟩,⟨(R u117 Z1914 117),(R Z5742 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z6885 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3776,Z7655,(R u68 Z581 68)⟩,⟨Z1320,(R (R Z5245 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2140,(R Z6086 u110 110),Z2140,Z2140⟩,⟨(R u57 Z2927 57),(R Z6990 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z888,Z4178,(R Z7810 u52 52),Z888⟩,⟨(R Z1443 u96 96),(R (R Z5440 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2320,Z6366,Z2320,Z2320⟩,⟨(R u128 Z3083 128),Z7132,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3417,(R Z7299 u77 77),(R u68 Z162 68)⟩,⟨Z1098,(R (R Z4458 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1750,(R (R Z5630 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2694,(R Z6702 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z379 68),Z3635,(R Z7479 u110 110),(R u68 Z379 68)⟩,⟨Z1212,(R (R Z5060 u32 32) u96 96),Z1212,Z1212⟩,⟨Z1962,Z5792,Z1962,Z1962⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R u78 (R Z700 u77 77) 78) u110 110),Z3827,Z7699,(R (R u78 (R Z700 u77 77) 78) u110 110)⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨Z2196,(R Z6170 u77 77),Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R Z7018 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z917,(R (R Z4262 u32 32) u96 96),(R (R Z7844 u52 52) u110 110),Z917⟩,⟨(R Z1496 u77 77),(R (R Z5513 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2413,Z6453,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7174 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),(R Z7200 u52 52),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4345,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u78 Z1545 78),Z5555,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6534,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3501,(R (R Z7351 u52 52) u77 77),(R u65 Z213 65)⟩,⟨Z1129,(R Z4518 u103 103),Z1129,Z1129⟩,⟨(R Z1816 u103 103),(R Z5658 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),Z6787,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3696,Z7540,(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R Z5128 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨Z2859,Z6939,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z721 15),Z3874,(R Z7739 u52 52),(R u15 Z721 15)⟩,⟨Z1381,Z5362,Z1381,Z1381⟩,⟨Z2238,(R Z6253 u77 77),Z2238,Z2238⟩,⟨(R Z2998 u106 106),(R Z7051 u52 52),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 (R u112 Z3307 112) 128),Z7252,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R (R Z4423 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1594,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1594,Z1594⟩,⟨(R Z2582 u52 52),Z6578,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u15 Z289 15),Z3560,(R (R Z7395 u52 52) u77 77),(R u15 Z289 15)⟩,⟨Z1162,(R Z4587 u106 106),Z1162,Z1162⟩,⟨(R u68 Z1862 68),Z5701,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z6836,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3733,Z7602,(R u4 Z551 4)⟩,⟨Z1302,Z5204,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2903 128),Z6975,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4122,(R Z7789 u52 52),(R u65 Z840 65)⟩,⟨(R Z1415 u32 32),Z5414,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2285 112),Z6318,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3037 121),Z7104,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3359,Z7275,(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R (R Z4440 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1706,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨(R Z2635 u52 52),Z6654,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3595,(R Z7449 u110 110),(R u4 Z351 4)⟩,⟨Z1183,Z4676,Z1183,Z1183⟩,⟨Z1928,(R Z5750 u103 103),Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6893,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3783,Z7667,(R u68 Z589 68)⟩,⟨Z1328,(R Z5259 u103 103),Z1328,Z1328⟩,⟨Z2149,Z6110,Z2149,Z2149⟩,⟨(R u121 Z2931 121),(R Z6999 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z895,Z4198,(R Z7821 u52 52),Z895⟩,⟨Z1447,Z5448,Z1447,Z1447⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6386 u110 110),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨(R u128 Z3089 128),Z7145,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3424,(R (R Z7303 u77 77) u110 110),(R u68 Z166 68)⟩,⟨Z1107,(R (R Z4463 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1763 u106 106),(R (R Z5640 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2699,Z6725,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z398 1),Z3644,(R (R Z7484 u52 52) u110 110),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5078 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z1971 u110 110),Z5810,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2808 53),(R Z6915 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3833,(R Z7703 u52 52),(R (R u78 Z704 78) u110 110)⟩,⟨Z1346,(R Z5329 u103 103),Z1346,Z1346⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨(R u57 Z2947 57),(R Z7023 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z938,Z4290,Z938,Z938⟩,⟨Z1500,(R (R Z5518 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u15 Z2417 15),Z6470,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7179 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3179 u64 64),(R Z7185 u77 77),(R u1 Z10 1)⟩,⟨Z952,Z4311,Z952,Z952⟩,⟨(R (R Z1521 u14 14) u32 32),Z5531,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u112 Z2428 112),Z6493,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3469,(R Z7332 u77 77),(R u68 Z171 68)⟩,⟨Z1115,(R (R Z4468 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1782,(R (R Z5645 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2706,(R Z6744 u110 110),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),Z3671,Z7503,(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R (R Z5115 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z1976 u110 110),Z5831,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2819 53),(R Z6924 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z710 15),Z3841,Z7713,(R u15 Z710 15)⟩,⟨Z1364,(R (R Z5343 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R Z7029 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3244 128),(R Z7234 u110 110),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4369 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u15 Z1565 15),Z5584,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2507,Z6545,Z2507,Z2507⟩⟩,⟨⟨(R Z250 u14 14),Z3536,(R Z7365 u77 77),(R Z250 u14 14)⟩,⟨Z1137,(R Z4540 u103 103),Z1137,Z1137⟩,⟨(R u4 Z1827 4),(R Z5666 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z6812,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z517,Z3716,(R Z7561 u110 110),Z517⟩,⟨(R u121 Z1277 121),(R Z5142 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),Z6002,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2883 u64 64),(R Z6944 u52 52),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z3879,(R Z7759 u110 110),(R u15 Z729 15)⟩,⟨Z1389,(R Z5373 u106 106),Z1389,Z1389⟩,⟨Z2245,(R Z6270 u77 77),Z2245,Z2245⟩,⟨(R u57 Z3010 57),(R Z7065 u77 77),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3323,Z7260,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5604 u32 32) u96 96) u103 103),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2600,Z6606,Z2600,Z2600⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3574,Z7420,(R (R Z329 u79 79) u103 103)⟩,⟨Z1169,Z4608,Z1169,Z1169⟩,⟨(R u53 Z1874 53),(R Z5721 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6860,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3741,Z7634,(R u4 Z561 4)⟩,⟨Z1311,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z6065,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z6982,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z869,(R (R Z4140 u32 32) u96 96),Z7800,Z869⟩,⟨Z1424,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1424,Z1424⟩,⟨Z2300,Z6338,Z2300,Z2300⟩,⟨Z3052,(R Z7114 u110 110),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3378,(R Z7285 u52 52),(R u4 Z154 4)⟩,⟨Z1081,(R (R Z4450 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1729,(R (R Z5622 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2658,(R Z6673 u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z366 68),Z3603,Z7458,(R u68 Z366 68)⟩,⟨Z1195,Z4702,Z1195,Z1195⟩,⟨Z1942,(R Z5759 u106 106),Z1942,Z1942⟩,⟨(R u117 Z2781 117),Z6902,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z614 15),Z3791,(R Z7680 u52 52),(R u15 Z614 15)⟩,⟨Z1333,(R Z5267 u103 103),Z1333,Z1333⟩,⟨Z2159,Z6130,Z2159,Z2159⟩,⟨(R u121 Z2936 121),Z7006,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z905,(R Z4214 u106 106),(R Z7833 u110 110),Z905⟩,⟨Z1470,Z5478,Z1470,Z1470⟩,⟨Z2354,Z6418,Z2354,Z2354⟩,⟨(R u128 Z3095 128),Z7155,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3183,Z7193,(R u1 Z16 1)⟩,⟨Z961,(R (R Z4319 u32 32) u96 96),Z961,Z961⟩,⟨(R u78 Z1532 78),(R Z5538 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6502,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨Z175,Z3488,(R Z7340 u77 77),Z175⟩,⟨Z1122,Z4480,Z1122,Z1122⟩,⟨Z1793,(R (R Z5649 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2713,Z6756,Z2713,Z2713⟩⟩,⟨⟨(R Z436 u77 77),Z3683,(R Z7510 u52 52),(R Z436 u77 77)⟩,⟨(R u57 Z1244 57),(R (R Z5119 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R (R Z6928 u77 77) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z714 15),Z3859,(R Z7723 u110 110),(R u15 Z714 15)⟩,⟨Z1370,(R (R Z5348 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2230,(R Z6217 u110 110),Z2230,Z2230⟩,⟨(R u57 Z2956 57),(R Z7037 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3263,Z7241,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z4374,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u15 Z1569 15),(R (R Z5590 u32 32) u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6553 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z264,Z3543,(R Z7372 u77 77),Z264⟩,⟨Z1154,(R Z4556 u106 106),Z1154,Z1154⟩,⟨(R u68 Z1848 68),(R Z5670 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6825 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3722,Z7580,(R Z540 u79 79)⟩,⟨Z1288,Z5159,Z1288,Z1288⟩,⟨Z2068,Z6018,Z2068,Z2068⟩,⟨(R u128 Z2896 128),Z6956,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z3883,Z7773,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1393,(R Z5380 u106 106),Z1393,Z1393⟩,⟨Z2266,(R (R Z6286 u52 52) u77 77),Z2266,Z2266⟩,⟨(R u57 Z3014 57),(R Z7078 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3339,Z7266,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1680,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1680,Z1680⟩,⟨Z2607,(R Z6622 u52 52),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z335 4),Z3583,Z7431,(R u4 Z335 4)⟩,⟨Z1176,Z4632,Z1176,Z1176⟩,⟨(R u117 Z1903 117),(R Z5730 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6875,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3756,(R Z7641 u52 52),(R u68 Z574 68)⟩,⟨Z1316,(R (R Z5242 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2131 u106 106),Z6077,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),Z6987,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z882,Z4170,(R Z7806 u52 52),Z882⟩,⟨Z1436,(R (R Z5437 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2316,Z6358,Z2316,Z2316⟩,⟨(R Z3075 u64 64),(R Z7124 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3412,(R Z7295 u77 77),(R u4 Z158 4)⟩,⟨Z1088,(R (R Z4455 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1739,(R (R Z5627 u32 32) u96 96),Z1739,Z1739⟩,⟨Z2663,(R Z6682 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z373 68),Z3621,(R Z7472 u52 52),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),Z4720,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1951,(R Z5785 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2785 117),Z6908,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3809,(R Z7693 u110 110),(R u78 Z692 78)⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,⟨Z2193,Z6150,Z2193,Z2193⟩,⟨(R u121 Z2940 121),Z7011,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z914,Z4254,(R (R Z7838 u52 52) u110 110),Z914⟩,⟨Z1474,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1474,Z1474⟩,⟨(R (R Z2372 u14 14) u48 48),Z6439,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3102,(R Z7167 u110 110),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z7197,(R u65 Z21 65)⟩,⟨Z968,(R Z4330 u106 106),Z968,Z968⟩,⟨(R u78 Z1536 78),(R Z5547 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z6519 u110 110),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3495,(R Z7348 u77 77),(R u65 Z202 65)⟩,⟨Z1126,Z4502,Z1126,Z1126⟩,⟨(R Z1813 u103 103),(R (R Z5653 u103 103) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2717,(R Z6768 u77 77),Z2717,Z2717⟩⟩,⟨⟨(R Z462 u14 14),Z3690,(R Z7527 u110 110),(R Z462 u14 14)⟩,⟨(R u57 Z1251 57),(R (R Z5124 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2000,Z5954,Z2000,Z2000⟩,⟨(R u117 Z2845 117),Z6935,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z718 15),Z3866,(R Z7730 u52 52),(R u15 Z718 15)⟩,⟨Z1375,(R Z5353 u106 106),Z1375,Z1375⟩,⟨Z2235,(R Z6226 u52 52),Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z7045,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 (R u112 Z3298 112) 128),Z7245,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4419,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u15 Z1573 15),(R (R Z5595 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6561 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3550,(R Z7389 u77 77),(R u78 Z274 78)⟩,⟨Z1158,(R Z4576 u106 106),Z1158,Z1158⟩,⟨(R u68 Z1857 68),Z5682,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z6833,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3729,(R Z7593 u110 110),(R Z545 u79 79)⟩,⟨Z1296,(R (R Z5195 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u112 Z2076 112),(R Z6038 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u128 Z2900 128),Z6968,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z817 1),Z3915,Z7784,(R u1 Z817 1)⟩,⟨Z1403,Z5406,Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z6309,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3028 121),Z7087,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3353,(R Z7270 u52 52),(R u4 Z143 4)⟩,⟨(R u117 Z1062 117),(R (R Z4437 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u65 Z1698 65),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6642,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3591,Z7439,(R u4 Z345 4)⟩,⟨Z1180,Z4644,Z1180,Z1180⟩,⟨(R u117 Z1917 117),(R Z5745 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6886,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3778,(R Z7656 u110 110),(R u68 Z583 68)⟩,⟨Z1325,(R (R Z5246 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2141,Z6089,Z2141,Z2141⟩,⟨(R u57 Z2928 57),Z6992,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z891,Z4182,(R Z7812 u110 110),Z891⟩,⟨Z1444,(R (R Z5441 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2321,Z6370,Z2321,Z2321⟩,⟨(R u128 Z3085 128),(R Z7133 u110 110),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3418,(R Z7300 u77 77),(R u68 Z163 68)⟩,⟨Z1100,(R (R Z4460 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z1760 u106 106),(R (R Z5631 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,(R Z6715 u77 77),Z2695,Z2695⟩⟩,⟨⟨Z387,Z3637,Z7480,Z387⟩,⟨Z1215,(R Z5062 u103 103),Z1215,Z1215⟩,⟨Z1963,Z5794,Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z6912,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 (R Z701 u77 77) 78) u110 110),Z3828,Z7700,(R (R u78 (R Z701 u77 77) 78) u110 110)⟩,⟨Z1342,Z5303,Z1342,Z1342⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7019,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z919,(R (R Z4263 u32 32) u96 96),Z919,Z919⟩,⟨(R Z1497 u77 77),(R (R Z5515 u32 32) u96 96),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u15 Z2414 15),Z6462,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7176 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),Z7212,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4346,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u78 Z1546 78),Z5560,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2498 112),Z6537,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3505,(R Z7353 u77 77),(R u65 Z214 65)⟩,⟨Z1130,(R Z4520 u103 103),Z1130,Z1130⟩,⟨(R Z1817 u103 103),(R Z5661 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),Z6790,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3707,Z7549,(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),Z5132,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,Z5982,Z2033,Z2033⟩,⟨Z2875,Z6940,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z722 15),Z3875,Z7743,(R u15 Z722 15)⟩,⟨Z1384,(R (R Z5363 u103 103) u106 106),Z1384,Z1384⟩,⟨Z2239,(R Z6254 u77 77),Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z7053 u77 77),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 (R Z3312 u96 96) 128),(R Z7253 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4424 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1597,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1597,Z1597⟩,⟨(R Z2584 u52 52),Z6582,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u15 Z290 15),Z3566,Z7399,(R u15 Z290 15)⟩,⟨Z1163,(R Z4588 u106 106),Z1163,Z1163⟩,⟨(R u68 Z1863 68),(R (R Z5708 u103 103) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z6850,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3735,Z7615,(R u4 Z554 4)⟩,⟨Z1305,(R (R Z5209 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2904,Z6976,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z843 65),Z4126,(R Z7791 u110 110),(R u65 Z843 65)⟩,⟨Z1418,Z5416,Z1418,Z1418⟩,⟨(R u112 Z2287 112),Z6322,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3038 121),Z7107,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3372,Z7278,(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z4445 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1712,(R (R Z5617 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2639,(R Z6658 u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z352 4),Z3596,Z7450,(R u4 Z352 4)⟩,⟨Z1185,Z4680,Z1185,Z1185⟩,⟨Z1935,(R Z5752 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z6895,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3784,Z7670,(R u68 Z592 68)⟩,⟨Z1329,(R Z5260 u103 103),Z1329,Z1329⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u121 Z2932 121),Z7002,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z897,(R (R Z4201 u32 32) u96 96),Z7824,Z897⟩,⟨Z1450,(R Z5458 u103 103),Z1450,Z1450⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6394 u52 52),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨(R u128 Z3091 128),Z7146,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3427,(R Z7304 u77 77),(R u68 Z167 68)⟩,⟨Z1108,(R (R Z4464 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z1764 u106 106),(R (R Z5641 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2700,(R Z6727 u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z401 1),Z3645,(R Z7486 u52 52),(R u1 Z401 1)⟩,⟨(R Z1230 u96 96),(R (R Z5089 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z1972 u110 110),Z5812,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2809 53),(R Z6917 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z706 15),Z3835,Z7706,(R u15 Z706 15)⟩,⟨Z1349,(R Z5330 u106 106),Z1349,Z1349⟩,⟨Z2213,Z6193,Z2213,Z2213⟩,⟨(R u57 Z2948 57),Z7024,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z940,Z4294,Z940,Z940⟩,⟨Z1505,(R (R Z5519 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2418,Z6471,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7180 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3180 u64 64),(R (R Z7186 u52 52) u77 77),(R u1 Z11 1)⟩,⟨Z954,Z4314,Z954,Z954⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5532 u103 103) u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u112 Z2430 112),Z6494,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3470,(R Z7334 u77 77),(R u68 Z172 68)⟩,⟨Z1116,(R Z4472 u103 103),Z1116,Z1116⟩,⟨Z1787,(R (R Z5646 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2707,Z6745,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z422 65),Z3675,Z7504,(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1235,Z1235⟩,⟨Z1978,Z5834,Z1978,Z1978⟩,⟨(R u53 Z2820 53),(R Z6925 u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z711 15),Z3854,Z7715,(R u15 Z711 15)⟩,⟨Z1366,(R (R Z5344 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨(R u57 Z2953 57),(R Z7031 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3245 128),Z7235,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4370 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1566,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6546,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3538,(R (R Z7366 u77 77) u110 110),(R Z254 u14 14)⟩,⟨Z1146,(R Z4548 u103 103),Z1146,Z1146⟩,⟨(R u4 Z1831 4),(R Z5667 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6815,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z523,Z3718,(R Z7574 u110 110),Z523⟩,⟨(R u121 Z1279 121),(R Z5146 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u48 48),Z6006,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6947,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z730 15),Z3880,Z7760,(R u15 Z730 15)⟩,⟨Z1390,(R Z5374 u106 106),Z1390,Z1390⟩,⟨Z2256,(R Z6274 u77 77),Z2256,Z2256⟩,⟨(R u57 Z3011 57),Z7070,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3325,(R Z7261 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5605 u32 32) u96 96) u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2601,Z6610,Z2601,Z2601⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3575,Z7423,(R (R Z332 u79 79) u103 103)⟩,⟨Z1172,Z4612,Z1172,Z1172⟩,⟨(R u53 Z1879 53),(R Z5723 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6866,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3745,Z7635,(R u4 Z563 4)⟩,⟨Z1313,(R (R Z5238 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z6066,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6983,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z873,Z4142,Z7803,Z873⟩,⟨Z1429,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1429,Z1429⟩,⟨Z2302,(R Z6342 u52 52),Z2302,Z2302⟩,⟨Z3062,Z7119,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3380,(R Z7287 u110 110),(R u4 Z155 4)⟩,⟨Z1082,(R (R Z4452 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1734,(R (R Z5623 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2660,(R Z6674 u110 110),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z367 68),Z3604,(R Z7459 u52 52),(R u68 Z367 68)⟩,⟨Z1198,Z4704,Z1198,Z1198⟩,⟨Z1945,(R Z5766 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2782 117),Z6905,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3801,(R Z7682 u110 110),(R u15 Z615 15)⟩,⟨Z1335,(R Z5268 u106 106),Z1335,Z1335⟩,⟨Z2160,Z6134,Z2160,Z2160⟩,⟨(R u121 Z2937 121),(R Z7007 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z908,(R Z4216 u106 106),Z7834,Z908⟩,⟨Z1471,Z5487,Z1471,Z1471⟩,⟨Z2356,Z6422,Z2356,Z2356⟩,⟨(R u128 Z3096 128),(R Z7159 u110 110),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3197 128),Z7194,(R u1 Z17 1)⟩,⟨Z964,(R (R Z4320 u32 32) u96 96),Z964,Z964⟩,⟨Z1533,(R Z5540 u103 103),Z1533,Z1533⟩,⟨(R u112 Z2485 112),Z6514,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3489,(R Z7343 u77 77),(R u1 Z176 1)⟩,⟨Z1123,Z4490,Z1123,Z1123⟩,⟨Z1794,(R (R Z5650 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2714,Z6758,Z2714,Z2714⟩⟩,⟨⟨Z440,Z3684,Z7514,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1986,Z5871,Z1986,Z1986⟩,⟨(R u117 Z2834 117),(R Z6929 u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z715 15),Z3860,Z7724,(R u15 Z715 15)⟩,⟨Z1372,(R (R Z5349 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2232,(R Z6218 u110 110),Z2232,Z2232⟩,⟨(R u121 Z2973 121),Z7038,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u112 Z3293 112) 128),Z7242,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4378 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u15 Z1570 15),(R (R Z5592 u32 32) u96 96),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6554 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3546,(R (R Z7373 u77 77) u110 110),(R u78 Z268 78)⟩,⟨Z1155,(R Z4560 u106 106),Z1155,Z1155⟩,⟨(R u68 Z1851 68),(R Z5671 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6830,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3725,(R Z7584 u110 110),(R Z541 u79 79)⟩,⟨Z1290,Z5166,Z1290,Z1290⟩,⟨(R u112 Z2070 112),(R Z6022 u52 52),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2897,Z6963,Z2897,Z2897⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z3884,Z7776,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1394,(R Z5381 u106 106),Z1394,Z1394⟩,⟨(R Z2267 u48 48),Z6294,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3015 57),Z7079,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3341,Z7267,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4433 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1689 65),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6630,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z339 4),Z3585,Z7434,(R u4 Z339 4)⟩,⟨Z1177,Z4634,Z1177,Z1177⟩,⟨(R u117 Z1905 117),(R Z5731 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z6878 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3763,(R Z7648 u110 110),(R u68 Z577 68)⟩,⟨Z1317,(R (R Z5243 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2137,Z6078,Z2137,Z2137⟩,⟨(R u57 Z2922 57),(R Z6988 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z885,Z4171,(R Z7808 u110 110),Z885⟩,⟨(R Z1441 u96 96),(R (R Z5438 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2318,Z6361,Z2318,Z2318⟩,⟨(R Z3076 u52 52),Z7125,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3413,(R Z7296 u77 77),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z4456 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1741,(R (R Z5628 u32 32) u96 96),Z1741,Z1741⟩,⟨Z2665,(R Z6690 u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3629,Z7476,(R u68 Z377 68)⟩,⟨Z1209,Z4724,Z1209,Z1209⟩,⟨Z1954,(R Z5787 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2786 117),Z6909,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3823,Z7694,(R u78 Z695 78)⟩,⟨Z1339,Z5289,Z1339,Z1339⟩,⟨Z2194,(R Z6154 u110 110),Z2194,Z2194⟩,⟨(R u121 Z2941 121),(R Z7012 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z915,Z4258,(R Z7840 u52 52),Z915⟩,⟨Z1475,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1475,Z1475⟩,⟨Z2401,(R Z6442 u52 52),Z2401,Z2401⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7168 u52 52) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R Z7198 u110 110),(R u65 Z22 65)⟩,⟨Z969,(R Z4332 u106 106),Z969,Z969⟩,⟨(R u78 Z1543 78),(R Z5550 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2489 112),(R Z6526 u52 52),(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3498,(R (R Z7349 u77 77) u110 110),(R u65 Z207 65)⟩,⟨Z1127,Z4510,Z1127,Z1127⟩,⟨(R Z1814 u103 103),(R Z5655 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2718,Z6781,Z2718,Z2718⟩⟩,⟨⟨(R Z466 u14 14),Z3691,(R Z7535 u110 110),(R Z466 u14 14)⟩,⟨Z1256,(R (R Z5125 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨(R u117 Z2847 117),Z6937,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z719 15),Z3868,(R Z7737 u110 110),(R u15 Z719 15)⟩,⟨Z1377,Z5355,Z1377,Z1377⟩,⟨Z2236,(R Z6234 u77 77),Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z7048,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 (R u112 Z3302 112) 128),Z7248,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4421 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1590,(R (R Z5596 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2560,(R Z6562 u52 52),Z2560,Z2560⟩⟩,⟨⟨Z277,Z3553,(R (R Z7392 u77 77) u110 110),Z277⟩,⟨Z1160,(R Z4580 u106 106),Z1160,Z1160⟩,⟨(R u68 Z1859 68),Z5686,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z6834,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z546,Z3730,Z7594,Z546⟩,⟨Z1299,(R Z5197 u103 103),Z1299,Z1299⟩,⟨(R Z2079 u103 103),Z6041,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2901,Z6971,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z3922 u32 32) u96 96),(R Z7787 u110 110),(R u1 Z819 1)⟩,⟨Z1404,Z5407,Z1404,Z1404⟩,⟨(R u112 Z2275 112),Z6310,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3029 121),(R Z7091 u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3355,Z7272,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),(R (R Z4438 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u65 Z1700 65),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6644,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3593,(R Z7440 u110 110),(R u4 Z346 4)⟩,⟨Z1181,Z4647,Z1181,Z1181⟩,⟨(R Z1919 u103 103),(R Z5746 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2758 53),Z6889,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3780,Z7661,(R u68 Z586 68)⟩,⟨Z1326,(R Z5248 u106 106),Z1326,Z1326⟩,⟨Z2145,Z6090,Z2145,Z2145⟩,⟨(R u57 Z2929 57),(R Z6997 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z892,Z4187,(R Z7819 u110 110),Z892⟩,⟨(R Z1445 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2332,Z6374,Z2332,Z2332⟩,⟨Z3086,Z7134,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3420,(R Z7301 u77 77),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z4461 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1761,(R (R Z5638 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2696,Z6720,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z389 1),Z3641,(R Z7481 u52 52),(R u1 Z389 1)⟩,⟨Z1221,(R (R Z5075 u32 32) u96 96),Z1221,Z1221⟩,⟨Z1966,Z5795,Z1966,Z1966⟩,⟨Z2806,(R Z6913 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z3829,(R Z7701 u110 110),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨Z1343,(R (R Z5314 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z7020 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z924,(R (R Z4264 u32 32) u96 96),Z924,Z924⟩,⟨(R Z1498 u77 77),(R (R Z5516 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2415,Z6466,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7177 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,Z7224,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4348,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1548 u96 96),Z5572,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6538,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R Z225 u77 77),Z3506,(R (R Z7358 u77 77) u110 110),(R Z225 u77 77)⟩,⟨Z1131,(R Z4524 u103 103),Z1131,Z1131⟩,⟨Z1818,(R Z5662 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6791 u52 52),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z493,Z3710,(R Z7553 u110 110),Z493⟩,⟨(R u121 Z1271 121),Z5134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2034,Z5989,Z2034,Z2034⟩,⟨(R (R Z2880 u52 52) u64 64),Z6941,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z3876,(R Z7744 u110 110),(R u15 Z723 15)⟩,⟨Z1386,(R Z5364 u103 103),Z1386,Z1386⟩,⟨Z2240,(R Z6258 u77 77),Z2240,Z2240⟩,⟨(R u57 Z3001 57),(R Z7057 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3317,Z7254,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2585,Z6590,Z2585,Z2585⟩⟩,⟨⟨(R u15 Z301 15),Z3568,(R Z7407 u110 110),(R u15 Z301 15)⟩,⟨Z1164,Z4600,Z1164,Z1164⟩,⟨(R u68 Z1864 68),(R (R Z5715 u103 103) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z6852 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3737,(R Z7625 u52 52),(R u4 Z555 4)⟩,⟨Z1308,(R (R Z5222 u32 32) u96 96),Z1308,Z1308⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2905 128),Z6977,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4134,(R (R Z7792 u52 52) u110 110),(R u65 Z845 65)⟩,⟨(R Z1420 u32 32),(R (R Z5418 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u106 106),Z6326,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),Z7108,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3373,(R Z7279 u110 110),(R u4 Z149 4)⟩,⟨Z1076,(R (R Z4446 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1720,(R (R Z5619 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2645,Z6661,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z353 4),Z3599,(R Z7451 u52 52),(R u4 Z353 4)⟩,⟨Z1186,Z4682,Z1186,Z1186⟩,⟨Z1937,(R Z5753 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z6897 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z595,Z3786,(R Z7674 u110 110),Z595⟩,⟨Z1330,(R Z5262 u103 103),Z1330,Z1330⟩,⟨Z2153,Z6122,Z2153,Z2153⟩,⟨(R u121 Z2933 121),Z7003,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z899,(R (R Z4202 u32 32) u96 96),(R Z7825 u52 52),Z899⟩,⟨Z1453,(R Z5463 u103 103),Z1453,Z1453⟩,⟨(R (R Z2346 u77 77) u110 110),Z6409,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3092,Z7147,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3460,(R (R Z7305 u52 52) u77 77),(R u68 Z168 68)⟩,⟨Z1110,(R (R Z4465 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1765,(R (R Z5642 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2701,Z6728,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z404 1),Z3647,Z7498,(R u1 Z404 1)⟩,⟨Z1231,Z5096,Z1231,Z1231⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R Z6920 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z707 15),Z3837,Z7707,(R u15 Z707 15)⟩,⟨Z1358,(R (R Z5340 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2215,Z6194,Z2215,Z2215⟩,⟨(R u57 Z2949 57),(R Z7025 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z941,Z4302,Z941,Z941⟩,⟨Z1507,(R (R Z5520 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u15 Z2419 15),Z6474,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3158,(R Z7181 u77 77),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36906 ok36906)
