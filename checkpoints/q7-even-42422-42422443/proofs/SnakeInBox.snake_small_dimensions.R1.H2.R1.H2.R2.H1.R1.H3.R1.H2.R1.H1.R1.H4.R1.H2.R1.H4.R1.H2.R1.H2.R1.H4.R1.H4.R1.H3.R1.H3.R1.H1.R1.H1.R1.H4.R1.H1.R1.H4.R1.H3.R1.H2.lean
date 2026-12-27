import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s41227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 7969822183543728963604) (lf 90117)) (node (lf 8338730055520019054755) (lf 1008905279020367877) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015844126878) (lf 9371954882630858309662) (lf 105015844126878) (lf 105015844126878)) (node (lf 140752589652184) (lf 124807187431444) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1253509) (lf 3375437) (lf 990895282450038810) (lf 1253509)) (node (lf 11611234443) (lf 1026938371710943318) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 837765196256067630) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3473789) (lf 1044938479991849016) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 963864884028997660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 7896134307331279798330) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153052362329948336) (lf 1044959922884509788) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10404224882845128286218) (lf 927828393717252126) (lf 8117540284307098763344) (lf 10404224882845128286218)) (node (lf 466985) (lf 1144040757645852700) (lf 466985) (lf 466985)) (node (lf 66526963769431) (lf 1008923972329013334) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065690716) (lf 1153035863212032012) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1597573) (lf 3309863) (lf 1153040261795479572) (lf 1597573)) (node (lf 125906229502117) (lf 918836583665713159) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 783720901215895596) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022431474689376278) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2885804043) (lf 3293529) (lf 8117396144929766834212) (lf 2885804043)) (node (lf 97318390292645) (lf 1135030259721961479) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 963865985822670894) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 1022438074040942648) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 86863432089605) (lf 8560262128882793775160) (lf 10403111059)) (node (lf 434227) (lf 1135002771930857500) (lf 434227) (lf 434227)) (node (lf 12396644407632502259728) (lf 9298167921729048674362) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 8117234002149041668108) (lf 2023651) (lf 2023651))) (node (node (lf 6241361941) (lf 1134993976442454046) (lf 6241361941) (lf 6241361941)) (node (lf 11585104749883086422042) (lf 7527055295275178770462) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1802442) (lf 1144037459111116896) (lf 1802442) (lf 1802442)) (node (lf 140754603131118) (lf 675618015739559950) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 1155205) (lf 3473717) (lf 855787293360242710) (lf 1155205)) (node (lf 1035923583082487942) (lf 1144016568389681157) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 8412634126500250615852) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 1022431474957811738) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835723) (lf 3408231) (lf 972868785286086694) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 126452763656294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 7527109350565335220276) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 12617277534) (lf 7449927759) (lf 7449927759))) (node (node (lf 5838725143) (lf 113258757996572) (lf 140750643232836) (lf 5838725143)) (node (lf 11363716796102272647188) (lf 1026922976333217820) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16443449541) (lf 9371873843126332932172) (lf 16443449541) (lf 16443449541)) (node (lf 2007221) (lf 846766899294666764) (lf 2007221) (lf 2007221))) (node (node (lf 52228882915343) (lf 1008900883457245228) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 7896044219945569435678) (lf 139100906021045) (lf 139100906021045)) (node (lf 2072797) (lf 124807187365900) (lf 2072797) (lf 2072797)) (node (lf 3547567) (lf 140750105985038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3440961) (lf 990874387702579222) (lf 598023)) (node (lf 15637749927) (lf 1135019265209892940) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 9371972904725949218860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 140752723410980) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 3424627) (lf 1153029268558086192) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 783713199668314140) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784587) (lf 1008905280631341108) (lf 52232238784587) (lf 52232238784587)) (node (lf 16040927441) (lf 1022431477910601798) (lf 16040927441) (lf 16040927441))) (node (node (lf 5972893717) (lf 138547525812252) (lf 891817186132803646) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1144027563506122780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 8486466157483194499150) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295513) (lf 8117396131735627300876) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 794655) (lf 927837185984806917) (lf 794655) (lf 794655)) (node (lf 1040447) (lf 8265069173412979130398) (lf 1040447) (lf 1040447)) (node (lf 105785658228184424395685918) (lf 124807187382286) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 8117243013746342936596) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3178785) (lf 855787293226024980) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1026919680013271092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325425) (lf 9371972897029367824414) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1022431474555158548) (lf 843875) (lf 843875))) (node (node (lf 1384593) (lf 3457359) (lf 990876586725834778) (lf 1384593)) (node (lf 12550758563) (lf 117656804851798) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 7896125293534955274286) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1044959919931719728) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3383707) (lf 855785090578890808) (lf 14026940557)) (node (lf 3288719401) (lf 94566053412892) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416656526) (lf 927843785873408058) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958563) (lf 140753059471464) (lf 958563) (lf 958563))) (node (node (lf 10671579275) (lf 1008893186875850782) (lf 990906273539784784) (lf 10671579275)) (node (lf 8120639541) (lf 6641602572536254922782) (lf 8120639541) (lf 8120639541)) (node (lf 12691792317210438467608) (lf 1035945570093285462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609204256988) (lf 140746884366348) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1204363) (lf 3457325) (lf 6789095455934860443670) (lf 1204363)) (node (lf 8412526040113556504708) (lf 927843786880041018) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 8264952087519248678956) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624254603) (lf 3244383) (lf 140750106165284) (lf 13624254603)) (node (lf 103915460059277) (lf 1144037459110920199) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140421) (lf 8486511175887282241582) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941733) (lf 140752723574840) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 94560953008133) (lf 1153042463234687032) (lf 1220629)) (node (lf 417827) (lf 927840484519739420) (lf 417827) (lf 417827)) (node (lf 114912858316945) (lf 9298185936127558189114) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 6789077436038792790028) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1144001175831429150) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 783713204634501150) (lf 105016045559963) (lf 105016045559963)) (node (lf 1654938) (lf 1135033558257041510) (lf 1654938) (lf 1654938)) (node (lf 17249067261) (lf 693632414249074702) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1105927) (lf 3424567) (lf 103364160110614) (lf 1105927)) (node (lf 3288670247) (lf 927853682350473292) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 8265069181109560524844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 140752723329050) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3178857) (lf 828759094768107568) (lf 918828891447050372)) (node (lf 26941189349391) (lf 1135033558995271782) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960662733) (lf 837768494790950964) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449731119) (lf 17181409379) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171532435) (lf 123151744991237) (lf 140750777450566) (lf 118208171532435)) (node (lf 101716973740181) (lf 1144016568389681180) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 9371909871923351961676) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 738667311011233804) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014032031895) (lf 1035922479140667397) (lf 105014032031895) (lf 105014032031895)) (node (lf 1135011022429913260) (lf 837756400163045406) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690001999) (lf 1022435872064864268) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 1153029266276384782) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3178821) (lf 1153018271965249562) (lf 204817)) (node (lf 12416589993) (lf 963883579015348302) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1135001672419835948) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 124807187578918) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 1153040263674527792) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 927828389891653660) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784527) (lf 9371981916323250487348) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248919785) (lf 1044959921408114758) (lf 17248919785) (lf 17248919785))) (node (node (lf 10268893333) (lf 139647037456412) (lf 140750239809598) (lf 10268893333)) (node (lf 4228325399) (lf 1135024762163740700) (lf 4228325399) (lf 4228325399)) (node (lf 103367511432038939215151174) (lf 8412724217184495861838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 936852085981970444) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 794649) (lf 1035923580733145134) (lf 794649) (lf 794649)) (node (lf 4228341807) (lf 9298086841542593069086) (lf 4228341807) (lf 4228341807)) (node (lf 6510338137) (lf 1022435872199081998) (lf 6510338137) (lf 6510338137)) (node (lf 3195157) (lf 7010456383720266088468) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3326241) (lf 103364025892884) (lf 286731)) (node (lf 95119098552483) (lf 98964972961844) (lf 95119098552483) (lf 95119098552483)) (node (lf 175926021652528) (lf 1134993975838441502) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892579) (lf 1044959918052671508) (lf 1892579) (lf 1892579))) (node (node (lf 1646761) (lf 3260753) (lf 6789194542823244169252) (lf 1646761)) (node (lf 26941055131685) (lf 1026943867054456839) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 7896134300734210031662) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 103366441852984) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 3506559) (lf 8117459206319666413624) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 837765192095219740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523156041) (lf 8412679170193105797178) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 837756402512576650) (lf 1026907585385365534) (lf 1153042465382170712) (lf 837756402512576650)) (node (lf 101716906541208) (lf 7895981169550786134046) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272279) (lf 8486529217773582450784) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529118) (lf 6789068429939049660430) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3522863) (lf 1153006177068728342) (lf 1597587)) (node (lf 6912598055) (lf 1008908580172857402) (lf 6912598055) (lf 6912598055)) (node (lf 125907840344261) (lf 7896044227642150830124) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022413882771505178) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476885643) (lf 3408225) (lf 7969822193439333613606) (lf 11476885643)) (node (lf 103915728511117) (lf 1035953267681312868) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 9298185929530488422446) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 124807724630084) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 98964972404764) (lf 891817192441036862) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 1035926877187244060) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 9371981919621785370682) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566565) (lf 6789095450437302304780) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375596059) (lf 810742494416699399) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 7527082316872943042590) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057693) (lf 1022398488668962828) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304291885280) (lf 1153018271159943182) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 581639) (lf 3391803) (lf 855766398881218582) (lf 581639)) (node (lf 3825541157) (lf 1008918475777507404) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 963864886311043116) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 103365099675684) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81604190059559036492267526) (lf 3359083) (lf 972880885416919088) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 138547391594616) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 9371864822732938641460) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958063) (lf 1044959920871243838) (lf 1958063) (lf 1958063))) (node (node (lf 963857191877664902) (lf 125353251864604) (lf 140751448539216) (lf 963857191877664902)) (node (lf 103916265447589) (lf 112158239719452) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960776175764) (lf 9298167931624653324364) (lf 120960776175764) (lf 120960776175764)) (node (lf 1040503) (lf 7674638245168773726220) (lf 1040503) (lf 1040503))) (node (node (lf 87421510402190) (lf 1144008872278605868) (lf 87421510402190) (lf 87421510402190)) (node (lf 138551150149804) (lf 7896125284738862252062) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332689936415) (lf 140752723214348) (lf 53332689936415) (lf 53332689936415)) (node (lf 3178765) (lf 1153035863346249742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598041) (lf 3293509) (lf 7969822186842263846938) (lf 598041)) (node (lf 3154485291) (lf 113258624122958) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 8264952088618760306734) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1022431475763118118) (lf 909421) (lf 909421))) (node (node (lf 3288473615) (lf 3473785) (lf 1153049059767681072) (lf 3288473615)) (node (lf 105015105904783) (lf 1035914782559158300) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 7600977394952135344186) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906513073) (lf 124808529166416) (lf 15906513073) (lf 15906513073))) (node (node (lf 14563877013) (lf 810734803271188510) (lf 8560262135479863541828) (lf 14563877013)) (node (lf 11437512784544570687526) (lf 123153356161052) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 135804250415255) (lf 9371954909019137376334) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496542763149099064) (lf 1044938477039058956) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2617548835) (lf 1135002772535476270) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 8486466131094915432478) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288977) (lf 140752723230734) (lf 6510288977) (lf 6510288977)) (node (lf 3326229) (lf 1153006176934510612) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 855765299369590804) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1144013270325116980) (lf 125906229436579) (lf 125906229436579)) (node (lf 97322144410151951708749891) (lf 6862972516317008347180) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 64328477483045) (lf 103364160151574) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1812045835) (lf 3178841) (lf 1153018272636338212) (lf 1812045835)) (node (lf 59926403915789) (lf 123154228772960) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 9298086850338686091310) (lf 13893198019) (lf 13893198019)) (node (lf 1071986468854513834) (lf 891813887933464632) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5570224147) (lf 123154228576263) (lf 8117504242315940200504) (lf 5570224147)) (node (lf 11879686313) (lf 1008901980485435420) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292552) (lf 9371909862027747311674) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 1035914784774340638) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 774706005379743774) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 1035951067651424352) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 6789077437138304417806) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 106501) (lf 3309873) (lf 846777895082197014) (lf 106501)) (node (lf 127005338427555) (lf 102263507845178) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 837764096744439852) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 103364428587034) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217805837) (lf 3391845) (lf 891816091453014054) (lf 42334217805837)) (node (lf 130304812884109) (lf 1135032459483644004) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 9371981913024715604014) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 118759873077336) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147957909) (lf 102263507337244) (lf 104466221875262) (lf 12147957909)) (node (lf 29140480991253) (lf 918836583665713180) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 8265069198701746569292) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2072821) (lf 8117261023746805940236) (lf 2072821) (lf 2072821))) (node (node (lf 4228112399) (lf 918828890909671468) (lf 4228112399) (lf 4228112399)) (node (lf 855787295844155546) (lf 9297969747952281223198) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843421) (lf 1022408384273760268) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 828740403070435342) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3522875) (lf 891795195900248086) (lf 1630343)) (node (lf 7046897705) (lf 1035940071326973957) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 1008900882584829996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 1022431475628900388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124972175) (lf 3539307) (lf 140750106263600) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 139647037456504) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 9298086853637220974644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 1022438074846249028) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 8926461980) (lf 140752253845596) (lf 3825410071)) (node (lf 103915996881045) (lf 1008919572671741980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1135019264605880396) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7010591487311040937996) (lf 17114783975) (lf 17114783975))) (node (node (lf 855771350710796430) (lf 837765197128482862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341791) (lf 918821193455861790) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 1022407284896333838) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326221) (lf 140747018584078) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253511) (lf 3227975) (lf 1153022670011826202) (lf 1253511)) (node (lf 3959775243) (lf 1135020364855738446) (lf 3959775243) (lf 3959775243)) (node (lf 13490512069) (lf 7896044228741662457902) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1022418282294476848) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3375485) (lf 936852088934760504) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 783720896249823260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 8486421110491804434490) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248690353) (lf 124809066037336) (lf 17248690353) (lf 17248690353))) (node (node (lf 32437539397651) (lf 918821194328277022) (lf 8117540278809540624454) (lf 32437539397651)) (node (lf 11437512784544167936022) (lf 1135032458745249820) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 135254427492502) (lf 1135020364117508174) (lf 135254427492502) (lf 135254427492502)) (node (lf 2072701) (lf 1153025967607234572) (lf 2072701) (lf 2072701))) (node (node (lf 12013838499) (lf 837768495663366196) (lf 12013838499) (lf 12013838499)) (node (lf 105015911243935) (lf 8412724190796216795166) (lf 105015911243935) (lf 105015911243935)) (node (lf 141302345474257) (lf 1022408384810631188) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277079) (lf 1153018271562596372) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 8117396136133673811988) (lf 155653)) (node (lf 1351717) (lf 1008905281503756340) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 8486529181489698734110) (lf 139650796044462) (lf 139650796044462)) (node (lf 140752589652176) (lf 1022421578950361108) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1384581) (lf 3457357) (lf 103364428546074) (lf 1384581)) (node (lf 11745452195) (lf 1026938371845161046) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 9297996778346138517550) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1022431476434206768) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3506557) (lf 140750106329144) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 1008900880973791260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656582) (lf 8265069188806141919290) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1153052362061512880) (lf 140752723869788) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 102815008776339) (lf 963857190602063902) (lf 972891875030270032) (lf 102815008776339)) (node (lf 466969) (lf 138546787581980) (lf 466969) (lf 466969)) (node (lf 66526426882121) (lf 9298167937122211463254) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675347548) (lf 1153040261258608652) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1138823) (lf 3326247) (lf 990873288190951444) (lf 1138823)) (node (lf 6641602578041397330052) (lf 918836587625283642) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 9297942734051098345516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132933) (lf 1022435872735952918) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3342681) (lf 1153022670682914852) (lf 9597722763)) (node (lf 103915728511147) (lf 1135030260460388448) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 9298122879135705120814) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 124806918553656) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 86870344319004) (lf 1153040264211398712) (lf 12013723795)) (node (lf 3959857203) (lf 1144009971319816220) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 9371954898024021098554) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 666609716973174796) (lf 2023603) (lf 2023603))) (node (node (lf 6241361933) (lf 1134993975837704199) (lf 6241361933) (lf 6241361933)) (node (lf 94905178124557991190806554) (lf 7895990176750040891422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1802394) (lf 9372081019704308629600) (lf 1802394) (lf 1802394)) (node (lf 140754603131070) (lf 1153003977508569102) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 1220741) (lf 3522869) (lf 891816090379272214) (lf 1220741)) (node (lf 1035923583015338118) (lf 1144016568860000314) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 918828890037256236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 1022435873004388378) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774698310208405636) (lf 3424615) (lf 140748629196838) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 126451891093511) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 7600896326860307644468) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 15235252318) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 117653515763717) (lf 972886383780364358) (lf 84023517438318590189256710)) (node (lf 11363716797751741415444) (lf 1035930175722176540) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564237461) (lf 8265105227498765598796) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543))) (node (node (lf 52228882882575) (lf 1008900880973791239) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 8264979101420431556638) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305037) (lf 1022424876948422668) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 8117423154432903200782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139269) (lf 3522881) (lf 140747555454998) (lf 139269)) (node (lf 11879653541) (lf 1144026464464650316) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1035922480349102124) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1022413883576811558) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600770206283894702214) (lf 3473779) (lf 891809489551409200) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 810734797835190300) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784583) (lf 9298167918430513791028) (lf 52232238784583) (lf 52232238784583)) (node (lf 17248936145) (lf 1022435875957178438) (lf 17248936145) (lf 17248936145))) (node (node (lf 466969) (lf 139646432673797) (lf 936853182406590526) (lf 466969)) (node (lf 9002857884217955877012) (lf 1008923970718318620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 963883578008715342) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 828739303558807564) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 237593) (lf 927837189676056622) (lf 237593) (lf 237593)) (node (lf 4228243487) (lf 8412643126002923978782) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1022424877082640398) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 6493947549655459119124) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3211553) (lf 936852086518841364) (lf 286727)) (node (lf 88255274378863047984037892) (lf 1026919677798285319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516153) (lf 1035914783767707678) (lf 516153) (lf 516153)) (node (lf 811075) (lf 1022435872601735188) (lf 811075) (lf 811075))) (node (node (lf 1646737) (lf 3490127) (lf 1153042461221421082) (lf 1646737)) (node (lf 12550758539) (lf 1144031962157006934) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 8265060175009817395246) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 140749300326448) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 3408255) (lf 1153025970560024632) (lf 14027202705)) (node (lf 3288719377) (lf 1135001672419213340) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416623758) (lf 9298086856935755857978) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958547) (lf 6789041407241773760524) (lf 958547) (lf 958547))) (node (node (lf 12550660251) (lf 1008893184392282119) (lf 1153042464845299792) (lf 12550660251)) (node (lf 101716906541208) (lf 6862963501421172195358) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601495359512) (lf 9298194958719975735382) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609204256956) (lf 1153049057351761932) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1335435) (lf 3408175) (lf 846761402407534614) (lf 1335435)) (node (lf 1368103) (lf 963872583899070522) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 9371756731943835041836) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 140752723296278) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403045515) (lf 3277151) (lf 1153018272770555942) (lf 10403045515)) (node (lf 103915728511141) (lf 1144037459715145824) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1008901982096457774) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072813) (lf 104466221916222) (lf 2072813) (lf 2072813))) (node (node (lf 29139004465171) (lf 94567060045852) (lf 140749837156408) (lf 29139004465171)) (node (lf 12550840499) (lf 963869282075574300) (lf 12550840499) (lf 12550840499)) (node (lf 15101206735) (lf 9371972912422530613306) (lf 15101206735) (lf 15101206735)) (node (lf 8389599349) (lf 846759202713157644) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080595991) (lf 783720902088310828) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648923) (lf 9297942726354516951070) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 1144040757646000230) (lf 1810525) (lf 1810525)) (node (lf 141304359002337) (lf 1153011674090078222) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 122887) (lf 3473719) (lf 140750106050582) (lf 122887)) (node (lf 3825541159) (lf 927853682484691020) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 8412643133699505373228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 1022408385884373028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828891648401540) (lf 3211625) (lf 1153022671488221232) (lf 918828891648401540)) (node (lf 34637904994343) (lf 1144040757645852677) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 9297996781644673400884) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 17181728956) (lf 1958119) (lf 1958119))) (node (node (lf 711652314142883974) (lf 123154228576284) (lf 972891881338503248) (lf 711652314142883974)) (node (lf 103915996995749) (lf 963882476215304220) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482261) (lf 8412724216084984234060) (lf 16443482261) (lf 16443482261)) (node (lf 991351) (lf 1153011673955860492) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 1035922481221517356) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150198964) (lf 9297996769550045495326) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701911) (lf 1022438071088152588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 8117459183229922230286) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3195205) (lf 846777895350632474) (lf 335889)) (node (lf 15637815465) (lf 1008919575154917454) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 1144008871808794668) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1022421580158320678) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187857) (lf 3408249) (lf 990888681353740336) (lf 1187857)) (node (lf 131403519221903) (lf 963857187447488540) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 1135006070466347060) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906709713) (lf 140752723689542) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416393367) (lf 774706006252159006) (lf 7969930296323065118788) (lf 12416393367)) (node (lf 3825524759) (lf 1144031961552699420) (lf 3825524759) (lf 3825524759)) (node (lf 103367511432038389123694614) (lf 8486511193479468286030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466033208) (lf 972880883000999948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 794641) (lf 1035923580867362862) (lf 794641) (lf 794641)) (node (lf 4228341791) (lf 9371873817837565493278) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 1022438071222370318) (lf 6510338129) (lf 6510338129)) (node (lf 3227925) (lf 7674539170375017906196) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 1044938477575929876) (lf 548875)) (node (lf 99517145063587) (lf 98964099989511) (lf 99517145063587) (lf 99517145063587)) (node (lf 1597507) (lf 1144001175227400222) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 140752723279892) (lf 1859779) (lf 1859779))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 846773497975144484) (lf 7379454317793767374980)) (node (lf 26941055131661) (lf 1026943869403299936) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 8265069182209072152622) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 124807187726392) (lf 1859787) (lf 1859787))) (node (node (lf 5570207763) (lf 3539327) (lf 891813887597920312) (lf 5570207763)) (node (lf 11879702701) (lf 918829986595848220) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 8486466146488078221370) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 6493920523659648335884) (lf 811091) (lf 811091))) (node (node (lf 1946378261) (lf 1026907583170199559) (lf 140751984640088) (lf 1946378261)) (node (lf 12416516248) (lf 8264916051025648255006) (lf 12416516248) (lf 12416516248)) (node (lf 14564384969) (lf 1026943868396666976) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 666610816484802574) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3178801) (lf 846767999477399574) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1026922978548154426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 8264979109117012951084) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 828747000475746330) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3473761) (lf 8560118003799113007142) (lf 13624369291)) (node (lf 130304812916909) (lf 125353252028516) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468941) (lf 9371972905825460846638) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676941) (lf 108864268427334) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836931263069331460) (lf 98959536390151) (lf 936853188714823742) (lf 10182836931263069331460)) (node (lf 12550824083) (lf 98964099989532) (lf 12550824083) (lf 12550824083)) (node (lf 14027432081) (lf 1135009369001230394) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 846761401736445964) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080563215) (lf 837764092583575557) (lf 2080563215) (lf 2080563215)) (node (lf 105015911211163) (lf 7600869293167915466782) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718491165) (lf 1022399588180606988) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 846777894545326094) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3440955) (lf 8560145016600784257046) (lf 1171591)) (node (lf 7046766629) (lf 1026932871938015237) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 9298122878036193493036) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 124807187562532) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370651179753903570950) (lf 3391851) (lf 990895283926433840) (lf 81605370651179753903570950)) (node (lf 34637770743823) (lf 138546787581959) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 8265069185507607035956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 1022425980218163268) (lf 17114718439) (lf 17114718439))) (node (node (lf 963857191810515078) (lf 126450682527749) (lf 118759873036376) (lf 963857191810515078)) (node (lf 103916265447573) (lf 1135019264605519900) (lf 103916265447573) (lf 103916265447573)) (node (lf 134155184308372) (lf 9371954907919625748556) (lf 134155184308372) (lf 134155184308372)) (node (lf 7986798679) (lf 8117360102938608271372) (lf 7986798679) (lf 7986798679))) (node (node (lf 104464276209814) (lf 1144008872412823596) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564735) (lf 8265060166213724373022) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1022398488803180558) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 1153040261392826382) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3342661) (lf 8117396139432208695322) (lf 598057)) (node (lf 3959791659) (lf 113258758340686) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 9371756733043346669614) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1022438072832983078) (lf 893027) (lf 893027))) (node (node (lf 5435957263) (lf 3539321) (lf 855787295641944120) (lf 5435957263)) (node (lf 105015105872015) (lf 86869471903772) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 7896125300132025040954) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248886993) (lf 1044959922079203408) (lf 17248886993) (lf 17248886993))) (node (node (lf 14564139161) (lf 810734803405406238) (lf 1153042464039993412) (lf 14564139161)) (node (lf 11437512784544570687510) (lf 1135030259721961500) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 135804116066455) (lf 9298185947122674466894) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 140750105968652) (lf 1024123) (lf 1024123))) (node (node (lf 2886000675) (lf 1135002772669693998) (lf 2886000675) (lf 2886000675)) (node (lf 8523341871) (lf 963857189729648670) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 1022399588717477908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162391) (lf 8117306064141126238228) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1153025968144105492) (lf 1138821)) (node (lf 99517413531813) (lf 1144013269854748679) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 7895990184446622285868) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 124807187447830) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885787659) (lf 3211609) (lf 846777896021721124) (lf 2885787659)) (node (lf 11068532859376786292772) (lf 123154362990688) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695947) (lf 9371873826633658515502) (lf 1695947) (lf 1695947)) (node (lf 1941613) (lf 1022425979412856888) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 125353386082309) (lf 936849883871707192) (lf 10134659219)) (node (lf 11879686289) (lf 1026916379263352860) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 8412724206189379584058) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 7231790286609372577804) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069845) (lf 86870345056286) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751532957909034) (lf 9297933719155262193694) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272217) (lf 9298194964217533874272) (lf 15101272217) (lf 15101272217)) (node (lf 141304358953151) (lf 846759202847375374) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 172037) (lf 3375413) (lf 7010591492808599076886) (lf 172037)) (node (lf 783718705347707014) (lf 102263642062906) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 43435608825923) (lf 9297996777246626889772) (lf 43435608825923) (lf 43435608825923)) (node (lf 108203214782563847118798886) (lf 124807187480602) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 140750106181670) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1144039658604183652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 1135002771931463726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 124809066807384) (lf 15906480301) (lf 15906480301))) (node (node (lf 810731505810817156) (lf 102258473926663) (lf 1044939579771912254) (lf 810731505810817156)) (node (lf 31339638464533) (lf 927843783054671900) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 8486430127586663841868) (lf 14832836805) (lf 14832836805)) (node (lf 16980549813) (lf 693631314737446924) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375596047) (lf 927836090164428844) (lf 6375596047) (lf 6375596047)) (node (lf 846779546229620890) (lf 9371756724247253647390) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305037) (lf 1022413881831981068) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 1153022669206519822) (lf 3293443) (lf 3293443)))) (node (node (node (lf 139271) (lf 3350935) (lf 1153030366324899862) (lf 139271)) (node (lf 11342766245) (lf 1035940073541779532) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 9298167914032467279916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 1022435873675477028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96217938911371) (lf 3285391) (lf 8117423173124600873008) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 1144052852743716988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 124807723860036) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 8053293063) (lf 127555966140510) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 1035941170838618140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721043) (lf 1144026463994839116) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783959) (lf 7305739392490930634764) (lf 17114783959) (lf 17114783959))) (node (node (lf 253981) (lf 837765192095219719) (lf 253981) (lf 253981)) (node (lf 8523341883) (lf 9298077834343338311710) (lf 8523341883) (lf 8523341883)) (node (lf 69825364353055) (lf 1022408384407977998) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162383) (lf 1153049057485979662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3260743) (lf 855787293628678170) (lf 1384583)) (node (lf 11745468587) (lf 1144027563976278094) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 8264979110216524578862) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 103365904982064) (lf 909387) (lf 909387))) (node (node (lf 401425) (lf 3391869) (lf 972880885953790008) (lf 401425)) (node (lf 8781505959783715651750) (lf 837764092583575580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 918836586618650682) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362330144976) (lf 1044959922616074328) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 85231410240267290920763402) (lf 918821194462494750) (lf 990900775981645894) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 1144039658134208540) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 1144027563506466894) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347548) (lf 7969876222341210996748) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11476983971) (lf 918833288956182580) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 8486511167091189219358) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345441489) (lf 1022413882368851988) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293463) (lf 846777894947979284) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 828743701605318676) (lf 548869)) (node (lf 55528894308389) (lf 1008905279020367879) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044446) (lf 1026907584512950302) (lf 139650796044446) (lf 139650796044446)) (node (lf 140752589619408) (lf 1022424877485293588) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1646725) (lf 3490125) (lf 140750106083354) (lf 1646725)) (node (lf 12550791339) (lf 1035945571099918422) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 9371783754641110941742) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 1022438073504071728) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3539325) (lf 7969849224932702535736) (lf 14026940559)) (node (lf 1450033) (lf 1026915279751708700) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 8412643141396086767674) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153051262549885104) (lf 127558583386206) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10671579283) (lf 963857190736281630) (lf 8560262142076933308496) (lf 10671579283)) (node (lf 991289) (lf 139646433427484) (lf 991289) (lf 991289)) (node (lf 66526426882073) (lf 9371954913417183887446) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719037) (lf 990868890144440332) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204359) (lf 3375405) (lf 1153042460818767892) (lf 1204359)) (node (lf 8412490009117514285188) (lf 927843783054671877) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9371729710346070769708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 1022438071759241238) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403029131) (lf 3342685) (lf 855787294299766820) (lf 10403029131)) (node (lf 97318390292621) (lf 1144037459110920197) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9371909855430677545006) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1044959920468590648) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 86863432089607) (lf 990893079400251448) (lf 12013756563)) (node (lf 3557187603) (lf 837768490630152220) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573325) (lf 8486529196882861523002) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 8559955859918876213260) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 1134993976576671774) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559987) (lf 8264925058224903012382) (lf 105016045559987) (lf 105016045559987)) (node (lf 14765605018) (lf 1144039658134372452) (lf 14765605018) (lf 14765605018)) (node (lf 140754603065534) (lf 6789095451536813932558) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 1351813) (lf 3359031) (lf 936852086653059094) (lf 1351813)) (node (lf 1384489) (lf 1144016568389681159) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9298077842039919706156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 1022438072027676698) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3457383) (lf 846777896827027504) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 1135033558256893957) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 7896044232040197341236) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 127555966140515) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421443301523) (lf 117653515763719) (lf 990900782289879110) (lf 87421443301523)) (node (lf 103916265447603) (lf 102262634922012) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443449493) (lf 8486466156383682871372) (lf 16443449493) (lf 16443449493)) (node (lf 8523817079) (lf 7969732107153134878732) (lf 8523817079) (lf 8523817079))) (node (node (lf 52231030431767) (lf 1008900883591462956) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100905971885) (lf 8412553054010376405022) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386013) (lf 1022425976460066828) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 855762000834707470) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335877) (lf 3547567) (lf 6494001596149522546714) (lf 335877)) (node (lf 12416524453) (lf 1144026464598868044) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9298194935630231552044) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 1022418281623388198) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842263877932630150) (lf 3539315) (lf 1153030368069730352) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 837756396002066460) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 9371954894725486215220) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936113) (lf 1022438074980466758) (lf 17248936113) (lf 17248936113))) (node (node (lf 729113) (lf 139646903238684) (lf 972881979425620030) (lf 729113)) (node (lf 9002857885867424645268) (lf 1035945568885194780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 9298122896727891165262) (lf 52232641470487) (lf 52232641470487)) (node (lf 66527500640313) (lf 1153022669072302092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 237585) (lf 1026916381478387758) (lf 237585) (lf 237585)) (node (lf 8523341871) (lf 8486430102297896402974) (lf 8523341871) (lf 8523341871)) (node (lf 6510338141) (lf 1022425976594284558) (lf 6510338141) (lf 6510338141)) (node (lf 3326223) (lf 6789095454835348815892) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3244321) (lf 972880883537870868) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1035926877187244037) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516145) (lf 9298194927933650157598) (lf 516145) (lf 516145)) (node (lf 811043) (lf 1022438071625023508) (lf 811043) (lf 811043))) (node (node (lf 1384601) (lf 3178833) (lf 140747823890458) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1026943867054456837) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 918829989548884014) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 140752723509296) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 3441023) (lf 1153029269094957112) (lf 1204243)) (node (lf 3288703017) (lf 1144008871808172060) (lf 3288703017) (lf 3288703017)) (node (lf 1071970524325265550) (lf 9371873833230728282170) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515))) (node (node (lf 12550627475) (lf 1008893187010068510) (lf 140751447769168) (lf 12550627475)) (node (lf 12416614568) (lf 7527046288075924013086) (lf 12416614568) (lf 12416614568)) (node (lf 103972048137830297584074776) (lf 1135024762164019286) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139544861982818492) (lf 5534689832924518449166) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1597579) (lf 3440943) (lf 7010456384819777716246) (lf 1597579)) (node (lf 3154452519) (lf 1008908577555300357) (lf 3154452519) (lf 3154452519)) (node (lf 15369543875) (lf 7527109346167288709164) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 1022407285701640218) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476787339) (lf 3318163) (lf 846777896155938854) (lf 11476787339)) (node (lf 97318390243469) (lf 1035953265466703877) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625501773) (lf 9298167915131978907694) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941709) (lf 124807321976894) (lf 1941709) (lf 1941709))) (node (node (lf 83417800140907063963435012) (lf 95666437472284) (lf 1153049060304551992) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1008905279020367900) (lf 12148170915) (lf 12148170915)) (node (lf 14027448465) (lf 1035930176930496570) (lf 14027448465) (lf 14027448465)) (node (lf 8121131109) (lf 8117243009348296425484) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080595983) (lf 810742494416699397) (lf 2080595983) (lf 2080595983)) (node (lf 103916399583387) (lf 9371729702649489375262) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 1144052852273938552) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249067233) (lf 1153012773601722382) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 188423) (lf 3522871) (lf 7305766419586253045782) (lf 188423)) (node (lf 7046766631) (lf 963882479369502796) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 9298086849239174463532) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 1022413883442593828) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171471) (lf 3260777) (lf 855787295105073200) (lf 1171471)) (node (lf 26941189316623) (lf 1144040758115811430) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 9371783757939645825076) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089199) (lf 1022424880303865918) (lf 2089199) (lf 2089199))) (node (node (lf 7895918115861830975622) (lf 123151744991239) (lf 990906279848018000) (lf 7895918115861830975622)) (node (lf 103915996995733) (lf 1008918473160097820) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443285653) (lf 8486511192379956658252) (lf 16443285653) (lf 16443285653)) (node (lf 8523800679) (lf 6789194529629104635916) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014031999119) (lf 94566926450732) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 9371783745845017919518) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690001951) (lf 124803965763596) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 1153030365788028942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3227973) (lf 7010591495007622332442) (lf 598033)) (node (lf 15637881001) (lf 1008919575289135182) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 9372080991117006307372) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 1022424878693253158) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973581) (lf 3424633) (lf 1153042462697816112) (lf 1140973581)) (node (lf 105015105904807) (lf 1008893184392282140) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465414) (lf 1144013269855305780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919761) (lf 1022435876628267088) (lf 17248919761) (lf 17248919761))) (node (node (lf 14563877015) (lf 774706006386376734) (lf 8560226106682844512324) (lf 14563877015)) (node (lf 4228276263) (lf 1026943867054456860) (lf 4228276263) (lf 4228276263)) (node (lf 135804250415303) (lf 1008919574282502222) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 990895281510514700) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756948515482959888) (lf 95666438078510) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8523341883) (lf 8265105202209998159902) (lf 8523341883) (lf 8523341883)) (node (lf 6510321753) (lf 124804099981326) (lf 6510321753) (lf 6510321753)) (node (lf 3277077) (lf 8117261028144852451348) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 140750106034196) (lf 286739)) (node (lf 99517413499043) (lf 1135006071070359604) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 9372080983420424912926) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1022401787874983958) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3424599) (lf 7010555471708161441828) (lf 1138699)) (node (lf 24741897609229) (lf 1035951066443415557) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 8486430111093989425198) (lf 1679563) (lf 1679563)) (node (lf 1859755) (lf 1022421581366280248) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 95666437472263) (lf 1153030368606601272) (lf 1812127763)) (node (lf 11879702697) (lf 927837185984806940) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412361) (lf 963872582892437562) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 6789068428839538032652) (lf 811059) (lf 811059))) (node (node (lf 1946378253) (lf 1026907585519583262) (lf 140752253075548) (lf 1946378253)) (node (lf 101716906541208) (lf 8412490003615593103390) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509769) (lf 9298185957018279116896) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544902398014) (lf 1153002877996924942) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 846773497035620374) (lf 7158066364012550996100)) (node (lf 96218610196643) (lf 1035930177802911802) (lf 96218610196643) (lf 96218610196643)) (node (lf 15369609413) (lf 8412553061706957799468) (lf 15369609413) (lf 15369609413)) (node (lf 61029942616103) (lf 1022418280818081818) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 1153022670817132582) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 125352379449351) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1035923579860729902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 114361826566224) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876947) (lf 98965106622492) (lf 972881985733853246) (lf 10268876947)) (node (lf 837768498751226002) (lf 1135006070465789980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101206729) (lf 1144016568390189114) (lf 15101206729) (lf 15101206729)) (node (lf 7852564533) (lf 7010456379322219577356) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228112407) (lf 837764097616855084) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221098) (lf 8264952079822667284510) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1567305453124812828) (lf 1022401787203895308) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3195139) (lf 7010591488410552565774) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3473723) (lf 1153025968278323222) (lf 1237127)) (node (lf 3825606697) (lf 1026932874152804428) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 8412724198492798189612) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 1022424878559035428) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590043142) (lf 3457387) (lf 103365904941104) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 138547525812344) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 8486430114392524308532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 1022431477776384068) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910037) (lf 126452763508764) (lf 140751985410136) (lf 1677910037)) (node (lf 101716973625493) (lf 1144026463994478620) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915709076) (lf 1035940072535146572) (lf 134154915709076) (lf 134154915709076)) (node (lf 974951) (lf 1153018271025725452) (lf 974951) (lf 974951))) (node (node (lf 104464276209806) (lf 810743599364210734) (lf 104464276209806) (lf 104464276209806)) (node (lf 516155) (lf 8412634118803669221406) (lf 516155) (lf 516155)) (node (lf 69825364418639) (lf 1022399588314824718) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 990869989656068110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 828747000140202010) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1135020364117164037) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 7527109347266800336942) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 1044959919260631078) (lf 1007725) (lf 1007725))) (node (node (lf 139277) (lf 3187075) (lf 882808893406216248) (lf 139277)) (node (lf 131404458746023) (lf 1134993975837704220) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 8265060181606887161914) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248886961) (lf 140752723771472) (lf 17248886961) (lf 17248886961))) (node (node (lf 1269787) (lf 837756401035460638) (lf 8117504250012521594950) (lf 1269787)) (node (lf 11437512781245633052694) (lf 1144037459110920220) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 135254427492550) (lf 1035941172046774350) (lf 135254427492550) (lf 135254427492550)) (node (lf 1040507) (lf 8117423153333391573004) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 1144009971790233646) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9298122870339612098590) (lf 8523341855) (lf 8523341855)) (node (lf 123709890961617) (lf 1022401787740766228) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 6789194534027151147028) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1153029266679037972) (lf 1204357)) (node (lf 125905692598437) (lf 918836583665713157) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 8264925065921484406828) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 1022424877619511318) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033271307) (lf 3227993) (lf 7674674287159932289060) (lf 5033271307)) (node (lf 11068532859376786292748) (lf 1135030259721961477) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893197963) (lf 8265105211006091182126) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 1022431476971077688) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 126452897726469) (lf 1153035866164822072) (lf 10403094675)) (node (lf 797232803100295312) (lf 1035923578652311580) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396576851988690042896) (lf 8486511182484352008250) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069837) (lf 86870479274014) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751532957909018) (lf 9371720695450234617886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008925627905540248) (lf 9371981940512506298464) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358887615) (lf 7010438366023221690382) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 303109) (lf 3391797) (lf 828744801116946454) (lf 303109)) (node (lf 8486285992611741450374) (lf 1135009369605242938) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 9371783753541599313964) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563297027211302) (lf 1022424877887946778) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 891803991993270310) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 1144039658738401380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301387) (lf 1144009971320422446) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 120958896332892) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 102263641554972) (lf 140750240579646) (lf 1237015)) (node (lf 11363716797751741530148) (lf 963872580610506780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482329) (lf 927853681478058060) (lf 16443482329) (lf 16443482329)) (node (lf 2007269) (lf 1153006176397639692) (lf 2007269) (lf 2007269))) (node (node (lf 6375858207) (lf 963864887183458348) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 7527109338470707314718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980386013) (lf 1022418279878557708) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 855787292823371790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3375425) (lf 936831192174034966) (lf 204807)) (node (lf 11879653543) (lf 112159112495180) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 9371954890327439704108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1022438072698765348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113810124955787) (lf 3482023) (lf 855780692532379696) (lf 113810124955787)) (node (lf 97318524510375) (lf 1144052852877934716) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 8412724202890844700724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040714415) (lf 1044959921273897028) (lf 16040714415) (lf 16040714415))) (node (node (lf 204821) (lf 9060679708) (lf 17181409374) (lf 204821)) (node (lf 9002857885867424759972) (lf 113257751363612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 9372081008709192351820) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 7674674273965792755724) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509813789) (lf 837765197262700590) (lf 6509813789) (lf 6509813789)) (node (lf 516143) (lf 9371864810638310735902) (lf 516143) (lf 516143)) (node (lf 12913153249393488019486) (lf 1022418280012775438) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211535) (lf 6789077440436839301140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646727) (lf 3293511) (lf 936852086921494554) (lf 1646727)) (node (lf 11611234467) (lf 1144027564110495822) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 8412553062806469427246) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 124807187660848) (lf 909355) (lf 909355))) (node (node (lf 663569) (lf 3416479) (lf 990895284463304760) (lf 663569)) (node (lf 8781442908838841073806) (lf 918828887084204060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 9298077849736501100602) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144944) (lf 140752723837016) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10404098780955983101962) (lf 927828389891653637) (lf 1153042464174211142) (lf 10404098780955983101962)) (node (lf 466997) (lf 126451891093532) (lf 466997) (lf 466997)) (node (lf 135254360244374) (lf 9372081009808703979598) (lf 135254360244374) (lf 135254360244374)) (node (lf 1711436586065756268) (lf 1153029266142167052) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013854883) (lf 927840488210939956) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866527) (lf 1008893186003435550) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214430691536) (lf 1022418280415428628) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3326231) (lf 7010591491709087449108) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 1153022669609173012) (lf 90119)) (node (lf 55528894341157) (lf 1008905281637974068) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650795946142) (lf 9298185920734395400222) (lf 139650795946142) (lf 139650795946142)) (node (lf 827491) (lf 1022425976996937748) (lf 827491) (lf 827491))) (node (node (lf 1253521) (lf 3359055) (lf 855768597904474138) (lf 1253521)) (node (lf 11745452171) (lf 117656670634070) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 7600977388355065577518) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 124806381682736) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3359103) (lf 8117423177522647384120) (lf 11879456909)) (node (lf 3288719405) (lf 1035922479140667420) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 8486430117691059191866) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 17181728862) (lf 974965) (lf 974965))) (node (node (lf 102815008776331) (lf 1008893184392282117) (lf 1153040265822011472) (lf 102815008776331)) (node (lf 8120639513) (lf 1144052852273938460) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769417) (lf 1026938370838528086) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224522429) (lf 1153042460281896972) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335431) (lf 3391789) (lf 140747421237268) (lf 1335431)) (node (lf 8412526037914533249156) (lf 927843786745823290) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 7600869300864496861228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 124804636852246) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476770955) (lf 3162463) (lf 103365099634724) (lf 11476770955)) (node (lf 95119232770189) (lf 1144037459580928096) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 8412724199592309817390) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 140749837197368) (lf 7315497005) (lf 7315497005))) (node (node (lf 801725406134829203) (lf 86870478536732) (lf 8560280143281303289912) (lf 801725406134829203)) (node (lf 483379) (lf 918833285130780700) (lf 483379) (lf 483379)) (node (lf 14027448525) (lf 1026922977675739194) (lf 14027448525) (lf 14027448525)) (node (lf 135256306630834) (lf 1153002877862707212) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10478164980977407000588) (lf 1144001175697211422) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559979) (lf 8486285987109820284958) (lf 105016045559979) (lf 105016045559979)) (node (lf 14765605018) (lf 9372081021903331885156) (lf 14765605018) (lf 14765605018)) (node (lf 140204243271870) (lf 7010456380421731205134) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1613957) (lf 3408183) (lf 972880883672088598) (lf 1613957)) (node (lf 2751782949) (lf 1144016568994218042) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 7896134299634698403884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3539303) (lf 8117396151526836600880) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1135033558861054054) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8264979113515059462196) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 127558584074344) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171548823) (lf 117656804573212) (lf 108864268386374) (lf 118208171548823)) (node (lf 101716973740197) (lf 1135009369000722460) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482309) (lf 963882478497087564) (lf 16443482309) (lf 16443482309)) (node (lf 8121147495) (lf 8117306059743079727116) (lf 8121147495) (lf 8121147495))) (node (node (lf 87421577519247) (lf 1026915281966759980) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916332548268) (lf 8486340030305348829214) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353229) (lf 1022431474018287628) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 1153025967741452302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598021) (lf 3391811) (lf 846773497304055834) (lf 598021)) (node (lf 15637749925) (lf 963883575726948357) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 9371981911925203976236) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 103365233893414) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574581174406) (lf 3252619) (lf 1153035865627951152) (lf 7600842271574581174406)) (node (lf 131403519221927) (lf 918821190502694940) (lf 131403519221927) (lf 131403519221927)) (node (lf 61029271347279) (lf 9371972909123995729972) (lf 61029271347279) (lf 61029271347279)) (node (lf 16040730801) (lf 124807858077766) (lf 16040730801) (lf 16040730801))) (node (node (lf 5973155865) (lf 139646432673799) (lf 990896377935134782) (lf 5973155865)) (node (lf 4228325415) (lf 117655797940252) (lf 4228325415) (lf 4228325415)) (node (lf 52232641372183) (lf 9371909873022863589454) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 855787292689154060) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 794653) (lf 1035923578652311557) (lf 794653) (lf 794653)) (node (lf 8523341855) (lf 927828392710619166) (lf 8523341855) (lf 8523341855)) (node (lf 53332690018385) (lf 1022431474152505358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178773) (lf 846761402273316884) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 990895282047385620) (lf 155659)) (node (lf 88255274414894044227608580) (lf 1035926879268028468) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 466993) (lf 9371981904228622581790) (lf 466993) (lf 466993)) (node (lf 1876195) (lf 124804502634516) (lf 1876195) (lf 1876195))) (node (node (lf 1646745) (lf 3244369) (lf 6789149506826970382372) (lf 1646745)) (node (lf 1417261) (lf 1026943869269082208) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9298077843139431333934) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 140749300523056) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3473791) (lf 7969885253729721565240) (lf 1543675923)) (node (lf 3288702993) (lf 810743593928343580) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 8265105217603160948794) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 12550627467) (lf 1026907583170199557) (lf 990910671586295896) (lf 12550627467)) (node (lf 12416614552) (lf 7600833264370896437278) (lf 12416614552) (lf 12416614552)) (node (lf 12691900407449987383320) (lf 1144031961552978006) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089087) (lf 5682263785514463297550) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3457327) (lf 693636812295585814) (lf 1335443)) (node (lf 56628003266595) (lf 1008908577555300359) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758963909) (lf 7600896322462261133356) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 1022408385213284378) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624270987) (lf 3375457) (lf 7231952430489609371686) (lf 13624270987)) (node (lf 130304007577765) (lf 1035953267547095140) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 9371954891426951331886) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941677) (lf 107764756799556) (lf 1941677) (lf 1941677))) (node (node (lf 10182728842672787832836) (lf 98959536390149) (lf 882809993186279486) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 1026919677798285340) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 9298194943326812946490) (lf 15101206733) (lf 15101206733)) (node (lf 8121131061) (lf 6493947545257412608012) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228112411) (lf 810742499852582956) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 6862999530218191224862) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555702301) (lf 1022395190134030348) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050849) (lf 7674638246268285353998) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 319495) (lf 3359035) (lf 8117423158830949711894) (lf 319495)) (node (lf 3288670245) (lf 1008918475643289676) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 8265105209906579554348) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 1022418281489170468) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863667727) (lf 3309929) (lf 936852088397889584) (lf 43433863667727)) (node (lf 34637904994319) (lf 1144040758250029158) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 104460249186366) (lf 1958095) (lf 1958095))) (node (node (lf 963853893275631750) (lf 123154362794012) (lf 114361826525264) (lf 963853893275631750)) (node (lf 99517816152213) (lf 1026932871938015260) (lf 99517816152213) (lf 99517816152213)) (node (lf 134155184308420) (lf 1008918474770874444) (lf 134155184308420) (lf 134155184308420)) (node (lf 8523800663) (lf 846773496364531724) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771350710796430) (lf 1135001673023848492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135011022429913260) (lf 7600977379558972555294) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701903) (lf 1044959917515800588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 8117504219226196017166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335897) (lf 3260741) (lf 7674674281662374150170) (lf 335897)) (node (lf 1400875) (lf 1035941170838618117) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 6862999539014284247086) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 1022425978204897318) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 139279) (lf 3449251) (lf 140749300285488) (lf 139279)) (node (lf 96218744414351) (lf 1026907583170199580) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364581849158054887438) (lf 9372080995515052818484) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248919729) (lf 1022438075651555408) (lf 17248919729) (lf 17248919729))) (node (node (lf 12416393365) (lf 783713205641134110) (lf 1153035866970128452) (lf 12416393365)) (node (lf 4228177943) (lf 1035951066443415580) (lf 4228177943) (lf 4228177943)) (node (lf 119311441649815) (lf 9298167932724164952142) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543862660726840) (lf 103363489021964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1335331) (lf 95666572296238) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 8412679154799943008286) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321745) (lf 1044959917650018318) (lf 6510321745) (lf 6510321745)) (node (lf 3293461) (lf 693635712783958036) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8117423157731438084116) (lf 548883)) (node (lf 125905692565667) (lf 1144013269854748677) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 6641611587432091074604) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1022418280549646358) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3473751) (lf 8117360116132747804708) (lf 1006739467)) (node (lf 26941055082509) (lf 1035951068523839584) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 927837188803641390) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 1022424879901212728) (lf 1663147) (lf 1663147))) (node (node (lf 3422740499) (lf 102263507337223) (lf 7969930289725995352120) (lf 3422740499)) (node (lf 11879702673) (lf 963865983540641820) (lf 11879702673) (lf 11879702673)) (node (lf 53331750395921) (lf 9298122885732774887482) (lf 53331750395921) (lf 53331750395921)) (node (lf 679987) (lf 846758103201513484) (lf 679987) (lf 679987))) (node (node (lf 6241361947) (lf 1035914782559158277) (lf 140753058463838) (lf 6241361947)) (node (lf 1531963) (lf 8486276979910565527582) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 9371972933313251541088) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544365527102) (lf 5682272792713718054926) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3260721) (lf 1153018271696814102) (lf 1089541)) (node (lf 127005338443943) (lf 1035930177937129530) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 8486340038001930223660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 828747002086359066) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3514795) (lf 855787294433984550) (lf 1155085)) (node (lf 103915460010125) (lf 1135032459349426276) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 9298194936729743179822) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 124808529936464) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147925139) (lf 102258473926661) (lf 990896384243367998) (lf 12147925139)) (node (lf 1482805) (lf 1144013269854748700) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 9372080998813587701818) (lf 15101206673) (lf 15101206673)) (node (lf 16980549861) (lf 7674539165976971395084) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596055) (lf 837764092583575559) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221082) (lf 810734802398773278) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492374438441746460) (lf 1022407284762116108) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3227907) (lf 8117396132835138928654) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3506491) (lf 8117459187627968741398) (lf 1368199)) (node (lf 7046832169) (lf 1026932874287022156) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 8486511174787770613804) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 1022425978070679588) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96217938927759) (lf 3506539) (lf 1044938479454978096) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 139646903238776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 927840487338524724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 1022435875822960708) (lf 16040911023) (lf 16040911023))) (node (node (lf 204823) (lf 126452897726492) (lf 120958896291932) (lf 204823)) (node (lf 134702591025317) (lf 963883575726948380) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184144532) (lf 9298194953222417596492) (lf 134155184144532) (lf 134155184144532)) (node (lf 974935) (lf 846777894411108364) (lf 974935) (lf 974935))) (node (node (lf 104464276177038) (lf 837765192095219717) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228341807) (lf 8486421095098641645598) (lf 4228341807) (lf 4228341807)) (node (lf 52232641437727) (lf 1022401787338113038) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 1153042460416114702) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187975) (lf 3211591) (lf 8560117997202043240474) (lf 1187975)) (node (lf 3959775267) (lf 1135020364721520718) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 7600896323561772761134) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 140752723427366) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3219847) (lf 891816092660973624) (lf 3288473613)) (node (lf 131404458745999) (lf 1144001175226662940) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 8412634134196832010298) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638077617) (lf 1022438076188426328) (lf 15638077617) (lf 15638077617))) (node (node (lf 32437673631771) (lf 837756401169678366) (lf 1153035867104346182) (lf 32437673631771)) (node (lf 11437512784544570589206) (lf 125352379449372) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 118761685827734) (lf 9298194954321929224270) (lf 118761685827734) (lf 118761685827734)) (node (lf 1007675) (lf 855760901323079692) (lf 1007675) (lf 1007675))) (node (node (lf 11476967587) (lf 1144009971924451374) (lf 11476967587) (lf 11476967587)) (node (lf 69823216607263) (lf 9371909846634584522782) (lf 69823216607263) (lf 69823216607263)) (node (lf 141302345474265) (lf 1022407285298987028) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227927) (lf 846773496901402644) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 8117459186528457113620) (lf 1335429)) (node (lf 125906229469349) (lf 918836587491065914) (lf 125906229469349) (lf 125906229469349)) (node (lf 1017924579749298371) (lf 8412499018511429255212) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3277145) (lf 7969822192339821985828) (lf 1812062219)) (node (lf 11068532857727317475340) (lf 1135030260326170720) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663171) (lf 8486466139891008454702) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 1022435875017654328) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 8926461959) (lf 972878680890736696) (lf 12013707411)) (node (lf 1466419) (lf 95665565057052) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 1008908579166224442) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 7674512144379207122956) (lf 2007219) (lf 2007219))) (node (node (lf 1946329101) (lf 1134993975837704197) (lf 1946329101) (lf 1946329101)) (node (lf 11585104751532957843482) (lf 6862972508620426952734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832722075) (lf 1135030259722158176) (lf 14832722075) (lf 14832722075)) (node (lf 140204310388927) (lf 8117243010447808053262) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 565253) (lf 3424565) (lf 1153022669743390742) (lf 565253)) (node (lf 1035920284480454790) (lf 1135009369739460666) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630151028807) (lf 8265060173910305767468) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 1022425977399590938) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136398098436) (lf 3359079) (lf 1153030367398641702) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 126451891093509) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9372080992216517935150) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 124809335242844) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080563219) (lf 112159112134684) (lf 107764756758596) (lf 2080563219)) (node (lf 11363716797751741530132) (lf 1008908577555300380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832836757) (lf 9298086866831360507980) (lf 14832836757) (lf 14832836757)) (node (lf 16443547829) (lf 6789140486433576091660) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915351) (lf 1008900880973791237) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665325) (lf 7600896314765679738910) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810637) (lf 103363489062924) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 103363623239694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 3408193) (lf 972859989193064470) (lf 335879)) (node (lf 12416524455) (lf 112158239719431) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 9298185928430976794668) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 1044959919126413348) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113811198828687) (lf 3359091) (lf 1153025970023153712) (lf 113811198828687)) (node (lf 105015240155307) (lf 774706000279355420) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695823) (lf 8486511179185817124916) (lf 1695823) (lf 1695823)) (node (lf 17248936169) (lf 140752723673156) (lf 17248936169) (lf 17248936169))) (node (node (lf 3825410069) (lf 138547391594524) (lf 140753059151976) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 1135020364117164060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 8265105228598277226574) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654554501334) (lf 7969822179145682452492) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 6509813785) (lf 918829990421299246) (lf 6509813785) (lf 6509813785)) (node (lf 516127) (lf 7896134291938117009438) (lf 516127) (lf 516127)) (node (lf 12913288357932668928030) (lf 103363623280654) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244303) (lf 846759203250028564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187973) (lf 3342663) (lf 972880883940524058) (lf 1187973)) (node (lf 12550774955) (lf 1008923973335646294) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 8486340039101441851438) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1022424879364341808) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3441021) (lf 103366441812024) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 927836086473162780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 9371864826031473524794) (lf 113813078204559) (lf 113813078204559)) (node (lf 1071986469257216176) (lf 124809334472796) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10404224882845128286226) (lf 927828393583034398) (lf 140750776680518) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 1135033558256893980) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 8486511197877514797142) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756252) (lf 8117459182130410602508) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12013887651) (lf 963869285229969460) (lf 12013887651) (lf 12013887651)) (node (lf 140200551768223) (lf 9298167906335885885470) (lf 140200551768223) (lf 140200551768223)) (node (lf 123709823844560) (lf 103364025933844) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162395) (lf 7674674278363839266836) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p41227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1040238f250c363c6a847c045008e423c859861b215d4ce6365864ea25b44b4851861b22194cde8f4885ca66b010c02385550aae15fc2d585f2a66709c416b533191ba22f2997c6bf0c711f2647387c900e9204644981ed10b62042996c521260f4c1c03a48bb917623bc47f532b82d6024a994c2e304794c9e2b781d6a64b22643f9c8f50fe5225e0f688970fed4c8e44d87e991ee1fa2990c07501764c7e98887c6a63b043c0a147d382da052a0c0c1810fa54c6e29b8092a6330dcc486884991de2122470c8ef11c21c6241ec8fd10794c5e3ef889d91ce227298ac8090fb723d43ed5313913a225e473880c8ad31d4c2b488970c714c4647b87d2a61f01343fa8142a61b2a3c5498092a617163c3e5c0750f96227a983d3070f914c2644e930791ce223a982c0530605205e4738816957b2aec55e8092a607041404951a7a34e1042980c17301254bfe18986d105fd4bf61278208a5f7106c2a752f98d4a1e0297bc3330662124a97ac77707da22d2926c5c1249922564778894a5e71a248ce52f18216024a42cc86510b1212e42588c591ba2312929c77707da494a1f5c777064e0fac1cd4907920e213c3c9c7750f261c441cd52ef8d121682976d1e911f14bae0ba85a8a5d31ddc1ea9252a5cf499c34c52558c124952972c74d0d7e1e42971c10301c54b8634985a6a5bf110431c52dd8b5e1a9c05c91e2a5b709a41ca52d98a4e141a96bc49109a54b5624280928fff23d43ff52d38f9601d2968c48b01254b3e2c88578a59b0fec3d252cb8c8e19ba3e1c7c310494b2635686fa91ab235434152c78d9a1e82962c6af09364a22961c6d105f54b060a09062a57f1d6c3d052bd8ee61d3c3ca52bb8d2e16a295cc3bd256f0cc41999271a4e216a295ac6970b414ace35c91a291f712542d047bd8f7a23ea958c2850d314abe14283fb0db61e9c39183bca55b1244955c0df0a114aa621a84d2a54f1c8c3d352a5894216a23cbc7750f2d4a8e145818f07754a863628796a53f12548ce529d8d9a1e928f2c8fb11fa217a443d1e5110d4a6e367922c916b1d443ca47bf8f7e22d294cc12102a54a5e0c585a2a52b167c3c652938e72154a93ec6a524fa1e42948c3fd0f4d2ede0ed8bb6a51f1a3c92b528d846a0c0a945c6c70eea1d441f98792a5131b3c34c449d893a126401a477b8eea1dec943c831250b1dd43a686bf0f2518f6304863ca507184436a84570eba194a940c5910bfd49fe248925ca4fb20c43c0527b84c2096c31552798c22185411e48d18f86234434148d38d060b5c46988fd105549de3c192758d0623e448488d0a4e31284938527381660634938c49f0069124e24b8493006949be1e186b9057949b60c5926b8b72168a934c8c31219499e30986150069499624a85a8a4c7125492b52618e9e17543c8488391ba220a92fc183030e00d292ec6bb2459496e3ba8792a037183c39b86b10c553de680d819f1ef1496630786b52459495e0c585a89063492c48347c18f8220c2416c63b105a230e47788c2871f0e3c3415255888218f244bc8c511ba225a929c3270735494613a832707451e463ba8790a49f1714926c7390f11492e48488f8905f237441747cb91b61f2a320c41b08b50b9e02b864105ce08f21b2c04504b607d4113435b86b61c7c1b2524980ae0974171823a8187010415880c2a48f1fa40c0c8f7101505fe0c0800f02fd491608f8726a4870cac1da52418da2032c06186ad01520a1c34c523f8e4615d291ec04302de024a91dc64708fe486a324c6110c921a6291cc1f5044948de3a0835ea46b183c3098436a467097412d82bca46307ec146522f88f211ec269522d84fe1a62915c173091648a290cc27b2431486e02b921aa453015c12f8092a44f047409d522588021b6c2025223823a05bc09d5221a416031490fc27b0d76487624a8698a43708fc019845ca4331b5c17e52178082484290ac6110eb21c9a909c2b72415484608e83550275483e90580c50d760af2906c3a90321482e02080c2902b23dc40a520984b6015c0fa823ea40f0b8c902c05704ba090243ac8f510e9480e35887370f1548062448092a3ff47ec3c191fd91f21f0c42788df073619fc38c51fb8ce619dc38c839b23f323844778852a3ef16e48e951f5a38e1a0425d48d7910a1a0c3df88d6a3e717042d151f18dba14328f7c185031200d28f6d1b70b5247ae24f845aa3d3242442751e78eea0c9c3a883a3239a1e4a8f2c909115d478e28991e1891e12e28efc49b2339471e35391c6a383181c39a86a1238147761958362a3b7074c17481d08c53183c31451d98d161e328ebc5ab0b45218e3e08862a3ab469445751d3893616828e8c221239f183c21a8630a3931ccc352877c90a31dd48e487c311f246f442887bd12161e543cb87070ce21df28dec39d0e1a46f28e6c90b239723f442851c98eea213c483839d0e221e528e3c0b9053d4716191839aa38717043c651c1840e18828dfc5130be546f61cf86770ef946ee3ed88f5111946e60c591b7893616a28dac7750d8e09c43c991b38d06242c1c7c8fd11a50e361c7808d071946c639586a30ef946be2c08749235b1cbc8d5c3890ed546a618386c707ca10443c991a790ba46964848906a3471ce43c651a18f7e24428cfc41d08c146762e085a0a3371724247844109d9466613a82731841) (q (ReplayFast.packedGroup 6 0x18a29d5c5bd0f114aa635992a8a5c702ac97153a98156038a9d3c12103214e962488502a74712542df85a0a7431b6c95f539f8db61e929cec5ad27371a8c3c153998d661cf49c9c4350c5123be28988eea7234bb41cf5373820a039a997c6d9257d4ca635b85c70f114c763df85f2a5fb1a3c3d052f98b72168293bc77304ea49da96fc03102954a36090814aa4fb1a8c2d6877aa4a31a743c152418b021d9a910c10301cd484613888ac8a0b1a3c282510fa2561d948c950b1a16218dc887520f883611728ffc6d90f4147ee0289392a3db1dcc93e51e78ee647fa8e2c053272146f630793728ad318242b451a9808249028d0c0412441466e020920e8ceb19d48fd4f398ee646f2484c77523510b6e30482da91fb1d4c96f48f780b247b247ac3ed23cd23be360919a91db18248d048e783423ce2472c7772389238e026931c91bf182499748dd80ae4ca246dc03d25f923663b992f891ab0a0c94648cf87d2494245ac775116923360b79210917f0294906439f8eee0e7a30ec6070c3904b601d812c8c73182431c420b807a082a106c03d0419082601e8208884b00fc2124423807e108a213c03f084d02ee01c80ba817b00e405e40bf807202fa0a1c04d028504c601d813081a3012c06840d38096034a06ac04b01a908ce0278232826700ec099420f807a083a097c03b025d11160288444888f0144223444380a2110a225c0510895112602884488f2b1dd43ca463b8c1218ea20cc8fd0831209e47e8826917323f445c47cd92121f3245bc909117d211648488448033236c00c486f91b621ba3ebc8db0fad224646d88cc906f236c41b47e191b61f8243dc8db112121e646d887a8f6f239c3db486d91ce21b240fc8e7103d1fde47387f68fd7239c3f5486591ce21e2426c8651099210e4328842910b22dc4424807916e201a456c8dd11a9229647788ec907f23bc41f485b90b62292439c85b10e5228e42d88a29127216c449487f90b621fa453c8ad119d20e64568838904322b44104819915a20623dac8f70f6921ae47b886a900323dc40047b391ea1eca433c8f5114d206e47a881a8e33239438c47cf91c61c623e6c8df0e311a0e46c86828833219c20c40758f9e01d23e3c7cd00e91f163e380748f731f1403a40198f7200623ddc7bb00311ede3db80188f6b1ed400c52a18eea4a821cdc77707350e8e3bb83a2873b1ddc1ce43a18eee0e823c1c7730f051e063b98780a3631dcc8d847998eea1e6230fc6070c3d18863038620a3d701648f5537d80a64df29aec6af26b91f4e02a87d2a5c7014c97153398c224ce29b2c52726c94d7e356935ea6ab1ab49aa52ff84f64bfa966c6db25990b9e12e82e68187041c061527b8c1e49ea320c0590c8149be13f926ea533015494c52618d8a498291cc25b2471488e0219222a477098491d52278086489a90bc16f242d484e05292128477015c11d423d80ae08f211fc057047d090e02b824288bb016422e446180b2118222dc05908b5116602c845888bf016422f519f80b2467a120c0570481089602282248193010406440c580820312100c6150401107e309841e8277010c09d40e580a60392074c05301d1194e3088652829b01540a6414f80aa053a0a9c05502a5054602a815081cf014c07340e180a60382071c05301c5031e02080c681970104065414b80aa052a315c60f0c5518be307862e8ca31844328464f8c22193a326c6110c99088e0228222844f01141134229808a08a221bc047086d47263b991c88c5b183c31646318c1e18c29bfc05326fd4cce3579332a4f3015c93c5235808e48d29cbd037036e43ba9cac5bb0b411ece3d98018a72703fc233932ca7230384056938f815e1a629c6d0f121d21d94865538b88ba184c39353898e4e049c9c153878d2a1c9a9c2d1510be245529c1c6950d2602d49335381a206103c86c51a18d7e18ea445c7750d8a13c43cc91a111154dfe08284f726f947ae27a91eaa6fb02bc071537b80a6015c17e5379a6f217542ed8bf4a6f32fa42ec8d64a6ef1a84103829aa6eb01642bb53738c2a1a5411382bea6e3123c28984f0a6bb0c6c9ae536fa6de173c2e58d64a6df35bc2ea8d82a6db41a40ca8f54a6d7401c0c99078a6d31b1c35f8cb6a02f17948ac4f759eea067c80b4f398326067c79c536782e60e2a9b2c6cf26c712442845023a04606840d18f22a047408c0cf8f84a2c73f148b184e522c14d869b081db03c22dca9b0cbff03ce2bd29afc6cf0a4e1c029aec6cf0a5a1c029adc6090d861d549ad490787de241a9adc2310c75241e363884f8ee6241a3e1c7c3109d4d66398869d0efb1dcc3be535784fe0afa414c8dd10514d5602080470a5e13729a9c84911fd4d462208ee6a69f110485f534d8d9e14ac285534b87c24a1a847c3dd06420df430386c30eaa08c484783710caa213431d8865118d4d262209114a68f09d4974477f8ee61dfa8e2c27523894d161518698a4971b2c37e49078efa492c483488991ba22229a1c3e507b62762799c193033e3cca9a0c90510c61042943c773250e1df299fc32306794cf619a8726917b212c8fc4841867a22f446e8840a67709cc974533380820114189827b057d4c7e1839332a3f30c841be8370905b47e438c42db8d861d54118882d05b542ce1238e74a15f4c7c03a4f2585c20ba41de4f1b8086) (ReplayFast.packedGroup 6 0x545e2b08bf2aa2b021c2ce5513812202342ce551188fe117a9b1c6d926c5543e38d8552aa1b1b6c1ff87a4aa171aeca25550990e61fc2a65c1112995541e0b98392aa0b04843e955038a7e3fe2a80d0ef0bd6439aa7fc46b0f9153f63448697057953ee35c873b0f1953e625f84cd0d3153de128803d009a056496945418a821c9aa7ac49509b153ce27d80e48f9f23143e754f1903608caa77d1970aad53b69ed85910a7153ae0928726a9d3043c09754e7825e521c47154e583f2089aa71c625044d538612d823aa9bf04b400780baa9bb15bc0a748ab8fc222aaa6dc0a5018953663ae8578a9af199422d47ef90321fbaa6ac09701a602f4a69d3110fb9534609694870285533e08a817d02861fdc40154cd88ca11b427754cb813202eca64c17d0ffe1f42a63c0a30202038a3c9d1a523d21e4aa62c85f10ba472c8d28792a9871ddca6088ad10aa243c3c954c18e1e1c54a5fd25b297b47341cd54bb84c6089a9c5c26504494b56190837d067922c602392d48c8711cc2f880fd26590b7e20180df0809030636785270922142435680c10d320bc428182df0dfe09b423f86430cde22c4a5e94bb27160e32a5ec79b080552ee36785270d5a0b7c37f826d294e15e2a4fc8a50ed122c61d7838d293e1cfc3cd93868c871b3c29384910a121ab4060869905e202b428182df0dfe190c458810101c2072c2d4514ba2a617ac8a554b98e821552a55c67124b5523e3e688e891630bc405684d709b2171c2e185470f621c9c1c688b1068e0d1419682c505190b7e36785270922142428180c10d5a1bd4134810329221a6413e82df24921e6c327948e8a3f05bc1a983948a33027c069444d8a3201b428f40c18922149c36786110c1e0304136866f08fe140a060c7210c221c7429386ad09221b3c37f844d26ca040c17481cd0a0615e4a5580c0a96f1b1c13a884ea74b1b3c284444d89224e942268508a96b11cc77954b382de0d8a226c7210c22124408182e9089a038490780a309ad52c640c87c6a95f023c0488392a95b368432b8d96a93b0224a4e54ab8d5a149c367879b071a4e2ca4786fea717483c02c826d08fe19bc39f938b068e18c2a54c7470e561da447888eb118a1ef431c86710ef9529e0b58392a94b4f0c3bf54a38e9a4a1493488dea93f1244284860f00b250fc1c9808702d605bca4f845129461c8c2bc54a38d3202b417891c50806072c14494a1824e00d2a4fc38d0e7e483c22e84d70c6200b4110920aa93b021c1c942d984ea0b62a47c26909221e6c28482e92922113490784d7054a028c34c80e1291e526e0478392a41f11e4907444d84d20164248943f089a024c0b58578a9331d3494293b9292f229448642df8d320b7c201922d063952560f88208a9270ab4112549185d2040c18e543f808e010426b40c18922100c20380c1291e1a641d783a7076650faa47c61308ba14240e68578818309a402c80850116023c23c831d0716135c916827f077e0cac06082ad24ce0d8c08e83baa91b0cac983c3bb260e0edaa45c27f28da1c7c1dd548990621dfaa43c7e90fe9521610191c6a90704040655481907e0cfaa3fc73b07820cac3c5868b077551c61ef9470a8fb0ef41998152a8f71cac3bf54798fae1fb2a3bc323073951d614283bca8e71d143ca547182821d5ca33546fa70e0ed2a36c6b907861e2aa35c6a30f0151a6090814ca8cf0df4a32c32106e551063a29440a8c71d0439354618daa517e3ae84570c99517610387350c3d516e1fa88b4a8b30c8447054578d8e1e5aa2ac73b0f15514e3a388e0a8a319dc3c1544f84f60b02a26c27b05fd512e13d8698a893081c19e54478db60fec3d35445870a1daaa21c49d0d3151063c188310f2950fe9c383baa87b18443ae8726a7db1b549f6543b8e7e18a2a1cc7330d4a1e0aa1bc7330f0550d60b4814aa867088431542d784620b5aa18c75d0c9d50be3aa823126b6212e4258370a4231b24908542d85160ee28e8c73d23a150ae399877ea85309cc1f55427914a1daaa12c7c90fbd508e395939ca8430c9c1ce541f82da0542a0ec8430e31414e32b814120a5506e12f8240a5cf063c0c683b325cd50660458436a82f1e6c39354158aa61544a09c73d086d50461838410a81f10a42a7540d86560d7aa05c75b0f4d50262899188a80f1fa43e2540584421ad4318540387821e32a00c273073d4ffe36e8698a7fb229442953fb875210129fcc27f07694c1e14284068a3b11d412c93070a394fde34e87310f054fd605680e8a7e709fc92153f1814e482a9f7c21505794e5624a9394a7db115c28153eba33a1a2492653e98eb21b4c3d053e78d4a1df2458c3af242922be45888af0f7a46943c193e58ce21e429f1c57f0ecd4f863e388a70cc14f7e418877ca7bb08ac21c8652a7b7106c22c531d8b5a4e74289931d12054f663be93d7a5da0e729eac4370a9d4f4e130823aa7a30d2409d45fd8b7217f29e7c42310e601d29e6c6b10e6e1e229e5c72d0c394f262e184d2a78f22dc47444318d6610c431453ad8d624eb29e2c0ab01c14f0e3de88eaa78309941c95277891e49da9dfc121277b05ac0a553bb829615e29dcc72d0cae1da29dbc2ff06020a0c11f53b582de04ea9d9c28507694e4e05580e8a48b1acc9c95197a48a04ea887d10f232d4ec63da87dca75f1cf431453ad8e6e))) (q (ReplayFast.packedGroup 6 0x53aadec04f1f5a097c7dd82611fb6023448f876514260cec7ca95b9823604eaacac17524d5247e6f880511f9a1d0448f95b92b75247e0278fad00a23f34aca891f02d605b490d8fbb1fa6191c3b28fdaab2b0cdc004805d123e04e4a5c8f9511361fa4098491f923e1d040278fad00a23f346f895c4a9730174030816d1fa656542c7458b80a23f3402e80610ab215bc2c58fd2923f247c0288fcd08fa11e4a5c491f811e1d040288fcd1be2046c48f8fbb069256f248fc0511f9a11f4048808f01161d0448f52cb84c24b2aae3c7650c362ad2437c86f113d282e19d861b141557160a780312a7a192c22e55c18936142248fc04f1f5a01447e68df1123e08fc01781fd2b7b56ec0a7491f9fa6013c7d680511f9a01546f886470c963f6ca9e8765029e247c2278092ab7715cc39355b9809e3eb4adc81fd2b76529c7dd55bb881e102c7d892491f8d56e612e825f1f62103c7dd55b390161fa4096521b811e023490d55ab84be08faad1c11b02d2053aacac5e91fb156460b4816b1f2a0cec7dd558f83ea088a994c73926515636198828907694f4e32993d30c99562631882670c5156160b89226a4a33dbc853829721a91b9e37886e70d31076602a805303b12c4e0c592b72b152be695d83ba95c32b8459192512aee2c8457c8b172386561458986a30efa23e48d292612b1d56169ca9251a4a22c7aa13d2bb077949465708b231632562457c8b170e9e470c2c0924587c222d41c2942712192b8657c8b1723862b8458c87572b720ff494e8b1f0f5216041c28b210ed623ac3de95b295c32be458b87ad253a0ff458f838515c20504ad185d72b1d2be6ade8b192b1e56ec5918af91642491458e874d2b7a2c64ac69595121a22948e18b1f2b0a1da49dc865516364e6458986a32b5549163ae86112b762c8cade8b1915f22c84ac685910af2565448587bd248a16ac928873d26b22c6a928c7270aa60cac1999590a48b470c928878316361a8c39e8665248a2c4aaded5bb16465624ae088ff11f222948d292e5163a56f48e194612b362c7c32a857f0e8a1d9aae1c4910a4e4fb2ae0caf91642470cad9d39d162656fcad95547aa8e23a2adfc5ab11f556f658a95958d8a5652addc6cd2ada1d6c94887ad2b732b840f08b18aae70caca314af995f22c8ca2fc7a92ad92be658f87392abe2c3cadb838907862be43a295771632562435591c328be2c74972890d107e22943b486552ae64b52a2fc78f28bd56de3559578ab6b0e3487f555f8e76557aad9d1c30efd557e355955eab6318443ae9462ab5f1aac1e09454a83b4f7c3c84705840e5072381c7050d0a1c0aad6c6ad0a5e1beaad5c90b0f7a470c3be48fd8c1223f2ad4c6d92521569e3c193c30ecd569622b94612b3615f432987d304c200bc11d55a3a0c644acad0c16b02a1567e9e1876a916f22dc47c559d810e052aacdc4572b331d742ba55978f7a1df2acac7510f21564e24784ecab2305a409d558fa3ee2c52ac6c5db24da2b82ac5d25703161a5c1de547f8b8e468aa2fcb2307c255dc58c9589163e0e14a2f91692256101c1c6818b28fd56262e785d3162a46e4570545f963e2c8c3a8875d0c2255dc58c91c328be243442488a50ed2195499c873904561c9c18f8370ab0f2164489925aa39f1cf48e75585870a2c7aac1c7a90f15553e3508389040e553aac0c3e124b555fe131831ca8bf496c94287950d7a1b1458e85cb162a2c5cabf86f328bd55fe9428795163a172c58b849b27d955f63ea80baaaf71d9c9e3d3c70c7155e62e091a2aaef1ce4ab85575a4b619f41cd55718f5e55c2ab9c203040e18ac58d55718d564eaaab7c6650d961beaab6c6cd257d55aea4b925aa83b4b54190941caad3121421b5563888249842ea890f111213b28e1d56323861ac458d872d163d15a62208568a387470c59187290b8255863d48788aabb0e141ea933b266f4cdc20851c38e5255845908b1f0e5a2c6c35891c3163e1cbc587956116420f041e28b112aba2be2ab3c1750b455596139839aaac72c84ab0c72b163d557e1e091c2aabb09cc1ed872b16421c3438385c107362164489925b0d8a474c58a555b84da0e4a96bc52525ad474635d91d0aab31254aabc49f086d5556391835caaa710d4359863106b2155aaa8c2210d6a0af2a4fd49f1219553e30f87692a9b22e4475554b8a920d6aaa4c2c5058208541408034aa8f46943c8554587da31d2aa1c7330ef950ce35a9432aa8316ac8e9553f829e54f60918726aa17028c080920b018a531c07084910dba542aa9dc4432a7321fc3f25537850608e436b82fa89bb05b42b7814c89ab043c09844d189ba1a2426a44c189a2130434c481181fa204428d553586620a241dd402784da009aa99c637046554c635a862aaa5f03f4406888f03da146c0d484df298d54b607a803902ba04cc3f687d725a6001c05e552b82d6097c1c848238c6e08cc224887f1045188e01c80f90f71131631184c5086d54a607a8039009a043c3e292d18fd2549a05fc19f017d009e013801f02e64b42370c6eb0dc21a62a93c19f025d54960888193025d548e245866f2a4218c2037c86b0fd201cc037812f0266005c1028426aa431aa4337551f8e7e18c2285c87f0ff91416282850aaa3b1b4c3d3551b8f8e20e641c8310a9e317c48c94813a9e2204aa8cc5e921d1) (q (ReplayFast.packedGroup 6 0x337c1c48dbd033e37f2117c60f0c22185414786570cb2196c66e8a91151a1f1418c83130712205411e8ca71c9e082c1178e649deb183c3088b6f0cae2db2743d5d51d0e068c6e487651b793a1e75087651ded281e5498e8716360b641e286b91dea46f475283891e12281c5018b2d0f0e3eaa8dec2690a3e0e5404781732c0e1e1cafb960c9deb1a543078615057e5644aee4a939d0e2c6c16c83c50d720adc158838d152538c68f4883a95271a3430892cb2bba1e1caeb8a930cae337c5b783891c621bfcaec808f2c1d2a4e3078cdd16da2a4c1c481a1032e37f47ca8e349d0f2c6c16c83c3078a1a34349860f0c221ae4743866f011e12242428395237a1e1c38082b109ae3bd4afe8cce9deb3bd476f84ab1ba146f632a871d0f121bd43d491bc9d0f1c7435c8e870f121ea4135826d011a0b6432a8b1b07860f148ded2351c63575c8de8e31032e489c71a52358c1e18445b78b6d165a2dd459f87470e5a0f6c1c4949f250946f6aed95d69d0f1e1caf94e2d9c6a38b419d8df49637183c3088b1b2bd6121cb0483c52bd657c458d95e5090e48d426380470e3a1ae43c486950df246f415f82652bae1794751840f1d0d579638e95f12bd60f14349855702e25792b0bc157028557c6af586b9078a1a343c3853f0dfa0aac18c93670d1a183c37e82b11d52384c73095f11ba20cec0cf8b2eac2b01440268e1eac27103c73f5611881e37eaaf5cb1b05b257ac04884890902583638e854f0aaa1e1c28f9604abd70b6458d95eb078a183c30a871d2c1a089cb0886f92bee581428f8554ac231a3434a871d0d721bf415f87870a9e583e2639234ac1b2c6caf583c50d1a1a4c38e86b9011a0c6437e87872bca154aaf5c6b9078a57ac34a860f0c221c7437995fb0cde09acafb9329011a0afc2aa960b818a00a409d56098de657cc33756078e3a154ab02cf092bff3bf43b28ea8abfb0e247544b1b8d7257f458d868d0c1e184437d870106322c76245866e963757f416c83c3078a1a3430786110d721e1caff96050f521bfc18983050562575458d8b8116622d0c58e83db0d8e0e2413a94c508212c6e32b8747165e2dec5a08b1b0d7e0f6c92d91cd11c9581678085ef1de5036606c8508abff183c30886f5091619bc13695ff1d42580e2f78e9cabff57fcb00c40f1d0557fe2f795d6abfb57d43c395fd0be217bc77b55fd9dde17b477655fb8c1e18541338226abf30c6c38055f7a65248d2af5c07f0112042408591bc926b0b34a8d48bd8eaa0f749ad8231117924c6498893501250b66509878705b2183c35c95eb16ee183c30895f12be619bc24584892beb3bf42f88ef4abe70c6413692caabe31a3430786130df61bf478482ab1cc2186c76f95ef898657b62408436abd7079c16c55e9863209b437e4f9580863e52af3ce5f1c220cec75255e5827604742d355e39216472c1ce55e18f0e284aaefd5df1b96067c70655df8342068c6d855db8342576aaeecea5081e3a22aedcdfd1c63065c0d0840f1c615766727861b1d2d38c66fd92271c61575e750840f1d095756aea8dcb033e065470695851c8957560d18197034236d4ac28db0aba7066c19f4fab9e02065c7d555d1833e3842ae7c173012609a413282beab9b042429c55cb90361ee2ae4c5d517c154ae0c4952aab8f176c6af559184ca089aa95c18524cd52e60ae824d2a5150ce39a861b06794b2e754840f1d19486e1898402a3f73b9c77c85631c4d3f6e0e5850c864b0c4c37e412b82560c9419f4fd382ea3f2634985a89f5b13948fd4fab9c8e3c040d081a31c22373c7cac11d014a499a509c6930b410b663498a130c2236643908df11b421afc1e18d1f07aa0f14670868d0d720b6432a86fd060a0c4c655827511ca360642a882f05ad0b663088d990e4237c46d086bf0e9a0f0c68f83d5078a338434686950c1e184c35c82d91b0210e4ae3847f0c7219bc22d88c10632472c38088e509f60bf46554d818e4237c46d086111b321ae47ca8d6d1f5636042ea93509f571c84346860f0c221ae42ba848b0cde4ca404483190a721c027cac68d0d261a54307861126ba143428186f70912149c3378267057e028c06242d98c22366435f874d0d1a1a4c37e8f05060a0c4c65588e510aa20bc46282d911be033421c84eb0a1a35b26f8c7a9258d284e3c385a0923f1cdc3c647cb8e7e50ca2c5c47f2595017e026805f1f4515363e585888a831a1434582fe80c321e444f405f9be2013c7d680511f9a486c32585412a7a017ca6e8fd280bf153430b891f009e3eb4a958fbb1be201447e6921b0c961504a9e86471fb618cc030805f0eca198c448889f0b1652e40a7454d923e013c7d6952b1f7637c40288fcd2436192c2a0953d0c8e3f6c1b28fab0a9a3f4c3b28a132b220cec09d8f94941707f419a454d809e3eb46f880511f9a486c32585412a7a53722a0c0511f9a013c7d6921b0c8e3f6c325891f1be21c7c39e952b06ca3eec7d5854d1fa615042a28fc914163e52ae3c2612b8956f635a8628a437013c7d680511f9a37c4ade823f005e07f4ae395bb2436053aae3c0511f9a013c7d695bd047e00bca6e8fd324123eac48f873d2a563eec2a68fdb2b8b11fc337454d8e7a571c3b28fc91426153419d8f94a9bb05b4a6e55bd809e3eb49048fab00a23f34048808d2b7a3f4c2b7845d0062) (ReplayFast.packedGroup 6 0x98ca4948ed8e9a23b2471c15511c52c463a688de91bb097446e48cf8eee233a466c04311992b865708b10ab73028cb32405f8096017aa8ec1012b7151fe3ac951ca80b1cfca0246b78d6e51fa9edc47927b547ae23d91ea8c8311e43205239808a48e2ba9c6dd01be0c0aac3c3ed2b0e494aba8c27307da0e6aba7c75927a546ce30491b325095d360d981b71f715c061979700ae97067c7fd5749870a1da2ba3c7a924055d161eb93372cb95d0e189944eae832164482877e886319ac218573f8e3637c2a2ac3c528a95cf63388677297d4c061349300ae771b5c328573984c6088ab9bc571029d5cd608480caae671cf4317573190d6232ab5cc4852d715cbe0e393a880c301842c4572d809a056c3e4543b844650ec1125649849a186c0f8820aa71f040c0729649271d5cae323845aae530984322866eae4f1a2428457258c4e089ab91c11102c2066c097572184b25c7e0b387c8ae3b1abc37f571b82ce1d942c75719807e21b43e4800d08455c5e08396e4ae2b040c9e251bb81da025c27485eb2cde46ec28d57138d221a5c2865711867604cab87c1090996536ab86c4b129a95c2e2079038ae1306b4b225707820a0392900c26b24015c1605980b10d315c0e39e96d68c7f18fc27c845aad830424b605701865a00d2b7fc80b03d953860fa94e0adfb041429c56fb8d9e1244b7cc6ad0d315bde2d4818d006921be4378422adeb0e249ac93c327715bce196832f09395bc624784b4addf184c30887210aea5bb623d845aaa2b03bc3ef83e501a947662a8854f0e82489a180c08b2a290be6180869105f1247e358891e8e77490c39d91d8add7244c3cb56e9842e0802b73c90126621882b72c0a524155b8e395941ca6df4dbc6d156e18d961932b6fc17d0ffe1f9ab48c46d082a138cb4856dd82aa53a2b6dd5b102755b66969858d913e1632b6bc6a90c555b5638d8554ada70a3c11456d181c6038426f82c71045473e04b96d08d671acc8e756d181da02f2b52c4e32d495b3ea7c80c4ad9b00fc23692d28303060405e56cb88fa024ab64c09f2cd55b1e23d84fb08b15aeeb5d812cad8b128c28d56c390fe01d2b60c4c701895afe969880f03d958860849620858b05ccb4342bb85761a2c16256bd90e61fc4a9256bb866e0e32b5cc6270cdd21be4378588acc3111cb308426ad6f191c11f55b3ab6607b2b5ac47f08b95ace11195bd044d5ac626780c48c4b1d0431256af898e14e2b56c0f9095602f2b55c09901795aa60ae81b72d2d5a9e3ad965ead4b119c221489782ae06ac44b8142ad4709b404956a1812e5a7e07680d2ad3b1aa437e569b82e648a2b4cc47d08b15a5e0879646ad2b04840a756938146040406256918ace110ab47d4c707f256e2b46d3a329b55a2e08d94dc935326a44d38092ad131b643d2568784da0e528cdc0a523355a1602894fe86af0d5c1a38726ad07119c271851aa9bf4c44a6f5681896202f2b3fc00f017959f60288415279d59ee1a38226acf309b43375677836e585a9dac353276954960ae9524aceb0d4c9115673814e02a434c56718c4e10dab37c4e90376034ab36c2d501a1563e12d958eacd713940695637807658dab34c4150c6e1112b33c1cb278957e635795f8a8d305b4a3456658202482ab31c4f709fa1a62b30c86b10ed597e36c87a6acbb0f5c472565b87fe08eaa7dc72b0ef93f6e3a883e106fa469c92d4501878a53ea27fc6d91fb61e92175c4ff0a021a62170c2e105d61a62b2cc5630285595e08484bf0152031ab2ac111067604b2989c1ed26261622312c62506c9594e088819b2647058409793230b11594601680e4ac9f091c0f8820cac9b21e496980050885592e29c86ad09b5592605682e101c9591e0d0924783da491c097520182164802b22c09f01a1590e2058eacac830af41618107018958fe2b18e28817f03d405f563d9df617a4782563b8156499ab13ce430be23902b0ed6271d2542ce0778de699ab18dc66a4e5fac3a3b742368ef29c97392c8598e5eac7305940ae8e0aac6f4b4cb1ac7ed025d58ce08080a301c158c60228041058558be07a8099017558b6749840f1cf952ee3078615297558ae2e38436ac530ffc3d356279c020cec72956259d6e17c475d549b8c22183c136949b0cdd588e08280a32c43132c062422f8d7208bcabc54b3871a52cc1c94e4b84a60934725561f807e00f472a561d88ea11c476a561b9c02064c71d5497a92e4a12b0cc39302e61552b03d6070f89583e07a80fd1b8d583677a8b70ac131f243e287d529bf1fa4a6f56078fd204caaffc16f072557f638e8554abef00ec01f8e04abe737040cf8e00abe3008c03b80c4abd70d5416c55e582de57861348392abb73bcc2f88efaabab013c6edc04b1bb556e605180e49d1348cc11f4e639cc63a241248e749cc7095c1268e629df33be477685e91de13be62f885eb1df1564670585f11c11527e3fc8142a757064c71e523583263902548c0f501322a421d0c8ad10aa0e828dec089010e0e527d5c08f01220e5277bc1a11c4908be117871d0d7257849d54e8782864c942c44cdd81da4b4a549c19515252c6e0b495b8952703d404c81ab152302ec0c0c18103d9281e24095f6845f0f141c6822e85b3183c30a9590845f0b6458d8a071dea07940f18a93078a184474387872bfe4b2c29f82ab045e)))) (q (q (ReplayFast.packedGroup 6 0x571eae38becb0ef1b1cc3b521f8da2487aa60c85330f91c66a60871911c22164c3ec90d2ae9530633f94c0b0f70f9463d587983ae074c05580e4b0ef1b146495741ae822392c3ac1bb1f81522636383e52912496a958c6d1256161ce35293deaeb71b44bad587187b661be1eb8caeb0db4d7c1749364b0d71b6c95858698796440a0c6c18f031a499ac33c75b0f45619636d921eb0c740940cf8f86b0c3195499c8d9ab0bf45747e081c3209560b6c1683bcab170ff4ac5585d84ea5d04974585b8cca1bfa948c75b252150fe0428047008201fcb25943ea55b1b3429392acb0b3149c24884d6b0af1a8c6a55855a786611ac29c3ff2cbd6146c2897f0af5b5eb49e953f987864fe2c28d3fd308d4ece1fd93b2a91f1ddc193874b291e611ac27c6d30c99512e35c822f2895235e46b96f0a61f1ed40aa930eb09b1d6cb14584b91e21d9ac24c047008a18c2b14c6db2c51611e3a59444ab67064cad9584583ea0afa2ddc52f0d5a16eca7a57eb8d4a4f9c18382712fd62402a29c60928a5610e4218904a8230f74a0858418da2101ac1fc215057d60f6207906ab07756ec093583984e20c1cbe95837ace60322c1ac3852e92104432a83050dfd60ce3b983d5064e1d5c33a91fd0ef960c6938982f8d261c9ac16c27f07a149c61969270b0575c04393582982ee5fc2c13c67f0e2a0e6ac12c3bd07720cac1e85823a1b6431ac10c4750f91607e14283f907716076195979cb037123c4565819862220dc3fc52778d461b2493b58178d9222b2c0ac37d067d604e101829ab023015c02c8652b01f1a5c15f580d812208f286dc40b21b5602e0fa823c9987330c3e58d04b0131d6c2ba58078db6502ac02c13d06ed572e3e58bc486530dcc1bb8329009e572c1195803a62a07b20c0c09901ea06540c05801822204b2ad9c11102ba56cabffcc31186e518461757fd8f962d02bf2c6092fc95fee24d85a4a67b00c4019933caff353ac0c857f789364aaa416c777064e4cec3ab882cafeb4cec9fe9748afe709ccbe9840d28015fc61ea94209edb02e47b657ef8c121b0445657ed8dba126c34c57eb90520a7299bd3372ac95fa632a9748afcf0ffca3f57e58ea62382bf1c6550f955dce1969772afc31b4c3ac864eafbf1f24a97577384fa5dcabeec28304720802bedc04500820aeabecc22b0c9d5f5e016803103214876356921ca8b31d2ca2c57d58eba4ce2be9c0b90d4e0a72be8c08d010e0c72be7d7bb042a49cc97357cd891e12eabe5d00f033e3db2be4c6a711595d36134831c9f375d3482481bb1f355d360db81b31f7d3e66ba6903d03763e62be3c321067d5f1613f832b077e0eea9f9c3bf27e533ae1c2837d19d55f0e95d97c2a54f0ee41db8691254d51d61fd9474af874adc1dd57c1a0e606547b057bface60312bdec84511d15eeeb2080a505855ee608380caaf6f1a1434784d2af6b0fe4bca57b380ea224c28d4f759eea06840d18f18af631954101862aaf5f0e141be8cecaf5b016422a8034af571c8c3d397a98d1e16a29e3d3c70ed15e9e0b6814caf4b015402981d6af471a3c2d0523fa47e1f4c2be57a187ba2eb2ac4c39306c14ae695d92b8844718c4ac48222af3f0f9c2ec92bca5571b74955579d850a0fe41de579b814a0322bccc6af0e01555638d9554a7df09f49f7579782d60532bcac28524852be60c58af8af27046c0a65791ab4205440b4835eaf1f1b4418986af0dfa0af4bc6c65504065e12bc5c751234a47a492d867d25d15e2624a86ad25cd5e1e9ac88f923d24694398869d27b20e7c388867d24b55e1634e87310c3d5e0e3508307032a0a72938c32f24e10e0e48688490706055c1b957818e8a1cac42f885d0f7a4694a55877caeff128401a577d893e1682ba4c74b2e915dee24a925caef30114041804301020e4c1ad5777a9660d72bbac03500b25d3abb9c21504010fae3be92ed07d55dc6357976f84fe0af21d0c77707415db6183827126ed5dae1be976987aa43cabb3c37d07ba43cabb2c27526b24bb497457638462212cbb0c65726b55d7e3be88f923d20f6c3a892e90cfa4f7abaec6d104f60c4c35782fb06ca0af2badc27b0d5e1a62bacc47f08b14a6e357849b25353d0605c8f40a7bf4f7c92d531b8a6a4c6ababd54325da2392ab2c3232ac95c861bf874b0ed146ce3ba91b290df11bc437551583725452968c15d25a1491e0ae9246ad2f055cb4b567d88ca59f2b26c0512c9949163a29244ac8f0574b23552d833e54b2411c46b1045553e39a954ea9af11eca6b464382ca190aac3c7512b0d5c3623b9720adc703b4b864897822a225ab54c7452dc5558e2f296a895230654548552982ae54a2a1ac11b2869554e36295628e7f1cfcaa9552384da548aa76c48129d9530633c94c0aea30c9cba8574f8da65d3ab8dc4772e355c460af9710acab057cb2a56c981e65b22b35c0f32cd559be079966eacd311c4b34565982b65962549c157152557a635795e8aa4f0574a9354d581da5352a99c24d2a655d562e9945aa7731d1c9dc44198c161062b9bc16d2e6d5ae613396b8ae5711fcb95572584ce5c92262c489098918fe23f863e8e770f0439d54e384ce538ab47c1012d1d59ee132967aace31214b3856b784c25adab32c75b288d52561239494ac5f0654b1748fd8d8223f2ab7c6a92add522e1e1948aa927) (q (ReplayFast.packedGroup 6 0x5e4c974c2782f20e5c14783cc982f0e141b94a018e9605e440985b907da0c9c1cb83cb079a1d042d18a0102ea16441ce855310b204dc09c834d12265b6c92d92850d8a35da502c27b0da20c4c17d4a0187da0c9c2d18175073a2164489925b25ea4a14362991926f235dc53b8a79030a5dfc11c9772937f09ccba895870b42215442c86bf0d8a646434b84a1092a127c41489131aee336453b8a792e0234fc97a95b126f2168c8f7823916be521410049b181721a9c8f049ad8af224a63ae8640906f16442bb85790e361d74320855490271d2c4094833a80e04c2409c72b32491456124880f106e0c4221dc1f1102608320bcd1df02f235a41f683270e96530442494bf08760f141c2978b06e60dc442e804d03c21044124815701f6079c1888aff125220cc362951b0fb6561c28a827901a264aa21dc1791ad226fc39783ed064e1d2ca608849297e26b41c2978b06e60dc442e804d04561044182824902ae03ec0f38b29238624bc368827b087526b61f683270e96530442494bf184e26b460b89b10d8a0e14bc586d12b0e496c1b8885d04de0e0c1158411060a092407d843b85fa546c0668515325505e68ef81788833037c17e4179aaee35a41f6874b02f20f1462486c524b6242c8e5942104ef05d48f94179aaee35a44df872f0e160fb4193874b29822124a5f8c2918e228046698a05045e09ecbad8313070a5e2c36886c5165a12341b8885d2b0e496c115841104f209dc487890b07060bf412480fb1112472c066951b06225084a66883502f21edc21d84189ad326fc1f683270e9653044528849297e09ccba8958710b21afc362891325ea0e141b8822b1ad2172c2f481e70ede19548ef91c316b61b5c5ab4d6987da0c9c3a594c1109226fc394872d070a0dc411582732b0e1aacabb91df0d8a1afcc3b8d6b1ad219943148433085a1b5c22c973a937f0fb4193874b29822294424883f297e1e3c1cb8739137e0cdc1bf9721067e0cf4af1838d0ed60dcc1b8824d0252043c0aa81f10b0215fc2a985ab310a0f1c202828f035264d40a149bfaaee64dc4df89c38e960fb419387192982229442494bf070a5e2cc23974906e60dc442e8581049a046420881e12c2e03ecc0c49bfb26e1d2c1f683270e325304452884932760f144e189bf327164ee3a583ed064e1c64a6088a5109228145009939870a5e2cc23974906e60dc442e8477049a15740ad841101f61532c9bd75110b2244c97a83ed064e1d2ca6088a5326e4bd43a583ed064e1c64a6088a510920e14c23974906e611dc2ad8157036e046474359378bd2611ac9ac7fb3267208440c82332772082aaf1c74b07da0c9c38c94c1114a212441f94bf06fe5c8419f833d0ed60dcc1b8824d021e055423b855d03e2162499188a1113220843f9823302861afcaf15931ace64682c97c397079946fe2e791beb25b115c2be592b87da1b142e795870d02222ac94c50f2de11e6636285d50f31649e2958602b2331b1cc8c5925864e61f61f6987cb24709ec17e59218d121a3c37e591fad260bf236bc75d0dae193a157c2a1055e1a62c8ec7c30539646e25080c4b2331b1464c59178d961942c78c22b31e119369ed8650889f199c3ae86cb089e1932c8ac26f060a5542c89cbbf28c22f1ac7bc75d287a63dc2ba546586fe5192c88c27f0639643e36e944ab21b1b2c3ae86650c99642e1dd87252df564260918152b20f1abc37e5429a8524bb43c158d18d966342c82c175119d640e1158370afb31b4c3ac97d8b20320fc19e543f8d5a011c0209859287d63fe134923cb1fb114420f58fb808e010426d5481a90223fac7cd8770f2163de196927108aa47bac7ac2732b0d63ce118885331e321241b858ef805e0642c76d8db236d63aea9e8152b1d34e6cc73c83124c16396b4982bea8a3472c3de94510735638e0b5814eb1a31aa4c6858e1a4120beac6fc77704e65f2624797c8b1bb5f8c9ad58db8eba115cacd95050af90a661308240852b0a5414c88ac87ef0fdc92d4e319c620d021f8c3f12ac952fe1f786c704ea52fac6cd7050321578e0bb83f12bc6496ac6bc0df0dba4aac34b82feb1ab033418158d3af46502a7dec1bb1f79634633286fcb19f1aa431458cd8d5e0afac65c6a52d5152aea558782aeff5df4bbf85a0b1931b142ed8790b18f195c47658c58d5e0b02483c2730d4a241a9c8d3910efd630e38e860f24720d72c60c27b2fd962fe35a827b0da20c4c38086fd058219acae6485187b62142bc7c27b2f1d62f68aa915f0eca440ac5dc7370c5562e6064979b0152169ac5bd7352f721c02c5ac75b0e4d5fe63ad85a10b461a4c25097f8aac31aacab058b38f0e168ac58c6c530e562bec3b93deb15b0e243a28908b1571a9ca6158a986961c9ac53c6cd0f4d0b5e138830705ad62963639872b14715e40e49831b06216a2c50c04500860d8aa61c6c5091e530ac4fc6a52ebd6276366940ab1374794a085899860e5572bc9c1692f25625e9f388f923d24ceac4ac13d0af1624e22b875d0daa4f4ac48c3e52b9146ce35f91b2b11f1b1c9ef588d8d7249bc37a862a91a71824361823111a5622e355878cb1131994a30588781be0be2c09d81306b962168858787220d620e0c5979cb1031b3cc3fc5270dfd1c663ba8718b0fb5cf4baf55c98d8e496aa56d4ad1b39571eae385d92b91) (ReplayFast.packedGroup 6 0x636e39598c2b17f16e4c5f58c3870a076c1ea83270e965c84b68884710be23ac1bc837306e21044ba481570492079423b985930d962fe1938adb15ba3054bbe85a302ea47bc1ce977331e2214ac44c28f02f20e141ea83270e96258c4b38b870e565c84b68884710be23ac1b9837108225d240ab824901f6195423b951b0f965d945bd5567870a076c2f183d5064e1d2cab38853109222941bc837306e2611cba4815708ee09340f2986caacf559cbf8586d8c3e000c2a6585bb1ca0bf2c2cc55d3065405e3569016b09f043cb1b584982f232fcc4c8c6ca24f15741b947638ec617c42f691270de64462a47c581308d20b60bc948f105a160462e57bda7b6645ab90c72b308e23acb68d1cb0f7a4ba433b877c8877091c21d567b8e4a630aaa6c3fd1625534629593a4a9571aa4a5547998e9e1e62a1fd355287d51763569858a54b1a84a2e47ab8f564a920fcc1f92cf5533612696d0a90b19ec25b48418d4251741038840a8531ab437e53d78d42195ca2e954d27714bf619398f3268d4a962de92ef0f12168438d92fca44b121c29c51a98eb2613a80bc52f0e01365629385029ae71a94a1447a38f4248943d14d698d62612269fc6650c593136043853895435e6c95280c894f3037c8f848d7891e235a53ac5132de122de9fb88b72ec126fe3d6956c923f043ca68488184ea0e6a409c8eb290a611a38cd3d70efd0e8e3ae992c87075ef41b842df88ee187a13cd19d0d12468a0bcc27902f256da13cc8130e3216e41c287190b560e8c1c183ed0e96496c36286bd0cf619c4c4881790f1e0c9c1cb87b129825e2c89e8ecb22062124452885d11021014201949d06f20dcc1b88411035246a4115824902ae03ec1828f730072247c16f97f704f23f04287868b01aa1bf43ef86550f921dbc2378587096a61b46a8491f9ad235ba38cd1d307da204c1d183852f16217420880fb064e1d2ca60884906e6055c1b8824906f2229448f85e30706496c3628c4d14ea26fc39792192e421c644e1c4770a99247e3c787b107460e0c97a83ed02f20e5c1c288131d964564881913d293a100c8d490171ee6068c5b943a394f216e453c8813051e0e0c97a83ed0e96496c33e9891250a0c9c2df891f093616a40ba83a310a6212435794cd0ba6172c5508d3f13861cb46ca860f31125d6c65b491f8f1e1ec4409828f07da1d2c1c1925b0d8a05e4c8c8d73123d29e6409838307da1d2c92d81790d8a1af4bbe91d316be646453c8a770b464e8c0ed827b06261abc5f497bb2aa30b048f7969303ea0bf26b9d8bf0e5a35ca48fc81307da1d2c1c1925b0d8a270c6b74383923e17041c1491f870605e4c45873907051e2e35c87390f16468c11087cb280a247c37a949d2aa20aec14096b08707204c1c14ab98caa5f521c1c90b23964cec1f6838316165084aca81e718b50e0e486884907da0c9c3a5838506e208ac1c1977330b61cb4c6d8ab91b29636e1c2838302f2244c431890b23960fb492999150821616e486884907da0c9c3a5838506e208ac1c1977306e6242c8e5933b114a1ddcba498470caa11dc3e598db0bc62ae430393b911c204642ae985b16d2076c30f4ab996f22ae455b81db0b72301cc95d77d23de168ac6dc90d114a611cba484770caa21241f683270e960e141b8822b06e6242c8e5933b0eee365430393b911c20464c2d855d1386360ac2dc55930b6076c4e1861e9b2b2de40f38d948a2b09f411d43839226218c48591cb121a21240bc83ed0f1e1d2c1938397071a5d441c2837306e208aca5f92532842440c8798e9308220e0c13787b108060c140d580fb0bc61b4428a8a9105fa07b47ab81972d26130487e58c1883610daadec73d2b791c661f6874b064e1cbcc23855d0e31624e32a83258d5e1b44192585bafaa2dfaac9c5132b2552ae365985aa88723ac47487bd234a52aa9f1c73d273210d432a93e30a9d3a1e36794428c3f056c7434379809e01341bc442f8e82153c2a9842f0c3d606e2a985570b3210dac0cc1f52e495cee351981aa99b496c94298910d8a366c65694cd1add578e21b8556aa9705d493254cd8c226302a42c57f0c0151563979720923f247c110954b280946ae2c091aaa6d310842bf854ea4330fb43a5832706fe1cbc3b588a5298147862e792a09aef100c0ea4cd98906155a5a9c055028e4c6a30fc13901251446396869f0c3d106635c945484f31b7420c417982f214442f1881304f24d82500c385221509e613c849b19b20fb4193874b0a2253044248813297e05e41cb83cb236e05d41ce88591226496c97a92850b9634fc50080df23e2016422b8ac72a565d6a13cc1a919b20fb4193874b0a2253044248813297e05e46bb86c50b9e561c92d8279121e242c48988892396218ca10817524ca079c5908b53070a0e0c9b8837306e21044a6780cd04560c14477921916fd35de288881302f235a60f38b5e984f07c4c994aa197ea636c6064a01a6d2624c19695b08a2305e41f6874b064e52fca6088131092280465683852f160dcc1b8885d04561044182824902ae14446b786dd184e316c13d841926c12a7623b87c88a2303ec1f6978b11022a8454e83272e7a52fc362958724b61a04139890b239650845b9817502ee2a440cb92651aa212e4288951a940347dc5004d3f8e96328c6c5838501be0c4cc81921899b3))) (q (ReplayFast.packedGroup 6 0x22d2a2bc3e528ad630e4188796b17f4a2c655589b820e536ac44c7ad258d61a63378702af0f14acbfb53dd87b65e1a2b5d3dd0ad50fae13983eaa4ef16cc93b585b8ea26492c28d89b27cd612646792ed29f55fd6368921caf9f062cbe257b1afee17e48e9572da8c21bcc9f655a58daa5692b51c3b32f9d559e236932caaa311442be4a0187c22802a1fc4012d4d34c636c85029a5f02ac9d34d2d88fa11725e3c0ab03212d0ea3c96dc8d7b1af45e381db168534962ed92a09a3b1cf46684a378d4628da689c4892d45341e7ec81b320c51af635e943f2aee347267cc3890e5e1da2409c49b14f11af66978d2d0e56204c68e86bd1a26160467c984711d61ef43c186a32aa133e640995671a39204e6838d310f5a34b4395939519f22d0c2d9939b0f7a16e44094d079a4a47dc6834d258d7a344c3a785d50d8a4e8c67c86a30f22242c3de8b43146f16cc3c04a358e8a1e4235ed43f1a3a16e4a1f8d1d2e5a349435e84df146a28dc2d085a32efa1a248f797b10b22154c2a786410aee2c6c30085ff04321bcc31557b1ae5a1cf4692572da87e347435e84df0b225cb438d85750af219040a385b923b2168ab96d43f1a3a16e4a1f8d1d0b22185c2a793950b42555c24085fe90830c84420434382520d0aab3c5b1168555469d18cf8986f1cf431546bdaaa234bc68386bd1a6226fc3ad96a71a3a30dc69646bd8ea21af41f0925b12161ef4aa88d2f1a0e474c9d185ab28d633e2aa8d1df1a0d521614197ec98ff1d44ac046bd8d7a31fc36386c91a62341c4df875b2d4e37c46968d1d1a5e30de8db872b039607249b28cf9284623fc45298470afe15e235ec6bd0cf619c451a8a37309a34c43628d0701be4d9467c948509361684bfb952b23e25d6c2d5850f16860a0c61b80b90d3212e435588831a5e240446c51f181be126c8f7845123e15216c268d310d8a46dc683543f83ce2d0aa1cc6ff0e061aac3d842dd84ba07ec16e823aa80f0f9c5a453ff812e0342964c2b12e2d471e02792d29d33120c023805302064c02668c72f107e229496a97b128a9286e1e192b28a974e8c6688e9919de152c2d98b368a973a642a587b104ee33341c683850b7243f42d183a90316441c50bc3df177520ce2dc85fe8a9709dc666838d070a152c7b2838522062cdc419819520f120ce1d583a922160f7c1ee8bbb310631ca2a5ce9919de4e8c13b8ccd071a0e148e3910319a21a8c3958a1b142e0e1415882b9056e53ec59b96932196428c47f85b31f7603c412788a522525d24c2384770a96401c4199079075249be206910a8a971954851854b0a9218ac886861b19cd20ce0b081111065471e1e891029d332cdc0f3957719c9367635c95789b2f1ab437f86fd0a5e1ec2554c495287d0326064979b05160eea552c27f045e0f0c355926f2c820b0c372967292cf101c92148b38226591a416d439040e640447f478b8a4e1b3c9644763850a4ffa31cd78511764fda2c3c7b122050c4645985f284ef0e5c1c2831104ee1ec42c3863903ce05e45c398890e5663c231cc38d30d1161e0bc8b7531b6368a13bc7630e5a1cbc18882770b0e079c3558739070a0f540bc83270e962a945548c5d19ca365c139955d26760c3c186830710aa214c4418829118a2124452837103c61cfc6a986a70172471c101964f0876406c31888150caa10843e2876f08d211cca4286388e7f171c39f86b68ec70c4413b858703ce0c4413b858702f20e140ed86ab0e720f5419383970e962aa462e955d26765fd42e09579061e0c3442991d3078e21244528373308e056c2bf84770a9e154cc3683530ab215742b193db1d3220b22c3c179070a0f5419387770e962dd458686ab04e64cec42a8853109222941b881e10456161c384872f0e5a2cdc5bd85c1249a474cabc876316c22d54be486c1170219949d697d52f791d8e9cc86b30caa0d443b1876e8b0f07a41c283270e960f5499d885310920dc41158373114a5574186830f02f2259c4b187772fea611c32a84770b024b4c5b587f92faa585c5c0811928a509de188817904ee1cbc396878b03ce33942c38d968f172cdc5bd8587878a1e2a1bcc6d104f60c4cc2d42778e720c441c283d502f20c9c3bb874b0b0e076c13b8853109222941bc837306e2611cba4822b0afe056c32a824d08ee079c0f2986d0ab21574bf285c123a63674bde854e8b0f0c440bc896312ce2dd48578b370b0e09de13b97f08b0f0e141ea83270e96214c8f4883f1092229442e833f067a0dccc23841102ba043c097824f0b0e07aca0350af8b8214026bed0af2c5d20d6368827b0626647c1604311870a0f540bc83971afa0e34abb83cb21e6101420183110e5e1cac67743118da20e1474985e302f20c44c618adb15ba559cbad827b06261abc2dc977d243e168caa894fc86230b1c1c283d502f20c9c3a58963170e63c4b9096d1312e0c4c42388eb218a0dcc1b8974901f6092418884772e5a20d26bec38507aa05e419383970e960cdcabb98bf079a559c384872d0e562e1cc248c6d274647dc1638273267635746be885510a602e435398df1052212414f86c108760dc2ab3c1790bc60e141ea83270e9663c4c618c6d0b72559c99d85a3272a214c0ba979b1aba2124c2880b906e615847b758f1961a625c5c358bf82f255dc2f1838507aa1d2cc4481db317e) (q (ReplayFast.packedGroup 6 0x1a2cc7d4b71839254121d1c49b074663b23e1d65d0f865db254dc6410aed2a663618d8092230fbc47ac6c7109d23b605c8f6e910b16e49404857833e3d9a1dcc1ad1f890de636c850c826b495409a421d8772347c1f68135a7460ee468f81351222367c9298da123be47cc6b681750d8a23d209ad82919c224446cf8c59045e1aac6a792531b422dc442b88850772347c54d8a9904de19dc33e868104ea32ac368944b06265fb46b687390b8204d41bc82bf045664c4045808702121bfc32a821d2956366425bd28524d223b210ed5572e5253ba09ac5c10e721b44a2584a1093e0c4c09a8365140a0bf410e943926fe072c8f9421d84ce59c411385570a9e00bc0b8813a826b1704355924d0e72085c10e8035096e1bfcb928557026a489c8f944b784060c8c28786f32d661084b7884b7033a06941ce885310b220fc48983410e0e496ac14cc59122242bc6cf4c599a9e494c6d083b91a3e316413986a7298635b448891df1b3d5d7e33298baaa8711ec22e52539222367c5fec7a927d524461dc8d1f064e2ff462c86a504e62dc49d18d4f0b661e0447c91e91221364e386877c954b1d4c5524bfda4a62dc41dc8d1f2a86364c6a785b30f0223e48f4975f195660c4c148bfcb06309ecb1483ff0eb2281490486af25fe0c4cc72575f96e20ee468f95431b26353c2d99747b05e1e026c9d54316e20ee468f92551b2632acbab8ce1305e5d1a6c9d25316e20ee468f98650c1e1c846c9962926b25d7c5fe582f91f247a49a355438d46550ac15c7410d261284c155813b05e16a293ac7410eb660c28f3c75525f91c56303869d24ea4d62389c7130e121c3c38a91e6aebf23e48f49828aeb31844307866ea4a70ee468f92530cee19c4ac38da0aba7647c47c52539b420ee468f83ed24a5550e9d18d4ea4a736841dc8d1f2a8619f43628d6d24a6216448295410f0155d6398975eaa8736841dc8d1f109e550c47c91a50ea2496aaa1c3b91a3e09cc62c95432aea3382a5ec3db109f213cae9870d2979574e92d8707109d55d6ba38b70922349541cd48578772347cae997591b3e604c67084190f5236841ed891110ae0c9caba58138772347cbac8d9f1222215c19198130f5236841ed95758ea255d2c09d7591b3e574c357924caebb0c8caba575996e2574c48193591b265d64670974723a21a8c6a757598772347c48193591b26183cae988572cba50dc655921f1a9d5d1e9ac87811b2616cc8e88d4eaba7215c62c83b92676347a20ec6530c9e1074bac525587720f5468f4d8187d236049a34d9d84ce0892219c33105120ef21dcd255327e36741fc99412f3a0cac1c68ce106fa41b414283b908662dc41e88197310936762198c5919560c1cae98d9d1b421b1cbae83c12e8d5d9eb3980c2aebb36843a886c708663164183827124aa367c352925b121e242c41487bd053a23640d18b709b3b3674c9f55d3995610cc62c8307327e650492a95d307fa0edc866832b2fa24b6cbb38ce0aba710cc62c83071b421b1cae997479fb63382ae9cda10d8e1d442198c59060e09c492a87410656557c6cf86a524b62424487837b1052604aa45c25f29654eb6138830711a549762168556a4b3068419f525587c236841ef8d9d17f92a9636092548b0f1c243c144f5893e107a219d25d1b3e0f0c21985871b260f84ba38da0886710ccc9c837d19c110ce92e8d9f078664e4219838d21e510ce92e8d9f078610cc35b8d4e886764e4251838d0b0e364c92e8d9f0786480c35a993919c209fcc9f83fd07f23684655948b154a1b1c365866529c23f6c92c93ad2faa645c1828433085a116427a9438a4bb2dc492e98a0a86f16cc3519436a91732ac6cc8231326e42b292ecb71327233843998779064236746d0875103160e343d8837d07c2442c83c83f924ba32ac4869489107e574a6ceca9b153255322c3ca9b1532161c1e18d9d0f6264f4aa68bfca4bb0fe4c5f4d9d8b0e0f0c6cf869d3272338439a8a9b153264f45fe954d1b420e343a8837d07c24f7c75486c524b9161eca18da129162ff41f385871b3a1ec4203913ca4bb4a6c6b64587b286497430b993919c20e341be85870d720c4cbb883651069522eca18617327233841c6837d0b0e522c65583f92eb9522eca1993919c2497439a8da132723384ca3818b2915651e9458aa5121a080cca2c83f25a9650e30b993919c20e34c9f83fd2ece5d74655525da4ba64e467086b725ef1ec41c6837d220549765b8993919c209fc54d8a99071a0df4749925d25ee0ed41fe98a0a4bb1b3492e5941831664fe5fe993d83b62dc2c9dc0a5006964e65b897c5031662860ed8bfc8f6f0efc3db56a38e82011402183608a5314a406c55898e82020c0228043010256223dbc74106566284b51405d8fd61edc02e812c9b2b12446ca5937a4660902c9ac65711f964ce1ec874b064e06ac60b557b8e921104360957ab25f0ecc95d592d8f5a4fa2b51d6a32f8949063a49240a7a71b2c9e957438d5e5d0ac92c1f705194f2624a93c8ad475a8c9f946d5a1c2186c84c43a38daa115c1d181c70a192c4632b8b10b18f240447f88c5114a631c1b393b8aaf7195cabd549787c2525cba458b187c262c2c8fd1a5251564662d993f687ef1b1c1fb591581723e1ac80c1791a1563ce36286c718ed63c608e8190a9a3126ca6858db87c2) (ReplayFast.packedGroup 6 0x1c74117842f0e4a5ebc5c0835c8c3310bc749861906fa10bc40b87250d2a0eec74986b70d1a1a4c3438a1925cd205e392869507763a4c35b86110e3a5a8c1ae835f32ee48244fb46199cd6186470d842f1d261adc30786110c2a10140d481c9039a38ecb168de1013e23740778e6901a21f7c40b8c2b19ce33bc66694bb0e62394cc4b949498571c9430786150e3a5a8c1ae835f292662ea30cce6b085e3a4c34a87250c1e1a1c30886150e3a0dac734823f24120984919835d1ca63b1c6158ce719de333430c98969cd710bc1be8e928d6f015402b86b697036594b1649f7a86a1ada299c6110c2a0b1c12189f7080639ac2178e95070a14ca566c37d040e393a4fbcfc90c221854163824313ee39ac1d48e6893ef0b1c30889f704622b34cbb8c0f03b62e026d5c3a91f911ade70d836b1cd114ce6d58231197910be1c686b70a66526cb0c80470c1e184ca4e998532c20e4c0478079086e170c21746b78a661ebc343924e8a6752bc1c696190a66183c30984370d6e58aca4d868d0d0e1c741a983c10aa6541c13486ff098e577c5c2935184ee2d2253ec4df0c8114cea4d868d0d0e14cc3d886fa8a67183c309961926a2120c21b8a7d008e526c34685332602365a9a8d61929361ec478494ad32c257d41c94e719ce211dc23a8eec9ce352d477d4acf8c1e184caf74a8b9de618dc7384a7dac321c8430786110c2601f403d805500b22b3c55584372a0e15ec96c8a8b14fa17249a856e78d3a1cc4b7393f6b2f711c423b8ed6ac3365f4cbd851f2c3165eea4d86870d1a09a437e997d32fe65ecc9e59818c221854ad5597db2fe65f4b93d4ad0c1e18440f39726b2fb6604a4d868d0d0e1c74cbe85550a9e05bc2fc9986b2fb6604a4d868d0d0e1c7437e997d2bc1661eaf086feb303526ccc0998582e61a3434395e10dfa17ec37f598182e6526c34686873302578437e598182e61c94343871d071a0e4c3d88265330165fea4d868d0e4a1a1c38e8f0932fe05cc1c683932bc2099437f85fb0f6265eccc0c3630a7e1e32cbdc78732f565fecc0997eb30765dcbce5981a9363b1ca4d8f0933021c742aa854f06a61e1c1e859818d1a1a1ca4d82690dfe099434a871d057e15542a793b500525882cbfc71d072665f60b7855493ef2b3c11889f6ac331c74b0c597b8e3a155c1a9838cb2f33c2476f861b1cc165de0c1818724cd65d617e8406b2e74d7cb4759718396604a77ecefd0bd23c1acb7c3df1759497e34a87250c2a184c4fa89f707aa321492f83bcabeb183c309871d011e05bcafa85530aaa130c21b596d8916659acb5c19f032a37d2cb4c68d0d0e1bf438092cb2f5709b4bd5596784d65d62503c6f9140d319e307861118ce3182a56c60f0c2252b2cb2c60f0c2a6212cb1c3892e896586346860f0c2602441348d97086d6576307861104da6572cafcdc11d6212ac75b595d890a19bacacc6a1197e32e4cac8cbcb2b74ccc4e85959a9f64f0c9dc5957844a0d4416059558e8e5bd2ca9c6f51d516546041807f0639653e37a8ecab29b022c0449758b29739e472782971b79652673286371d35651e2638436b2873b942f78ee0b2831844309856f08b964fe35185ad0f013aee75d87651d2564f632a93d58d0e1a3437e86ff0c1e184c38e8d970f6214d49ea4c6798d6195c63353d58bf217ec9ea52db8afe15527d5c60f0c261c7496d8fab02e605bc2aa85533273170c21b5937a6824d626d3c6950d0e0afc189831924f12dee586820716f531b66d3820718d9647e06e8508b1f756e417e58ed9cc23a3414b8dd0b17f3984754833b1c2533a6392871d06c2183c3088f091cc23aa4709833b19d162ee08d9382b143183c30a82ab310b098c11255d1aba2373ac21c4830aa535f66e18e3d01ea05746be583182ba03d43e492d30faa1fb405d982d801e549ab1dc1212c755eae244975889b716fc93284950d5a134c26d85332dc933a66768ce70cae33a2b93cb8516f6195c5c054ef8d161a4437e5489832e068c79e54818342068c7935303890e4c0aa04c72b291120ae35294fa904f209c415527da31617ac8ca5177b05a0eda7e8c6852e4d28eea40878294570644015977e93bb49f451895772746277451f4a239fa213ac8bb49dda4fa28c45118a470f5a2772511ca2300a6016493e8a31269a28a451d85d50b2228aa51dc05300b24d3451486c50d465aa451d50bfa31a45fc2728fd893bb014c02c934d1452015ca25929d2ada1af4515844122fe42fc2eb823112ee0ffc4ee527da4fa5eac523527da4fa28fc94f8a2329de49f451f8a230bc601dc03e919d0b82126c51485390b9e502293ec05900aa5eac52398310afa1d7435e8a3b0e564e8c51183e124f960c62f1982980f201f42ce57ab8bc65ca21bcc49b06f15ca603c807d0b3a5b2e3ad9252a5b31b3c02c805309224b62ac5c48f2aa553be2d7893c946b1b1451a42d185a20e3aa25c6d30eb260421a0d84306814ec623e94dd0ade00c422c52d78ea20f848fc52818d4a0f94ae4830704e2243c48588290f7a0a740d18780a4ab062c8f9525380aa01642be523f87c24a126d0c6572951367e391923e9b334ec40694d8180aa014c0e84d6d8d764b5a259c18b2f56562a253c4b3094e22b26a7c0c501961abcb394d1f881a44f2670c0592d9532ae1188aa51182472c9a34c598d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x9a4a534d0d81fa07b2633c249049a39fc6338edc99d3156430886130ac2159c76b8d2d1da532fe65f8de302060ba4b3381ab1c7932fe0e18eda984b013c12687c4816b381465f8e6d0e4a184438e837b016a0d7c1188e5506c20cec59840b59a1a3094021824b009e1a4c34a860f0c2a0dac1b38e1d1d9a015408d943524ce06a40e681c9016a378c71e949302c633a4b22961f2849343676f86f50df2397a674c0ef01ea378c6e181cd05d2028c07580e0984b0dec1af836b1c3a381472a81f102be57dc125804f184a0e1476f8ce90f7201d440d88a304661bd476e86371da6343423d847d1daa3b5c2f8858e9a1b1844309845d3282156476b8edb0bd25b62674cccd0dea3b72666c46332f611ac636d9411da50d7e392871d31420d7ca5d4c678dea3b7a615c46332ce397a612c0fb1cfe03bc07a8b819d62378c6e18acd8146030a4e9d5eb05b2381419b819f134f0574096454bb1423ac2217c42f13a6072470e810f1c0a269c2a58e6c942f025c30886132cde5a7c76a84df09d65bb476949a786d6269c74b49d3821a38f408881151c0a387402180552705269eb3a8eb08a97660465f96131d2d10be76687210d1a1e9c1f080da877b590c74943b58366375a14ec1ab035a375206dc0db053a205c65f93d4853b0a741e9868d0d2a274c1da996f0606285c2a5842f0e4a0f7c30c89a717760ef41be963b1c2e0dbc7324a178d1a1a54503c05300ae0c0a1dac29d076a152c06d842f07aa33341be83cb1d250ed64e9829d07a6497c2a580db0d2a1c941da8cb326660f424e9c3dd0539152e14e83dd0a960a741e9925f32dd152e14e83d30d1a1a54308854b24120bec18999648a9710bc392829d07a61a3434a871d06c2152c9f983d5148e0c4c17f8c731f91152e21787250e3a0d841ae80db053a0f4c34686950a96015c65f82ff18e60ef41e6454b885e1c9438e836106ba036c14e83d30d1a1a5417d830300a6152a30cc3df07aa2f3206dc0db053a18641b384091cee32fc746461981b610bc75440db845e0a741e9842f0e4a183c3088619140e274cb5183c10d7a34ac61e83df07ba2f346428a17159a628406d4acd8d2a18445668cbf0dea5d4c75299490c825762566c68d0d2a48cc17f4a178c3208bc50389d307820e1469a49d3845e274c14e83dd1701274e30c829d085e1c944e98d0d199a32cc50b49d38c2a08bc30782290c32309434a8725053a0f4c1de842f07be30ac56689d3173a2744cbb4c2b8c1e2aec6598c08984b10bc3078d2b159a30f2503c29d07a610bc34a87250c1e18541da8d2b187a0f746428a0704522b346664a078d1a1a54392871d2cf60d74cb282fa8c330f5414e454b98e63c941e645339f2a3f2214eca070c320a742998dab184914ce2a58c25197e1864c508533085e319c7548ce91cee0e14021836b185632f2633c54b184a32fc30c98a10a6610bc392871d32ce02147548e77070a5ebc1b58cbd06c230ae7158cb32869152e6128619060a0a74299842f0c1e39ac61592e71d2a10441fc83a910be38d43de842f3142393c30786f506263a946338ead0a9647246364eadb14210bc392860f0c221c741b094351c2e06ac7568c0f0cae3022973c60f0a660a746128e6b185610bc392837d070a34346598ead9826076c5c24cbf8c22185412e823e99673ab402b868d0d2a0fe49828eac98570c146598cbf185664da735c5331cd63214927c277197939ae30c8c25053a36ae18983cc984b1c8434686950e4a1c745038e6b184a36ac202924f32e20bf2927c42f102e57726d5c619140e39ac6d58c24a46756e4ca54ead8e4a660a735c29d32793436b518a1881b71a54346937b0e4a184430a861324120d6417e82fb080a036c0e681cb294133be34686870df931ce02186150c2602ac08e803498d70ea41e54c258d1a1a5417d88171da1281e2998a07053a3094615c38519793096612860f19661844cac4b81984a183c659842f0c2a08a45668c72940f281c299829d197e183c659869d0e62186421783bf164631cc190837d1d2a0ea471a8b7b832e064c51d4a078a660a7465f860f19661a7439887210e4a1c74642832727b205d4c09429d97020a743d78385170a079c09a429d970218645bd83c1045e10bc1c28d3518d62e14139933b10aa20a450392cb0c1e369435086930d0e0c1437b9967053a5f4c24280b709ae356a503c60f1b4a1a3434386fd0df662845039978970318645bd83c1085e1a3430786871d2a2e046158cef1d4a1bf437d98a1140e576469582771b4933be5c08c2b0782205c201842f0d1a1a4c34a8cef1bba0bf437b99671d3a11fc2838e9b09ca343413b8d7a99df0ba49654c2b8782100c117842f0d1a1a5430786150f5e5c9c7528d9d102e1bd46774b81878208bc61e827718d52dee1178619085e5ebc5bd8c2b17024b2c3c387af0de63a84b018c5c985710bcca98b81845e10bc6338ea496f7183c117842f0c2a08a4bd78e4f0a66152c5c08e950c322b346158e6b060a2dec1fc93371a5539ae217822f0d1a1a4c343994b0dfa1bfc08487872dca169a615c60f0c2a08bc114842f0d1a1a5440b8c2b19df63ecca54ce7839a049a615c42f32a52dee117860f1812076c5bd4b819966081c612454b8a9633b24fbc19f1b6d205e30886150d6f098411f46198a6610bc7498ead0c32) (q (ReplayFast.packedGroup 6 0x38ae27d86409c3b11e4c9c4e058d1a1a1ccb387009bc705e45924dc3927a05e44ae491f82aa247a6d5c7d7017533a60aa984e8fc720843f14ce78ace533a639c4692e3d31b62ac95a098cf183c309871d308610da533c69d0e624a1a50bc0cd0d1a1a4c30885090c8124d630786130902651a217d1fb085e157c2b08e1e885f3b8c2b38e22845b183c30980a5099e5064b58415f80aa048467340158d2600542d040b5a9a602ea00ac42f002a381430886130a7e3b5c05a846308e611a476a8ed30a56116a05ac42f016a319c76a40b5802a38147e98e3d0a7e3b5c5668de3023a24d421785e30a1e3b6c0af80b5045a387402a8f951b86162498b8a16845b00547028acd1bc63b6c27480b50d1a143c34985091dae04740af80ef085e178c390813d0af2299c2c4804b0c22185444c889f0fb61fcc9698143048a003c11f80d1045a39b2633c5f91dbd24d600a89351c092e060b884870b39274e35e8d1508823422455c4cb2e6910be349842f0b41152e2f281a302ae07b2217cedb002a3814217853f0bd23b5a217cedb085e152c76b89d3002a381439087250e3a604cb878dc3159a22ac6f14acd80a631ca4e9c5590abe205c76948ab9db6184430988ab2dde357c23084eb1da522ae76d84df0376285c45585dc902f184430995428a97005429f8e04885f1c84392871d3026205c76a8edb002a3814021811d0a7e3b5c0b2815f0a9622643ed87f3085e0154b1d92671bc60254b37442f9db602d400a8e05023a1c8470e8579085e585a40bced51db6005470285e7102d10be53f8bed19ce31cc217493582ca205e29f8ed68a973b5476d80151c0a11cc2c48ce902be046c70e415f9db6005470280430d1a1a4c30886130ab233a42af8e1d1da60154bc98461323e499a05ac0151c0a010c0db81bb1c3a378c02a963a802b152c74b9613016a00540af819f1b85057e05a801527564b2475840b58a963a5c094825504a239fc1af8e54802b274c2a58e9702be005470e810f102e370c49a812d170202d249ac54b1d2e183c30a83370676395475882b70451205e00a8e1d021e274c76a854b1d2e057c094868d0d0e03e405a812d066e0cec72a835f2bf61bfa05ac04d0a963a5c0af803b0fda4b4c72f836b102e39b200ac9d31daa152c74b815f025200ec02a8c6718da1fb407e8acd1bc6012c3e28815126a395419d9655025a38f408680150412339c6e18297016a39fa673c6150c260104c9d493593a63b5407e803b18ce152c74b815f159a378c02587c5262231b43f6805502521a3430786870c2a184c022835f126a0cdc096810d001e044401a8e3d014a370c05d828f1b3a1bfa49ac54b02520d7c73f804b1d2e057c01d860f0c2a0d941148e6d051e24d2566c9d31daa03f463687ed18ce01542a58e9702be00ec307861519ce39fc6d58e55008a58ec71e8111025a0cdc1b295fb04523ac47368edd051e0adc6128dc326222b326d5cc6d0fda339c73f89d31daa03f463380550a963a5c0af803b067659540968e3d00120054b1d87c5008220546e182970411339e02a854b1d2e057c094835f1caa0cecb2a812d1c7a04346d5963a98db274c5c08c6c999b0974172927898db00ec4e98ed518ce152c74b815f25a6013c736854b1d2e183c63683651caa0cec4994c6d82521c94308871d24120d82633c46308e6119c6368ed6959b026407b80ba93a7152c74b840f1dbe1be473f454b98ce4c442a58ce71cfe38ac07d8e7702ba333440a87e9081a3b3475883a913a65b94909828f045e39541e5833711b6005409649d3999a339c73f8eb1081a3b341d480fb1c56057463387e926221a543438dc3159a02eca6f800f066e274c749c2bf078d3a3612b96849cef04240828dc31bc62b34735c097017538ae666854b033e06846e1970f1db136ae04081c7029535f6174966699cf152c37c8ede999b38f40888c670fd24eac0ae96ba8a9704a401d87250c2a184ccc08e6d009e2e042a58e7f049205742068ecd1b560b1c1668de300a638ac66680410202028c01a8ce701c1333671599811cda152c73f8249009e333401d8dc3159a35f2715c54b1cfe6604736803b009e319c5c0824902ba10347668dab059a378c02982c70fd218543099667015601fc08080351b860434a934dab999a1f243ef86930d0e546c1478acd1dbe3ac46e195b91bc65c2471e979b0752134c65fc78707992b363078615051e0a5c9c58e548a972b346f18dab1b86025c63399811cda2e040278ccd1daa4c4401d815d0a96067c72a91cf048e1f2440687df1c5606e465f8ecc9c57034c28981ec997f06a465f81ad1c3a4efc71e4dab959a378c13499811cda2e040278ccd0076183c30a9493020e39541238eb105624b2418e8e3d058e027c0ae81ad0f921f7c06849a78222269a566cacd330239b46338b8102ba1fa49888dc3033e36ac14780bb001e04ba6d5c26929223b341b78d2b1c392e0676a80ff01e603e45c08e7e959b2b347584ccd88c636aa633d9811cda333470e815518ce00ec02787f51cd61f1471588e306de3b3465f80fb1cfd39ae70e86110c26118c6d597ab1dba11ac769845b08ba13ec2ac8edb1bc6070c4714dab8c1e18446d54e2b99d23b6a666cccd1a5639fa666c0fb1cda0924736804f0076183c308815d0f8a118c66696791db936aeb3c8e5e9a57) (ReplayFast.packedGroup 6 0x650c75b8015000a14ec2f784671cba3894739824719d10ef600a80050a760ef45468acf8bde2ad62f58efe9563119c9694a8d802a00141de893514bf14ec7778a138bca3bc21dec015126a0ef407e8eb6877b005400285c5045a057430a860f2926150cb0e81330fd21fac49a8611077a237475b994f1d8e005400285431d2e14ec63384a308ea3094754952f1bb5171600a80050a863802116c015000a14ec2a195df045a4b247008015000a14ec0d08ebe845b0054002853b0a862ac2002c0151426183c3098005090a16fc21b4005800a08b41268a5f0b8927deaf998a113ee37da16cc6950c1e1a1c30a8e4d32ae0b6252fd9811cc6256ecc08e4b314239a2116c0050b8a08b416c83511d8d246e0818d7c845b6604725414d832a225a002c015142615240028e0b2c7217140a6858f002a284c5678eed01fa39c45618e43123608b46e4491b800a00545098acf1ce258e47058eed01fa17140a6858f00761f143f48efb1dc65a1440691fb033e54a4a9381ed1c4604340d493bc829b47ec00a8a13159e001477680fd0b8a0dec738860f0c22184c320847909be10dc2a485c30946133cb1c8e0b0a36372448d819f111e25343e44005a3f6171400a8a13159e39c452f858f12b605941bd800509461524546814d1236153455a8e070abe383a55ac58f02ca0dec48d930b0f8a1fa42a68165156a067c6e2855f1b992ad634686871dea04cc37f83371f5505365098015159e39c42e28a5f0c26183c00284a30a922a3455a8437011e022c2c78165045a5a4c0628029012a371c01d8ac30f92153471f8dd70fbe15642b1966b1c2a06a40a64dc79c0e37d46e984e51db21f944498520956b163c0b28015159e37a4704803b0a992a3600a8acf1d5a5a4cb074005802a284c5678ab5142600545678e7112b6297c0028a8d1b8e15247034dc7959e152470484e31c1d2a365098015159e39c42e28a5f0b1e059401d8075112615342918de8951760b405e4a53832a5aaa48dc03b007a00e47ca8db08b1f6604737400582ca005456780470c1e2a2c6e38de90a36223c44987eb113a163c48d80050a92381c01d952500ea38fc02596152c763792002c8652d0a00142228657151a170c5294de9802a2b3c7928ee09587064c5614dc7802a2b3c55ac0eb1d5a583c05196b0951705942c4889910ea2ad407e80fb1d5a3b847418449199a2a2a55ac589113e3b7cb268ee094bf00545098acf0c1e1844309864108f2483c26f84370ab2152425184cf0b8647ecb0781650b123b7c4518dc71c1200e40cf894d00e9256e0b2801514262b3c30786110c263bccaed80fd12b6190423c920f09be10dc2ac84a31dbd256e0b2801514262b3caed895b1b9e396c77980fd1ce23ba402880390f9220340f681a90f8a1fa42e285490a9a38442ac8e952a4e05ac086814c92b73ba4028801514262b3c77980fd2bb6059473885491c2200ec52f45c5802a284c5678e710c1e184c7668e1d12b6171477d8ef31b9e576c07e8549099e384421b803b08f23ba40288a5f8a9a1f1474a87e902be549472345c5802a284c70e895b1d9a2b3c738860f0c2615242e28e9f1d3a36f46fe85f101fa133c01d843708f23a6c028854d0f8a158c3f48e172a4a057c71a45c5802a284c567854914be38744ad8ecd1ce22ad402585c51bd217c46e38e5f1bcd2ad650980150a922b3c55a8eed1c16372407e822d1c9e1f14b138ad38fd2549255aca13002a15245678765156a17c4ac88dc7099e08b4b4992352c4e3ab4561c1112c6d2ad650980150a922b3c727813501fa3ab42e196931b8d297e34686871d2e0d7c37f45c5802a284c70e895b159e16ac346860f0d0e18440258de90eca04d455a8ac30b86171452f8ad30df61eb434f873101b6102c3bd4de99b92397c6f44e4f942600543e280750fd2228cb8d8e0b1b9254941168e429c3b1a5430786870c2218541228e1d04ae0964129824d1cf2393c732822531423a2270ec2450c221854752824b047e39d24add1fb01ea00e4766801514262b3c73886110c2a387477d8ea51cb615244ad8e11081657741c48ed1026623743f691c71ce9396e00a819f0a92384270eca13002a387472d819f0a9237f272dc01514262b3c70e8e9f23f603d401c8ecd1ce2484c74d80510a9a157c7514e1da3f63b3400a8a13159e39c472d8e1d0a92382a70ec0f50072005430786130eca04d470e8549261601447034e5ba3f603d401c8ecd002a284c5678e71033e484c72d876512b7256c9854e5b9cb63b8a909c60f0c2611e421b85c32c1947ee00a8a13159e3be272dc259033e03d401c860f0c2a0144b4287c50faa1fa4a9381332e22003c19b8e5b2da602ea859c40f1b793f4e13688b09f2b36dcaf58dbc9e4b157c7784811835a2042558cab11c8a064c7064ab1832e06846fa491d9dde0684704491b8092183c48e86570cb6246c03a491d8092183c3088ab1123a197c03a4edf88e6146c98485889dbb3a6c2078e809db7580474e4ed9835a5b2276bc1ab1cd93b5607d80f51b753b4e2b1854c9cdf01440278e6e9d9b05940b18e9e9d63091493c8e4a9d5b03f48594ea98c2218543e28e4b077a2374b16481189ca204274bc03b007a37da74acefb2c7e3ba273fce2908d6387a73bc179167939b608a861e9cbf133cb494e5584da48f271ec3592bf5))) (q (ReplayFast.packedGroup 6 0x319c251888f06be148c2338edc86bf012476d429d809203f407d8e82845b012400a80050a76150c63384a309be08b4447844d1db508b6349868d0a061fac3438015000a14ec2a18c670d2613640ef815d0906011c3468611241e65042ac85910a1204d40519267021a04bc77b87f703be057411696771d4508b63f5837f0261077e0248015000a150c6fd81df32ba08b20efc015000a18440ef853b0a8619040248c670d1a1a1cc3f41df802a00142a18e0703be01246fd86870d1a103c6fe995d0dfd077e0248015000a150c6fd81df1c225eac116c40f1bf9077e00a80050a8624d46d880390a76577c02880491bf603ec63384a30d1a1a54308825708d60a746fe9981045a37e408285310c6e0bf46e991cf059a1f543e88ca90f921f6c0ef93fe853b012400a80050a865842116c049002a00142a18dfb126a36c429d95df0906011c34a86870c2205cc9148df90c6e08b46e980532606573c1328df7052e2c1a116c015000a150c2418173008e48a46fc86371b6214ecaef80491bf6319c251868d0d2a184406691cf059a0bf43ea89eb103e024ca99826503e237da024c015000a14ec2a18c670906011c3498687053a136408586f706be38442e28e07009209641268dfd2d3637e2024c35f002a00142a180491bfa058c14e8db101ea00e4343853b18ce1a4c26c86f71c22042c11684a32d0a1f5420591cf14a6380c6e98d7d1be9012614e8015000a150c1af8db101ea00e424186870a76319c34984d90dee3844085822d0946011c74c93011ba601540248059239e37cc70387d502ae53fa1afc3b5002a0014343853b0a86319c349829d09b21bdc39286110e3a0ef407a80ef1b9e36bc7158ccd1d3237146dc835f06c236f431b8db7067614bc66f43bd82ba005400284830d0e14ec2a18c670d260a7426c86f7021608b402383bd0faa1fac09996dd066e52ec4ad95e71c520154980495b845a005400283bd0faa1fac2e2815d02660cdca5d853b0a86319c01d86870d260a7426c86f91dd6398412996848b8b005400286870a76150c6338693053a1364283c6110a0d0ef63438015000a14ec2a18c670d260a7426c861112b617141de8dc50a0f149c32043bd92b61714283815d077a005400284830d0e14ec2a18c670d260a7426c86f7045a128c02385b5239e02f404a8007001e58dc50b956314be0154ca09267024238fa52fc6111cfe38ac6ea4a17802a37b43088e2b1dcd256e1de8015000a1a1c29d854318ce1a4c14e84d90dee08b425180471b9e16d48e78e471bde014cb1d87e59e0a558c71445c580a2057401d8687002a001429d854318ce1a4c14e84d9021608b42518483008e11ac2838ce90f8a58dc3f4800f026602f419b8db3297601546db93012e2236f2283c687002a001429d854318ce1a4c14e84d90216120c023825904a609342838dbd2d3636e2283c015000a1a1c29d854318ce1a4c14e84d90dee08b425191cf017e0a3ccb28e4b199a37621dec015000a1a1c29d854318ce1a4c14e84d90dee08b42518e0d1b963c043f2815d01ea3b94028846b077a473c05e80bf1bd6003c1478ccd2c6e659472543bd802a001429d86870a86319c349829d09b21bdc78087e51dca11ac6e580f51c1a057401d87d526225a14612825912b63a821dac29d002a001429d854318ce128c1da83bd1b9603d43f28ee50b8a141c72247e5802a001429d829d1b961a1c2a18c670d26136411684a3090618443208e2b3282137c6f58eff1c4a070ca6a45c5802a001429d829d077a372c07a86870a86319c34984d90dee3c041da815d007608b4251846b0b8a37ac8e787d526225a1461282591ce6660475045c5802a001429d86870a86319c349829d09b21bdc1de8f011b960ed40238053199a58ec73994b91c4916d607a8507aa4a51e452943bd8bca1a1c00a80050a76150c6338693053a136437c8f06876b0054002853b0a8638342f28e0e853b0a7400a80050a762b3c00a8935053a297c002429d877a4b2400a8935045a001429d854318ce128c14e80fd1dde382472095250fe2216c2da429d877a4b2400a8935045a001429d854318ce128c14e8e091bea0ed46e981ad0a0e1f943ed8893101207b4038851b142e13947034507835a005400285430c223b6428c8a7d1c0d0ed630a860f292600540028543053a37dc49a8e09077a4b2474b822d0a76319c2518483008e1c9402980a3199a3a649338df91bfa049c027824702c6650470384672fbd0a761de92c9020e005449a822d000a120c2a180470d1a1a4c392829d00a6028c933810d024e491cca081a90a06038a14ec3bd2592041c30a860f2926005449a822d000a120c02383b526020a742e288111c2a18543079493002a00142a18107008e120c98083bd259238b449a8e410e4a1c741b0868d0d2618440b699410126141c135825d1c5e38fc72384e519a9204608881ad248d17160ae8015000a120c6ee8dd71bce37646ea825132823794028846715850a7609e829c876b057402a80591b8e171414ec10f248e0a741da45c5802a001429d854318ce128c70f8dd51c2a119c40843bd820e18543079493002a24d411680050906011c2e283bd1d324c047568055151a386c0879247036637826e3cead002a001429d8eef1bce38840d99696951b016402b804900aa3ab400a80050a76) (q (ReplayFast.packedGroup 6 0x25c6491995b15ae2a9ca1188f923d224044148883010201fc041808512ea26a44b88a7b25ba25924bacaa703ba25924b8d1b702ea062c4b297f31485248e567892312fe29f4c29899b0086011c4ba85510b5625fc567892314fa614c4c485550e521d0439e873912e226444d0869d0f0623fc4528a8d235e260a546d853010200749dd4975924625fc53e9853159e0204042857f0b3a59944ba97211be2268253ec0810086011c042871b19a925fe8fb8923959e010c023892312fe266c53e89750b7215442bf87ab2e4226824bfc043008e5434b14871b151a17dc2aa496b879a5de2491cd731ad22b3c02180471afa154466e85550b5616fc4bf89890e52248c4bc939b1202220c96e933312d535f604080850afe1674c26980713360fecb9089749ae7010c02387390b82155a6b4cacf010202144d0984d0b3a337602180472daa58a2654c043008e155c654855499ab1d6c633c59d0aa92b3e5678c6714fa5de499983cc995317dc3d04acf8b822b3a633ca7d159e319c2d58ca913f233342e08a14999b0c9c1ef872b28a21c644239932995306a453e8acf18ce309c00e80810296020c1ca85ab0e5e17040d48041003a006c0c883cb03c2076c49c895f1ae640e47ab8a9320d5319e0ed8958984f0e141be8a10959f06a453e801d003606442d14ab58086011c3a0855694fb29f4a238a8d8086011c545c71b0aad29f60408043008e021496694470e361d6c2aa85f70b39297e78b81951fcd285e0b1900094271d6c2bc49eb848e309a4adc69d0d4a271a49aca7106fe27f248eca1506fe2b423f2c20701723cfa3ebc60711a220949bb4761a7861dc2327c043008e16442a846498e6e35a22e2c05700a61a5c34783028b1f163c4c285d51301163e2ec85db14d114c623c98c08a0f0394016802b015a02bc324980d08b513660c183332f390ef6082847b09f6594422d43b58072012c66e42d987ce0f6464242278a8a1c9a0efcb450e7a2d0411382d903be2d221afc2a527e10b665a28739168e1ca439e8b410d3a1df447f88a52e922d1416c8739168e1d0459283890e7a2d04394869d0efa23fc45293b90d7a2124366871b0caa1d84327822b28fe0f4c8fc42d98e722d1c5a2873d16821ca434e829db0aa1df2116c71b0b725e8c3d042278e722d1a0efc741164a1d141c487290e365bd49ac86bd11fe212445287690caa4ce411592d682bf001421095fc80d301b40358819114e593c1bf8662802b01a40368014817f073417480e0802b00540a14049882a110a00ac7f910f2110a002c0150092001476a89350539001611685e303be057401d8049002a001429d854309060d7caef815f0fea02fc16c8f01044e575c0b999810b3a39cc2ac8c2511c611ac71299411dc9089e05f8015000a14ec2a18c670946077c1af8dcb0b6a391402382271c4a0154b1d8eff037637aa113c015000a14ec05f82d91e02089c1af8dcb03be54a40db846b0a0d0b6605f8015000a14ec2a18c6706be1a1c34984d90de63c0a113c015000a14ec02480bf1d0a1a1c2a18c670d260d7c26c82d9076a5eac78040bf802a00142a1853b06be577c3438c670d26136411681df02ba012430786150bca141c1de824505b202fc3ea87eb02660cdc78382270de6392ccc095e685b3091412b825904a60b6473c4507802a00142a1853b06be577c0af87f50d0e319c34984d903be128c3088a170a0e043cb6e81b30fda585c3eb8559239e483c6e24507802a00142418ee73282389a1dec22d0bca005400285430a760d7caef815f0d0e319c34984d903be057401d80510f8a11ac78386f31e0902fe00a80050a76150c63384a303be1a1c34984d9045a0ef42f280490c1e185405f828f1e0a1bcc6ce98ec877b37443798dce86bf005449a822d000a14ec1af8015126a08b42f78a1286bf2ad4777415f802a00140ef87e92a4a08b429d854318ce128c1de96dd06be24d4283815f1c4217bc7124507845a0054002853b1c8217bc722435f845a0054002853b1b9617946e6422d83be057401d8049002a001429d854318ce128c11689351daa577c1af85070a62202c40683bd1b763a346e24531802a00142a1853b045a24d4aef80491daa077c0ae8c67094607b40d4858f0fd20ef409796dd0a6204349de8db28b1f077c0ae8015000a08b449a80491daa141c1af86550076183c30885c53302398c2c787c508d63bac2fd81350cba19646c84507845a0054002853b0a86141c63345c5802a08b449a8531000a012496585fb06be3b540ef815d007614ec2a18c670c2204d429386410b8a39e474d825700a211ac3e245c583be012400a80050a76150c63384a304b2103c1c48e8108d654b2298c049216636ea1afc22d00920d7c29886f3259514c61af80492bb90d7e00a80050a8614ec11689352bbe012476a81df02ba319c25184830e4205ccbd58dcf06be16d421c8e47077a202c0f681a91e1217ec9df857d0b390ef698887e915150ed61228015000a120c12a97591d4908b63468687009208b437f435f83be0054002853b09063c0477499410fc908b600a995d053a077c0ae803b002a001429d84830a86183c30896b90cde01ec1228261045a1904737835f0fd61f241da8467123a3a74b888e58876b077c00a80050a763b9472b8e9b03425c421afc29d00920054002853b0a86) (ReplayFast.packedGroup 6 0x193c35186c70cf6271c5198271109d19eeae993588c9f0cacb51837b07ee087401b8907122a26ac4f2892d0c9e0f849ac8901110616cc05c87310d4661ccc9b81e70cf61b14187830d03c612e4ab384ba920f0cacb51837b07ee241c4e38951121202e438397ea920f0f94363832b2d460dec1fb86a30e62299cc9b93df060e1d3c4e595b1137923d6021804511ea1d0448383bf23b9241e47a8047280a0fdc351821d120e276451986c707ca1cc44884907808e50141fb86a3043a4d0c26d957513c923d648388f50d8e0f841fb86a312231d449ef49078e621ccc49a48f587c20fdc351821d13aa1ccc4ba89e526b24a1c47c89e9234a47a4308864f24b61b144f1975d25362762327c21d0e8a27b21fbc21d07ee23d4327890713be27ec4dc83e512ea295434e821d13be1b1c02080452eae287c13f82bf060a3f6a483c5bf155123d61fb821d008a011c327951f11ea277c52a89b907ca1cc434e9779077e52dc50f48f58e82011c02185bf0aad136e13a88f487ef0fdc4ba828f043a241c19596a306f6136c4ef8a55060e0f94c9b4907851e241c26d8a1e920f1a941398911120d213e1f7884e920f0874020804713be4d0ca2e884f0d8a278a3f2c9e513b21cc4c4f44db808e136a1fbc3f7274627ea1fbc7330eea08744ba83f70fca277c52a86c704e21c5424692f887ef472447c91a5043a25c452e89df149e1d1448383f71306287c4bc91b9149124d64ba8a08923b1aa448e49238caa3c6c788491d808a011c69f481384624b5a327c6ad0d5e26e231cd1a70f2d0e460268ce8843b24d4409821d13361cf46b98ab7040e1d0431c895f01720204020804501060e4448e8f3e843b248c4a588130e821ca431c89350d4e1d1410e8043008e1df447f88f9114a46948fb85b90aa2193c2bf91ad13fe49844fe48139026087249ac21d126a35cc4a5821d12464ccc3a289cf12b61cac8fb85b91376193c362893f1379252e10e85b90086011c4a58ab30e7a155a4a5c94b1ae62b424a5c6390d3e087449187310c9e2a1c3a791f714e21b1449fc5d5283918e631c93a314b918e610e86390fca295449ac73d102716e44b247e58b864d5231cc21d27461cb431c85910fca23e49999577137229843508783239216ac55a89fa8fcb293449191a524c247dc52446398086011c2dc8550843b25c431c8a4f043a26844918179143e280c4fd8d7314c21f942d8893e8fcb0c841bf872d105a4ccc4dc46399ae6268410e86390cae195440987e5126a248c50181790d7924d63a080810086011c042946118cd1f9631c86551342087432b88131296020403f8041008a011c04180850fca4ccc49a89af141e5184498859d13fe02e42c08f7b0c363d1249ac21d1296268431c89230e8a508c47f883f0cae1954396893528c2272c103837f13830c8419e4935a84623fc452872d126a46ac4de493586fe16b4396832110591f964d08081008201140418a152666273c4af8391123a1f92409c9a1043a18e44a5897100fe021429c89352666204a49ac21d1296248c3a089650b5624d4a1188f9234a260c5018179144d24d6021804714ee173c96d8a8c9027248c04080450106270440989cf14ee081c2898391123a4272409c9232846240447f88f9266220fc8d289831026470449a8321286527064fe8a151083260c41894228c73252c491821d0e8a268499989c11082260c4dd8d7314ee16b453186390e82081c4fe4a0386565622420c0810086011c0428d7323a616ac50188410e8215542ce83a3874646da420cd7323a616ac501894b134208743968a6b139e285448e884094d7248c3a2942314c623fc29e88a52b3649043b4837f13fd280e4d0821d12461d144a589c10e5a29ec5018a6b250929ee491874114c6525c5634a6b9406631ca1189cf123a4f5c50a4a03958e272c50782070c71270662c8d7314f6273a4a5c9a1043a1cb449187450086011c6b98a9f14d6474c2d5939b11fe22944a587670afe15543a094551405252e4d0821d14d6252c0408043008201140238083010a2b3c2ce93330aaa27043a080b914060e44103837f1e7d29ae6b98a9f14d635a448587bd19a935a649186c519bb1d14ac04cd5b232252a62cc72d0086011c486890b114a1ef43b393f70afe16ac2a84acf8caa195ca308a96954f1ce42aa4a8da37e475451a4a7d88161daa53dc90f121a4cc4452872d0086011c95287670afe15544cdc7410e722852409d333137508764b88a5d12460874409851314e2143c4d08d7315a216b49fb88f9234a5fdcbaa899a9027248c3c78d730f6225c499989cd14ba0104022881314f63d2a409c92312e2268410e8d73266627345688a5d0b5a4fdc48187bf0c2e02040218041008e020c042820714221d0453e861b0aaa4cd44ac859d0ba6173c05c899b14e23e2c40984570cdd29f602080471efa29ee05c8958934326844ba8a8e934325d44d04a638e8a010c023872b284623fc45292db0ecd26860f3895093130f841c284109307173c51a497f8b9e1b14a0e49718082011ca2e807f0082011c04285bf092a592c26849658086011c2ab492392461b4406d896512e2298a4b2c92312ea259455d4975808a011c39e86318d5218c24b8c5bf18b248724b2c9231ae62b6ccad8043008e25c42dc85570e8228641038965008201142d980b91e8d)))) (q (q (ReplayFast.packedGroup 6 0x56e24a8c1212b3a4f121b0c74106c1252e0c99654927305940cb85ed03d924d65e18bbd0b5a2f2a496c6692495248e9bf80e701c614e405686d12df1247600d8d129233159c44b49178356050a408c0ef102124563f0887901a6004c2214911882a1194213490782de4f4247ac1bb03d922feb6096210aa1213e27d80e28fcb076c1c481328f9b47ac37346b98242072445f4667865656c222bc01b0dba1d7422b865314f208e424e81490af9193e07a8a528c5b2294424874b06fe51541b886552fb1187630e8da30b5e2e1a30ec5ad0b662dd2259c32106fe193a1cad015033e3dca19cc40f24dd08f608294f2843b006c391925331fa00d2102c1c9277d05de9ca94da82c3056c0a140859f660b34856408382c215840e18589264a238a040c01b00aa4caa03fc0f309ca0352023c56f29ba00c422e404583325952021c273323a4d1a020c6670df500de01f84ab08da4f3a00fd34725da46c200dc21d0036244400d821d13da0104398821d0036020c00f823b008627643f296d111d65d2200dc3dd00fe010c023801b008a26d4a028a3300824d64482886311fe229442488f9127228e43988607122e1dcc01b9589063e1d2c1c28c1706e25d24c2387cd0822079c0ad824908ee1574185854c80ff010400d83d700fe1cacac4831f11022164482877f0b562ad203fc07f008e006ca028ab32eca010203fc043003635cc4b5404587ba25d41838041008601145199937070a28e2022c97504e20c1c02086a5008a53ec9ac8ab2808b006c47c890523d2218c1cd8411063e0decb5140439406006a020c01b1ae605dc56d86cd00822a7c3a095890e4632a2020cd7303ce257a010c3fd0965007635e86552fc1006e00d8a111ae6006c50a872b003a010400d8d73142a4d6449a401d8036284400d8655003a28240bb8a19043a007c04186570d72283a00dcd7302ee0874040807f010602141ca801b13ea2b6c56b83890086195400e8abd109e4d644e888f90d5e47a4b2e8a4300420c141ee9936808705dc56b804312ea2aea021cd7302ee2b6c3999359008323fc4529748804301040229356803b0114023973280370114023801d2e66020c04083950c5a006c00e89071582007c10e823d13da423c559401d810602041ca862d003619540108ab3184e0072010c21d13da247445e8ac0803b087400d89ed0082011404180850c2e213c33789cd0d5e4d6447c91e92cba28e413f82bf0dea4fa200dc733010602141c4801b0c2e1a749ac890111fe4cc441f88a5003a19543378769254a5e1430e87710e221d24102846f067e64b49f486f50de6058401b8043033e0082021c041006e3d347ae80fb0be224642a6402181ea60c40038009017651e4a93401d80360e240228047003a1eb4896401d8712006c9ac88ff114a4ee44838a9703ce255200dc045008e23d4b9988f507121b3410e8081003e0084041808500862a3c00d8907047a2abc3a3801d08ba167454085812162448200ec21d13ca4a4451983d725f9006e10e808100fe007400d80e11322052c7cc404387121ccc3b986cd0086010402280470f5a26fcad690a3221a3a9c7b290071502295419c8749095646c4258911d11fe44a445288e10bea46b42ad910e91eb020c04288f512ea64b433748f5810201fc041808511ea25d498648f5843a23d4488c97513c923d639986550102021447a859d12ea010c0238a810aa249042d594a491eb195436688f5252225d4519965d27fa515247ac8f5123a07844c848f5810602144ba866e8c5b35cc10e8045008e27c447a8ab70d5224743168ac70caa22f247ac08301020e5447a49078eb2087400f808304764ce247acd7312be23d43d681e7153d23d66b9821d13e2007c041823b211e4fa4563484f843a01141478307040e654484847e582ee08744fa86550cae5f844f447d787aa479a3e1c19f03263cba35cc23b2fc11a863c486b9078d19ee13a8a988c9f1cd4a24464984622a921fbc6ab0d9a1bf20bbc64f02ee0fdc3a29891060e244c431898887ef19ec327817707ca09c41fb87513122243c485882923962b443248ab314225de41e0895914725e0ca00467b82ee0a3c10e99510c9e0c1c1f282710d8e0fdc3ba8045315a19ec3a68ad10c921aac5598ac10d421f0c10386110d961f5c51c9093212a12341d386988cf7193c0bb98ad07ee624448788292eda2b443248ab282ef193c1fb81770cf61aacbbc87e5109e5f6cb18830504fe28e44fc874507ca0e248d39890909f05dc1fb864f0cf65de40218047135e27343a29891121a22948d6857f154d1f960bb864f2ef21f944d789cd06461d14a5f47e582ee5f6cbbc87e502f228423f2c3050c9e05dcbbc8c272e8919ee4e78ad12fb61abc18296312ef209fc50a9963147905de1fb8d73139e2b44357864f07ee0104022874502ee28f413f83bf057e28541f29891060a0e248d341778e8a193c36383f700860104022804707de09d4a5f8793298a5724386831f064623a44858a1523965014b51839f156e257c1bd817708221da418581e7032a56cc491464f843a0fdc6b989f089b70fbc26d43f792ea193c47a83f7043a19ec4ea89ab13ca081c10e89ab0ef20104022892d07a23d0233dc8f50fca19ec4e347e58c9e19ec49a95d32391193e47a821d12ea193c42787e51355213e47a83f712ea) (q (ReplayFast.packedGroup 6 0xbaa6e2c0ab01620bfa6dec03b2c1136ee26794da9b73042424096ae9b6f059498945b5894616d20fcc62703f21c9a48ec10500a605cc48e448590fe1f62173c1f505ce015c242862724720abc24995569b670484bcb4daf821e59da4d0c3230e6626826bec7412805319e7f4819f1e6908fe0fe823e96b71704633924c962b2d6c3eb8b149ae7040c0494d6980ae09840494d3fa9e24632689cf6f033e4042674c61b1609338606f854087db0fb46b84cd98bd617a48c34a078d161a145034cd5807e00f401c8f4299833304c378d2299830fb4c3d4cb38ea20dc2654d5c70ba6173c2e58bde98c340bc0d98fa898bf08c463e4c5586423302625c2f126fe1a62620c74519f1215e42b9008986b127c2508034984f0cb41124c1f83fe1a625cac3c12af12c1660f8b9503b62c121cfc27507de0e7a60fcca918aa307c6308c5f0b4212546208c2716264a5c61a4c1f98be1dcc01093a3186a31043518c5523a616842d18c4b091a05d458283cd0b663af41ea97f1226e21541ff8c1f04ea605a62ac5b9160a079c62a4ca9a5e6493465487af18a932a60f38b0498e7468c633c6890b4d2abe24f8aae98b316b45894c278b662c1260bc7270a9e108400243b78666060c1db4b5386fe1d2c3b54b1387c21d4419389cb2e7a23e43c04adb84e652f256bc26704da0d82568c665319d2b3e66c855295970f6c92d91cd28ed14562c8813480bb09f4b74400d80220342005c27b0a29001e006800b0012001c0cf805d2af90a9e08482a7158f59ccb67486f8bda0594437451d81fa1dac3b389710a392b160948552958300ec0ae80fb0f712afe08a8561122d2af627480d4957703b4c0189f0955b098c1ae4a9588f613ecb7e4a6fb11204d252cc25b3015036629680d8941b59cc0634a038c8a48224f3c6a71052220c05c91f4939310b409b8034932f0864aac495b814a064245dc69d11764fda4a9c3fd2539201e47e926924c105de043817686830fcc50141a7834e2b141a0957715290d060f38952853f1ea492641a78682272435289530072265c3be89011206201c441829f14de00ec4ad8ac1034e552c52c495b92a616cc4ad49978e562afa1a0c9530682079c54a43418682256e9d18a5886830d0435e8abd155a1ad45068733053e29bc351877d1202220c55d8ac08d6b1ad413f83bf2f8a08848e897ba86830a7c537834113ce1b2413a83d7157a2ab44cb8a0d12b61c24386839b10aa47444ec8a5892b72af4556834113ce265c50682210d6a0f5c13a829f14de1b2401f8005007200f4563982712b6240447c89d90f262964565852f0f5a1b3438090a92ece3d2a4adcabd155a50144ad87ca958f2af45568997141a1f2ca028859120a256e3be86a30cda256c52c4997807a00ec399965d064638c21a0c03d0076265c35e8acf141a1ccc1918341158d2b3e55e8aad280a088435a827b007e001401e803b12a65d6c189921f09420afc52c85b92d8216cc2ff85431fe52af634e9359117722ec55e4997959e28341df97b5132e076c4a94acf807a1ccc563994511fd2b1e399803f000a1df4351921f14b12b0601c803f2f992aee2d98952853f2aec52c86a3007e001401c803d093647dc54a85ad1582240447c8883105247a425d8681053e272494d975b0d7a4d1c4f34ac1957664fc52c4abbaa82149c248803d007e16fc9548aba957b00f401f87310c412aeeb738aac956f090412180910066116a00dc01b26052ad600d8cb29567006ccbb4ab1803649d2557c01b30552aa600d8ce0954f006c95c4a2b803628aa54fc01b32552a6600d91f0952f006c7434a8f80362d4a546c01b2f592a1e00d98f69503006cbe14a7b803647ba53cc01b2efd29de00d98a294e3006caa64a6b80362c4a531c01b24e1298600d978894bb006cbba4a5580364c6a529c01b2de5293e00d9700949b006cb7b4a4980364c02521c01b240128f600d952a9473006c95b4a3380364e2224ec01b0939289e00d92728927006c2494a1f803648a250cc01b245500d600d80348127006c0494a1582b63b4a508c01b0d5e5522501c2311405283e36698409413006c199833104fe3a1a501caa524d21e6233ec6770cfa630c3c149ff8036121c978405d807601724dcc0511371020e23980828a9703d42a549fd80a231ca38ac7730e2927ee396957a93f31d2c60b482d8e6620b241ac6af106920460c9881093eb1ccc99f461987c2186220ec68f083914a6248852893a31cdc4e8412d82aa04b24b2c1bd12c9213e082884e8093119402449a78326269a023c47d008d02fe08180be87ef1ea41fb49f181da4ffa4f6c74128190d763a0835c86c71d041b149e98e82538a4f2c46b29991d563aa976293c71d04bc849df8eba56924ecc7732e752756399974093a36234a3649cf8e5e51624e6c40f21b5272e1f0978a938f00fcb3e4823849a208a4ded66f0bd64c5447a412d821e04b201bc4ab2e321f5405e8007002600da4ddc2ad2e2d26e607e8ab0922b070c0aa810f0ace2454a4f40838bce020a4dac9b522d206e47ec49b5837a06ec7e349af8816440a4d5d5d3273526863a7987c831b006c0c692e093371d74c08499182f228a24bcc17912ed25d62d9939a92e305940b1876a92d74164272905c92cb014c02a895f837206d47d0495b890a10d43374959a1c6103c88949558626) (ReplayFast.packedGroup 6 0x13ac7e74f1fa06206dc8464edd9dba06540c98f1489273c7c2498fea9e3f124c0ca8f1e9e5f09a49b34e839d02085c7414f2d833e3d52793c1871e4b0cc401a4f119e2240940cb8ff09e4307ec11d4f1b8326421231bc63721e13c4eb39920a9e1f102c8654ee39702150c26848e791ce3b8c0cb81a31e1d3c460c981a1211506660cc8f729e1b067c79e4637a15618dc8724f098016538415f433594160cd40ff82fc9e0b0ba49104ed58a8a3b52781c5ef2d7d3c0615897b89dff1b548784ac395863fe277dd82507993bde7fc819320d13bd60d081971fcd1dc6ab987709de3434c0d18f4e9ddf3fdc0cf8f4e818f029406340c98656032211fd209047e0d82770d14d03463da26f4c26d2a0d1f0e77087c3032a3c4a0fec6532e9e07f490a44938326067c79b435b86b648da214c493085239ca613d58d076e37a21adcc2706b53bae1d483cc9dd30cb41b04e97ace63a5a773c40d220d3b9615993449dc7239c7f681951e413b863e18fe29dbb3cc40cf8fe49db7079c0ed8bc29b6b3dc40cf90129b6365ac6d881931b693b56113834d0ee13b4e7fb840f1ff53b461358d729d9b3cb40cf8fe09d7f103c7ab4ead833e06847bf4ea986b20afa4c6c1db03ce2632753c6870d2a0b0a752d77d2746578a751d2653236169a750c2a5056a1a62726ce4d22013a7e343869505813a7601181909d375f2c0d081a31e2d3a661fe81d69d2f12540624e9588fa117a746c483086d1dc60b891968edf51fc36d98e08e0f1dbc38387709d131a2497c4e87ad2a075a742c40f08164372741c73d24ba00d2740c73d2a6139fe36d82fc9cf340e4879836f215939d6344980e9ce7107c01a4e7182ba058c7ff4e6f82da5a52736c5eb0bde455a561c15d1585395eb5994e51cad34c622e8d309c7f03ec71f4e69870a04d2732c62d10a5398e17c825f1cbd3986309933c9c9f06ec7cb4be59c9e43e25f1c5090a0a126422e4bb397d22f945f38bb332aa2f8a716c0fb1c59397ea3f86db276d39760d581b5036e421a72dd03d036240a2718c15d1c61396608892468a9706dc2a54e578c2a1c9a727c40f219d393620790d69c9712a46a54e4780ae09740494d3fad4214647974cd999b234fa722c03b2c0d285e0b28a169c87114cba74e41812e59ba6f3c46d084d35ce0298d729bcb37946f381b9036a3e5a673c1bf19cd38fe07a80fd1ea138d607a80fd01de3c32718c16302ae3f72717c0530202024a716c0ef01fa3eba713ce27213138ae131826906c138a607e96969c4f593c8554e258916167252ec5ef21cd1b4e369970514b9388e26396709c4309941b14e1f8eba482270ec29719d102d605a96a09c374f6c2ab4a15809a285270bc16b2d29385630a86870e4a50ec1b04e1183924a62706c59d0ab2382e47194872db9382623e856f1c0f05b42ce4e038d0e1a4c26b4dfd81f21ee43e487db0faa5a8428980bc9bf70724a1a434f8e820d3c3934df99bf2431c12790a09bf3094412a90969bef42d412490ca9beb07d49244defaa1224426f6c259304137ae2b196590a1611226f4d42d0069367e1998d9e870f0e1c1b9815b0ed51d8639583890ec253ea52fcf3314bd379e81681b31f4d37960d781ad03563e726edc19503263c9a6ecc1ad035606c47d0491589d624526ebcdd7176a079c5714dd783c2076c5964d6b9ad6340c3eb8c929687119c271891495732d0c05d4a5394a62ae47c384a91ef92ae625584af22e5294e8b78f810962462a46fcfb109ca439245ad0bf09d2138c7e6403788da00da215d0af08561c7cab8442ba7d61ea4195801d0af6370c196832f063e09dc3a88b09026a4cec21598f5297e21645a886c5163e244c2498b5d2eaa149c9558af28af709dc5c2442b8656370c00e8dd504e61a9c99d95872986216435f8b5d12262df452992f50b965cb45b3401d865600745a387230af610ac6f88b488af70cac00e8b470d560d2cabc442b86562d1400e8b47070a376459f874b1baa0cb4391831f0856243c48688c5109222944fc8371027a08ac45a857f0b022cf42bd843911be2d0439693b92e922ae435e48df8d565d7c80d86bd0caa237a45ac3850e96611c3b7872d0caa406c5a0401d8656375c59f801d16921d4449e8dd51bb623e48d295c9116a496c9428ae10d8a1af459d8a530a564fb49558b3d0bb22b926edc32b1bae2cfc9ca832b16722d1419586a3127a0cb4197872b1bca1e0a214c4290069375e195832d1baa00745a4842b12161ef448688a5065e379c46c93f715f62d043e58655168a1cacba4442b8ea2572445a975515c2172c5728dd7167900766ed8de907fe2b84195832f065a376459f8def1bce1e7449e8dd50e4a0c7c5a2872b070a00746f588ff15f64e749fb86af16722d0424994050d3210ac6f64de9865637646f48b3e9bdf1c8c963401d870a1d2c42488a506e25d241158231003937aec288dea9bdb0a045274deb95c20ffc6f4c1e115c9379e49e8de58b5629e26ecc32b127a0cb41978dd89bbb0b1c2004ddb8e46629a6ecc5b914f1375ec268b49127a173c59d8a99953246da6eac32b07aa375439183dd07c22b84b148b488ad31b042b44dd587aa0cac1ef8ae489eb13d401a4dcd8692488a6c9c2730d4a364c1cd4dcb8e8262a22c9c5930aa910663d484188037014c00d4dc988e639b26e3c2a30566))) (q (ReplayFast.packedGroup 6 0x3b4e769819320cd4c266a1983919394c1638989d8a39b47343cc4f199ee6068c8ac4c6798ce06540c98f18a60726bc89e52dd8e424b72980c3d314d54bf681187871a2547368e6839ea5eb103c87e4f5d9eba4562979d1b724cd4bc654f85a10d2e0802976c1071fe54b9e8428f1b032e405429f9158a573343c95c8d229d0f3a1c0ea4ff3a7463fca96ec725147a604a96dce2524e94b2e344868f0df54ae62ea8d02a56f06240c28a9f0a7613d2639c5c118e54aa6660913c9d2f1a243478e96a1ab43fc20790d4a54b06b4a6a52a18496095485552918e8263aa701c0050842380a74fce9f069e0aea78bc03b00723c5a944c72532ca0d8a335c66d0cd6024a93ec1f7310949e6a9a83af0516049c01a52758d121a3c37f526f8aa21204a0a50878a4e1b3cb4e95ec9f534a4c3d84a0daeb628321dccfa9035e0ee27d4d08703723ea2817d26f1cba40bc0de902ca4e71a2c34886fea4e30444b6f98009a3f347c86c4ebf9d7e3d3a833d83d20cd49be0d781ab20a149a68b481b520c502d604b80b49f8b3f140d99050a4cf499c5ba5157a2ae068c7b7526796c617545ac525f823a28aa92ecca91b0a30042eb8d70a4974c5428c52358d3a615a919ccf502f2354a918d113026948ae3a48d848c3b18746a94f1382123c4cb9a5229a4ca62e2911c1371efd39de73b8b66a42702acc788e9a813b0424a6d409b813a026c4565201b24a0a340ff835ca1131a948444f2184be3c826acccfd02f235628a6cb47229a2e0a8fdc72b288147d634582fca3e31d14aa38768a30f461c60851efaad257b437f5183834644da8c0d1832301479e2d993a319e946fe2ea8850a32346fc8c84adb8d4a2b6a8eec2832fe9475661f85b31605473e4858d93a3961ef46c951959db62cfa8c4d20903ee0be41465181a31217a42f59180a30717948c14c4d811e3132506c6e31419463e13e8034a31346242f8918ea32346442f49194a38f0474c6c51bf8bca46fa8c1c5ed0bde460a8e0c7b122b128363768109141946fe2f69192a3572d8c5968b3f13422dd2896d12d1a41469e5778af30cae2bc28cbc1052449413e371904e89df144c277518d8d5e4a228c5c6890d1e1c028c3c179179545d61f08b74a2e709dc691516f86ca643490444d1a98e248c268514d82f22e1a896c1791b4544866a980b918b9444e5ba8f3b82f22cfa791cf3b1fde06547914f3b833e064c79d51018d964402886c37f19c5440686d98689c0b1a343438e050df5248e0828922a1c7595c827c6ed0d313b9e29894ab0c8127364e68ee730453f0e24584870dfd3e7e7cf81b503663f0a7cfd04f03723e7a86ec6cf0a193d4e07d80f51ea508d617c86d1047208d49db50db8916121c3814dad9b5a09dc69b50d398d25d4469950c98d2628f42d450bf90b25baa859c31907a142c63669290862f06446f24315862a0c5c049431b865a0cbc1468a9686330c6418d8092a1430ff4c33509d955e0f2a84bc5b1285542561ed83e5173d424e0eb83a903a1035e36880d72899424635184daa11f4694950508d8d5a6202845c3d71101422634e8b04a10300acc77506187ae2d22796cf2d200d41769be82e087db0fb46815059a39e534c4f850319fb206b48465025815e16a280fc18b0795406e1c48bb4a027409c0cf8f889fc349f42f785e523193f567f0906103663f52808c331065a0f1a807cb6116ba05e459d5001a4ca3fca7ffc09f13793fde20a8465088d087627c8c1f04393cb60cf8f649c9f3cb47fc4dd98bd607b2630cdd918c206dc7274ff3a9b60314054c0a90b513fc6404880b0fe64c44b3f8142922f045448b4feda64e14127c0c31f003a37541ce4f27a86a3d2a683cae916c2174c5ac4a239446341a78ec72b27bd28265798af702f22b9247ac725141103e607788f4806f03e401b49bd81fa26f255fd41b1f01060e0c18f26942f057450b414d81ea0532003c0f5000d036636780d8957b03cc55e490782ca2afa08fc11f120d245e0ab8916815b02b478e44d582aa13526cac6cf1b2925460e3895095635b2c5584feb893263f21d8c3b1282d3fa60ad986c96f71ccc5bd4085881e021251dc73314753f9e1ee93ac951b1d745464a778e8229da543c741150d3f8e3f988e29fc306dc0dd8f9e85b30f8c16c4fdd87b2501a7e7c3a908053f36584817915f53ebe86f903706d2432a787c1c906730ce478790de956f191c55b4335866a100a7d5c3ab15661c9a686c5ef1a193e8ebfd937d0b493e5e34b820109393c7617792309d5b3ab478e4dc39b8625a27cac3e52a893a1674290c9081a44227c6d4c72c665a4cadc8491321d35b6b498d6d2b713e2e0ae812e9f0f3e1c0cb81a31e753bd67c58ef5201d3e2e77a819321013e1e7c2819521113e06a708243065a0d72789c4cd1e253dfe61a85a6839f2c6c0e74f1d9e3a068c80f4f7d820a4f1278fcf1f035606c48314e9da9123e1c0ca908a94573a745154f339e6645d2511c1bb036e3e8a45ac8b5144642fa7bdc3cd07960adc1b04f5d834240527a8d4db03a13d3607a80bc9e975204c314f47989647127a1c3a927013d0607b80f921cd3c367868173246d3c3691b93c106c5376e6ed8f0d1fe11a86350873907953cf629d85a28d431a841e54f3783964e4a766d0231e6e06dc7664f37837606dc0d08f8c9e6b05740b190069e67) (q (ReplayFast.packedGroup 6 0x316c61f91d528d5294ec73946a86833a94931834089b302e47c48f850f0e3dba1a0ccdb0d563a940c5834108672ad426c83f908664ac21a0cea519b646e46b7804319a60d042d5813514a648cc487890d105220fc09a83850e72154c0948c291892313c6384c299852313e39797c68683010c1a08c4f261232746af83e5211e20921a0c18b0e9e48cc487888310520d02624d839315a333a1a0c341183a322c64986a70172123c25d84210e7217042a74341b0ee0d04c1c83071fb6333a1a0c6ab185231241be834118ae184436585c1306e0e34be04cd3831646dc3a8923319a6243c2ea88292612313a669c7511892334c649911386fa24226b7cea50316444c66dcea519b6062c3a8926507a2062cc0f91b72466243c486890b105220fc3de922b1aa235bc46c4d519aa260e46564cdb9d4a062c9328cdaa46761dc8ebca6b24b5336e752818b23ae336a6b7c5b3199e1ccc190837d24b1336e8e08cdb238246e43a892331add47060c58ab509b20fe4bad8433886647026b7d87731f2243c486890b111221243de924d19c635446b78cad1fb64b5c1a0848f060a0b346cd84f10d96143c3d89798a49b51aca158ccea46717549b781d907f234e466992331925336e6c18cdb1a863274919c733135548ae62d8c2923aa50aa8eec3f903b14706250849f0b8a00d2889c3c318e529ae1e981d9831607645355101a2aa412c2b0915c904f60e441382d6a0234d1c6384ed58caa201a752d3a31daa3a9469191df25721ce402185c10a9e154c09493db1a06343c67a86ab2af204d451a890d107e3d2c66390af06a630ccc5c80b92b460e147948f5f0ac63d6a7a5c72f07125f1a66fcc710fae337a780d34719253a9678082c71daa348c687874f1a4228b451880431e961d041f081350f621cac1c297810822078c0f2830532d23a9467a86a30b6646c494391fb288623fcba498471092095c7bfc5831ef315841944f4b9daa331c1e592f69e033b5463d8d232516242c3de8d21026a46c49194b7b86fa2dea76acca714e13a962df926523ba503c53d4ea3987e4bfc189827b04426392702cc4f04562812653c17902692b3e35286a30d3a307464591d1194d29c68b98134947b16cc91945a78ab660ca0c6ca7b236d010ec14818d14e206345fe8043167e04d42bf972116e5010e0218739031a1704ab040438086063418098292a2600848db92650b4616a47f992250a7e1a5c250849f14be169c1ff80e52a0e0f341e581d1149e0d840b682ab25b5169e0c6830103aa03942698efa80870634c148a71008501761ee8c7a808704d43a5818d026a544ca8383011fe64e8cc14805d0b4e0ffc18e8a3d1a42316c6a88cad0d4e02e41838042947b0f3456793808b4f01741e695132a0e04d42d38d21070a5da22d3d3a3026a15fc39585a723aa16ccc4b8cf480bb0634737857f026a0c047f98175147a0f4c1ff805d1a4232b4bf88385064e214c3eb8849114a366c1b8822b2fc21954383405d831a15fc09a830130523fcc7378a3d07fe1b34a898acf27d21e84120872300ba38148e9405d8d5e4e8c18098292a26489437d8e95091619bc02e92b6959f15fc3cd8acf0b4238162d585a6959f167c55783cb264928f6a3f84d330f2474c2d585a71a42366c656876f870a1f5a2d3c72b28f623fc452944489a71abc189827b0ede0afa0c6c1350afe06345ba85a70d56134c97991132af20f04596872f2489169e0c68b75026a15fc5b9872b09a64bcc92244d3826a06340c59112839f1b2c3af418d89a6063463987b125cd063626992650602544c0c68f01039e2b3c1e183c11d460c740b884d90275073e2699265031a3c048db83013052544c5678b5b0b823a8c37292e11daa169c1898403039d169e39185a70d2e0f1c18e8359026e3dfc51e8200839f1aac18983c5271e073a567c7b11bb614fc74e418d89a6499418091b7244a60a4a898acf1d463d2c3d8818d21b6376c29e853b1c0a032c15b8ea51a9d3d2e18084d324ca46dc9128acf1d46544c7a54ea396b6170475190669e971ec41e683cb1bb63c44bcc8741056e14ec752c63122013a0e3899276959f05c429f92db0b4d294e3a2922a89a7062c2694627850a6442269c6272b6e134a313c18b0c4d28f611c875e8c4f189c52986ab0e720c04c1495130b8228f40c28189249a1bd47a58acf1d4a389474183c69e97150cac2817106b20d3476a850115520c7427a8ee3afba1d7a712cacf153e3a9410c96d68c4f294c18098290d561ce48ef85c12746467454f8ff3244a1a5c34792db24ea3f0c0b981711d4a155c31382bf078e40441b04d4b87c245ca529c18b09a70c047bc87b109a65b941e68f7303464702269c7b10d5e352c7ae8b810a8656140b88a531c4a4b2c2694d4b8d5e1ec4a8983cb0e82294c77191d125924cac2ab84c722021c02529c7b102ea0c04a6d8f4b1702150c52994051aa633d46a893dd1a954cae5c0854302e24b6c2694f79860214fc3d88f792dca0f341ca4f798b7e60a451e859f2eb605d409a8f791b46348c6a98caf26271a8cc244f79b05228f42cf975b0602536c3d8853f2626100c7bc5325ab0a3a6a980c72b0e8a4c049ef4ee39dc63d2a0c6c18d264948ce9d19232a64b3a7474b85a6a6370c7c8455313b0e261ea986c6d106265e6278dcf1b2029419e473878714bd) (ReplayFast.packedGroup 6 0x1e0693593a302ea46fc3c088178b6651ac4e588f88f0305e469e439f946a20c4a3d431b86360e7c652817919410e7e1cf8d671b1e0f5c3958753274635221cfc3ef24d64e8c0ba839f10b2244c3c090911a8d1e063a295c886370c6c9278781102d1e4e182990686371e4c93593a302ea230c1eb831a91870fbc8e6485190aa422a3c9c7931af649ac9d18175262635023c9c2750e9e1b1c1f795c90f26242c47c91cb2b2a3ce240bcc9b02f2325a18dc8cf10aa09dc18d47818baa565442847538b663a0a16fd39519f616e497c85530b66467cad1917905be45ea2d3d22f08bd035e19380d68b0f0f54193926b25f24e8c0ba848d2fe24f6442c8709120a0e843c082750b66323206bc0d72e41156e8a391430ac2410a269c65519850fa613b8d8e873b05e46c6436d82f2351a1a0d9011af10c6e65e8d5b04ea1b242d9930481af60ccb68855d108e27e2064c0c90042010c5b180c9167e035c5b78bfd026a2dcc395877727462d3419383d5070a46c417d88fe81af03243ac8df1008603245b18b7301ae0f4c1ff8b19064e4d1c4298849026a1cacb90985913f1035ea3f80c8810b0f74413404381922ff4021405d86264bfc502975b2d26482473a40438192008402e80851b0603240218d211b361d4c09a838507aa0c9c9d1834107fe035c424837306e208ac50283cd226a158489c40d7ac521c841ff83d5026a0e14366885310c223fc99d8411156a0c1435780d73262134a17dc75310922294bf283730aba1daa02ec0c90042017216fc5610abe415a06cd45d241e365202ec0c901b204d4395871b010a010c16f91d3236e16ac0ba877f11fe23e445291e92746017418d97f11a1d01768db818902ea126c09a872100ba037cbfb975b079a0ffc390975b253a1be48278e632312555202ed7f10d7a0e1467a805d18f61b0cba493b9104e195468d87cb18650b7e06480d9026a1cac3a1871b010a1b3402182df05f6343c1c296d107aa0c9cc4b8587108e38141b842df87fe0b7a17dc13527460c6c1b6890111fe0e7417d8889118a21241f48d030d7a33d430484410d822a9424789d9045613cc13798d487d31cac5bd436d8e561df48d8882b0d3648d467a8d4d1a723a8c6558ace85f71cac3b9890111fe241446288a510c60e741f48d030d7a0e1467a86090d822a94c2389d90456156c13782fb28a60c141b6841087d31cac2d39846873b23e48f48901118a23fc5ad839d07aa0fa218dc13507960e341c290fb21fe15842af903921ee2c6c907855482571cf4c6740d98192021402180212c5229bcc53812b05be126c06c87410d9a1e84b148021236e3fcc0c481cb06f2570402c8817241e1be437687270aaa0c6c1a68e9e85bf0f4c395874b070a35ac2c382df07d30e143958849118622941f4876a8b0f343c6bf87d719390fa61ce8327224e60ca1cec6bd0c9231ea095c0850e96010c1e58385071a43ec74890ff0b0e0f4c3958773035204ac16fc85311fe1dfc0cb942123cd04ae41f8849114a273c095946719f2156c16f40858192010c09a839d1b061d241f483850e821d64a2580212c5251fc6908cad155e48541e98327268e16a4196885323d2072c9e98a7b1092217420d8371082215541158349069a02121f4c0c900420fa220ec6a91a390fa6064838d073a338c09a8d2107965dac1ff83e8873b03240108043019204d41ce841c96f70f54c1983272e4215744fc439d8e821d64a25962928fe0e748db92150312072c527845306f10e763ac947f07a61d04395944b0c222abc90a85a90b420c7c19681750b564f4c3bf93db11fe23e45688555114a47a41a4834f069a0e741c28d1b21ea426c30d9748883b04d439580c90eb258a4a3f83d316f61df43bf86a50b56474c2d093a3083a48d48ea94e10cca3a025bdc8ff11f247a43169011198d18b6190862c96b73c04681484b8eae08c41ee884b15492b16562833e87d334846718cad221a0d0419383e91cca4d1a2c3ccdf198d0d066908cad0fae366a064c0c90682161c3558b5b172a2cb25adc587068203245b18b75008646e45ac9261121a20fc39c85c10aa604d40948f4a93830f04468c32b15f10d061a08587065603245b98b75129e062cc4197c516322c0c36386a5260204d22c3c0c924610d060648b7316ea2d8c3a78b2d0b0e0d044688b0316e62cb439983d1303e2c641f098a491a303248ba80c90e662dd41be832116c61d3c3ba81a923724704933923330ee18e4486890b283a03ec41f87bd0ce60cfc3bf88b311c1161e0c58341819246ac5b940c98192498c75240c986823a94021858711a2317489089c12b5e0f0406497b51ed632bc09a83071e9e5f4437a8f710eca57847ab49c19d4a161c0c58b5b18e6010c75283411b0a161c468912119ca062c3c38785026a5fec1c4854f24524f6c7d4838d1eb62c6c79485631ebd23467528587104b1aac1e195788c3b0e1439789c08b0f0d047528b7b1b4631746a986a30ee618740c591b71ae2123c614832b310632bc13898390d92209441488d11202161a614cc5d1b4633941e89437303e2404657882930712dee1a08d531d4a368c351818b2f8a33941be83210f620e345bd907886833a940c5926506823a943a8832b0316620cbe28c29078231ca614c18b236e48cc487890b10521ef455a8d5111b24a042d98c8a956b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291e15f9207040129161f08751263231fa520d51d1aed28962f8914a944305940ae900c943b04d46728179198d282e7ef819f1e5528160ca8f6a93df3da40ca907c8afb17c46e44509a01a067c7b5421d91861d6c4df90b10f52629c1e5838d043a168c0e48a132b0a281210ec8c30f525b2c86486cd0eb6629c858984d043a15f446190b10eb623c41c683cb14390876b6590c90eb6629c36691b7093607240e58185031214342848a130dda14f429d821c8afb07240c2857d142611f429e98b51cc2282c22d93390dd227ba50eca5f25da3b4a502ca0503ce39a2502d0fd03423fea10ec21d316927ce0cf8f6293df1844b8294eb0e4e2a342cf8c1e91e32c6c29f857891db11cc2a64499a1ba14147cb8499093a085caf648cfa2a6158c82448c7870a335a1afc10706be1302461c1e706d910ce0c58432917305d4bf8488b8be2453a440c2032e050fbe1f790bf1101129e74a84a690a3512c36c849b0d3209f42d48e4314f5212e1fe95a90e464fe2418c72f16a5209e29392d90d9e09fc93f8ab31c060ac4c85481781be4bfa3e0c18b25751e262af8567208d1e06029805921b91dbe1c690a28ea71d4c863476daf82068c0cb8f308ea706847fa471383423ff2341c6832006067c7b046838342068c78a463bae963d5a31cc8e707523dd2269c38509a5161e019845c89a70f7420844a7a5f611821d0c3e122790b5e1ee86c305ad0e7646c947b28d6310a1b6c21124da03221a0c18b14722be218dc6ab0f5e1e22108c0c92aee084217dcf73032a421216fd5a30aa9035e1ea80d685b705aca9f4211842247dc064421181920c6c3d698892a1a4a749f4871b0e461d0c1e982db0422345c6858c831a661af4360844104620e1431e884b1182231c462870d064222e43e0884d11e2332c16b837718760bec694939505be33f217dd4050f964f6c32a866d0eda09042b090bc85bf195c34f876d279616e49b442118422328c6c6876f1b1508461e9939505be182417d8c9913e632ec64786c124d616e40ba8a9f2842180c30088550b362314c6f8a5511fa64d461182110caa3a0465842fb8ede32ac6bc42df87a636a465b8ac91aae0c9c1c2934710aa214c2dc882910922a7cc1c83710c061804632822b0b364bc41088a5485b71eb494e83d331124fa4a8686cd05be0bec63c86bd1a0234543648231070a1cacc288c310d5e0d0467990172b5a0c14903865505b6430c27594a886831cac1c29851186208c43a1871b0b6646c445b890111fe34444628cd10c765f8c66242fb85f64e541a0872b06da1dbc64483270b66565438c436d9a8a1d4c64f4341994236246a386c90c120e7217dcc911ac61dbc6b042df8f5a4a741e998890e461c6c9f4950d0d9a4e5417d86bd06820b7c1b686a30b6646c44808883118a64d447e8aa50caa317c35498cf0df61084c94436d8e56110463a838530a2212ca548c2d18aa195432b87cb19ed0b7e35e84410d824e546408cfb0462209c35185b3154a30e446087bd286e1e0c9fb8cc90e1a349c42582df280a08841bd854306c10d0663b8d0919e21b0c41385b3236230bc45b890111fe1abc68288c519a2134c9ad42fb8f5a4a741e982fb01af1cac06b42fb8f5a54349f4929d07a64e5417d83410c121b04220836d0d4616cc247839d13de0c9c93585b925f205d495a92ef153e18048cf83a10c0616642cd91452332027418c983f07950e7613a875313b21c34428436d995632321a0c773196a355413a86c9268e1a8c2d9848f10b21c4c34142fba72a0bec64b8d751a7a1b0c351858685f71dcc395834106da25d447f8327070a0bea1b6c76f190d0d0664a801f1a750c6e064831b06da0d0469b8d171a1617549ca8cfd24d616e497c84a7317230ec1e688ec86830c6c6d6831b073a0c6c1b6834107c21e6448591cb272a49ac2dc92f9094e05e486944a78d261a5c34481890da20c4c9bd8a9f140a072c17e823903ea1d7c84e964086db0c6c201836d1a6e345c6858c8331e61dd41f0874f0f32175448789131d9e218c699838522124e54a4e8cfd1fe6123c2dc8f7722ce12bc253888b059226221b6c31b1b5a0e741b6863924d605d446146399af2359464c87493122242c8e59595119d0db60bc8cba86370db49ca82c7063649ac2dc92f90d2618e468c8a41148a291c67f8d350eae2a7c35185b30e560e14a7d88ff120a229443197490ed619542c285830f020a3c1898a0524ea0f4c04e84111ea6095ca8d478199fe30f41e698b91ed918e631c8d0119e634543a883e10d8a1e0231cc6390d4616cc529874f1a122894395838529f60f8447f92872f0247eca21884913125d243b580fb04ae078c7bf46398e9e33ec6788a21143a1cac1c286c50baa0f848f88639248a61cc07d825703c6160ca8d436d863616e497c93a308060db46428a4719fe34d41ee8a9f0b660e1489b9107079a0f2c1a987412ee62abc712864528350db69d198f306da31e46798d150ea20f943c0c6a31e390db63a7836d274633ec6788f95070a17548849139071a52741a98ff320450f3e15f83ce87d3085cb6b436d8b6651ac47c91a524c2624463b431b86364e541f4881706d90c6e3c0831b272a49ac2dc92f904ee20c2502ca0504720172418d77d031205d456c8d5b153e16ccbf88859120a50dc9fb8ced1b4a2abc52782191dc5) (q (ReplayFast.packedGroup 6 0x55fa62ac6ab2b05313e03e807b2eb131267098193033e39249648dd0987b50d41b04c35a9c23ba411d49cd8d9a2732613d5a31bb5305ea1a8dda96b7352c09a44d5a90e1352564c6910d16471a10ec68b04392ad60b9951307252ace9508df6952f1d14a0442238d52088a523c74b0ea2304a512ca250b5e16c45ed4a2597a616cc5ff4a1d8056008c0148281152d281635786cd2f7e0424afc49ef899657324e6c7032a421c0210ec1fb0439263e35694f492ab35646ae48bb931e22ec4cf48c781120234b05483797162e740bc8b988ee305e45de4187984e061c01a47138e8a55ac3b54597ad263d4225bc19f20310ef62a2877080b70e3402d40a987520f1a02dc05b27d602a2159c03b007e4072054c0a9096e0f44158805b077a0acc58d8596896f0acc02a8341077b016c05482b316360ef41e58f1b072a4e54c4d43bd896e02a41e882b11186016c1e590a105662c6c38983bd202512de1598b1b0152016c3898f1b072a3d74734970f096d0ef60c583bc906b03f4b6642b38566230c02d88278b22148e2dc860085670acc02d80a90a460f2c1e882b10b2f062c6ed45239186016c2ac81a9072a041c1ca8f5d202a3c6c82588e329b636ecb8787f90946450425b915110f611b407e85228567230c054859707960f448498313252e0acc29f88f10aee1c846e3928f271d165e413805b0b2e56142d1482780b614fc2cbc59722051c4e9b58f2d2592440a0cdd085202a066c8ac46e58a7e44a21dece692f5e173c8db88c681531b9402d80a918d60ce2054c6e50796016c1de8ddb1e2202a43a943bd80b6230c58d81d321260fe43898e9d11e214fc3ae8577077a1d4e8c585a88e2765ccb4946e580b64e022cbd15d22aa17a47344595ae1e0e521b3c3671cf241041b590b68b27402c0cf8f68896f45742f5915088b711ec24085750e36164a227c19f20410fa64558f10874b30e4610867b18c50bae0438ff2843b087411d42ab8d9e3f4438042798d5e09e2154c4eb0a3109e622d8f09043b24b4121405b871a0aac02d82a90df2087446182eb04f20e943d785ff18d616542cb97a521650e9610e805b05560bac1d2958520461a0cbd78e690b9e474c46343a59186087402d82ab05d609e415486f5203e1e149498b1b244e15dc2a793a300f24a5c54f853107d20f1a175c2ab00b60aa408388fb29b50aae2dc821d0b821ec202dc5a300b60aa437786e5043a230c1758a5f20ce36c41e883cb1dca0c4c3d885f7096e01540a481472166113c15581d522ee23d49c742ab85460aac1d28a47186912de0e885771b8e4e3a175c21d05520bac02a86ef0dca4324228c107096d0bae8ed81d30e26074202dc8c3043a0aa458d91db03a60744389810300a614fc2bb86ef0dea1be437285590352100c3a985e3259e1c843ae938f05d6481c26f80dd08a20e9c144827f0c4e00d4b9c8245021a28140b2854915663354564861f00b6190c822475385522c6c8ed81d3043a230c0e887130a7e1bd437c85590f621e1c4f78a25026a1524559838521f640e476b906a8e271c4cadc9693104e100a1b3ce7906d20d9c819471392aa547225bc35f2f7d116e0fd984484f309e441b43358d5630f2154c33511860aa462487af0b4631541c6821d08b61a0c7ba83e12f5d116e19a88c3055231243d785a318aa4a5c8e9929f071a0874c5c9693013a4bfc39c8553264e273422d8713156a1794660445b96b639a219ac8c30552168c0c285a10d1e1a5c94b8c49253e1aac10e83d303960724201833505fa4dec1158a9f047207d422d8e932345116e1c687af18aa38c40ba84a10d261a3cbbe91d33172031404e94fd011650e43c2845b0caa1c9c2bb87430afe1d4c41a8ab50bca04d450e9173096e486435e4ab58342401241ad7af118e12dc36286bd24b6242c8e597f08ea70e346fc8ab50ea6400c7db9125223220d48884ab5918e2ad420790ea9253305c2a789290aed3126154821d118616842d192970796312441bc8371d3531262508c49189e1ec262ac8fb23a62c6c9139585189a15dc58c8ee70a9d20de58d95850aee2c643d892fb0bfe14ac41b4c4f8b2222fc2ff4c49a44e561404387b129b630fe29785fe938717b44e14c3d8dc62b1e0848ac6985f4324a428a98855317041544b5b88065ebc46383e10b9e458a154c21d0552167c97c87b091ef103c86648358bd600ec7d647c389563b7a154c5c111860aa410e883516360e343e1840f1db920d62d487b10bee17e42bb857911ee49d2154cc2f043a230caf89693106a1e1c1e882b705520f2c3d885f70bf2424c0ea8149074a0fe492b94d1093e128493a803504022adcacc8298906b30bcaf8821d118630f41a08b5b0b5246dc24f94fd148220d4b95916e987b16a4250962124e927ce4f99004985f4e5410e929f0f6130a68ad90a7227e49446744c1f8b52432474b40a9815258825bdc16f2d0d23de3ae847f11ed222e8a585e911152d6e9328aa08307060ca3742b985520ae434c4b53aaa200d258cc71b0af12be607984e90a312b660268fe8959f15b43934ab5956a3cca463c37d118d2ad627184e91f952ace55a8ab3230a11c48b54ab588e62ad2564c61f0a9a013c8194a05940a41fa41bd2cf0eba20dc22d808f244d0396072828d05d52ad6236847522e12ace237847722d9294e83d81932011) (ReplayFast.packedGroup 6 0x3356002904e99a700149624ccf800a4632268c00509a1332e00298d8999300148714cc7800a5efa662c0051e8d330e0028ee499830014c1b46d3800a1b4a65ec0051b95312e0028c4a85cf001417341f9800a07e2153c005054d1f3600287cc8ec700143b142af800a0aba491c005124532de00298b4844f00141134cb5800a353a658c005256132a6002921e994b0014c1d4ca3800a5c1264fc00530d53276002986499370014bf64c99800a4872649c0052eb5323e002929a99170014bbd4c87800a5bea639c0052ae531c6002967298c70014b3142e1800a0b8262fc00529d50d5e00283568dcf00143734c4f800a56ea624c00528c530ae002953c965f0014a8546e1800a1b82260c00509812c3e00294f8959b00148e24a89800a48b2542c00523411a6600286988e4f00143934a838e8208643184a7f882a111a519c17916a1285634586910df527de0a981510052021c07143b1800a0ec24f1c2771799224621682248b1b22442c648f5893e16a20e2c1c51415061eac681868fcb1abc3f248f197ce22de3628c7e90230ea47df47e5a7e6283c3db47258d5e09ec1898ea92e851c8606b8b248ad71d241c281410ad60dda38ec3df13f11a5638f872311e21552349d2210d1b0014081905c8d0f038c630461b97e649845f34615836206dc8154613a05e06c472e902c8c232eec1bf8c128c1f2e442ea8b8e8773183c0de83b88c1f0ee40d881bb1f4d169e1ed8ae48a6728e453183ca8a3f176c2ec8b56896f12dc7bb44ef856a5ee21f7c6c707dd11fe8cf85a688b7421c381442f891e13ba16ed90913c5087616e821c8847121c22d43cf832a4a9205ac0ed01690e1e35788f485430a8493e4351809637f2160c74b070d08be0ae87e4845311a450a420f88c6108a0afc4691bd5036e79d8134806f043c0d99246800b1a4c2d080050b72313c02c80550e42183c3089253305210bc5448a7f15062a1432b963c800b08a401b86f9041e036c0af8037000a16e477c81352bca3aec76342299d96083e01b80050a3e036c0af85b9041e1be4b028efd0269083e01b80050a3e036c0af85b90e421a3477c81352c0a1e1c3d887a7041e3bac7e4420f806e001428f80db0e421a340af85b91df204d4b0287870f621e9c38e820f06260efc96e840081b7057c01b85b90d1a1a4c37a86f732ce11fc2818ef90e4215d434687a101b60324631415f8a7e001201bc5c1006e08a40af800518e21a5434382c1190d08a600285b90d1a057c67787210e4a1c743d887a704520d6458742298e421a343d380370d0e1a54392871d057e317a0afc037000a1a4c0af99690de614fc2d48c73159a32620afc037000a1a4c34a86871c7a0afc30d85a8806f14cc002c22906a20f3c01b95f3000a08bccb292890c265874307815e8c2708bc944861482bf323c59740058b7208a41a880371d96001421087210d261be461587b1314e16a448d8c98806f08a4c50872502be0d8401b83c70c263f220afc229006e0d441e7868d0d0e20443c3815f0df520461e78a330c37184c1e6403784526284392803706c20014210860f079e083c37c8c4932f262fc597420f845e16e4390868d0d261a1c37d87b10b5231acc53403784520f3cc508615066e00dc0afcb4f02bd00de117828f06a208a42dc8005007e1084390868d0d26183c34386110e3a30ac37d83131b4e1ec496e85a91d625c54aea98a7040a38d464587c71032083c01b8e45234e383c0dd8dd2841f0014ae889f70c36083a30acf2f02bd0d46114860f0c2a524c1a883cf0e4a0d8c30888b72e2e22acadc961b102258745978b311666195c763481184d24d9c40848b78452183c30a949306a21c941b185ab045e0e34b0e88b70452183c30a949306a216e43928363071a587402d8dd6879f65b40af4351992608a634a8687079e0d4464d82c10452321a64dc3cf0d1a1a1c26b86fe98bf3bacc0943518b720f3c62f83510e3a4b743078611193657748d381e12c19326eaee860f0c22079c0ed813517f6195c5fc4c5fb2d21e1c343868d079e16e437f84d70d2a0afc39087250e3a1ec41e698a70752604a26bc1091fe50f3e1e799690de6183c34a87250d0e185462f82c12be636741b184d698bf183c3088c5f04ce19bc245815e98bf0f3cca687210d2a1c9438e919b30250f3ecb487870d26183c3088c5f0b52057c309848b2eb259e413383ce98bf326c307861518bd326e392949b06c216e439099690f0e1ec4c5387250e3a2c3e6359812916f183c3088b3516662cbc59888b706262c3a5a7c10b090e2922519c00508421a5439283d11df638ac5198e1484531c943078615169e08a2408d62510210f3e34a87250d0e0f3a519c2690e421c9438e94a7292228ca5a7cb4f246d20467008e3b1022378264cc00508423adc6e0995f1bc246ec7614037800a3bcc01b8dce99274b247e4451f84d2147a647c0051ca6186c7634c8b82ba055c6f943cf86c20f3a644c10d029d321e6438e7c86a3001421087210c1e1c7413283511cad321e002860f1b82394c70e8ec6969f001421086870c2a0994a1d44d79d4e001421086930d0e135c307995f1ca62d3c593820715f931ce002846d08de3bb2638d5eb2c59318e6548f0698bf0adc6ce4c5d84ce0d72534c5cb0b9e29a2309c6930c2a184c0c78a4c98af04844ad42ad855a))) (q (ReplayFast.packedGroup 6 0x5a14119847721ca18cc02390e885ab03d4855804f21e2025c16a966d0fbe207c119836f0c6618dc81b804721d2059454e4db1965a174c59b4dad81de492c07c4da7820a3e8a6d2c055029e00bc54f4da3891235a26cecd7903d9366e07a80ef1eaa520c7d84d8b82ba064c7ff4d89955243926c2c54921c12a162dc8600919b2d0cb418fb10d43128cb49460182b6168a17bc1d303a2547417882f7161d0986b498fb0833b3d040ce8099095e532405e415ba1da34fc0f7815b1ff2090eb3a90d882b707bc6bd86a102b6090c1308205206e35e46ba8ae321da04b43f4880b1a1a439c6c290ee84c335d46bc8ae302e6437c68f96751ff22a1470b9037025a0dbc3f490ab1016097c55e81ec848735e46bd81ef0d42056c300817321da43bc1218ff90a8a59d44668dcd0a86164470b903702ae347c0e58fb104c2202c40a8393291609b477f8e26848735e46bd81ef0d42056c300860321de090c6c2c15d0252056c0f786a11af643b46bc8741150a385c81b891f025a159c3f490e5101609847d884fb1c352a163a085591509180659680c90e8215643008ff9150b247c81b82050ae2437c6ea87268c0305cc08e88cd1b9a5b6c2a195232e663bfc5b6415b8d4207bc6bd90ed1af243a42f68a85206e361487786010ac22cb4064815b0e823fe46e691d31251361687690e90bda35ec6bc8d8a950b43b487485ed0d4207bc6bd8d79040a2a1486f85591b0a1d046ea8c4f21ca11a46c48d8b8c022bb26c4d0ed21d217b46bd8d79038e3ec40778db69b0b18045964abd81fa03bc873801b1f612a166d9860101911a8619b8243871a07be19c81ef066e4e041d486a083df35ec6bc81ef21960e1457941ef86724e041d490cb02c635ec8768d79039607247d8903721de03bc13088091016205454293e92a1a072481b838106d642aca708243213207bc10493eb051e3baa542c7db21de0dac20190ab058e0bd44f88abd01a23d54873809502122a126c1cfcd161935feb9b87269af743b40cb906903463d542d088fb0d121a3c04e87009af34e5c0d490ef037606c40de8fb120d2437c09093bd01563d0c0c84d77a86a2cbc7274d7582ae057481b94351ff135be5978fb09ad704242638cb4927358cc9bf8c93290522aeb1088ab13de00163578004918f5a3483442618bca03e2114c4a3032e05d4135826d2196058c1339099007a0984855804f048a022406680ef1272231c0658228918f065c135826d2196058c133909904c242ac0f8828f1ad6091454881ed1eaa202c4638815066e08226b5c26b1a7f179487749399f6241a404f8ff9067649c2114cf55096243842a190e90bda24e4114880921ca1f6c20d85311a7e137ca6b422988d208a4b5f854d206e06a42ac97929acf3d9405a8fba92d725ac7d04d658be2447a6b1c5eb0bd2445a6b0cf890bd23e0a6afc6ab196135760f38b509ab71b4452a83150e0135662038a0f05f90d961b29922855b041c1564d57895e06026aac80b0fd25b721a8c097009603d401c83512d7d13be0a08d0488a330ac3e9435f88a20d7c27742c181ae0b0221fc43f0cb2528a6a8d3fd19f1135626a88e29a87079c62a80431319315602a9374988b1ce465b4c43ae7e31525a5c3db13852b166228c4301ae30b24e1d2190afe0c8ca60883f0e5e0e2456246719696270c0ed8bd0827f0fd43a8873306420df467f8d4327ce4d643be867124b62914486813f107e212496a833f25ae076c12781f104161fbc7c54d4387ea1d4447f88f910924694a3381b728b533fe1be87331fb61044338959710bd270e4e185e306da2d2a591c3f30ea2623a4e1cd4303ce2d2a160c27525d247a442e8859120a214c4528849064e0f5c269872b2e4251ecba482c106160c244e14b1fa7ea33fc0744ae195c22c845918179163d2c866a88b2127d6233a6a8cd5116432b841ea83272386517c58f8b212da25c84423857f13f204f45094d53908e15fcc4a89f89aa31ea4467422da4d608b42dc8d4fa4be154a693c3dd1a4d311e2d888d88fc71f8c4f847878f0e16e43d8460f8c1e17642ed8c469a9b35f49a84d4b8b421a242d19585023a35f45154d499f0e489c811445da8fe5a9c22e4d2787c2349a6a3c281231d35166a28f93035a3fba6a2c1bb03623e3a0adc15b021e539a69ec72b2b4d34ee368840519de42049618dc5006a1adc3ae8c5e99e333c478f49cda1b6273269cc3e120c22c8a69bd169036e415269ac3d516912f8e3678be28c2740bc0de86129a531d04bbb4a898d5e2a2267bc7ad19ed349e1ea8c848e131c248da4d1d99264dfc97f4d19852622b2689c5752dda4b7c2bc4d058e96519267fc0af0d3133de2958604946728cc59c4cf387c251ca502c6cd140a62da2cac5951e352c5e5be8b4516ba32ac5b348cf96422c7c58b80d715c11e2657980d715d5156e2ad8789119d1c961e58725079933c69e28a2299df5f5c47a4ced87520eb4373833890af4dcc17b8c4a838b215c0e28d1299d304149d44a1d827a27e2002c00514392b1e0028ac6940b00145024ac9800a2b22567c005159d039600280e486bf00141af4451800a114215cc00505710ef600283bc866b001419a42db800a0b6a428c00510a10176002805c941b0014506434f800a0d3a672c0052521338e002948499bf0014bfa4cdb800a3a8266bc0051e25) (q (ReplayFast.packedGroup 6 0x54874802d20d209140d481f10392072c81b90ef02b63ec42b085e90a9203bc870846f15b100560169069008e0dec046809103522a140f7853f1ff2005481b859d1c1a08a62ac805b066e135200ac02d20d2005409094dc82b324b422f40cb8996133c873883521c1017e08a817c805b552c0ba8015008e022404881a9150a08a402f8fb102c600b429c83cf09be3d549b696a121de36b43ee85e50bd243b4874853f02b100b6077816302ea0914044809121ce0984065802d09be14643ef87db0f92202401d803f1ad636147fc40cb9eaa4db41a8402da1ce058c04f80cb018a00b422c855908b640dc2b790ef21d23364b3793170b11116e07781152c2e1fe4a7b90d9056e42621e7d5cd09f232d2130c46d08e6438479e90e8845300545428a9521ce011c046808900f606a4330969302ea4db40b18a85152a3d547a0803921ce06040f6894d095620346f690e121e219ac29841599ff2044496840c780a2091423f92d2808b159c8774015835202440448245008e439400a80c720d209847aa936d02b208a47d880f50072014487783cf21e2099c84c847f01ea00e40b196bf25a617a43f690e9008a540a1e7c04700a20dec12281a908d62a7487483390a7e073465c422981ea00e40b183cf0452439a1e7c46706a108a60288a850a72137c28c87df0f9227f422d415984c23d5407a8039018e011c0b19069002a43941228089012206a454290ed02b23ec431790e70a72137c1e785190fbe5a1411490f082b309847aa80c720d202649b6804702c643940ac903719ce43ba0acc04706f60562317cd6b262a5b22130c0c7011201ec60f40c782b6031c00a90e50112536c130447f88d2116e23290e905ef14ec87042619eaa43bc07a8039206e011c12281a90ace07c40e58fb109d65a843ef87f713fa36bc36a41f1808e0dec19c40c7808e0dec7874015a1ca011c1bd80c7002a07c4787906883e335ec023816321da128c1bd824503e234fc0d4818103da3d54407887b04c2438424290e72d0643ba130c051007e1194b5f41f181de3ec40acc1cd0671005606390ed0946439402381a9206e05646bd815b20d2045487785e50ace339c0c0891900263d5407e801521ce137c17b40c7818e3d5425190e5008e09140b180f503e2439c26189c721c107c607a803921ca014423381f10cc25eca063c4a321ca011c26584cf21ce43840b180fd018d07c687284e321dd031e12289c6808f09140468089012206a48658a1f04ca09b4855909921e207c4023845b018e439c23f90e504c2128c31784cf21c23bfc20a842510e221a441088752a6659a416384df2a3a237a317c63721ce03f484c803d2156013c54290ed1af62974b5f816502ba43a47fc85430a8a3bfcbdb862f0ca23642130d0e701fa09b422d8265213200f40448091011a287c855804f048a2a1413090ed1af62974b5f816502ba43a47fc85430a8a438477f862f1c950986122808929b641a4130816502ba1b56a8190e884c303f401e804f0f721f6c76c826088ff432c06390e701fa09b4023845b04ca426401e80890122023450f90ab009e09140d4847f25a61f1440788151ad61b54a6d9069104615245614823a1e242648709649051e032a36ac1a92196031c873847f04ca426401e824504da011c22d80890122023450f90ab009e03f4969880f1ad643c441184cf0da935ae8768d7b1a19208e865826d008e116c1329099007a0224048808d143e42ac02780c721ce03f4122847f0f8a20540d4964f066e016cb5f86618bd643ba23fc15702ca057481b90e92d163fe2063d0cb04da011c22d8265213200f40448091011a287c855804f048a2a1424290e11dfe031cae689ef09461334a1490ed125a1b44a8e8fb101de1984b76847f08261564212886f10d643a43e2856f02ae40da330d0f121ca18dc20a86612e621092063d0cb008e12140d484df04ca09b4870845b213200f40448091011a287c855804f21e20914542935f0d9e57a40638d9b290641a47d885190fbe21943e4966902ae059487290371c1243a2242ca851b721b3c6b5445ba1e22a1423a847108d6439c87090e51b72106c22d4047a196090c02390ee8487393c121936c808f432c7aa80f504ca426401e80890122023450f90ab009e09b4878824503522a74874848508e2438479e8a850a863fe4023808d012206a40e48e0d206d12160d48245219609b487880890122023450f90ab009e099484c803d1eaa03d454e90e9008e12141e992d30f8a5afc3f6880526221794876882320d2072429f8cb9a06e0e447fc48239eaa0264b17853f1ff204444d3933702f51216038815702ca057481b90e91ff208140e6811b0a8643bc834936d2b4653747d890e10ab2439431b882309d612142244047a1be0f740234a9d82ca11dc2f496be85ab15848774047a1be0224048808d143e42ac023836f206d011e0d48245011202440468a1f04da099484c90ab03e200f47aa90df05aa3ec40e3906926da011c0b2815d21d23fe42a1811b21c2208c3ea881f0466537431b48239eaa026407a96810a7e43b2023c1a9048a0224048808d143e09b41329099215607c401e90df05aa3ec40e3906921de03d48788a85008e20343ea81ed0c9e17a42f584a321d2439c9128a9509be037cb44991721ca18dc41185cb1971011e027881f0f92) (ReplayFast.packedGroup 6 0xbbc6db85890486227c55992d2808f006c87480bb206e43bc2b085e900163d5407a81a9150a43942bb8469008636da022c0b51f620054873800b1eaa02f4988801b21d202ec81b8a850c9e128c54a90e50ac601140a64015803643a405d903703520054834804721dd005600d90e908e617c40058f5501ea02ec81b81a921de15846db824303e2432a005c0eb016a3ec4b49800b0ffa228c00d90e9017640dc0ab81a9002a41a42be90e7090a132c87090ed08de17b42c4401580161ff445187f9003643a405d903702ae01340ad90ef019617a40398588801702d47d88101003643a405d9037002a06a4066816111c6245c86f8faf06de04347fc906921564ed490b919b001656e205ec0bb206e02d47d887f5017a04040758917118d03ae05d903700360b5487440cd803643a405d9037016a3ec40e59069120e43ba05ec80b017640dc7aa80f5019a432c05e81f126d902f600d90e9017640dc0ab81a9017903367aa80f51016006c87480bb206e055c0d48243017b07b4022c5e921dd006e0229501008a02d47d88015003605c40b990cb06723fe405a8fb1150a072c8348ef721de179487680bd152a128c2658f550c9e09843ea40bd817640dc0d490e50ace238c48f87f5066e0cec98890d921320adcac7836b2155011605d9037016a3ec400a81a9150a02f4873801b02e205cc7fc90cb019a0da486f836b21560bcc07588e3008a4392075c105152a13ec3568506819b3fe43fa87e9019a549483440cd816a3ec40e58338817b02ec81b8157016a3ec400a81a901fa02f47fc90ef019a072c86f840b219605cc07588e30ff21fcc43d880903da393c08088cd1b1103ae05d9037017a3fe407e8157150a15640218d551b39033605d9037017a3fe408780fd03523bdc92340bda1de02f4834853f02b502f60b880bb206e055c0d480bd1eaa0604255854321c102f605d9037016a3ec400a81011c5e2aa424190e521c2159cb48850b122d02ee05a8fb1002a43bc05d8ff902d202f455e801b21ce17ac29f90ed019a04047178aa908c6120c87290e109c61054254851b111e21b410740cd816a3ec487781c720d2073405d8ff9017a05a400a801b21ce17ac29f90ed157a437c0d48f5526da355c257819d00e2193c00b87d50fa21f642a1886d0ffe224c42d90e102fe146c2db84250732139c2708714817b02ec7fc80b51f6243bc0e39069035243a40b285e9017a439c0668f551aae060487684ab1b09033687480b51f6243bc2f480bb1ff2073486f8a85039a071c06495b91636619cbe28b5a817b02f405a8fb121de17a405d8ff902d2071c029801503520414049846308f643942af8db71af6588c9b640bd816a3ec487780bb1ff205a4029801501d603f407a809321ce3d5423d84810146588487290e121da157c20a86a110dd02ee05a8fb1025202ec07e80f521ce3d5405188bf002a05b455e40bb817602d47d881c720d2064c0ae90ef039a00540d481ed067217a42f5816b21d2006c87340bb816a3ec40e3906915a6202a05ac1ef20d202d405d90370392347a05dd0ef016a07bc83480bb02b614fc7fc82ed01de06a4542938102e63834231847d122a439205ac0b50ab207bc83480bb02b614fc7fc815d05da03bc06681a921de02f481b81d711c6247c3fa87f3066e4c4440481ed0bd602a4873828f2e1e39ac7aa40bd817607bc83480150392541c19c40b5817607bc83480b51cde40da05ad0ef027a2a1406481ef20d202ec0ad853f1ff20bb406681a90bd6424c873970f1eaa02d426f84eb0b92173c8728b6b27d23a5205ad6a1016a1f7c14787eb078e0cdc09640bba1de43a40b282ed150a17a407c880d113a02ec23982f481770bb487481650bd203e4406889d10164c4440487db03de41a40ad85ab01de06a45428e8f1d16439cb878f55012e02f405d8abb2d421a9c13886c911ae11bc17ac5890ab20322176c1ef20d206a45428d7b05da40dc0e490df21de0bd487485e9008615641bd90e72e1e090c19c437b8bd2059427484730b12226444e886706a354542f042f583de41a4176903721de072486f805500b61d046bd80cd150a14fc727970f21b2439c2f584e9008615c4c338fed1f560fb2176c05b0e8235ec0f7906901de2a1417690cb04865c3c87382f521d214fc7fc90d9068a43bc5a185eb0e4e43942b6804285eb07bc8348d7b05da432c121970f21ce055c02d8741002a06a454285f108e6010c2ac858911321fcc4718ff9242e59d46e694b285db07bc83481f186f604f402d8d7b002a0dac7d790ab03e2393c61a82ed05ea4364260979b0b3e0ae20f8d0ef00b61d046bd8a850a7e43a42f480430aee04d49c696b70b1615240fa863083df03340ba81d103de116c0ba80ef0b4643bc08d8169035214fc2a490e921c2053c2f4846f0ab236da0f7c45b01de012c5428d7b03de0d440f8853f0a924264865804321d2058c870803d04a21564237854c869b0d34393445b9ff204440ba8ef7013e06a4130880302f909861308ff8856f0a3c15b962f1ea90d4602d835321b109863f5952483e314fca8c90ee83df05d402d8ef706b243620b3c05b15c1011e2b085e71b9100b60fa96b6802b07c40f78ff9008e00548748167005a41a40d481c9039640dc877815b1f6215842f480ef010636bc87387f32e1e202472781ec83df)))) (q (q (ReplayFast.packedGroup 6 0x1ce409a8b2d167e0f645fe8b750e8a270a063c5c10e7255840638b0301524e8c5a686a70b82168424d8b592b6e1234c5c85a3026a2dd43ba85db146a1b14487890b1226472c43180cb165a0fc459f83a907ce0e2476784111a323dda065c0c72b6e0f0491840c7815256dc2e085a109361a5c34493a33172168c39c80cb019a0f040638a2b1a96009409090231d9a49749c9868d232e34ec93a40cdab6e0f1c06595b70b82168424d93a33172168c39c83ab019a4974734838d0d065614a1a8928819b02a42e085a32b6e4fac2d0849b274662e497e8d49286a59d4043937d1cd23e62065c0a927d656dc2e085a109364e8cc5c85a30e72032c1e083b11cd20e34c6986832532489c7cc80872751032e2e085a10936168c39c80c72ff251a41808d4b26fa3b32063c7390b82353c8f940a995da02a460080eb172604d41c2874b029a2f0c0ad8bff0196031c415872b176a240447f98510e8222945d2876907f61954a3f8bfb0cae2fe4b6b812b273203320adc0a917fa30020a6c0a9180204d40758b9326762164482882b17fa2ffa075c0a918021b34576814d0f4e0f4c357829f01d62ffc06581350e561dfc482886311fe229441f898b130e1d2c1c29749308e60d44b8841104ae11dc37c81e50a9a035c5e1827f18e62b1c15f8bb5040618720a6c0a918021abc14f80eb17fe2bb406581350e561dfc48088c527461d643ad879b00ba2fec5f680d7174a2f0c3248c8f17c103ae5ff8aed019604d4395877f120a218c47f88a501523004366929d07a60e14ba484110caa1e4a054c0a9026a03ac0bc8bc281d703ac35a8bb515da05345ff81350e5e032c3bf88ff114a1d143c787b1152e33e4c498ba4829b04d407586b5176a1cbc13f87450d5e0f0c4e88203029a23ac4858cf9312219545d286d10626513c563971c829b20f496a41178d3a53ea075cbf901d620945ff40eb826a2bb43bc80eb174a4a2c487890b118a1ef4bb093f717f628943658c8a81d71de409a878f26b2240447f9331114a03ac5da94550caa1ec419240eb8ef20efc3d8978e81532e4c6538bc3026a1d140548bff0e564f9c47f88f9120a20fc42488a5234a218c0758bf9022e12cc5da838507c2611cba498db131225c423b865f061e299c4c38bfb0cce3de45f6411797261cacae993e681d72e4c0548bff026a1cac9f388f9234a03ac9458ba481d71aa45c98aed01522ffc09a872b0f1e4f9c47f88a51202220c3528ca7178632c424687b101965fa4965812b2732143c21084b517a502a609a8ca717862e4c355873901d6045c5d282850da205340548bd32652171c9cc843508621acc64384d10dea563c17e40a9826a406c5c98aed094602e4660815b026a406c3c78aed071a0f847b28f590f0e02a43b6415b871a3d5a0a6cca72abe2f0a08bc74515da62b4c488bb5121e1cfc414983917a503ae5fc8ca717861aac5c98b950e5a181c3a28775176a553c32e84b30e0a0f8441d8843234a2114479947328ca46b42b281190c3d0336210820313ce2f4a065d3a31449031e09a8bff105623fc41f84b3083a2fe205ec73d006a10b411140bb81922bb205ac197112d020e38d854e808f37bc097401b88ce3c0a00ac12d0fde236a005c01521ce011c0058d79150a020a00ac01b20d20054874800b016a541481b40b5a1b2005487486010a7e3fe424380471af22a147068601017a011c0058d79003641a457384c9002a43a424380b51eaa2a14043817306720ea405d8fb10156248c27e8c4b01c102f600a90e9003641a4300853f1ff2121c05a8f5501ea00e4023800b1aea35e405e8fb100a602ac08280e1109e4dfc64990ef21ca032c81b810f0ace585c48f87f9066e031c0498173270233b41e340cb8016006c83480152a0a43a205ec601016a3d5400d9069002a43a40058d79017a40dca34812109ba43bc2ac90e509d65a843ef886500920bda05ec0b51eaa025c00a90e90c0214fc7fc85ab0a1e03d40238d791d1e3a2c29d80372dba382c55c90e10fce1a9c25287db01a627c42e49211062102ee6ee9058816b006c834815b008e006c8348d7900162a14b8790e7010719845764047803641a400a90e9001635e45428d7b0a7e393cb878b2f21de439c7d884e90bd60aac5f0404582ea002c07e80f501de439c7aa8fb126fe01142d2401b801635e4542801b1af62bb400d8d3f21d9006e00a90e90a7e006a022c4cb1271006e0ba8ef71ff20444a9287e70ffe002c00d8099013e35bc7aa401b9af205f200bd53b0a31005600590ef002a15642b090372f26005c77b8e4f1b66436435c8338802f002c87785e91af22a145764015a1de17a42bf800b1aea35e45428bed002e43942bb8469002a36dc2c480fd01ea03bc44c90e71eaa3ec443a8485298e438426f8048802f43bc2f48a851af2002c21c8aed150a35e487785e900162fb42bf8d751d1e3a2c6bd8015206e006c09a85490af243843a1875b0eba11bc6008bfb0b12187c44d8017022e0464435842716221cb43e7401b9af6002c7fc8ef71c9e2cbcb878fb10106439a00acd7b1af2002c6bb94351f623bdc72781212e1e256c86c90e707520dec86f400b950a06a405a8fb1017640dc0268157003643a40058f55007203d400a90e7008a41a4055815b21de17a42b08047152a08f426484bd09861b44870869908de) (q (ReplayFast.packedGroup 6 0x8c443088a505e902b60d484df0e0213dc6b3408580b62b84143838d199e330c10e94ef0caa021485a823116620e6435e4085856e22f45be40278cca5f8200fc1a90db2137c3c7801f094614a495693650a4e1ab46438d9501ba03043d487ad004202b40729925006607fc013808507920a1c856909b009e091c01e80d905f2570c06442f9a1f243fc06c8643089a43ec4468d2d10ce15642f04287870a0df415b40d9a1fe17ac87c4027803e4ab49b280dd0db214a46ca86ad0182008407280332e9a52bc013908c8183007c9f480d8804f117401380c0810b64941e6835c803f007c1d88084803f0bfc17c8085003e1b643d493e90f4a0ff41438b45070a1af400592072fa2578485a823115c10bfe042801f05fe1d641849577026a079c1d5430987aa0be4042801f070a55dc1f6841110be472c9a3837a85ff37c404242f9810a1ea4997408585f21d6cc26808507aa008400f82ff06120ce442c91e9120a21742088385082a0e9219cc3d526764d1c228430987460be217fc2f9309a021400f83a3061255741f842f9810a008400f82f905fe4fa419c9199074a4ba442c8905082a0fc665d867b1b510eae590839d8cf62df219cc08507aa007c1c2833901ae06343384339803e021417c82ff27d25574184cc230cf6319217fc2f9010a0f541938021003e0bfc1c2955d067206342088c2310be472c84542ff8f5a0be4042813523324ba442c890503ce0bfc20a8b8285ff021401082f923324ba442c8905067231a4185946a85f31b64c2983ff2a1a1d6406f8e87011e02345f186f9276d063620891e523610216010818d187233ec0428b45050f079c1084085804261341d18c810d7a1b0c0428b44831b0a1c00f86d9070a1cac17c932f2d4e1d6c8e991b707a6072c0e4818d2b8215e41d5993730a21bcc376853d0c522c1217cc28700420bfc17c836d15f61cac1c2874b105623fc452876b0afe33dc06442ff8e560e140108c3130a231e41ff950d2fee1be41fb42f98e561604c2388eb0f7a20ac8d88338850f008467e8c3b050e1eb469081e7168d0a1e01093e92a1a1af464186c3010a2d1a00fc3092d121eb4a3f96a707e20084182801f050e30ec6348c5318ca316c1ea83850b020be43eb8c2285f35a243d6947f2d4e037cc438e5f046a56aca899104850f007c18496890f5a51fcb5383f100420c1436c830705f2348468b8c831a66160406f82ff310e397cc6b8385046a1a5c14391892b56544c506909f052e3d7a17cd65f0e861c8cb4487ad28fe008436c832726760f54429884905f20e141b8822b310e32b41bdc1e715c10be665d80df05f208d411595ab06e20dec675401f803e0e7499d8859120a1056aa088d8873b007c18383092d121eb40108305073a0fdea3f86bd2cbe1c6cb5386d918f2345406f82ff0a820be472f83852e2649ec21c8da11a210e76b2f871b28fe5a9c36c839d1902037c72f808d1d0d0e7635e83850e5620ac47f88a52e924ee4c2386550b0231ec68d80df05fe150431582872311007e18496890f5a5a9c1f880210672007c61c8c3118661cac1bcc58108290ce65628670803f0f5419383092cbe1d0cb53830506720e1400f872b01ae5b4460d884701be640c17c433986160e7447c91e9117246da184c3f100420f4c1ff8379085a114c5628309064e035c8cc839b10b224141ce830b8b5616b41fb813486131d5c2ac81a9187230644d989b70e5646c418583090671114e216837907fe0f4c01084df08a630e46188c19185a1d2c1c2872b23621d6c47f8849114a611cba4857f0caa5ffc2bc82313009114e216837907fe114c3388c51003e306a229c42d06f20ffc1e9875b08a24d1c42c89052a820e72228c32718421cacb908431ada2354a216c37907fe00843528307085a10c499d8859120a53ec6508c8d0eb629bc2d688d88863063463c442d861e0c34183837907fe00840d485590eae10b464089db13ae1cac415833991fe2294c23974912e2160423b8338885b156499d8859120a47dc5708c4701910de61ff83f106f20c1c0c691f7119e079c064437987fe0fc40108c3b184631a41c287d706f2319220ad85527390fde3d6992687e30c1436c87a90d560fdc38086d90f4a0ff4244950d265e4fa424d91b703121b8427f8587051907f63ac81fc87db0db40c043b18f5254321d5c53b0af103669b284910db21e2c3d2935f265e09aca488cdb01b10e666a8965c83e307c4a02437b81be4bfc24d97f7236e1be466a83cd1b8a46241ae418db09a2b8402d875b18920cb492996a723a629dc0c6853b1fd50de6a3f93e90eb2126c8db81cb030a4e941bc86f30dda3354229933903f61b4a19cc36d2d7d0c463a08a4f0e4d007600e8c4885ef16c457042f5966246bc5b242ef8bf217dc41942ed91ea118216ac6cd19310af63578313324607d415e42b79666016c5db42ab8aee2c644d6854e84c317349604243a0f206c4895422383c2076c0c0420f95e60e2457141f1885a351a0f7c0ab1f35067606480c683034facadb87a916ea036cc5980c7019215640d4878507820f0c1d58b2d16060c841be8c4516ea0f8409a872f0e4e1d745b786bf292e3f6c52287130cb619641878ad882b71d145a5414d83564122075c3c12919033663094351a89032e2288571283d031e05481db0152031c2e08a1b215e) (ReplayFast.packedGroup 6 0x12545288a4b06160db416b8078804b016402986cf09361432011c0250616015401285e3004601ec1e2822306da04ec4c04055804a178c03d822300aa0db42c7405586160096011807b00ae01dc01280550b9e2604539818b1321015602c80550aee02a428a818b02f228c203bc07d00ee008c9d1853900f6015c17c83c50ef2016402982ff0f6222d217fc175130229cc0c597a50e5628a41e9867d272100961118a6907ed008e03d805700a601547ea859f0f020c2418b8025004606a40c8807700b2014c02a807d0b7e14e419c896b05fe06cc40843398446077453643178ba6176c53643098b3e4be209dc39f133901e611183c50b66009402b8023032201ec03c807700b203143388a4b0e9e1b143c8890b0f7a0c5c52d8309088231cc09d8eac862f088c1e285b3062e4d6452b430985f21d7a03dc2f9044601ec0f38aaa80f74e542f1822300f60c2c1b6407b85f2014c111807900f601dc03e89a9078a29942d98055061216e47cf430980f201ec03b807d05f226a402b802500460644029805507523e6a02bc2f900f201dc03d807d1b02015c1f689a880af015c6c0805300aa31841e280a90612088c2d9926512f50c263a883c50ef20164029830912da236447c91a513964a2c4bb896f050a60941e9925b0d8a4d344c04309878a0e944b7928b12161ef4a1589732f8a25e44ce40579b020be41e2822300f201dc029805500f601f42d8830900ae0f4c63089a9133a4a14395817912161dec4bb87bd0d4a425c4b697c512e5015e6c0805300aa379403c807b00ee01f417c89a900b226740bc897700ae367ca134057933a178c03c805700aa01f44c2859d0b9616041cc905f06de4302184c223078a16c46c082f900f201dc02c805700a6015403d807d061237944d48999322e0c5c365899b0ea2267432a8995130a1a7419c430984460f142d88d8105f201e403b805900ae014c02a807b00fa0f4c6308a47135226644ce99170d96266c3958655130a510c92042f9a896088c02c805300aa0fd42f189bf0f5a4d3494e841507260c2417c83a91446016402b8999130a26044b78441046242e217cc05900ae014c02a8c6105f20f044cc838b12dd0e4e11183f50bc626fc02987ad253a10541e28779004a008c02a819118c20e4a20ac3fd04210fde02180a887eb5ca46a18222879315fc2bb43c584460f241e281e715450f161fa83c9004a008c0298055078a064463089a4878b0fd42f183c9044608444df83c487eb0f241fa89a503b6088a1fac18b0792014c02a83ed03a226921f6c05300aa31821e4c02507da008c1e4819123e50f262e0822300b61d041f686ab00b2015c02980550f1a1404ab0831b2f4a07441e485770b4227747e786970d1e0bf418283f5026a55744e243f583ce088a1e4c22300b61d0418d807900fa16740219181079246721f8c6cd0d310fb6029805507da062c0e843ed84464fac3d7898c878b0f1456e43c980ee01f424d84950a710f1651f817915a90be6029805505f10f06029805503a231844c043b18e72270a1d5c4352b790e9613d83130da24dea1ccc05900aa4584828856322c90c261fd8308872726944ce898501ae25da1c5c231269d0c5e02c8057062d0ce62c08d3c862f1994c8b43098b8a281c64f42ff80a601544b28fc485f30744630898485af176c9ca897a8447088c17c95b712c1088e17f8309127a0be44b0807900ee01ec03e82d712560f14498837d062e088ca2583ff12ae1f5c57042d785fe0c2449e822326762154417831728960ffc4ab82d715c10c5e17f8dc30613088c17c896100f201dc03d807d07fa0fe41e183c112d22b844958931315a257217fc223004a008c9068055124e014c630422384460094011805300aa5e9418b89268447088c0ec8926844701e403b805300aa01ec03e822312620e2c1be8f9884470be44b0873b0b7a088a17cc2f906121de4029805505fe249c3d88a2285ff0c2417c8969129e014c02a82ff03a25e944ab817507a61d3435f833924b50c2618497a507a6014c02a81d102ea0be44b48059269a25043628c7f0673242c8e587bd1e72062c49e430b8b223152184c05900a64d344a082f912d2015449385db18c20fd47e293fb1f350bfe17c896900b2015cc8b86cb0ca619546e1895d13361c8c3958947248223a4c4191a525162b8217cc2ff124e0be43d6805300aa288a17cc2f905ff5b2c4a3805300aa3a644ae80d712790be64a781e1124d0bd63628ada855f1a9426d8ae084f3305c78f4247b08e50845e441ffaa1e154c2a885750e7a14c2072c1251e4a064206ed87522b9036672d81b7035641d2060c01f07fe205a042d50d010a00849d180c101b22b845a88b83168a0c2c351974681b34cbc46140c1a65e230c04280212a1a1b643d287a10e461c6c00f932f27460e1457080ad0d5e4d7466383d30182036406e87d704622ce45a3818d060a09e485a40dd96ca2dfc06b86bc81b357a4a0d83530726541c03c8555093616a40c2920f03961262060d1030d5e57a4a578d29044259e437e849b055d02b61c683cb050e440a042c01f0f52212c20c93e92a1a016c5708287010a2df43eb8b44810b1b6400f87a91886212c20c93e9265e54346f88743010a016c570828727461abc9ae8cc70f4a0f4c1c6828f015a0c1490380c10f560602060d0b50822))) (q (ReplayFast.packedGroup 6 0x4f7a1cdc2f723ee31ea1b2c2f7272a31ea17bc2f706ca32121bfc38519010bde64087450e560dfc486890b114a1ef4a118c750b7e4f8c17b437f99021e3c4c18c7707461af4693928485ef31f417b93f686cb079c59042ff831e0bfa16cc2d921290cd613d8c9a86475784aaa431b820a3312020c6cb0a6a01020f9c6d12f2a0cac3a082850d5e2a2418997432ede4fbc0f9968f041f1c9c70f82fc840f51c49a991b082771ccc35193de81d71a443458105159901f60758af500fa23e48d2807b15ee636c0758af500fa23e48d2807b15ee081c09d8af100f62bdc1d18aeb0b9647dc054420795d21b1466e8af2827703ac57a807d11f2469403d923f15ed03ae03d8af701d62b8c09d80a9040e2b841078ae90b9e0c8c572831b104a2b7a191c32307dd083e1078af2863701ec57b820715c21b1c0758ae3060e3f6a107c07b15ee081c57086c7063604ec05483f30f2e243445280eb15c61d1467c91af0caa2baca30820e863704ec054807b15ee172c57583a3041f01ec57b8af1040e2b840758ae307e64a1448688491025081e103807b1411081e1038adf041e0f0c90182850da2357c189974313a20cd47c6821724ea52ac35b9922841f081c56f83c301d61b446af83132e8653f47c68364840f0a140758ae300f62bdc18d8aef0e6a081c96a883b0d56469463f86c5041d0c6e57986b10e6e03ac571813b015201ec57b828519a224344c1820f99362ba209dc5bd027603ac3d7831b279a1c6c56f8ae315de081c03d8af715e61d14107954f0caa469c99c92390edd04ee2de8af3256601ec57b874501d62b8c1e18ae50b4e0ec2075c0eb215e2b7a075c07b141201ec57b87510d5635f40758af3070a24242cf8d5f15c101f69d18ae723622bca03dcbfd15ea01ec56f807d314e0f4c579882b11f247a409d8b21288e2b941398375864e0e6a09dc07b15be2ff457a8af310562414431830709a501f603e80a900f62b7c5fe8af50eb62bcc575872b0b0261549f3407d8f5a01e203dc07b00fa03969d184bc80fb2bcc03d827f15c60394190807c81cb2ff457a91b105aa2b9a03ecae307122ff457a873300f223fc41f8849114a0cfc19e82030f5a02a48d78e0b2e92195474091a72fc208ac3a5837480f72b9403d8ae100fa2bcc5fe8af515c61ccc57280e507aa1d2c06b97212da22bac2bf88470af204f4a3240e597fa2bd43ad878880fb32745738af30e822ff457a91b111f247a403e8aeb0eb62ac439381751f0101f65fe80d715e901ee5728bfd15ea248449282c115e501e603c956d15d501e65fe8af515e61cac366855927d22bc406b838515ca4b34570985115be2a2413f8c99191e12f4574919f071a4d2203bc0770b5601e203bc07701520dfca3d88ff10922294418858100f61a8c03e407b80ee23e48d2928b11fe04ec5ee83dd0c5901e603b80a900f201ec072407981520dfc35185ad284623fc42488a51062160403e4077815201e403b807b8b622b9a03bc079174202a4190837f28f623fc41f88a5106251548d7857f0caa2f4403d837f0eba1b5c115807681cb02a4a3d88ff114a46bc5e894550caa20c42bf837f06421cbc41f833f0252543c03b822b2faa01ea011c02301c907c601181f08623008c18840bd804602f2260c0231ab512f601187e48957008c29941878046061a254c023169d12960119222893b008c61741838046060a24cc02316a50d0601183408923008c93c4485804663fa18ac02306290c66011831888ff008c7394429804610a222dc02309e9115e01189c888a7008c7e9438780460e1a228c02313fd10b601184568833008c50844178046395220ac023155d0fd60118aa687db008c54f43c580461eda1e0c02315310e960118a868733008c5404393804629ea1c5c02314f10ce60118a62862f008c530430b80462952184c023149d0bfe0118a4c85f3008c52442d78046290a14ac0231471088e01188b083e7008c24e41138046289a04dc023247900d601180348127008c04940798152508c47f88a51062160403c8ba30136088c5f7409b8152508c47f88a528aa195441885810b5a0c841bf882d27722e445f886d10d5e0c9418987b10dfe18b41e98d1c80f302a4a1188ff114a515432a88310afe20fc2d686a306420dfc39782d714760cf4094820300f2518404d882d27722e9c5cb86dd0d5e09ec18986ff057e108c45581fe813702a4a1188ff114a515432a94610d461cbc601809b0eb64d2c604409b8152508c47f88a528aa1954a308c03106215fc1bf88f9234a21242d680770c6a31fc60496a70af20f4c09e8d0480f302a42d6832106fe1a8c16b8a3b0252508c47f883f0e5e0cf445d88a5106215fca2a890111061dcc19b82f91766123c8f18a75084250cc2aa899318061c6c30494530d825fbc03c8113082e0a5404d81f313d61eea17cc0a9284623fc45294550caa0dfc2d6875d00f208acbea42d78152088e39e942311fe1aa4668413b87ba0c843a5837f17ae50bc118865506e2211c426883d11e601ea03ec32107ba28ec68281e71c1501ee3978bd727720cf44408bd480f301dc2bf883111d61ef4a3d40778e5e0c843a5877f11fe2124c4a837480b364bc64c40579ac6359488d40558e8232da029c4a10d3100962ca8f5c8047009401185ab0b42088c1e28025004616cc2d885ab00f6) (q (ReplayFast.packedGroup 6 0x348439583851892614418f832f065a30cc3578181197a07f435e8a8d19462ac20fec755285e346c32a96d683030e141ee87410eb6060435e8abf0eaa08c4a1790ad1a3619541ab96d683031abc1c286cd0e8207f45468455050231c434c8419092e0c140c68cf4825302ec2678181167e0f640948b7505b22c0c17a8adb16b21afc5b783a316c6473cbcf42d9817604a45ba84cf067e2b8413d8ca919a62d345ac86a3060504a62678181167e0cfc57080bb05b232a45a681350252333216ccb03099e1a940c08b3f017604d439583ea83030cfc57080bb0352060414282d90936323c3b186a916da0e1c1fd9665304a4b34a3f8b63026a4a643748b6f07be414a1c3c33f15c20b6424d87630d522db405d84cf16ea0f9c533935916de23e41d191a52f3e2d8a16cc4cf067e2b841428cdf169a1a8c05d8b5905b22dd4181c6c50bb65aa409a42d996b20b6419f8ae10da202ec0d483fb28162d8c2eb92af25c64ea4a4e8e8485b30cfc57082850da202ec267838707f6502c97f830316c604d4581822b0bae20ac48088ff118a212444a8aa516de1d6416c43878176133c5ba83e71a4a242c3de8387160620ac09a4387867e2b841428cdf0da202ec26786af078a115a19fc0bb0352060426782c707c60cfc59f838716ea1b1c09a87b10e561d14c398b03191e2d6406784dd2726101c7e344dd899e5f149328b2d02762d32074d1691fb23cdc81280e888af04fc59643878d9a0cfc59f80bb099e04d4395838716c60e14c288b0308ae2cb41038c8b1699115e05d81a901c90e1e09a833f167e1d6c6398b2d0712133c39586cd01760b1c0d4838d30a22c0c35787a708ae0e1c4ef8cb716de1cf4caa8b6c88af0cfc59f82c7017606a45ac8b1f019e3ee47d983a903623e9219fc4cf12922534160813481b71d04c67821908ad02ee05d80a9099e25244a6813501b62dd43ad90b12c522cfc1608ae081b7133c05493a3169a1a8c09a872b0e8a036c8dc81d923ba0f4cc5741298b6616ac25184dd0afe04a43a0854f23a62d6409a833f16de1904c0480c916c602ec1bf814101ae11041ef8b3f209a416c3cd8c72867f1d6420a85a0825316cc2d584dd0afe04d42518b2d236223fc41f88a507121cac1909455067e195409485530aa21cf45b6853132aa46a45b744dd826a1cac14ec6a30539136e05484d983ce01f226ac5db0bae2daa269d2f9022649aa14ac18b0529134609a85cf16b9133e0c08b72899352c41064409834a5b7214fc7ed002236aa03dc29f16d239dc5b58b3d1286251403d8b630f5a2d9c39582c1312e5b445908b0111d65fa4192407b853e2da473b8b6b167a250c4a28b670e560b040f09897164201ec58083f3ac520ffc9d1875900b90a7e3558e77053e2daa1e1c3db04e662aa1d8cc8b0789061e1db818687230aac58d81fe866733e49e191b086331abc2cd85990bf60c6437f42ed824e00d214dc31304f66332130c4090535091e00c9634833b0ccc39340c78ea2444a03cc2ed0722031c03c8d0b01820f0a03cc079033a0e4417683f31a2e031c13085810762091c0f086bd2fce2f2a0cec391018e0bb40ce43f387220bb4c268bcb03c2031a1d8c391018e0bb41d88d17309a0f0e0f08bca876317342e48bcb0182342a1c8c7a900f109863d48d32833b16bc5a3401d803a2c92063c26105da34840ce984d018d0bb613082ed0722343cc269194872307841c8984d04c2128c5e4942311fe2124452984d17921cac3ad8779314e0f4cc2380770afe2ebc6248579063e28721c8c2ed03c22f041768d15284623fc452872b2e9219541c28901110616b435183ff018251fc68086bd0a265bc49dc842102563442176c2ed03ce0bb41c88b3b0182078403e439185da0bdc5a242ed84c22cfc130855903b60fda16cc3df02821c7438b856a84c31eb403cd50d00f1091e28988ef110e17ca03cc07927d62f2c0ed8b4680f301e41d882471a12156436d950d0f422f243ac81410bae274c831917f25320bb2123c559018246dc8fb8bc92532098409a407980f2091ca8691f7177e076c59d4247aa1a46549cf83d327d21af4a86872b07621d2435185590b0216b4a1182d91a7a23fc47c890323a646dc32c865b114a47a43df817525320e442e68246872317cc8c990630a2e14fc76d8391204d01e61d8807909be156436d87a10eb21af4220917f08be3a54a8894af221d01e61d882f709be175ca8693e90f4602a435e871b08820ec42ac85b900f2129c2d9917c85ef1cac2c082f687634e84a868bc103b62cf21bfd793283e054c0a885530aa200c4047941285b31cac2c082d905ef172498e42d983c22efa0b3c0b124c9045e17b8c7919020f0c63d8749022e32142e5837f18de46bc47491a50f2a059c16c437f878631ec17b8c79022e32142e58c810b020dfc641872b24890dfe1e18c7b05ee31e408b8c850b9642bc2e08c1915c24e8c63a98b90b5e136208bc3b115c20dfc08b8bfd1905045e1e18c7b19020bdc63c85810e921cacacf81168763059c1d843ef8e56567c9f3411799021cac9f38c19022e25d463e91d118e90f0e2f182f715c208441d8cb9f03b62b821cdc5c107d90bde17b837b18f50bde17b957719050d962c8939523ee49ac2dc82ab03fe05a494642f786ca31d417b8c7b137e32141cd98f30d4632043a2872b1a4e) (ReplayFast.packedGroup 6 0x137c6d68ddf039a037c75583b708ba349a023c0710c0e011a068c02903520004757860b0c12181c2ac856f1d823acc2328a7f10ee219443587df11521094251807f1c7202fc6ef85dd1d66137c2718eb5232e17ec76440bf81de0aa203fc0011d5e11943048a7f10ca22a401481a9038e07246ef8eab09d60d42014d4351bfe00a475c95051c723b040c982ca805300a4a1a8dff00023abc038846f07d621ac439889b0fe21624a928559253238e2014c0291d7217a47604029a86a37fc03f8eb50446000475780710c0e1f4ca0f856f021a011c759400180023ad4014807f8bd63b02014c07f1c7200a4a1a8dff017e39ec06887ed134e103c19b838d1d21034601480011d6a182c43c80d1283e15642b78ec12d4a3aca068c8790052000475a80bf1cf6182c3048eb908e60344759840f088e31b474840d180023ad475c847310f601fc0149435017e39ec07f80d10ab24f6c26f852081a33ae46ff81531c7101fe01494351bfe00ec05f8e7b00023ad407f8071277e541494c8e911d7215642f8825508e611d4450889f1032229c4dc92d308621064759804f1ca23b140168e66805302fc73d802903920342014cec11c72000475a80291d72179c23981a9017e39ec07f807100fe07346ef8d8b09d2027c6ff80d32b461f7c2ac889d0b1101fe0688e7a805301fc71c8029034d01fe0d480011d6a02fc73d860b02422dc473781c71d82537475585591bbe3acc16796a52a7201fa014c111032606a405f8e7b00023ad407f8ec10bd6491a000c0011d7200a4a8294351c723b046ff81b1044601f2014c02900023ae476085e50a763af2014c0011d7200a40d3c5431bfd00a60148eb3017e39ec07d80011d72088c03881a903da202c3f4880910ea05b43058609248e54940868e39029e071c2ac8ec11bbe13ac2254029817e39ec07d80011d7205b424094dd0ade14ec086811b02a2167475e8dff0352178cb234001890202fc73d8029034e00040fc816b01c10b2e0d8807c83f350d46ff822301264a340828e39078a377a0d3c03b007237fc6df81690212024a000c0011d8a11dc05f8e7b04ae06a401480fb090201c419d8eb308363b042f481a70ab2051c0498109020a36fc6ef83b5113e11d20d3c0712b465b1c6ff8ddf0446012cb5f4001817e39ec16580011cce07ec75981a7067609541278e911ca207d44f48a0303f1069e304803b007a069c16c8dff1ca21914019834f2e490cee02880fb00e2182c30487b910ea111c2af8ec085b300f401c8e511c4636fa0fdc41b0c7e13140fd400184920002165c1a9017e39ec07d807100e611a4759841b0c7e131476085e903f6399c165881d1036205440481ed081e088c02d8e9105b237fa0fdd6b70c8e07ec8f586988597183430482ca805302fc73d802906763b1413680e0859708cc16582cd1d5607346ef433b848a11dc0008e6704be03862078e90800306a407d80710002377c0e680d1881a3aaa000c04f0c1a182416682331036207c3dc87df00020342014c245011a022424080bf1cf61834305928d02960544a1a8e390052043409185591bfe038401d8e9108a6287c7628e6708ee013c19d8ac11bbe027c3d9433b8c1a213c4f28eb281c337fc01486090c0e121476282671b463944733833b08760b1c16680e11bbd12166ff85591c72182c30484770832232446588750fd2111cb918eb31d7a151c65240bf817e1be4764447580e2162219fc5b91d79091e2ac810b00e205a424282d70126391c7488ec5048a098c7338e51067e3ae43b284770b1a1062111c19f032606846df8e392e1e3af205fcd2b1d22088c05f85591d6a3ae42f884731d7201c42c488a1114e106476286f51d91054e0c996531d7a16e409440bf9d6a088c75c85f101fa01c4306860b2b4637fc01d80bf1bbe012c0a9810d024238e40c9809f035a091a0a9c0bf1bbe012cad18dff00763ad41118eb90be211cc07e8d2b1d2201c40a981a908ea20340f6805b13da084223ac0712e1a1f247628251049639441738e66817f11d46df8d2b1d22028c05f840b1d5511d6ad18dff1d6a088c75c85f1033e11aa1e2c1ad00f9091e3d9880903d9088e6958e911d6a01c4306860b02da120c1e28ec504d63b441118ddf020e012c6df8039012e11d4737814f2b4604346ff8a5f048d11d630585590ade3b047598e412a725a921e2c16d01fa01c4306860b04b211d424b8e5104c6024c6b981071bbe36fc02580390c46025c1e28c890f65125e12c803d078a39bcad18e391bfe10c43f7894a867f00f43048607067e0f14034887c88d720cc09444578352016c6db44558902042c04044318c1a181c19d820c88331824303876504b211dc33143eb8c16181c21343d981fa37621e2c56f1d660144038833f08d65b0a1c3c0fd01f63ad473d825d08a10cfe30586090ab215bc759846b088d01c60ab8e1902ba37fc08d81651d7201c430586090c0e568ca6e85590a863accb308eae802f13ac00b43038a863aba16cc60d0c0e0cdc1aa820d1ca10a066ed812883fb04a40c081db015106060c0984d0eb637c48588a6f195a629c63d872b2e420f4c1938430830304a402d875b004206046f88a6f18920c7c98d8853109222941eb83850e9627e43eb8371027a08ac2bc857f2e42618438341818252016c3a0984d0eb60f746f886cd14de))))) (q (q (q (ReplayFast.packedGroup 6 0x3af406f801900023864263809d1c7217b405a806d1dad00a6234806100e9006e00b8eaf0002386401d806500ce018c6ff80d10a863ae42a48ebd0bda01a456c4019802e3abc0148eb9003200ec0d340199d6a03f40008e19003236fc0688ec10bd6006c6ff810f033e491a00cc0011c3201ac75a8019002e3abc02381011b763af42f780291d72150c6ff80011c523862023c01b1bfe017c0238ebc80bf00a475c80170a763aba023c0011c32043c6ef81b31d6a03f42f79646803700a475c80170605006675a80011c3238e408a81ab0032377c04f80d28033000470c8e3903563ad407e80171d5e01c433c867f0032025404c8dbf0202017c051880101c217bc05a8d0d0ab22024433801b1d664f6c76084df0bbe561c0bf401b9d6a01c4686880910ea03f400b8eaf00523ae424180011c320134305860908ce006c2228245008e137c7178e7b2a3a05cc17482e506cd038600b80f31d5d028e00c8095013236fc080805f000238640d58eb500e2202c1ec8ec080bf005c07f8eae8033000470c81ab022a005c757804d0c1a182c00c880501c236fc08080a300be03fe0cb80f3ad623af202fc0011c3206ac02f40e1832a05f206fc00100d23862069c0f3002e3abc0008e19009a01c4306860b0f6a01fc3fa84df09ca050c759855927b501fe306860b1b3100a675a8473000238642f880291bfe3b042b081b70002386447187fd00e2228c2c4402980523ad203ac60b0c12158c22340298be203f423980011c3201340388ec10ac2162444c889f0fe659dc00192d3048a0e04aff8e90802f182c303801700523ae42378426805301d475a80011c3200a46ff810f002e182c30380d100fe178c2fa8ebd2c8e01b421340d1800201ac70c407f805237fc03a8eb50446121c0008e1900fe3a440b98e0c80ff00a46ff80751d6a088c00b80011c32182c30384271222382c2388eb306d61564762923b1ccd01d63058607002e379a014c0170c16181c0148ec508e2109a014c6070c16005c213807308da119475a8eb300023864014806b836e3b02014c17105ae39ec0148ddf123a0382014c17105ae39ec24580011c3201d43068609021236fc0148e67059a1f8c11940298a5a5cac01996b6802f000470c886910e61f6c3f8801708c611bc236847108ca3ae475a8ec51d6600a473d806b1bfe01fc08281091bbe36fc0d989f12d420b1c16684df156e399a03fc0011c3205c403ac4171ad23a441b58e6680d7000470c8223025a0cdc1be82c51d2100a600b84711d8a11b475a846f1d7221cc3f880011c3201c416b817100fe37fa00bc0011c3200a475c806b1bfe05c400b80fb01fa0e1c73d8eb51cce12a41b58e90802f01ac6ff803f10e600a475c80011c3201340388075002e39ec12a824904ae093c7488e671d8a394450c83552379005e0008e19009a01c4439803f00ea09140148eb900d637fc0b8886b08a23ad400b8ddf1ae6122c7628c2504a6399c72882e529c1005e0148eb900d637fc0b8886d0faa21a443a803f01a23acc00b81071b7e025cb56853f03463af2068c60b0c12037a035c03f10e600a475c886910ea000470c804d00e218343058609021e1ecc068807500d6011c6ef8e7b012e36fc08380d31d2212a417c8eb508fa3acc06fc4e50889034e0008e1904a2092c1b48e511cce37d475540d190e61fc40008e1900e203f475a807f844653a2035c0011c321fc4026807100ea011c73d806b1d56246ca928e3880d7040c0008e1906d20dbc7488e6705ca2864a708ec504a63942023c2550492095c1278e911cce3b1472882c50c4a280c1a38726805321cc3f880011c3201c40148dff021e04c47c59527066e088c0d08dbf00b63ad475e8b2f0be216e46ef81b3015100a630480011c3221a443a807f1d6600fc43980291c7221c44538819009a01c4023808702de3a4420c8ec500d601d4128824b04aa39447338e7b03ea191c46e83691d5501fe2b18ff680d71834303806b01f603d473d8dbf2dca26ec147820b1ca1011e43480291c7221ac44d8421008e36fc03f857f23b101fe05280011c3201c4b108eb50be21624034c5611d81011e43480291c7221ac44d880b0002386403880f5008e3af42dc8ec1036e17a42c481ed0ab20fda023c57f084216ac8ec40298fe6000470c89071d81005e43988710002386402680710c12181c23e8aa9048a01d407980ff1bbe39ec7688e4705f2098c7628e671d2201a472840019d82000400b85e30bd617a475a8eb9090e381a000c01700520004757860b0c12181c2ac81491d8217a475c94dd1d661194b3040178052005c71c81c91d563b040238dff2b4603442ac807f1d65011e01480171c723b040e38ddf00023abc0238eb908de01c41f5886b1016226c07c85890446156441980c8802f000475780471d7211bc00b8dff2d7a0faa00bc0011d5e011c75c846f0052182c30486072b46156400b8ddf039a3aac06896611d650346ad180d101f603f473d8eb508f6091a068d5a30ab2000475780471d7211bc01484570e82313c1a4840b1d21005ead185591d82000475780471d7211bc01481a9007e01c4306860b0c0e012c0778457066e1d0400b8eb30ae6313c1a783491ca23a4412884c8808f3b040b680d12d2a38e4ad18dff0326053c0868031005206a40008eaf00e2011c75993b108fa) (q (ReplayFast.packedGroup 6 0x40541ca952707b200240d493bd00cd011e0099149083614c439e805f22aa05948ae85e9104e2a547e080491012226407c8025008e152478c4049904e457402f91550bd203740548fc101de004c8a485730ab200c43ed88670a3203542f09085058e1e3c0e481832551004e02f915502ca45742f488270ab200c423485891132226c43a93110092110c8a08013012a454405180630269028e25184c709863dcc78c8f4c80c702548a8855900be4554234803102ca45742f48589113221d4221841300924504224889f0146593407d80f501de43647b980631f81028e122865b005211548af800b2ce2093c85440958ab200c402f915508d205948ae85e90b12227c43d806f81fa148202fd15d00be45442f5856f104e00c409481fd25ce01ac06e8505015235c40e483a080d7071ca1a8061965e0e5202fc06b00be03ec07a80ef21b201847b9406b8ae2058c0ae9103202a151408f872680bf028c2b7914900a215c42ac803122ba017c2f291590a7e14ec29e9015004a45041598727009221dc43a87e910d61ee40998911048a01bc19b861729ca42a202fc571104e1564035805f25ce016c012822703920252051c56f2292209c8ae846708ca45448a085430a76009404bd1590bca04a2035d15d015206c4a82908480d303ec07a80ef014643647b98fc10a4a018a02fc1a9006245740f6880910ce1772018c06b0bc600c403480b500bd01a6291806a80bf01a4018806b09be45742b785f5229213ac7e08ce91b4d00c603584df22ba025c29197a700be00c48a8969909c6452202fc05f004a025c8ae94690596421204bc06b09be457404b81c71f8213a42759151229211ec22c85230bea5df204bc1a900d6178c02f901509be421478d811100d2028c923406980d6137c8ae91510c0a138c034406b812e0344064806b01a3025c02f915d01a217ac2e89151004a01f2068d15d015206c494c9084812f137c8ae809701a245542f480a930ea06f40d8913d210a3c14102938081a3025c26f915d0ade452427184eb22a23f042438922812f025c035c05f202a137c8ae85eb0bca17a48a8915922aa121c4f7806b1ee63f040e391970b6a421204bc1a90ab2017c8ae80b522aa03448a884e9012e3f040e38f1a81a3017c0128128816b06a402f901509be45742b7806b22923f0427181c722a2421478d80a31cb1017ea1a805f0a7e01ac7e081c70b45017e02f8b1a814703ec07a80ef21b23dcc7e096932a3a12fc26682e0812f03f42398db680bf568ca1a915d0e82017c8a884e309d245247e08c4f039a02561a4930280bf148cad180950e82017c8a48c4f069204d4c5e86f72701017e04a8129286a45742758fc1039a071c17d805f1a3d02568ae807f8bca17a48ac853f22a901d6455819880e32c6c3a0854e80db5b7c097406ba2ba137c2758069a7624522014d10304a200a2033c03b2206103c86c816500ce4b4cb5f930b0fda08ba033d1030496094485d90a903ea49249814029805242a2032c2512205018ea4182a5056a318c189951c80c33f0402fd6932b721aec25f82a518c60b84a8e4047a2aa156402391590bda065c842854f014a1624b60847322a1011e2ac91550b72011c2c493852e1e0424800404788c611cc45591508053440c125825504b242ec86c802922bd00ceb8195ec80536064173832f026e48da00dc46908de452420d9140803315c4624401780662242000c00101a20182000c05f1d72037c0008e19008e37fc087801b0032005c757804d0c1a182c01481610fea1ed403180952d8236fa014c5e300ca017c75c80df0032000470c80711d82070c0df8ddf1c7200a4055884f1d65018e0008e19008e37fc3f4806280cb017c75c80df000238640238dff021e006c00c80171d5e0134306860b035205843fa87e90f6a025403096c11b7e018e204833e80c3182c30680011c32011c6ff810f0036013402f8eb901be05843fa87b5002e3abc00c860900c2137c0af8eb3083613ec7608ddf00c6027c6df8e39098e5c3c93740618c1618340008e19008e37fc087801b009a1ed43f480171d5e00642408db91b7e102404b8ebd1bbe130cb7e405f80c2011c6ff80190446017c6df80f501a2019475980011c3201c42f181ed1d8220242b38fe280c3011c6ff80190446019c0308ddf002e3abc8cb84c31d7a04a42f28ec080cf019475980011c32011c6ff860b0c12137c7608567089621fc3fe8dae80c3000470c801b008e37fc087805f1b7e01947598ec101da13ac030406580be36fc0008e19008e37fc087801b002e3abc026860d0c16106c76080632d3215640328ddf012e070c987406580ce005c757841b00be36fc00c8ec100c65a642ac853b1d7a000470c810529da128c03281a9037e33a471c406780be03d46df4065808e37fc0d280011c3201c47f8854a80c301340304063800238640238dff021e006c00c804d09be13ec6ef80ed00c3025c0e1807e80bf017c00b8eaf0a763af400c8109098e011c6ff80011c323b042b395631d6603bca7684fb1bbd017e0238dff0032000470c80d10446382a023c0171d5e150c75c80df0032005c75780011c3201c430686070a923af40238dbf01a217b407a81a3005236dc0f68eb300e611dc4058ff108363b140fd8815094659c47338e5106d60834748833716f5011e00b8eaf0a92) (ReplayFast.packedGroup 6 0x322080c3f9065603fe1ae938101eb042cabf40f38f62000a076c3cd0005039e1f08d3481c30f7457040dfa7462c2c2d68afc80371eb434b868909820c54044992101c6006c73f40dd8b72164401b943503fd035620087a481a731cc677831081a3016c03940cd8d0a47d205fca2300f902d613f98c4814b4f149c98f7d011634c2051c1a92106064c066409994662d5204bc6710bae350204ac6af058502162dc860280e702148e9809502520adc04b872b00e62cdc3a2808509be24bc49985ab01322cac2c085cb115e17cc679872b121a242c45287bd2846147204cc08507462cc404a8129012e0adc24d8073166e16fc593942311f246949728db100fa495c6f14097966a477c0424095a3ee021615b807580ea2cd40398b37010a17042d18dd702f2062c592408580ea55dc59a4075a7460adc5938075165601cc59b8b290d8a1d1439588410252021447c91a5319201f48eb8de2810b2c9c35187830b2216ac1c84075a74601cc59b8b290d8a2c9c35185d52d520ada039c2b700e601d43d68dd680e701d43d48b3500e62cac010872080ff47fc3ac808480eb01d40398b2b12a654349f48b2515c22cc40428cab165101d615b807d00e62cac0a08385071a01d459485d7225501d603991b7253240fa039d56d00e61eb409440738bc6375c0108b2500e61ea459a4073b09a2b84497893305820ada038c0e70d9e2b32037c751316101b636882bc80d718e474d406990a2007a021c3a70085019e3718cc880cb06c405f406382260bfa022c0fb008901861f08cfe80bf06040644049838e34ba023c2bb1851010e1d98490807f0a9c66b40378b220aaa018c4fd189603ac63140198032568a016c7b1314e1d6c0a7401b891635a2009c5e306d90026631951c8007004c8aa80030bd24572001c0130012440400d801322aa00248258003202a043c016861f30be06a401f402d802645540018473004a454200dc02d00264554004904b0006405408793231c1611cc237847708d2006c0d491512282457c8a484c50c7e07ec85d836f227a0c6cc2f402d8026002488040138012412c0019015021e004c2f180470062491c01b802d229100de009800322ba00948a88395006e01cc01880470bc600248259015021e055427185671686050c7e087f92d2621ecb62402d80063c6c1ca803708fa00b44dd810705f20194854402d806e002c1248257049e42ec8af802d215100de00980470bc600248258003202a055401d804d00863f0401b802522a201248ae84e9265900de0218fc10026011c2f180092096000c01b9014808700c400980470bc600248258003202a043c021804922a217d4b239158809300c400980470bc600248258003202a043c2369141248e000c29d8f5c808700c400980470bc600248258003202a055401d804d2d7e1ee41ca8f1b007e1fccadc805b0396238c9f985590421004e8ae801322a2000c80a80092096010c0d4810f01fa17ac923822907ed010e8ae801322a2002482581b70bd602a201fc00300c100a60f08128802700a48428487002622ac7b98099007e00248258003202a043c0aa81ab00d9004e2438029002600fe8428003202a01d40cd40318012412c0db915c8053000c012801302525c3c7b9915d0012412c0019015021e05540148031036e45242e4812f0fce1f6cb508fc10b7e2a52018c009209606dc0018e0b202900a6004904b036e000c80a85671c15004e04b915c801f03240544003a2ba01fc004904b22ba06dc001800f015214fc009805b1e3216847f993a315420fb4344810727dd004e094800f800616448ae8003002614fc30185432282002482581b72efa5b1cb4c8fc109be003c8ac8f731e325b8a009c0030a7e150c8a0804722ba002482591490ace003c8ac8009209606dc0ab8f731e32152c2588ff0801f135c30140038a4600248809155209645740db8157009a02a406485771632003c001915108f6152445591411ee600fc23780f50b12004c44f40038012412c8ae81b722aa44040ab804d01fa11cc2c48899113e1fcc0b0800300274b4c12283812bfe440a007d1550252002482581b702ae01348ac8f19032e4214052854f2d8211e48a880fd08e6162444c889f0fb61fcc0b08003001e4b4cb37824500523f040b78e2e8013002402f801300625e4c02181290026148a021c523008500c6009805f001200c40128f1b0c0a01ac06e83f68063004c291805f0251004e02f8009006245740b680130092507cad18e6f029e4054842810d02ba36b49238fc101fa03ec0e6915121b244f425489ae80bf45742f491550bd6454424380090bc6381a024c00922ba06a40d894692109011e07e806922a1004e0048e6f25cd002602f915502ca15648ae85e9001245042378589113e21ec018801300de4542009c047104e004c8a4847b02120f3c023805f0012132c0388550808f457402f91550bd2209c0b2855900124504237858911321f6c009914900623dcc07a87c322a2011c27d810516b25cbc17d404780623f0406e96a08013457402f91550bd2209c2ac80310012128c0239151098e130c78c8128808f059407e8ede8013004c8a4841b0ae6017c8aa816522ba17a42ac80310a621cf4615804722a203f42398edf0b12226444d889d00921fa4406969308e603f40b2915d0bd23dcc25791590a92))) (q (ReplayFast.packedGroup 6 0x3d9a076c00d01d9035629586cf0f5a4c3406a40ad801a02b2085c5e9089d039e20690d081734e8c57e40318062215a03ac155081623da006c0b903ce039c2e08075001a0e5c3c7819923be168c807875102ea1b141e18acb1f9a42bc06840e7801a01d41cb878f27460262006c10b001a557c039815b03321aac2198ae100ea477cabb84d128ae244c43185c114362c241439410801b042c05c80750f1e1dd40cc81a923be4e8c0d283370e8210ac59d8b39168a173c362848f0a26260c487890d122617048578889114a218cc5c8afb26e2564c35381771cee50f41f680e70d7a10fc1c289891fce4ee48d981eb03d20c345a0800d052608647a441779306244c431890d114a1b1449d89372aa6160421e81eb03d20e144c481770e0e0c3439693e0834b042c8ef81a51689042e0f380b980ea06648ef9577035604a4064805b0ab24a7c3a081a7145a28bc6818cf50d8a123c1f086ab026a042c2e090af233a0e6c1c28c7f01721a9cc5c841512261d7443186bd131210fc8d99499061a0c3c0f182911a36153410c8f450c5637a479f410b833255dc094805b035601d4857810a834f55dc6538075833255dc03a805f00ea06acabb81a71a4506ae0cc95770252270402d41a7aaee01d41cb8a7080eb079c5fe91df0b821aac5c2815b1a9a01d20d2c15b00e9068e2e88d06816702cc66585a883430f8cbd0419bb13a1ec2070c0e1303a039a0cbd1cb0f7a422c386877e82b72ff40cc9255032e0cdc0cc805b26a217040cc91df0e720cdc02d874502b62cec2e78a35121a22948d791ad1cee15fc94f8390832f0cdc0cc805b032d0666abb8120832f55dc0944187878e000a0b8c03d0ce1051e01e807a820f041c694412181fe00a601484da8167317c2d4409da7462f6201ec827110a17e42fd91d32efa05c404e9395007902760a39395110a17e42d1809d0bf6474cbbe81710392071c94b812107164be405987af0df22a3c11a8187071a0a1c1e590f2830f1a5c18483a5042639d410083cd157d051e44285fb0bf2474cbbe81710b4607240e38147252e04841c592f90d1e1eb469388d50615060e2b88c7283034e5406e417d837a49a20bcd03b036e44220bbc3e1070a1c4a0b8d4d90aee5bb44194169aa0a148a078c0f12a35058e39587770cea47f4a7d415f8e560c9c1ea83850e96035cb9096d1108e217c475837308225d2407d825708ee2b620acc079022d0556879840d2189054e9df832b1879053e0d681b11f71050e7cd9435251a05dc0354133961e027201ed43503fe0dfa006c04b007a1f1c3e488190fbe00341064131823635fa097c7410699047e3a083450e4d045666583b3021b167c34c410b826a05e461941098b5616bc2d888fb12a9041609a8a3d2259040647a85a9094200d207fc1db09b503d61e08ce119c5038e00187ad0d9a47dc29192f924d61e942cd859909420ea400dc01b0801033636f86e90d31021e1ae826d1a5101c6049841718b900ce00180258dda1bcc37c8025021200cc4f683412f26010c86a8f9b00e2021c07d8e4d04ae042c87d84770bd2158456c40878212009437c86f300660d044f697930dda010c86a8f9b218a01c6207903521a2435c3b2951680874dfc0828cb100e100ce08480430bf214bc37987412efa154c2a783550065010e3768043025d005e00b8034808731cc021879b0005010e010832b2766009492180eb253a1eb416e8f9b09b500961958741196e021c46880cd02120cac02183bb004a4a34ad8810c819b010c373832b0776490c0128109141e101c94686990266033408f81151a51021e19580430776490c0848cd5010e07242bb866723d5021e02186ed0df21b8c19583bb2486009418d80870616047ccba40878dda33543a092950f61010e34b92f90d1655e40794017802e50ea012c32b0e82023404380e302620a2c14293870eba00940a380f5076634a431394ef2d7203fc0b780431fd65c1c0e840ff84fe040207ac14706561d049c3875d050a09fc043818702860d7407a80fe8287051c3ae8087011a1d04a59974d01ff53bcb5c8feb30f1009609880e301fe05bc0b5828501d6009207fc131050a0cac13f80e301fd04c619583bb0316259c19583bb01c6023408486d12f6a34a408a8131029e05a40a1414f82621b4491b816b028704cc17e87cd0aed04ce055884f0aed04c636892830dae33a437b82fc822b0cac1dd92430e820b8c0fa920931a21d741128c5f03e5038e043810906561d0437186f90de61bb408a816f02d60d8c09881330776335465181432f6a038c1074143a9c250c4086413382d6023413f8289050a3c84a1d9431153504c6376852b025f55e43d84115827227b2086d1eb0aed042eb85903482130cac0848f0c817f005c20f4025804a02fa084c32b0e8205c4084830b170232dc08a4109865605c4085874102121a2c34b828b0512043409b854308fd04362438acf0b3a14ac2fd81588213043419581710a7e0424243874124860eec5b88f7d025e4e8c65b809d0b3a17ec78c80be825f04244b3810d86564ecc08a810c823f097c12d835c822b14fc3a08591311603ca086c6d10a7e05c4243859d077a14acbbe875f2d3219a411b86508217041c228410983165ed419583bb2a6a1a5c1458f0d044e04dc2a1973708fe08f40e8410784d22ab2081c52319b2) (q (ReplayFast.packedGroup 6 0x1ea0efc1190252051c08c812903be1eb41548ae1000a1564200807f27d2035c58b41df800a15ec57081f30009065e76a8b7c8233001408c81df170a065c57081f384ea1b1cac341978232077c0028b8501d232a462c8d5c8233178c09080e907e60464200819683bf09dc0024119800a2b840d483d704ea04641ba8859120a4e8cc9f8b50832f2b842f181210d9a502c0748005035251fc0cb85ab23a6046458b419783520f5c4ea8073032e230408c976516fa63745bb40e984c203b43d6812901d21b340ef81f284c3360c13080ed000a0a240a082f5055e5e1c8074289844603ca130c07d05122c347ee8121007a01ec2ec822304c244e2144c07d024203b40028fdd1b26242c0a0979f028d098600280ed01d204a40a08d830806101417a97b1201d03a611185e301e6178c00281df15c210040d4801f01d20464584830705120e7208cc38501ae04620f9c1290242001457083d70446007ca05807b28fe44e42e48b17070a2c520efc0f507fe048207ac121300e01ec1118129000a030407a91390b9207a406b8b5c81eb0f5400240e981d2082cc4c81fa81d34d1c42c890521125d94a7d8b76819f472448088ff11f220a441f91e904c2559200ec2072f1a0c92002c01d000a47dc094401d803a2d240678b3903e62cec3628b450e8a1a8c3958005025200f449f807a803b00740f98b450e56001409487ad27d201fc35e80ed015a2cec3608747070a55b403d8441278e195432b97fc819f00149ca8128803b001409491f700fa2d1400e8b490e8a2cecc64890b0f7a07cc0028129272a46c459c401d967601f4002812905521eb44df93a307a601ec59c85d702b201e406780e8800b2d1400281df03e64e8c1bc8b38800b03d45a4801d00f6001407a8b49003a50fcb53807904e6149c64382f126c5077e0f9872b168900765a28b3b01ea2d240ef81f30e564e8c59c86a3284616b417b890111fe01ec44188a50eb629d42109847003a15fc65b83370d2a153a07ac1f3168a03d459d93a310822ce207acb4503e61e3c9d18b39284623e48d282ab0ba6172c03e807b07461af494283d31a72126c955849d0de203d2155cb450e8a1e3ca39879125ca1b1c35e8ae1056a01ec1558b450b021d140f9872b284623fc4528a7c856b10b47ee807c85574e8c1394143b00e2b82051c1430145058e3a080ca82c32d9c155836d0556058c0b0802105550586155805b1a2a084415a8ca1305e058215ac2ab0422345402d816302c223e48f482ab26760fcc62842ab83b62fca102c00f288d07ae1fd82a882c708142d88d8f02c62c4c68a416380b608142d8816312161ef49fb88d91b0e1ad462841638656363c94598831941058610285b111b24fdca358c511b0e47443384119ae421d2c39583d5064e5b44c4b8163108e217c4fc8371082204640b081eb0bda09243fd985d10710a26332828881370aa426d4085865e0cb4184841b085101be25485530a9e120404d400f85561e7c00780850a5e14dc65a83fd07f61eb429185f50eb6507c0378e9d05670ea40014085801e1eb404242ab801e0aa63d6929c801f1d6c15582a9001d0aae01084d9055306a409042a783c21362013cb99004e2ea214dd5a31cde154a14cc299240a6482103c6d10d5e09ec9868ac7053506369f38307268105069d18225038e2e14395896316aa00f43a58277070a2dac5a4926d00fa0f7c103814100e631cc25e875f161a18cc9f3985111fe063442488a5061e0c343b589710b060ca2152c32501d90a5e3a288ff121a4f94a7d4171a4c205c2149c5d502e10a2e2bf871285131b2c354873d319e30dca7097d50c990a1636597d5267219449ed808284fb1eb43d0427384e62ef40ed8b3884e72ce4139803d03ce33d2002c75b003e001466991b72d4e09f40c281c9093109ce1398cf503ce2ce2139c5e304222ce2130c2730d4a09844fa427186426052136c4eb22f909a614293f484c706a425b94351f89030e061812884bf124c2f58f228337088c445414d8c2a0534841400d801a066a06fc00d01bd096e006937881e70034079402d801a00b203bc00d00ed0966006914c84a700343924251801a12aa126c00d2259092e0069186848f00347bd4245801a3bea11ec00d1dd508de0068c6a846b003449a4233801a365a117c00d26c108a600689a2844f00344cf4225801a1ec2111c00d0799084e0068bf4841f00345f4420d801a2eaa105c00d170508160068d8c83ff003460841fb801a2c2a0fcc00d16d107ce0068b4683df00345bf41e9801a2d7a0f1c00d1829071e0068b86838700345e541bf801a30320d9c00d195906be0068bb8835b00345ed41ab801a2e6a0d3c00d180d06960068b7881ef03dc99041a3801a0f2a0c8cc5f03de0642084c257049a4192053c0a7037a06c483d41058a3e13545b040c38352068a053d139035e420a04ec00d0212041201bc00d01860ac40538efa80475df40558023023a00d48fb803719d24b8c9c985ff0c0654dc11387ad0ebd01be678807c804f027400681a517ce1b241ee827118221a941838773091e234c0378c0b0eb2622409a85ad0e2a23646028901004e20bc115931e834b47dc090406f801a0f7460886a51826291c384806e834300341e8419987ca06820bbc3bf0005041e08382ba82b731841dc879b19c9055685290cd052e) (ReplayFast.packedGroup 6 0x64d40df828504564b5c0d787410a9e1084012869b0d5a1abc31081ad03565f241488988804b47dc005838503d61b1401e825b23e21954922857f05de084c51a890f118a01f44868083034e64d40df8285109208ac96b81af18e6192c1f0874506ee158c365891310c622941d88989306a0c14012806b12b1020e354873d2dae33442a981af06b20cac95180da80df1cac3be88ff114a1eb42dc8083030201bc354873d308e5d24668857f0caa2eec2a99703043212940c780da80df07ac03785b911fe229448088c50e561eb45fb8749326a303c3658385308e5d242bf8655050a08ac06e8bad0472134a06ec90510c623fc42482c7033250448fc800117761abc1d840838e561df447c91a5116e07aa037c8f9234a1eb445b8c088017002c020d1f703d5002e01e80dd0016084426f872b0b72010403e85b312ea23e48d28a3525f25df4301937f0a6a3f5c22c826c808316e4351872b00822fdc15498890b460f4c007817517820c9c9ec40418082069402087490b72123c351872b00061df448088ff11062294037850f00fa16cc4d884b9096a051c05b8421077e18443b591290afe1544b3a8e9c80df01043a486a30e561df447f88a5000616e4251807d0b6617f42bf91ad17760efc5ce98b93229010607189e28017037410891f7007a3a240af86cb042607cc0f181eb24c2243c444890b0d8a123c12d87750946010403781a70c0e1a7c1c7826f0d32127caab845900161c0434988b4801707cc0f186c50eea181c930890b091e1a7c1c7890d114a243c4449331044e08a4287853709da13c421e800b0b72020a005c72d0e8a195437b91f10ece144400582550b0a0a4416480f081076484b7099170106166c723406f83e6078c362956f31a21994287853709da10e4b7099170e360974b6b94e10b7201bc1718a0082bf084c0f981e303d6498448788c51112242c362848f04b61dd40df8609100e562c2208657154a195428784f3034e285496586a90d321cf42dc84a70da245f410684ad05a103761078211272a03742f18bdd3112003c0af827281bb47dc0f5939501ba16ac149839e81bb4e540f580dd11f246940b840dda72a1cac9f38b8d26b22f540f5874501ba19c4930890d107e22943b8873d0d6a2ec41c48cf9235a19542bf8e810aa6080c1a1421184224e545ec421183fe038c609807d146e23e48d291f711e1083e9d181ac83e708bc0f7c7ad01c507ae09081eb0afe083c5f3872b27460a745e741eb83d62f3c2e18c3e83d7128c0f580dd17bd07ae10786a317ce1cac4be85230f5a2fac3be88ff11f2241442488a5234a218c0f0c74931221cac91f83e12e92611c1c298db131225c423b82570ac203ec194417d82fa34da0efc2ef0449050e2f181e08173077c2f180b903c202e4936814283c300f41b641df8bc602e43d689bf12a601ea05cc001028e076c0f081df007a07bc1f381eb28e6242c3de91b1017107be2ec8b0083d700040ed8b08828f00040a381db1619077e00081db025104961118c73034100060928b9d054e02a400083e100fa20dc5cc838503be000c2dc806b22164fec2d141df97320e145ce83e1106e0a9c054800100fa0bbc0ef806b0b464fec88385b327462e32035c353293a01acb7285a283bf0a9c05482ef17320e145ce83e10e56000441b832b007a2e4403e8025260e4a8c0ef949d2416263c5c691f70b6663a45c741dfa1fa43cc2d98a0f062e2e32000c03d17221dcc5c481a10e660df4000800305de168c8fb9299071a2e643079039052e49142ae89ce832f06840794125824a051e0a381df0802065a0efc121034b003cc444197855204820a3c1210f5a07ac0764125824a051c01e805e828f008403d4125804204660f3800481eb016c00240d58342000a060c03d024102660078c7280f7084400240698d5e1bb40cd4005828603043d6809900d207a4002803d00f64fa40f7844101aa54346558ae081ab01ec03e8cef0bae11848bf40c1813201a40f481430416001409480c100e6068c1c480d500f60464117984d15c223943eb88530c5a07ba06ac5c92b69030606080990286082c00280d500f604643ad87410e4e2ac418f8125065a10541c286af0d9a0fc46498ca303e22b8454681a50eaa07ba06ac1290182026403481e90286082c00285810e92172406a81ef01ea069439681470caa5f84115832707aa0e141c1948e828f0264105812901ea069439685810e921d9c0608069028607a42e480d503de1d6400288eb239610546498ae1320a16a207ac099041601a40f480c10b02172406a81ef0cca1f2a06ac74913f606943e5865511fa15a4462870b30950306060814301da1eb404c81fb04160014aae830715c20ffc07a40c1828603b43d6814680d3050c03480ed003e1eb4014406982860264105800501aa01f406086af070a2b8403487d703dd03560a181a901aa06a40a3c099045d050e04c825882330f4c1eb8142813300140a381190e8a0f6c3c781970e56077c074900f0d8a4f7c3518ca9013104660a38119025200141038277028e077c00293a103e5081e3d68140832f03a40ef827b19a5051e07481df04f6334c0748005040e2e1408c812916ba051c1ed89a10f3201cc48587bd26b22ddc3e58665032d081e07481df023204a43d6950d040e0c9498682670616166c11641f381ae)))) (q (q (ReplayFast.packedGroup 6 0x51ec47f8039175e0034c0383d30c59016600e8041179a1b3401c8baf17920e2400880df022e0164054806b000220ac0c688ff07a622948d7940b178101ae9d18059015201ac32a801d022e00e45d78bc90712004406f8273046a1a8ca1183330ec2240447f870f0e221d243a3857f110620fc19e8bc10d7a080cacd81eb0d92478c4ec80b704de068c04a406b803a0164054811700822f3401c8baf17920e2400880df00d6240447f8905111220fc4528863235e2f040678bc50c0e655435e991323521b2421c93a304e6276421782c905a61042035c01d179200449ac947b178a4e6411a4059803a01040f78bcc808300740208bc1007a00e43c780e2808300745e48039175e004402c80a900d61754020406b802200e400e8baf179201640548297114a310432a807d12161ef4035935923622f141d5827280fb1e3c30c92bc80b346bc2e588a5052d00e626c80a9007a007402c8bc109b202a400e805917920e140208011003a01645e4872b00ee2f342ea86c523e200e4b5486550d3a572a03bc1ef0241016609081a500160092013c159022e3274139401d872e007402c802702410166008807730b6026a013c7ad0159007603b80270002004400e94050f9601f421086552da223acba480d700b228da06bd1d117b1007603b801130b6007404dc2771825007600880e90eb6007460280d717dd0076008935912024cc40138001072e026c3cd801d080103a603e801100ee0c9c1ea9889082a02a42d892eb0e3101de00880df00221cac398802700023014008872b23a201f403b8a3717b101dea02842100221cac5ec805991f247a497486770b6623e48f4890111064ba4bf88681032a12ea013c02701520a3c1cb801103ce03a2013c0590f5a009a02cc2770049009e147839701d900360068077002200043998059040a009a03bc337004a065a02cd8971791003600680110002472447f883f083a12cc601400d80020cdc006818700ee1eb400891c911fe22943a38cf90caa655447c91a5247e00445e68059181101de00891c911fe22943a38cf90caa0e241f7995511f247a441f8733015208942c086cd00ee033c5e2956507a6502a067d7030e7a080c65b831f067901de0088bc117de016644080ce801b004400091c911fe22943a38cf90caa0e241f799551202003400580a90b022fbc09593992e06108433882030b5a279c03e400d80160cdc06a8011044a00343ce805900ed03deb5a920f275d03c6365823280230044090800b03fd039e35f8385121a2294424890f118a0f843a88cb306ee18f4386813d08720f24c2340df8e56037a071c1a301e5037e39982b681732b8405c80df0042079c65740df82862b8205cca6b01c62b8405c8c2101be0db401e813481bf037c62388f9234a47848dc8c968173037c57080e301ce02e40f38c1c81cf2b848dc80df105623e48d288ff114a21243a2872b30e61b1435292872f02016c1958741192a27840f0943d1921038e57097cf00b5037e06f88c315c1037e01e837b0365037606f8128806f4b2401b406d850601b2008c24b0021000600081aa81b7070457c40cb837636b205dc12f1d3d029e29e80ca812f1b148f6408181023efc0dc91388127025c0e986cd28161e9cad18723014e05aca4e838d295e388404940a78d9a1e9c391809703a6502cad192a7246e03d204bc0a70135020e3ad9512804b00940ff4081837a3ef2038c4df09d64ec488a406fa256090c0dd891b1f75014648d80b4809f17ac895403997162f24c6581c2803335840859012802b176404b401183e6078a003c011000e0054001840d00ea0014bca803324862b84867927307ca0f8c10380bb1bd217c40734015800e10340ed81e700063bc4177800d07ed001e00381e703b63d9c8c1800305de0fdc0fe8224800f001c008c38d00e9001e866833700ea03ec7b38003000e4104008801902aa429401c83492012005414f812c807352741b1816f08c601c489d847108ee44bc2a191348033099400c95070de6036a00cc265226611cca8391348023055c02680fb0e8200441a3803904ae092489d90b714061c9a008cf6702aa42941278010800f3d9c07d874100ea01bc02781550102001c804811b0692006489a8165002201448988c4f31c500661a48018800f03ec19b815d000e0042040c08106560012040c46302d61d041b1949d00e244ec0988082809f01d40378741068e013c040803880df05ac12b806e81030994231949d0101036e89d808388ee44d2037d55b2275013e028804f226242dc62781f52b56192c16d403981f60cdc1aa900902ba3912008c039066e03dc3e38dbd00222064804820906aa4292012cc1306ca01f48fb861b12161ef451b935917b2301435680dc8017002c3d6802503c647dc037869b0d461a745ee80dd181101ae41580b8804b47dc0f586c5007a002c3d685e300fa0094037869b0ce61a94351800100d6036c04140dd8a5e10d49e440db8e561d143ba8c7f0642243448588e103ca20fc3de827111661dfa041d3a3176101ae63981cf076100968fb81eb007a002c3d6825b146a0f841c2890d10920094394870d0e5e1cb465981af034e08ac639875f0cca5ef45684025a3ee07ac01e825b146a244c431890d1092243c462933100160e1410982ef0d8a1dd492291f10afe195404181a70c0e) (q (ReplayFast.packedGroup 6 0x3c7c0178cd9025250d478d803f0086048c0178495094250d402480c5293a091a024ccd9050100be24d937f005d010e2d180a709361254347868900020e6402483bf01321e1c66082790252010c0178cd8807f23d42508035286a4ef40a587d3011e00fc027c00b00930e64022c009034100fe250874106120d844cb8554805f12540008c4d18c2052c24a8c4d0002318401f8151286a108c29c80890b4600bc09180a7008a1bcc0ef875b00aa344c00597d5040a08ea01fc495189a054434486970d1e2b1ca1a88e714be01243c382510eb6015401f8124809309e40004045800212546268c610d1e054495f80c32061010e1fa8f050b524dfc8c540418d221a5c9fa80eb0a0500fe004800a807706f40db81bb1f39009e75f8be5095e4bd2006c95f1f890026006800903b100360048041071a0a1c0138001001a009c00081bd004e0104143838d001200fc597803b00023ff47ac81b10d5e067c83680432a0a358c235403f800206f40dd8fb48077000458d800d837a05e2004c041071a0a1c0048b1b001a000401d805101b100ee00680010082002458d838d050e3e62006c03b07f202e401380210082016c0048b1b07a60e3414381d121260034ac2803f0a4500ee1fc80b90082016c013802101a200241e9838d050e0a3c0e5800d0076081c3a895c900b224344858a89109222943de804b10660c6432a8c4100f900ee2f18b1b20f240fc2918a930a7e150c7b28d6d2d1d003609482250bd21794372912280130f4c035800d00920fe401d81cd00ae01041c681a9050e09fc14786af009e00240258cd50dce401c7b280452995013e05c802100820e34143827f051e013c2f1806100ca40fc6678a932a3a3d92027c129044a013c88e40658d1e1abc020838d050e0a3c2f18061207e180c3808a9306be3d92030c5e300820e3471881a9050e0e5c10387512b92244c431806510120182032c7ff02fd01860f680fb0821015e020838d017200840d48073050e40a47f29079021e089410385e30ea20164544804b20de03f4923404b815e13dcb83403b80920fe405c806b004e00840d4800d008201cc1e9838d050e09fc02b85e303a2018402580651c6e3f9471990790076057407781df040e1abc83987510d8e572402c890f15121234036906f0bf61be43798ac720e2633483b94e102122a72036c0f9101e21ec4de84e90142113425688ac80cb178c0138041071a0a1c032852300e23cd40654065804e06a4020838d072e05fc2f1880510021f8440580db00ca17ec50b80f880cb39c407c40618bc600840d4804100e60e34143827f072e0a3c7d28f911f760574103803f15221abc3a88f0b00b20ac40bf8ac7100238b4b7f4057804206a41cb8129044a41e48038fbb0222027c0bd88050fc23eec83c81d10bd201948918e09222901260068041071a0a1c013800100c2015c024406180020034020806b00e60e34143802700c2081c12140618bb200f403c405780020034020838d050e09fc1218225141e1abc1f8820509362c7a006c00d03960142006c041046e01ac1a0800c807f00840208073050e081c3a886c72b9224344248059007e1bd437c805680b3081cae4890d10921b1c36f86e300af0184419872f051500360208237001a0694203806d141e0162006c001008208dc1c6828704fe04a47cc950500ae003405a86f900dd01ae020838d050e009c02d800100ea08dc028863b00d63e6203ac0011dba2cbc024c14f03763e92013c041071a0a1c024805b0002009c0dc81b51f7240f45978b1b13e5009e0208049050e0e3403a808100b6000488483a900a23e6401380a280eb016c03a80008103016c090407581b241d458d8193200901ae175928c80930104143838d225601ac03a81a5009101f61058061117a1bd43798b7d26b252ac5bb40618d8e082c409806102762df418280f116a101ae03a803d008201cc000807500d6081c03e83e10ea21e54486884909de01e203ec13f041501e609f81f880eb04840358021044901ae020838d050e44aa028c3a9165e0142024c1df252d00fe024807504fe6314bb886af007e5c7432a8203044a016410b81f5106615fc0358b2f1ab101ae1e9804100b60fe405c828702821d44ae4890f121a4cc4452870704165e145bb40598732044c5444049871a0106be780e48067000487f81bb1f6500c69098004803b00c400e800100fe100c02080330dd60cd2020c031003a000403f82a5080500ce01880ec803b00c451181a9003a00c478f81a90a5a00c49e28325047a000a018c52b044a1e6c29686ed0df21b8c293838d00620004112838d0f36047c1c6801f06ae165c15d40318e8206a40188c6118be332c1d480328073184c0e98000804b00040408bc700922cbc08e81c48017068c07a800b0002009462b8b2f1f3500961c6800503460094143863a804f0bbc0b4402581ea002c08e8bc71636068c7cd8000803b1bac01840119eea06f4811400d82665c3cbd1400b8346000c00580f500022c6c0a6400b800a3bd4177800501ea03fa000c00d0002002c090400d801a1e3c0128120801b01dc6094001807200740088baf17920e240208bcd001a2f043a480270002061c1f787ad0b0202a2013c01d00822f3402c82c7004d003600e8041179a01641638027002200745e48041179a016403c82732b7e) (ReplayFast.packedGroup 6 0x2d442d68096803300340948015002e172c002878f044a002c195875131062b84363941c802f00540068129002e0014004875102c22c0439586a512fe46e45ab4017802e03040028015031647743e0829515c200e4a1e928b00122c1c584823101cd005e00a875107c21a94060800524ae47742468ae10e122c8a00ac00d005200540038140802b00144a980150e562e1200ac00512a600540bb8b0d0656062cc4180e115c206341c28b84802b00140048007034203cc10380d480230024002400b8086002a007ce2b15ae1c0a006c03d000e004400691f7007e531c97180ab272616ec2dc977d0b420054018800f0016094c111871b3036088473a4015a3ee003401f92e319d24ea441985b92efa0224a6385bb2726000400b826900c60024a83801900363bc4013801522ad006e00b800d23ee00fc97193932752022467488330b7209a4bbe80630012541c00c8001020a006a00cc03f047a068496180192a6e08fa00dd50721a90066011803e80230044935400d802e006c00080190019006e00b801103a1006600b8f9b18c206a400393fa802b005433840178bc6005c00c91dd00f500662dc8019106605b46d28016803316e400b91f707da00acb8380190022075200cc017039249aa00bd299007d00460a1818b0009003601d800c801f034c00540078d9a0074007875b0eb2001c3cd93a3002201dc1ff807f0016032400b8083060248944e68fe1063a14ec3579405163a1bea00bc01d0eb601dc00880c9000e1e6c03f93a3002e313466c4017803a003c3ad8077000a001c3cd83ff2746005c2d48689140a040c0258c2703a1005e003801d0f3601dc3ad8011019246440078005001601fc1ff87590b3e06240c281032e1e005c00d801914b22afc10e98cd0479006e38d86f72bc21b9c378862905425554151823c80331b3400c8489320e03b200cc00b08be116cbb980ec802f152400c4011803a001c3cd800f0d9a49ac2dc92ef23ee4be465186030a6a148c2cd801b003a1d6c00780130009001e0039265003a003c3ad800505521d6401f85a900be1a5c049824500ba074cad181d52d26012c12f4007803a003c0028033004a00cc94e802f055200743ad8723030a001c01695a302d648da003c01d0e46003c3ad802f002216fc2cf801700660614154805f03124a740eb9693003e0d8c91b8ab500d20fc41508006803f5a4c02f8759001e1c8c36681390a7e152403483f1006a34a404381070646024404486ff003e14e201ac2a103ee11fc54a819b0dfe086cae240338022167c366929d003a003c65f85bf0eb2017435782b9194600cc15480488067003c3ad80050eb200049d397d7014a00ca00bc011253a167c2df801d001e1d6c00287590d9a1aa465183f1002e00049d397d701ee009465f82b900ba0104019c03b12be098a00bc0110b3e1aa41f886cd194600bc00e87590eb6003c391871b030a07c4111801f0066087c10c8035002e544405f4033810e5b5a008c02f055200743ac875b001e1c8c38d86cd2efa00cc35493a300220e4c2d082190d2e5b5c10080870cda09041f98222802300140008ccb023a154c1808cc7002100cebbe93a3005e007438d80330aa604dc2a782a90eb6003caf69181019228aa019c01d0e361d6c14d91d3001e001401782a90d9a0c049d185a12efa3fcc91286891d1a2a2c09b8ccb00be61e41298e6d1dc100be00e800f0015007636687a7003a1cf439386a90d9a00bc0058415065a0cbc1f881f100660a34b1480b28067007435486cd005e002c20a83f10e7a1c9c0588338805f1cf439386a918e600240ce8331075e014c05e401d803a1b3413e87a7001600840178205000208dc1c6828721fe00cc0db89512071007620a85a9003a1d0420a8c730d9a011409787a70b424e8c29f8dfb008e01340c88000809b1d04393832d0d9a1e9c924812f065e1054639827d00be596c026808929b602ea023cc73008a1b3420a87410e4e0cbc00e87a70b4209f429f92c7025e013c02f804d008e04bc05d970f1115013e3668ccb178e2b2420086ef1cfd013696386cd033601a466a8ca3199658a490040478df2222a022c01d008a1d04393832f18e61b3413e85570aaa1e9c9638005008e544c02686af022a079c02f404d997e0d6a023c6cd18e609f408c81fc803b01143a08727082a31cc366827d023e0d5c1a485570aaa16fc0b985a90f4e2dc46f4949d156a5784a6d81fd008e00740268004803b0074912404d8bd6164a022c4150b521054366804f008a03343d040458d9a105402786990e821c9c022853118e64b1c66a8005082a01342d0853b30110136357812518e61d0439380452f361bbc20a8e3f314e168470885490a763c5c5108a0b1b6a3bbc2c980690a12156c026825711d9013e3a08727065e1a2c63986cd04fa332c024c11900bd0116042816705a9010e00480d4807f49ac01740398e3e1d0402283ba805f16a401f802f0072168c0218a1303bd010e01c85a3005e010c0058ab103bd00e6017849b000200e402189f700160ee40ad8404807300bc24d868f0d1223d4000803918c22cbc7828b1f05e60534128804928ea0892024c4a10d2e1a240058223057e5dcc1ac82ec807f128424d8049007e00041808686807f013c2d18ab103be00be017803f0093010c0b1800a807f3c7c000402f8002))) (q (ReplayFast.packedGroup 4 0x4aecbd48699000e004c5638022802b001c007803f00b65f1495d8c87002a1b445208016802b4aec64c4013801e00fc02d97c50626001c00780092436005c693803714a5003e0048007001e0054473400f800e4aec004800f00ce0fa2007c00f0012004c1128f10802756e400d81a1044600fc84988330306004a007d5b900360684111832b001200fc01090932f3a077c00794a706c20ab43a9401b801a001c07940178012100c6938c66802b077c6ed4009801a00fc2d1853f00b6001c19c85a900361524344868f1506089400a8103002e462c37d83a5003209ac33780092f3a022c18e40158b52128434b91b700b60ce42d1962105f60d6400a82012e0e0a640e883a52b45008e112918a802b005402d401f83ba000200ec1e70031006e09b81008033001c04e8007026a09348b98ca7026a1cac00393a304e625d447f88a51356045c11297490caa0a9200bccd90a7e3f8200ad81d04a5004694c947c800b00340908005002a001c0e380170656620c570800d237200440fd812903d2173ca2b891310c60c1c4c4820a802f00440d08073002e2b840c5981e802f005400381c70022031c0fd4015801a00a40028015001a04a400480170b96006406e8b0923720e7c57f40198d4a0064395800d0252005400b85cb0ea200148dc93a316ba) (q (ReplayFast.packedGroup 2 0x2c0008003136a05f45978f268007002400183ad27e60cac3a08001136a05f4a1a950512a200440a9928d189e1b4466f808f011a167c08685550d5202fc21b4009801a004c01f805b0e82003c35792bb00120054bd48017318a0afc1a582150442040447a8127028a05248f782df1f86167200bc00f0d5e) (ReplayFast.packedGroup 1 0xa000c004818b000e0002001c00d00390006000800d003e0062000c001001a0892000c0090566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41227 : (runProg 6 (evenMask 217) (s41227,get4 s41227 0) p41227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h91 h96 h106 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s41227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7123,(R u1 Z4 1)⟩,⟨Z859,Z4285,Z859,Z859⟩,⟨(R (R Z1600 u91 91) u96 96),Z5041,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z6130 u30 30),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩⟩,⟨⟨(R u68 Z165 68),Z3671,(R Z7358 u30 30),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z4598,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R Z5232 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R Z7695 u30 30),(R u68 Z361 68)⟩,⟨Z1180,(R Z4759 u78 78),Z1180,Z1180⟩,⟨Z2022,Z5533,Z2022,Z2022⟩,⟨(R u120 Z2909 120),Z6694,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z623 u45 45),Z4080,Z7833,(R Z623 u45 45)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z4897 u78 78),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2248,(R Z5799 u124 124),Z2248,Z2248⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6873 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7166 u64 64),(R u65 Z23 65)⟩,⟨Z908,Z4375,Z908,Z908⟩,⟨Z1712,(R Z5070 u124 124),Z1712,Z1712⟩,⟨Z2585,Z6210,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z187 1),Z3730,Z7518,(R u1 Z187 1)⟩,⟨Z1103,Z4667,Z1103,Z1103⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5282 u124 124),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2760 53),Z6518,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3973 u78 78),Z7725,(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4782 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2055 u56 56),Z5570,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2936 121),Z6744,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z665 16),Z4114,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R Z1472 u30 30),Z4925,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z5851 u124 124),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z6914 u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,(R Z7248 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),Z4417,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1782,Z5132,Z1782,Z1782⟩,⟨Z2646,Z6270,Z2646,Z2646⟩⟩,⟨⟨Z264,Z3786,(R Z7624 u111 111),Z264⟩,⟨Z1126,(R Z4698 u124 124),Z1126,Z1126⟩,⟨Z1959,Z5328,Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R (R Z6557 u30 30) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4008 u78 78),(R (R Z7747 u30 30) u64 64),(R u27 Z512 27)⟩,⟨(R Z1313 u30 30),(R Z4820 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2176 106),Z5662,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6796 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z720,Z4162,Z720,Z720⟩,⟨Z1533,Z4970,Z1533,Z1533⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z5990 u30 30),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3339,(R (R Z7000 u30 30) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3616,(R Z7287 u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),Z4506,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z5182,Z1817,Z1817⟩,⟨(R Z2689 u56 56),(R Z6398 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z328,Z3837,(R Z7666 u64 64),Z328⟩,⟨Z1158,(R Z4734 u78 78),Z1158,Z1158⟩,⟨Z1979,(R Z5400 u124 124),Z1979,Z1979⟩,⟨(R u120 Z2891 120),Z6630,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4044 u78 78),(R Z7779 u111 111),(R u4 Z561 4)⟩,⟨Z1338,(R Z4858 u78 78),Z1338,Z1338⟩,⟨Z2196,Z5720,Z2196,Z2196⟩,⟨Z3060,Z6835,Z3060,Z3060⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4209,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5005,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2426,(R Z6062 u30 30),Z2426,Z2426⟩,⟨Z3386,Z7049,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R Z7128 u30 30),(R u1 Z9 1)⟩,⟨Z885,Z4290,Z885,Z885⟩,⟨(R u32 Z1611 32),Z5046,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6146,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3684,(R Z7392 u111 111),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4612 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),Z5249,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6486,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R Z7702 u111 111),(R u68 Z373 68)⟩,⟨(R u32 Z1187 32),(R (R Z4765 u78 78) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2027 u111 111),(R Z5539 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6710 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u109 Z640 109),Z4094,(R Z7837 u111 111),(R u109 Z640 109)⟩,⟨(R u32 Z1407 32),Z4905,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2264 u42 42),(R Z5808 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3205 u125 125),(R (R Z6882 u64 64) u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,Z7177,(R u65 Z28 65)⟩,⟨Z915,Z4380,Z915,Z915⟩,⟨(R u106 Z1743 106),Z5081,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2607,Z6226,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z208 65),Z3753,(R (R Z7530 u30 30) u64 64),(R u65 Z208 65)⟩,⟨Z1110,Z4671,Z1110,Z1110⟩,⟨Z1935,Z5293,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6530 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z440,(R Z3977 u78 78),(R Z7729 u64 64),Z440⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4788 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2060,Z5575,Z2060,Z2060⟩,⟨Z2946,Z6753,Z2946,Z2946⟩⟩,⟨⟨Z705,Z4120,Z705,Z705⟩,⟨Z1476,(R Z4934 u124 124),Z1476,Z1476⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z5866 u124 124),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R u120 Z3292 120),(R Z6929 u111 111),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7254 u30 30) u111 111),Z88⟩,⟨(R u4 Z976 4),Z4470,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z5141,Z1790,Z1790⟩,⟨Z2658,(R Z6290 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3793,(R Z7640 u111 111),(R Z279 u78 78)⟩,⟨Z1132,Z4704,Z1132,Z1132⟩,⟨Z1964,(R Z5337 u124 124),Z1964,Z1964⟩,⟨(R u53 Z2822 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z532,(R Z4021 u78 78),(R (R Z7753 u30 30) u64 64),Z532⟩,⟨Z1317,(R Z4825 u78 78),Z1317,Z1317⟩,⟨(R u106 Z2180 106),Z5679,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3002 57),(R Z6803 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z743,Z4169,Z743,Z743⟩,⟨(R Z1548 u96 96),(R Z4976 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2406,Z6010,Z2406,Z2406⟩,⟨Z3353,(R Z7015 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,(R Z7342 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z4520,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z5190 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2699 120),(R Z6410 u30 30),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z333,Z3858,(R Z7681 u64 64),Z333⟩,⟨Z1163,(R Z4740 u78 78),Z1163,Z1163⟩,⟨Z1986,Z5411,Z1986,Z1986⟩,⟨(R u120 Z2896 120),Z6646,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4048 u78 78),(R (R Z7795 u64 64) u111 111),(R u68 Z574 68)⟩,⟨(R u27 Z1347 27),(R Z4874 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨(R Z3074 u64 64),(R Z6842 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z4234,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u27 Z1564 27),Z5010,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2461 16),Z6082,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3413,Z7059,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,(R (R Z7134 u30 30) u111 111),(R u1 Z13 1)⟩,⟨Z891,(R Z4302 u124 124),Z891,Z891⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5054 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6162,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3692,Z7501,(R u68 Z173 68)⟩,⟨Z1077,Z4651,Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z5259,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),(R Z6493 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,Z7714,(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R Z4770 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2031,Z5553,Z2031,Z2031⟩,⟨(R u57 Z2922 57),Z6734,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4098,(R Z7845 u64 64),(R Z646 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z4912,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u106 Z2269 106),Z5838,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3232 u64 64),Z6890,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R Z7187 u64 64),(R u65 Z32 65)⟩,⟨(R u27 Z935 27),Z4396,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1750,Z5106,Z1750,Z1750⟩,⟨Z2611,Z6246,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z218 65),Z3759,Z7583,(R u65 Z218 65)⟩,⟨Z1116,Z4676,Z1116,Z1116⟩,⟨Z1942,Z5301,Z1942,Z1942⟩,⟨(R u117 Z2784 117),(R Z6538 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3986 u78 78),(R Z7734 u30 30),(R Z464 u42 42)⟩,⟨(R u121 Z1279 121),(R Z4794 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,Z5580,Z2071,Z2071⟩,⟨(R u57 Z2951 57),Z6768,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z709 16),Z4127,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1485,Z4940,Z1485,Z1485⟩,⟨Z2364,Z5958,Z2364,Z2364⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6981 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,(R Z7262 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4488,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R Z5162 u124 124),Z1802,Z1802⟩,⟨Z2662,(R Z6361 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z302,Z3801,(R Z7647 u30 30),Z302⟩,⟨Z1141,(R Z4722 u124 124),Z1141,Z1141⟩,⟨Z1970,Z5362,Z1970,Z1970⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6594,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4026 u78 78),(R (R Z7758 u30 30) u64 64),(R Z544 u91 91)⟩,⟨Z1325,(R (R Z4846 u78 78) u124 124),Z1325,Z1325⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5691,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6823,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4186,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z4993,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2410,(R Z6026 u64 64),Z2410,Z2410⟩,⟨Z3372,(R Z7026 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,Z7348,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z4542 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),Z5201,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6426,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3862,(R Z7687 u64 64),(R u4 Z340 4)⟩,⟨Z1169,(R Z4746 u78 78),Z1169,Z1169⟩,⟨Z2001,Z5521,Z2001,Z2001⟩,⟨(R u120 Z2901 120),(R Z6662 u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z587 68),Z4058,Z7810,(R u68 Z587 68)⟩,⟨(R u27 Z1363 27),(R (R Z4886 u78 78) u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2225,Z5737,Z2225,Z2225⟩,⟨(R Z3078 u64 64),(R Z6846 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,Z5024,Z1569,Z1569⟩,⟨(R u16 Z2472 16),(R Z6098 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3420,(R Z7067 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7142 u111 111),(R u1 Z18 1)⟩,⟨Z899,Z4310,Z899,Z899⟩,⟨Z1680,Z5059,Z1680,Z1680⟩,⟨Z2575,(R Z6193 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z180 1),Z3725,(R Z7511 u64 64),(R u1 Z180 1)⟩,⟨Z1095,(R Z4662 u124 124),Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z5266,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6505,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z3947,Z7719,(R u1 Z402 1)⟩,⟨(R u120 Z1221 120),(R Z4777 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2051 u56 56),Z5558,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2929 57),Z6739,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z657,Z4104,Z657,Z657⟩,⟨Z1461,(R Z4918 u124 124),Z1461,Z1461⟩,⟨(R u106 Z2279 106),(R Z5844 u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3237,Z6906,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,(R Z7238 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R Z4410 u124 124),Z956,Z956⟩,⟨Z1765,(R Z5112 u124 124),Z1765,Z1765⟩,⟨Z2634,(R Z6253 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z248,Z3776,(R Z7590 u30 30),Z248⟩,⟨Z1122,Z4688,Z1122,Z1122⟩,⟨Z1948,Z5306,Z1948,Z1948⟩,⟨(R u117 Z2788 117),(R Z6549 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z3994 u78 78),(R (R Z7738 u30 30) u111 111),(R u106 Z482 106)⟩,⟨Z1296,(R Z4814 u78 78),Z1296,Z1296⟩,⟨Z2078,Z5656,Z2078,Z2078⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6775,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u16 Z713 16),Z4142,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1497 u125 125),Z4950,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z5978,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3323,(R Z6989 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,(R Z7275 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4493,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R Z5175 u124 124),Z1813,Z1813⟩,⟨Z2674,Z6378,Z2674,Z2674⟩⟩,⟨⟨Z316,Z3809,(R (R Z7651 u30 30) u64 64),Z316⟩,⟨Z1153,(R Z4728 u124 124),Z1153,Z1153⟩,⟨Z1974,Z5371,Z1974,Z1974⟩,⟨(R u117 Z2846 117),Z6614,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4038 u78 78) u124 124),(R (R Z7765 u30 30) u64 64),(R u4 Z554 4)⟩,⟨Z1331,(R Z4852 u78 78),Z1331,Z1331⟩,⟨Z2189,(R Z5705 u124 124),Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z6830,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z757 u111 111),Z4198,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1556 32),(R Z4999 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2420,Z6046,Z2420,Z2420⟩,⟨Z3380,(R (R Z7035 u64 64) u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,(R Z7352 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),Z4548,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),Z5226,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6450,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,(R Z7691 u30 30),(R u4 Z347 4)⟩,⟨Z1176,(R Z4751 u78 78),Z1176,Z1176⟩,⟨Z2009,Z5527,Z2009,Z2009⟩,⟨(R u120 Z2905 120),(R Z6678 u111 111),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z605,Z4074,Z7823,Z605⟩,⟨(R u27 Z1367 27),(R Z4892 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z5750 u124 124),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3158,(R Z6855 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z845 65),Z4258,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1593,Z5036,Z1593,Z1593⟩,⟨Z2494,Z6118,Z2494,Z2494⟩,⟨Z3427,(R Z7117 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,Z7124,(R u1 Z5 1)⟩,⟨Z864,Z4286,Z864,Z864⟩,⟨(R (R Z1601 u91 91) u96 96),Z5042,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6134,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩⟩,⟨⟨(R u68 Z166 68),Z3675,(R (R Z7359 u30 30) u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4600,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),Z5233,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6470,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R (R Z7696 u30 30) u64 64),(R u68 Z366 68)⟩,⟨Z1181,(R Z4761 u78 78),Z1181,Z1181⟩,⟨(R Z2024 u111 111),Z5535,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2910 120),(R Z6698 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z637,Z4086,(R Z7834 u111 111),Z637⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z4901 u78 78) u124 124),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2250,Z5800,Z2250,Z2250⟩,⟨(R Z3183 u30 30),(R Z6877 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7167 u111 111),(R u65 Z24 65)⟩,⟨Z911,Z4376,Z911,Z911⟩,⟨(R Z1734 u42 42),Z5071,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2598,Z6214,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R Z7521 u64 64),(R u65 Z202 65)⟩,⟨Z1104,Z4668,Z1104,Z1104⟩,⟨Z1924,Z5283,Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z6522 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3974 u78 78),(R Z7726 u64 64),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z4783 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),Z5571,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2938 121),(R Z6745 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z667 16),Z4115,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1473,Z4928,Z1473,Z1473⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z5852,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6916 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,(R Z7250 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),Z4418,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,(R Z5135 u124 124),Z1787,Z1787⟩,⟨Z2647,Z6274,Z2647,Z2647⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R (R Z7631 u64 64) u111 111),(R Z275 u78 78)⟩,⟨Z1127,(R Z4699 u124 124),Z1127,Z1127⟩,⟨Z1961,Z5329,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R (R Z6558 u30 30) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,(R Z4013 u78 78),(R Z7749 u30 30),Z515⟩,⟨(R Z1314 u30 30),(R Z4821 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2177 106),Z5673,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,Z6798,Z2999,Z2999⟩⟩,⟨⟨Z723,Z4163,Z723,Z723⟩,⟨Z1535,Z4972,Z1535,Z1535⟩,⟨(R u106 Z2385 106),Z5998,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3341,Z7005,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3619,(R (R Z7291 u64 64) u111 111),(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),Z4510,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R Z5184 u124 124),Z1818,Z1818⟩,⟨Z2690,Z6402,Z2690,Z2690⟩⟩,⟨⟨Z329,Z3839,(R Z7670 u111 111),Z329⟩,⟨Z1160,(R Z4735 u78 78),Z1160,Z1160⟩,⟨Z1982,Z5401,Z1982,Z1982⟩,⟨(R u120 Z2893 120),Z6634,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4045 u78 78),(R Z7784 u111 111),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1339,(R Z4869 u78 78),Z1339,Z1339⟩,⟨Z2198,(R Z5722 u124 124),Z2198,Z2198⟩,⟨Z3066,(R Z6836 u111 111),Z3066,Z3066⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4210,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u32 Z1561 32),Z5006,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2454,Z6070,Z2454,Z2454⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3470,(R Z7131 u30 30),(R u1 Z10 1)⟩,⟨Z887,Z4291,Z887,Z887⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5048 u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6150,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3686,(R Z7394 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z4620,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z5251,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6489 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3882,(R Z7704 u64 64),(R u68 Z379 68)⟩,⟨(R u32 Z1190 32),(R Z4766 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2028 u111 111),Z5540,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2917 57),Z6720,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u109 Z641 109),Z4095,(R Z7839 u64 64),(R u109 Z641 109)⟩,⟨(R (R Z1441 u91 91) u96 96),Z4907,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2266 u42 42),Z5809,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3206 u125 125),(R Z6883 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7178 u30 30),(R u65 Z29 65)⟩,⟨Z917,Z4388,Z917,Z917⟩,⟨Z1744,Z5087,Z1744,Z1744⟩,⟨Z2608,(R Z6230 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z212 65),Z3754,(R Z7577 u64 64),(R u65 Z212 65)⟩,⟨Z1113,Z4672,Z1113,Z1113⟩,⟨Z1937,(R Z5295 u124 124),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6533 u30 30),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z446,(R Z3980 u78 78),(R (R Z7731 u64 64) u111 111),Z446⟩,⟨(R u121 Z1268 121),(R Z4790 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2064 120),Z5576,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2947 57),(R Z6754 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z706 16),Z4122,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1479,Z4935,Z1479,Z1479⟩,⟨Z2348,(R Z5867 u124 124),Z2348,Z2348⟩,⟨Z3293,(R Z6958 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3577,(R (R Z7256 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4472,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,Z5142,Z1791,Z1791⟩,⟨Z2659,Z6350,Z2659,Z2659⟩⟩,⟨⟨(R Z280 u78 78),Z3794,(R Z7642 u64 64),(R Z280 u78 78)⟩,⟨Z1134,Z4705,Z1134,Z1134⟩,⟨Z1965,Z5338,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6566 u30 30) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4022 u78 78),(R Z7754 u30 30),(R Z540 u91 91)⟩,⟨Z1319,(R Z4840 u78 78),Z1319,Z1319⟩,⟨(R u106 Z2181 106),Z5687,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6805 u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z745,Z4170,Z745,Z745⟩,⟨(R (R Z1549 u78 78) u96 96),Z4977,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2407,Z6014,Z2407,Z2407⟩,⟨Z3355,Z7018,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,(R Z7343 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z4526,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R Z5191 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2704 120),Z6414,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z334,Z3859,(R Z7682 u111 111),Z334⟩,⟨Z1165,(R Z4742 u78 78),Z1165,Z1165⟩,⟨Z1995,(R Z5415 u124 124),Z1995,Z1995⟩,⟨(R u120 Z2897 120),(R Z6650 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4050,Z7803,(R u68 Z580 68)⟩,⟨(R u27 Z1349 27),(R Z4875 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2215,Z5733,Z2215,Z2215⟩,⟨(R Z3075 u64 64),(R Z6843 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z4236,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u27 Z1565 27),Z5011,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2463 16),Z6086,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3415,Z7062,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R Z7135 u30 30),(R u1 Z14 1)⟩,⟨Z892,(R Z4303 u124 124),Z892,Z892⟩,⟨Z1659,(R Z5055 u124 124),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R Z7502 u30 30),(R u68 Z174 68)⟩,⟨Z1079,Z4652,Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z5261,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z6494 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3886,(R Z7715 u111 111),(R u1 Z396 1)⟩,⟨(R u120 Z1212 120),(R Z4772 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2032,Z5554,Z2032,Z2032⟩,⟨(R u57 Z2926 57),Z6736,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z653 16),Z4099,(R (R Z7847 u64 64) u111 111),(R u16 Z653 16)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z4914,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u106 Z2270 106),(R Z5840 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3233 u64 64),(R Z6898 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R Z7217 u30 30),(R u65 Z33 65)⟩,⟨Z940,Z4398,Z940,Z940⟩,⟨(R u106 Z1752 106),Z5108,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,Z6249,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z219 65),Z3761,Z7586,(R u65 Z219 65)⟩,⟨Z1117,(R Z4682 u124 124),Z1117,Z1117⟩,⟨Z1944,Z5302,Z1944,Z1944⟩,⟨(R u117 Z2785 117),(R Z6541 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3987 u78 78),(R Z7735 u30 30),(R Z466 u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z4796 u78 78) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2072 120),(R Z5584 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2953 57),(R Z6769 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z710 16),Z4133,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1487,Z4941,Z1487,Z1487⟩,⟨Z2368,Z5962,Z2368,Z2368⟩,⟨Z3317,(R Z6982 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z7263,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4489,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,Z5163,Z1803,Z1803⟩,⟨Z2665,(R Z6362 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z303,Z3803,(R Z7648 u30 30),Z303⟩,⟨Z1143,(R Z4723 u124 124),Z1143,Z1143⟩,⟨Z1971,Z5366,Z1971,Z1971⟩,⟨(R u117 Z2843 117),Z6602,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4029 u78 78),(R (R Z7760 u30 30) u111 111),(R Z545 u91 91)⟩,⟨Z1326,(R Z4847 u78 78),Z1326,Z1326⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5692,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z3013 57),Z6825,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4188,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1553,Z4995,Z1553,Z1553⟩,⟨Z2411,Z6030,Z2411,Z2411⟩,⟨Z3373,(R Z7030 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,Z7349,(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R Z4544 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z5207,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6434,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3864,(R Z7688 u30 30),(R u4 Z341 4)⟩,⟨Z1172,(R (R Z4748 u78 78) u124 124),Z1172,Z1172⟩,⟨Z2003,Z5523,Z2003,Z2003⟩,⟨(R u120 Z2902 120),Z6666,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z592 68),Z4060,(R Z7814 u64 64),(R u68 Z592 68)⟩,⟨(R u27 Z1364 27),(R Z4887 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6847 u30 30) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4248,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u27 Z1571 27),(R Z5026 u124 124),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2475 u64 64),Z6102,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3422,Z7091,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7144 u64 64),(R u65 Z20 65)⟩,⟨Z901,Z4311,Z901,Z901⟩,⟨(R u65 Z1689 65),Z5064,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6194 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z181 1),Z3726,(R Z7512 u30 30),(R u1 Z181 1)⟩,⟨(R Z1098 u30 30),(R Z4664 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5267,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2753,Z6506,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3950,(R Z7720 u111 111),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R Z4778 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,Z5566,Z2052,Z2052⟩,⟨(R u121 Z2930 121),Z6740,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z659,(R Z4110 u124 124),Z659,Z659⟩,⟨(R Z1469 u30 30),Z4919,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2281 106),Z5845,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3244,(R Z6907 u30 30),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3563,Z7239,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),(R Z4412 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1766,Z5113,Z1766,Z1766⟩,⟨Z2635,(R Z6254 u30 30),Z2635,Z2635⟩⟩,⟨⟨Z249,Z3778,(R (R Z7596 u30 30) u64 64),Z249⟩,⟨Z1123,Z4690,Z1123,Z1123⟩,⟨Z1949,(R Z5310 u124 124),Z1949,Z1949⟩,⟨(R u117 Z2789 117),(R Z6550 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3995 u78 78),(R Z7739 u30 30),(R Z487 u78 78)⟩,⟨Z1302,(R Z4815 u78 78),Z1302,Z1302⟩,⟨(R u106 Z2173 106),Z5658,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2979 121),(R Z6776 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z714 16),Z4146,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R Z1498 u125 125),Z4951,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2376 109),Z5982,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3325,(R Z6991 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,(R Z7277 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),Z4496,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,Z5176,Z1814,Z1814⟩,⟨Z2675,Z6382,Z2675,Z2675⟩⟩,⟨⟨Z321,Z3823,Z7656,Z321⟩,⟨Z1154,Z4730,Z1154,Z1154⟩,⟨Z1975,Z5383,Z1975,Z1975⟩,⟨(R u117 Z2847 117),(R Z6618 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4039 u78 78) u124 124),(R (R Z7766 u30 30) u111 111),(R u4 Z555 4)⟩,⟨Z1335,(R Z4854 u78 78),Z1335,Z1335⟩,⟨Z2190,(R Z5706 u124 124),Z2190,Z2190⟩,⟨(R u121 Z3037 121),Z6832,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4199,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u32 Z1557 32),Z5000,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2421,Z6050,Z2421,Z2421⟩,⟨Z3382,(R Z7036 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R Z7353 u30 30),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z4550,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),Z5228,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z6453 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3874,(R Z7692 u30 30),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1177,(R Z4754 u78 78),Z1177,Z1177⟩,⟨Z2010,(R Z5529 u124 124),Z2010,Z2010⟩,⟨(R u120 Z2906 120),Z6682,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z620,Z4076,(R Z7827 u111 111),Z620⟩,⟨Z1394,(R Z4893 u78 78),Z1394,Z1394⟩,⟨(R Z2239 u105 105),(R Z5751 u124 124),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3179 u64 64),Z6858,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,Z5037,Z1594,Z1594⟩,⟨Z2497,Z6122,Z2497,Z2497⟩,⟨Z3428,(R Z7118 u30 30),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R Z7125 u111 111),(R u1 Z7 1)⟩,⟨Z879,Z4287,Z879,Z879⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5044 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2505 u80 80) u111 111),Z6138,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩⟩,⟨⟨(R u68 Z167 68),Z3677,(R (R Z7361 u30 30) u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4604,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),Z5234,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6478,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,Z7700,(R u68 Z367 68)⟩,⟨Z1182,(R Z4762 u78 78),Z1182,Z1182⟩,⟨(R Z2025 u111 111),Z5536,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2911 120),(R Z6702 u111 111),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u109 Z638 109),Z4088,Z7835,(R u109 Z638 109)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z4902 u78 78) u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2252,Z5801,Z2252,Z2252⟩,⟨Z3197,(R Z6878 u111 111),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,(R Z7169 u64 64),(R u65 Z25 65)⟩,⟨Z913,Z4377,Z913,Z913⟩,⟨Z1735,Z5072,Z1735,Z1735⟩,⟨Z2601,Z6218,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z206 65),Z3749,(R Z7522 u30 30),(R u65 Z206 65)⟩,⟨Z1105,Z4669,Z1105,Z1105⟩,⟨Z1931,Z5284,Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z6526,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3975 u78 78),(R Z7727 u111 111),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R Z4785 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2058,Z5572,Z2058,Z2058⟩,⟨(R u121 Z2943 121),Z6746,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,⟨Z1474,Z4930,Z1474,Z1474⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5861 u124 124),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3261 u111 111) u125 125),Z6921,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3572,(R Z7251 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4419,Z970,Z970⟩,⟨Z1788,Z5136,Z1788,Z1788⟩,⟨Z2648,Z6278,Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z7633 u30 30),(R Z276 u78 78)⟩,⟨Z1128,Z4701,Z1128,Z1128⟩,⟨Z1962,Z5331,Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R Z6561 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z520,(R Z4015 u78 78),(R Z7750 u30 30),Z520⟩,⟨Z1315,(R (R Z4823 u78 78) u124 124),Z1315,Z1315⟩,⟨(R u106 Z2178 106),Z5675,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3000 57),Z6801,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨Z1544,Z4973,Z1544,Z1544⟩,⟨(R u106 Z2386 106),Z6002,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3351,(R Z7006 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3620,Z7320,(R u4 Z150 4)⟩,⟨(R u68 Z1010 68),Z4512,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5185,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2693 120),Z6406,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z330,Z3841,(R Z7672 u64 64),Z330⟩,⟨Z1161,(R Z4737 u78 78),Z1161,Z1161⟩,⟨Z1984,Z5402,Z1984,Z1984⟩,⟨(R u120 Z2894 120),Z6638,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4046 u78 78),(R Z7788 u111 111),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1340,(R Z4871 u78 78),Z1340,Z1340⟩,⟨Z2202,Z5723,Z2202,Z2202⟩,⟨Z3072,(R Z6838 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z4230,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u32 Z1562 32),Z5007,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u16 Z2458 16),Z6074,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3390,Z7057,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3471,(R Z7132 u30 30),(R u1 Z11 1)⟩,⟨Z888,Z4293,Z888,Z888⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5049,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6154,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3689,(R (R Z7396 u64 64) u111 111),(R u68 Z171 68)⟩,⟨Z1070,Z4649,Z1070,Z1070⟩,⟨Z1871,(R Z5255 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z6490 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z3883,(R Z7711 u64 64),Z387⟩,⟨(R u32 Z1193 32),(R Z4767 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2029 u111 111),Z5541,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4096,(R (R Z7841 u64 64) u111 111),(R u109 Z644 109)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z4909,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2267,(R Z5814 u124 124),Z2267,Z2267⟩,⟨(R Z3209 u125 125),Z6884,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,Z7179,(R u65 Z30 65)⟩,⟨(R u27 Z922 27),Z4393,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u106 Z1746 106),Z5103,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,Z6238,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R Z7578 u30 30),(R u65 Z213 65)⟩,⟨Z1114,Z4673,Z1114,Z1114⟩,⟨Z1938,Z5296,Z1938,Z1938⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6534 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z461,(R Z3982 u78 78),(R Z7732 u64 64),Z461⟩,⟨(R u121 Z1270 121),(R Z4792 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2066 120),(R Z5578 u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2948 57),Z6760,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z707 16),Z4125,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1481,Z4936,Z1481,Z1481⟩,⟨Z2362,(R Z5872 u124 124),Z2362,Z2362⟩,⟨(R u120 Z3298 120),(R Z6970 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3579,Z7258,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4478,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,Z5146,Z1796,Z1796⟩,⟨Z2660,Z6354,Z2660,Z2660⟩⟩,⟨⟨Z281,Z3797,(R Z7643 u30 30),Z281⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z1966,Z5339,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6570,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z541,(R Z4023 u78 78),(R Z7755 u30 30),Z541⟩,⟨Z1320,(R Z4842 u78 78),Z1320,Z1320⟩,⟨(R u106 Z2182 106),Z5688,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3010 57),Z6818,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z748,(R Z4178 u124 124),Z748,Z748⟩,⟨(R (R Z1550 u78 78) u96 96),Z4978,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2408,(R Z6018 u111 111),Z2408,Z2408⟩,⟨Z3357,(R Z7021 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,Z7344,(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),Z4528,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z5192,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2705 120),Z6418,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3860,(R Z7684 u64 64),(R u4 Z335 4)⟩,⟨Z1166,(R Z4744 u78 78),Z1166,Z1166⟩,⟨Z1998,(R Z5416 u124 124),Z1998,Z1998⟩,⟨(R u120 Z2899 120),Z6654,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4052,Z7806,(R u68 Z581 68)⟩,⟨(R u27 Z1352 27),(R Z4883 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2223,(R Z5735 u124 124),Z2223,Z2223⟩,⟨Z3076,(R Z6844 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z780 16),(R Z4242 u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1566 27),Z5022,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2467 16),(R Z6090 u111 111),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3417,Z7064,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R (R Z7136 u30 30) u64 64),(R u1 Z15 1)⟩,⟨Z895,Z4306,Z895,Z895⟩,⟨(R u1 Z1663 1),Z5056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6170,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z175,Z3719,Z7503,Z175⟩,⟨Z1082,Z4653,Z1082,Z1082⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5263,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2748 117),Z6498,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3907,(R Z7717 u64 64),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),(R Z4773 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2035,(R Z5556 u124 124),Z2035,Z2035⟩,⟨(R u57 Z2927 57),Z6737,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z654 16),Z4100,(R (R Z7850 u64 64) u111 111),(R u16 Z654 16)⟩,⟨(R (R Z1446 u96 96) u124 124),Z4915,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2273,Z5841,Z2273,Z2273⟩,⟨(R Z3234 u64 64),(R Z6900 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R Z7228 u30 30),(R u65 Z34 65)⟩,⟨Z944,Z4402,Z944,Z944⟩,⟨(R u106 Z1755 106),Z5109,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2620,Z6250,Z2620,Z2620⟩⟩,⟨⟨Z225,Z3762,(R Z7587 u64 64),Z225⟩,⟨Z1118,(R Z4683 u124 124),Z1118,Z1118⟩,⟨Z1945,(R Z5304 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2786 117),(R Z6545 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z3988 u78 78),(R Z7736 u30 30),(R u106 Z470 106)⟩,⟨(R Z1282 u91 91),(R Z4797 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u120 Z2073 120),(R Z5585 u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2955 57),Z6770,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z711 16),Z4134,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1495 u125 125),Z4945,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2370 u42 42) u45 45),Z5966,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,(R Z7264 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4490,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z5172,Z1805,Z1805⟩,⟨Z2666,Z6370,Z2666,Z2666⟩⟩,⟨⟨Z306,Z3806,(R (R Z7649 u30 30) u111 111),Z306⟩,⟨Z1146,(R Z4724 u124 124),Z1146,Z1146⟩,⟨Z1972,Z5368,Z1972,Z1972⟩,⟨(R u117 Z2844 117),Z6606,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4030 u78 78),(R (R Z7762 u30 30) u64 64),(R u4 Z548 4)⟩,⟨Z1328,(R Z4848 u78 78),Z1328,Z1328⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5699 u124 124),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6828 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4190,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z4996,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2418,Z6034,Z2418,Z2418⟩,⟨Z3375,(R Z7031 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R Z7350 u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z4545,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z5223,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),Z6442,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3866,(R Z7689 u30 30),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1173,(R Z4749 u78 78),Z1173,Z1173⟩,⟨Z2004,Z5525,Z2004,Z2004⟩,⟨(R u120 Z2903 120),(R Z6670 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z599,Z4066,Z7819,Z599⟩,⟨(R u27 Z1365 27),(R Z4888 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z5744 u124 124),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6852,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4250,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u27 Z1572 27),Z5027,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2491,Z6106,Z2491,Z2491⟩,⟨Z3424,Z7107,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7151 u64 64),(R u65 Z21 65)⟩,⟨Z903,Z4373,Z903,Z903⟩,⟨(R u65 Z1698 65),Z5066,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6202,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z182 1),Z3727,Z7516,(R u1 Z182 1)⟩,⟨(R Z1100 u30 30),Z4665,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1913 117),Z5278,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z6510,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3954,(R Z7722 u64 64),(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),(R Z4779 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2053 u56 56),Z5567,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2932 121),Z6741,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z661,(R Z4112 u124 124),Z661,Z661⟩,⟨(R Z1470 u30 30),Z4920,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2293 u124 124),Z5846,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3246,Z6908,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3564,(R Z7245 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4414,Z966,Z966⟩,⟨Z1770,Z5114,Z1770,Z1770⟩,⟨Z2639,Z6262,Z2639,Z2639⟩⟩,⟨⟨Z250,Z3780,(R Z7615 u111 111),Z250⟩,⟨Z1124,Z4692,Z1124,Z1124⟩,⟨Z1952,(R Z5311 u124 124),Z1952,Z1952⟩,⟨Z2806,(R Z6553 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z493,(R Z3996 u78 78),(R (R Z7740 u30 30) u64 64),Z493⟩,⟨(R Z1310 u30 30),(R Z4817 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2174 106),(R Z5660 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6778 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u16 Z715 16),Z4154,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1499 u125 125),Z4967,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2377 109),Z5986,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3331,(R Z6992 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3614,(R Z7280 u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R Z4502 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z5177,Z1815,Z1815⟩,⟨Z2680,Z6386,Z2680,Z2680⟩⟩,⟨⟨Z322,Z3830,(R Z7657 u111 111),Z322⟩,⟨Z1156,Z4732,Z1156,Z1156⟩,⟨Z1976,Z5397,Z1976,Z1976⟩,⟨(R u117 Z2848 117),Z6622,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4040 u78 78) u124 124),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1336,(R (R Z4856 u78 78) u124 124),Z1336,Z1336⟩,⟨Z2193,Z5707,Z2193,Z2193⟩,⟨(R u121 Z3039 121),Z6833,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 Z762 16),Z4200,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5001,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R Z2423 u45 45),Z6058,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3649,(R Z7356 u30 30),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z4552,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),Z5229,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6454 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3875,(R Z7693 u30 30),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1178,(R Z4756 u78 78),Z1178,Z1178⟩,⟨Z2013,Z5530,Z2013,Z2013⟩,⟨(R u120 Z2907 120),(R Z6686 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z621 u45 45),Z4077,(R Z7829 u64 64),(R Z621 u45 45)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z4895 u78 78) u124 124),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R Z2241 u105 105) u111 111),Z5752,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6862 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1595,(R Z5039 u124 124),Z1595,Z1595⟩,⟨(R Z2501 u111 111),Z6126,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3430,Z7119,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z7127 u64 64),(R u1 Z8 1)⟩,⟨Z882,Z4288,Z882,Z882⟩,⟨(R (R Z1604 u91 91) u96 96),Z5045,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6142,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3680,(R Z7367 u111 111),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R Z4610 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),Z5247,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R Z6482 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,Z7701,(R u68 Z372 68)⟩,⟨(R u32 Z1184 32),(R Z4763 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2026,Z5537,Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z639,Z4093,(R Z7836 u64 64),Z639⟩,⟨(R u27 Z1404 27),(R Z4903 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2259,(R Z5804 u124 124),Z2259,Z2259⟩,⟨Z3200,(R Z6880 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,(R (R Z7171 u64 64) u111 111),(R u65 Z26 65)⟩,⟨Z914,Z4378,Z914,Z914⟩,⟨(R Z1736 u42 42),Z5077,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,(R Z6222 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z207 65),Z3750,(R (R Z7528 u30 30) u111 111),(R u65 Z207 65)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨Z1933,Z5292,Z1933,Z1933⟩,⟨(R u53 Z2763 53),(R Z6529 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z436 u105 105),(R Z3976 u78 78),Z7728,(R Z436 u105 105)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4787 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u120 Z2059 120),(R Z5574 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6747 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z677 u30 30),Z4118,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1475,Z4932,Z1475,Z1475⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5862,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),Z6923,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,(R Z7252 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4420,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5139,Z1789,Z1789⟩,⟨Z2649,Z6286,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3792,Z7639,Z277⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨Z1963,Z5333,Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z6562 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z526,(R Z4016 u78 78),(R (R Z7751 u30 30) u111 111),Z526⟩,⟨Z1316,(R Z4824 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2179 106),(R Z5677 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3001 57),Z6802,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z742,Z4166,Z742,Z742⟩,⟨(R (R Z1547 u78 78) u96 96),Z4974,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),Z6006,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,(R Z7008 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3623,(R Z7333 u30 30),(R u4 Z151 4)⟩,⟨(R u68 Z1012 68),Z4517,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z5186,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2698 120),(R Z6409 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z332,Z3854,(R Z7677 u64 64),Z332⟩,⟨Z1162,(R Z4739 u78 78),Z1162,Z1162⟩,⟨Z1985,Z5407,Z1985,Z1985⟩,⟨(R u120 Z2895 120),(R Z6642 u111 111),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4047 u78 78),(R Z7791 u111 111),(R u4 Z566 4)⟩,⟨(R u27 Z1346 27),(R (R Z4873 u78 78) u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2207,Z5724,Z2207,Z2207⟩,⟨(R Z3073 u64 64),(R Z6839 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z4233,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u32 Z1563 32),(R Z5009 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2459,Z6078,Z2459,Z2459⟩,⟨Z3412,(R Z7058 u30 30),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,(R Z7133 u30 30),(R u1 Z12 1)⟩,⟨Z890,Z4294,Z890,Z890⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5050,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6158 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3691,Z7490,(R u68 Z172 68)⟩,⟨Z1076,Z4650,Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z5256,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z6491 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,Z7713,(R u1 Z389 1)⟩,⟨(R u32 Z1196 32),(R Z4768 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2030,Z5552,Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6732,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4097,(R Z7843 u111 111),(R u109 Z645 109)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z4910,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2268 u42 42),(R Z5815 u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7185 u111 111),(R u65 Z31 65)⟩,⟨Z930,Z4395,Z930,Z930⟩,⟨(R u106 Z1749 106),Z5104,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,Z6242,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z214 65),Z3758,Z7580,(R u65 Z214 65)⟩,⟨Z1115,Z4674,Z1115,Z1115⟩,⟨Z1939,Z5297,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6537 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3985 u78 78),(R Z7733 u30 30),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),(R Z4793 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2070 120),Z5579,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2950 57),Z6767,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z708 16),Z4126,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1484,Z4938,Z1484,Z1484⟩,⟨Z2363,Z5954,Z2363,Z2363⟩,⟨(R u120 Z3304 120),Z6976,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,Z7261,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4486,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,Z5158,Z1799,Z1799⟩,⟨Z2661,Z6358,Z2661,Z2661⟩⟩,⟨⟨Z301,Z3799,(R Z7646 u30 30),Z301⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨Z1968,Z5356,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6589 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4024 u78 78),(R (R Z7756 u30 30) u111 111),(R Z543 u91 91)⟩,⟨Z1322,(R Z4843 u78 78),Z1322,Z1322⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5690 u124 124),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z3011 57),(R Z6819 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z752 u80 80),Z4182,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R Z1551 u78 78),Z4991,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2409,Z6022,Z2409,Z2409⟩,⟨Z3359,Z7023,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7347,(R u4 Z155 4)⟩,⟨Z1023,Z4533,Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z5194,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u124 124),Z6422,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3861,(R (R Z7686 u64 64) u111 111),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1167,(R Z4745 u78 78),Z1167,Z1167⟩,⟨Z2000,Z5417,Z2000,Z2000⟩,⟨(R u120 Z2900 120),Z6658,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4056,(R Z7807 u64 64),(R u68 Z586 68)⟩,⟨(R u27 Z1358 27),(R Z4884 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2224,Z5736,Z2224,Z2224⟩,⟨(R Z3077 u64 64),(R (R Z6845 u30 30) u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z811,(R Z4244 u124 124),Z811,Z811⟩,⟨Z1568,Z5023,Z1568,Z1568⟩,⟨(R u16 Z2469 16),Z6094,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3418,(R Z7065 u111 111),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7141,(R u1 Z16 1)⟩,⟨Z897,Z4309,Z897,Z897⟩,⟨(R u1 Z1668 1),Z5057,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6190,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z176 1),Z3721,Z7508,(R u1 Z176 1)⟩,⟨Z1088,Z4654,Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z5265 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6502,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3919,Z7718,(R u1 Z401 1)⟩,⟨(R u120 Z1218 120),(R Z4775 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2045,Z5557,Z2045,Z2045⟩,⟨(R u57 Z2928 57),(R Z6738 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 Z656 16),Z4101,(R (R Z7852 u64 64) u111 111),(R u16 Z656 16)⟩,⟨Z1447,Z4916,Z1447,Z1447⟩,⟨Z2275,Z5842,Z2275,Z2275⟩,⟨(R Z3235 u64 64),Z6901,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3548,(R Z7237 u64 64),Z35⟩,⟨Z950,Z4404,Z950,Z950⟩,⟨Z1761,Z5110,Z1761,Z1761⟩,⟨Z2623,Z6251,Z2623,Z2623⟩⟩,⟨⟨Z228,Z3763,(R Z7588 u30 30),Z228⟩,⟨Z1119,Z4686,Z1119,Z1119⟩,⟨Z1947,Z5305,Z1947,Z1947⟩,⟨(R u117 Z2787 117),(R Z6546 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3993 u78 78),(R Z7737 u30 30),(R u106 Z476 106)⟩,⟨Z1288,(R Z4798 u78 78),Z1288,Z1288⟩,⟨(R u120 Z2076 120),Z5586,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2977 121),Z6773,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z712 16),Z4135,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R Z1496 u125 125),(R Z4949 u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2372 u45 45),Z5974,(R Z2372 u45 45),(R Z2372 u45 45)⟩,⟨Z3321,Z6988,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,Z7274,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z4492,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,Z5173,Z1808,Z1808⟩,⟨Z2668,Z6374,Z2668,Z2668⟩⟩,⟨⟨Z315,Z3808,(R Z7650 u30 30),Z315⟩,⟨Z1151,(R Z4726 u124 124),Z1151,Z1151⟩,⟨Z1973,(R Z5370 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z6610,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4032 u78 78),(R (R Z7763 u30 30) u111 111),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1329,(R Z4850 u78 78),Z1329,Z1329⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5700,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6829 u30 30),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4197,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1555 32),Z4997,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2419,Z6038,Z2419,Z2419⟩,⟨Z3376,(R Z7033 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,Z7351,(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4546,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),Z5224,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z6446 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R Z7690 u30 30),(R u4 Z346 4)⟩,⟨Z1175,(R Z4750 u78 78),Z1175,Z1175⟩,⟨Z2007,Z5526,Z2007,Z2007⟩,⟨(R u120 Z2904 120),Z6674,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z602,Z4068,(R Z7822 u64 64),Z602⟩,⟨(R u27 Z1366 27),(R (R Z4891 u78 78) u124 124),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R (R Z2237 u105 105) u111 111),Z5745,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6853 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4252,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1573,Z5028,Z1573,Z1573⟩,⟨Z2492,Z6114,Z2492,Z2492⟩,⟨Z3425,(R Z7108 u30 30),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7154,(R u65 Z22 65)⟩,⟨Z905,Z4374,Z905,Z905⟩,⟨(R Z1706 u105 105),Z5067,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2582,Z6206,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3729,Z7517,(R u1 Z186 1)⟩,⟨(R Z1101 u30 30),Z4666,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5280,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2759 53),Z6514,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3963 u124 124),(R Z7724 u111 111),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z4781 u78 78) u124 124),Z1235,Z1235⟩,⟨(R Z2054 u56 56),(R Z5569 u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2934 121),Z6742,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z663 16),Z4113,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1471 u30 30),Z4923,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2330 109),(R Z5850 u124 124),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3255,Z6913,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,(R Z7247 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),Z4416,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1771,Z5131,Z1771,Z1771⟩,⟨Z2645,Z6266,Z2645,Z2645⟩⟩,⟨⟨Z254,Z3784,(R Z7617 u64 64),Z254⟩,⟨Z1125,(R Z4697 u124 124),Z1125,Z1125⟩,⟨Z1954,Z5312,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z6554 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u27 Z505 27),(R Z4002 u78 78),(R (R Z7745 u30 30) u111 111),(R u27 Z505 27)⟩,⟨(R Z1311 u30 30),(R Z4819 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2175 106),Z5661,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2981 121),Z6795,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,⟨Z1531,Z4968,Z1531,Z1531⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z5989 u30 30),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3337,(R (R Z6998 u30 30) u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3615,(R Z7284 u111 111),(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),(R Z4503 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,Z5181,Z1816,Z1816⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨Z327,Z3833,(R Z7659 u64 64),Z327⟩,⟨Z1157,(R Z4733 u78 78),Z1157,Z1157⟩,⟨Z1977,Z5398,Z1977,Z1977⟩,⟨(R u120 Z2890 120),(R Z6626 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4042 u78 78),(R (R Z7768 u30 30) u64 64),(R u4 Z560 4)⟩,⟨Z1337,(R Z4857 u78 78),Z1337,Z1337⟩,⟨Z2194,Z5718,Z2194,Z2194⟩,⟨(R (R Z3050 u91 91) u124 124),Z6834,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u16 Z765 16),Z4206,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u32 (R u27 Z1559 27) 32),Z5003,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R Z2425 u45 45),(R Z6061 u30 30),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3385,(R Z7043 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,(R Z7357 u30 30),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z4596,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),Z5230,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6462,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,(R (R Z7694 u30 30) u111 111),(R u4 Z353 4)⟩,⟨Z1179,(R Z4757 u78 78),Z1179,Z1179⟩,⟨Z2016,Z5531,Z2016,Z2016⟩,⟨(R u120 Z2908 120),(R Z6690 u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z622 u45 45),Z4078,(R (R Z7831 u64 64) u111 111),(R Z622 u45 45)⟩,⟨(R u27 Z1398 27),(R Z4896 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R (R Z3181 u30 30) u64 64),Z6865,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1599,Z5040,Z1599,Z1599⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z6129 u30 30),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3441,Z7122,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41227 ok41227)
