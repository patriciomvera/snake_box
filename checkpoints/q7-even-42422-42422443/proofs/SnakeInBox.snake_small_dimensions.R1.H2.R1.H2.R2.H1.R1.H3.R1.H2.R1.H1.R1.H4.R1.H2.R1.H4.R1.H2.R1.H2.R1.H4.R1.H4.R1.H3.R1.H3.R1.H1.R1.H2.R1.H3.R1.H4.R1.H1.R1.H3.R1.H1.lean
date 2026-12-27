import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s37092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 7969822184643240591382) (lf 90117)) (node (lf 1319057) (lf 1135024762163740679) (lf 1044949475913236548) (lf 1319057)) (node (lf 1515681) (lf 126458467762266) (lf 1515681) (lf 1515681)) (node (lf 1585320401457315920) (lf 7010438364923710062604) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1253521) (lf 3342661) (lf 7969849208440028119066) (lf 1253521)) (node (lf 15637749925) (lf 8053751836) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1026940568519524436) (lf 6107537483) (lf 6107537483)) (node (lf 128108541542568) (lf 7969930265536739541004) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14026940559) (lf 3391859) (lf 7305793446681575456800) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1135001672419835948) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223377) (lf 1022413882368851988) (lf 6510223377) (lf 6510223377)) (node (lf 974965) (lf 1044943974731137038) (lf 974965) (lf 974965))) (node (node (lf 7969822190145161576596) (lf 1144009971924451374) (lf 8191183127821809025072) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 8043699249423435006004) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 1022431476434206768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 7969822183543728963604) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335429) (lf 3195173) (lf 8191246163922941165590) (lf 1335429)) (node (lf 29140078370853) (lf 810742494416699420) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 16912449656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 6125039685380314759180) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624254603) (lf 3342673) (lf 127558114033690) (lf 13624254603)) (node (lf 11745452171) (lf 139646433427484) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 1026938370838528086) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 5903633721598635327502) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3416479) (lf 999920074293493792) (lf 10403111059)) (node (lf 797232803100295312) (lf 126455514972206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 1130506870629826582) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 1044917586854330388) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 14362001413) (lf 1044949474571059248) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 8412697181293080428596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 1022431477373730878) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3244337) (lf 8191075029336124031002) (lf 1155205)) (node (lf 6641602578041397330052) (lf 837768490630152220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 963872582892437562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 8191093036038052151308) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552868493) (lf 3539291) (lf 990883188224344096) (lf 112711552868493)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1144037459111116896) (lf 130305886822541) (lf 130305886822541)) (node (lf 893005) (lf 6493974567954688507918) (lf 893005) (lf 893005))) (node (node (lf 98966046916740) (lf 229383) (lf 7674692301558441803812) (lf 98966046916740)) (node (lf 33538930286629) (lf 8412679163596036030510) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 138003474497562) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 7010483405318030360596) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819112091) (lf 17046757502) (lf 990910677626060856) (lf 12819112091)) (node (lf 16980091067) (lf 123157785346106) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520908) (lf 1022439175700070488) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227907) (lf 7010456384819777716246) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598023) (lf 3506491) (lf 990888685379911706) (lf 598023)) (node (lf 1035920284480454790) (lf 15435874332) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 8412679180088710447180) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 7010609501709550452748) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11745222795) (lf 3539301) (lf 990893083829141536) (lf 11745222795)) (node (lf 8707709976289488437388) (lf 9298077842039919706156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730767) (lf 1022431474018287628) (lf 16040730767) (lf 16040730767)) (node (lf 1040495) (lf 6936768483318561112078) (lf 1040495) (lf 1040495))) (node (node (lf 2214797333) (lf 837764097616855084) (lf 7010609516003201613862) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 138004279853088) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 990882087907393556) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841487) (lf 1135019264605519879) (lf 990910677894496316) (lf 14966841487)) (node (lf 17114325167) (lf 14630469716) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 5682263784414951669772) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 1044923084546768918) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3162395) (lf 7231970436092025864214) (lf 155655)) (node (lf 2617548835) (lf 119854821228551) (lf 1044949476047454278) (lf 2617548835)) (node (lf 13356277955) (lf 125359358771296) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 8191029985643268849676) (lf 15101321437) (lf 15101321437))) (node (node (lf 1646745) (lf 3260743) (lf 7969876230037792391194) (lf 1646745)) (node (lf 8560118009301034123428) (lf 117655797940252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679563) (lf 1144037459110920276) (lf 1679563) (lf 1679563)) (node (lf 128108407095464) (lf 999920072951316492) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14027071633) (lf 3539315) (lf 1044942876427452448) (lf 14027071633)) (node (lf 1450033) (lf 6862999539014284247086) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1022431474555158548) (lf 14027432081) (lf 14027432081)) (node (lf 974947) (lf 990910674807488526) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 98964972666932) (lf 7305757426680649449520) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 963869282075836468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 1022420481854636088) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 7231970434992514236436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3162407) (lf 8191327228716233981974) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 963864884028997660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342723) (lf 7896125300132025040954) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 7010483400919983849484) (lf 1859683) (lf 1859683))) (node (node (lf 11476885643) (lf 3473749) (lf 7305649331493499338784) (lf 11476885643)) (node (lf 1417261) (lf 783720901215895596) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 1135024762164019286) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958115) (lf 7969669057857863204878) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3539325) (lf 6789194542823244169252) (lf 14161240211)) (node (lf 3959840803) (lf 837765193840148526) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 124809334931478) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 6789095454835348815892) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025429) (lf 15033171973) (lf 127558114213936) (lf 33537051025429)) (node (lf 68723570860085) (lf 9371954894725486215220) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733373595) (lf 127558584139844) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529086) (lf 7674737328758622568468) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3424565) (lf 990882088310046746) (lf 122887)) (node (lf 8412526040113757855876) (lf 1026919677798285340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430052551) (lf 8412697184591615311930) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644037) (lf 6789194529629104635916) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918828891447050372) (lf 3318163) (lf 6936768493214165762080) (lf 918828891447050372)) (node (lf 130304007577765) (lf 11543707692) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1144052852273938552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 7969714093854136991758) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 117656804573212) (lf 7674701308757696561188) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 9371909855430677545006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470535) (lf 1022408385615937568) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 7969714097152671875092) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966595735) (lf 963872583899070522) (lf 7674701321951836094524) (lf 14966595735)) (node (lf 12685058221) (lf 138550948364346) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 15571116252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 6051252714582900473878) (lf 3449251) (lf 3449251)))) (node (node (node (lf 335897) (lf 3277117) (lf 7674674281662374150170) (lf 335897)) (node (lf 2751782949) (lf 102260219002908) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 981896877006602316) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288199) (lf 990895281510252556) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731791) (lf 3457383) (lf 7231970441589584003104) (lf 2214731791)) (node (lf 26941189316623) (lf 1144008871808499756) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040648847) (lf 127558583681036) (lf 16040648847) (lf 16040648847)) (node (lf 8523735087) (lf 8191147080333092323342) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 1026915281966759980) (lf 8191201136722760400934) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1022431475628900388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654554501334) (lf 6936723450620822208532) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 999903581619568782) (lf 119855827861588) (lf 1044957171957874748) (lf 999903581619568782)) (node (lf 1564861) (lf 983124) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 6493920523659648335884) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 6789149499130388987926) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3490077) (lf 990895282181341206) (lf 286731)) (node (lf 11476967587) (lf 1144034161180262490) (lf 127558114476112) (lf 11476967587)) (node (lf 14161600707) (lf 139653010145376) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 6493947545257412608012) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1006739467) (lf 3440973) (lf 990900780007997466) (lf 1006739467)) (node (lf 3959791659) (lf 1026940568519524380) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 1144040757645852756) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 6124985643284297842702) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3424633) (lf 1044943975939096608) (lf 1543675923)) (node (lf 3288703017) (lf 9297969756748374245422) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 120956211978260) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 6493929535256949604372) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 98964972961844) (lf 8191201142220318539824) (lf 12550627475)) (node (lf 103916399648923) (lf 1144013269855010868) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311374549144) (lf 138003474743352) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690684) (lf 8191201126827155750932) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597587) (lf 3391789) (lf 6125039693076896153626) (lf 1597587)) (node (lf 125905424130211) (lf 1135001672419213340) (lf 125905424130211) (lf 125905424130211)) (node (lf 918844288368394372) (lf 9371864826031473524794) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 8191075021639542636556) (lf 1892579) (lf 1892579))) (node (node (lf 24740957921293) (lf 3227993) (lf 8191093047033168429088) (lf 24740957921293)) (node (lf 33538393350157) (lf 8043591158634331406380) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 1026940569861783642) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 6493947546356924235790) (lf 1859787) (lf 1859787))) (node (node (lf 46732801187861) (lf 3441023) (lf 8191147092427720228900) (lf 46732801187861)) (node (lf 12148170899) (lf 8043699246124900122670) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 127558583762966) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 990876590349172756) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477261) (lf 15301640197) (lf 990895284463042616) (lf 33537319477261)) (node (lf 33538661785629) (lf 9371981916323250487348) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224362949183415074970) (lf 1022439174492110918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9408965512754617893054) (lf 990910675210141716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3211577) (lf 7010510430214329516058) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 1144013269854748700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 9371954898024021098554) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 7969786150348663422988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 7969786161343779700768) (lf 9961448974183116652550)) (node (lf 130304812884133) (lf 837764094328520748) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415751) (lf 1022399588180606988) (lf 14027415751) (lf 14027415751)) (node (lf 16980484325) (lf 6125057700878335901710) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 126452897726492) (lf 1044957170347261988) (lf 14429659287)) (node (lf 99517816152213) (lf 9298194936729743179822) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1022420480244023328) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 6493992585651732906004) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819062935) (lf 1026922978682372154) (lf 1044939579771568188) (lf 12819062935)) (node (lf 1135011022429913260) (lf 119860458373196) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1576312652513886294) (lf 6051171644292049518604) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3211529) (lf 6936696430122569564182) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3277119) (lf 7010609509406131847194) (lf 1187975)) (node (lf 3825541157) (lf 1144016568389681180) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 9371972922318135263308) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 990896381021896716) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 3285391) (lf 990895282852429856) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 963864886311043116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074081079438) (lf 1022425976594284558) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2089199) (lf 7969840194643703595022) (lf 2089199) (lf 2089199))) (node (node (lf 12416393367) (lf 1144008871808172039) (lf 1044943976341749798) (lf 12416393367)) (node (lf 66524279119897) (lf 7896044232040197341236) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348821) (lf 1022425978204897318) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466033208) (lf 6789194534027151147028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 53328528777241) (lf 126450682986503) (lf 8191327250706466537534) (lf 53328528777241)) (node (lf 12685090993) (lf 123159664394326) (lf 12685090993) (lf 12685090993)) (node (lf 1827031) (lf 7231790286609372577804) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7674593214670058078230) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 8191210135125922136086) (lf 548899)) (node (lf 12013887651) (lf 125353252028516) (lf 1044957173836922968) (lf 12013887651)) (node (lf 46734412161093) (lf 139653278580836) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 7231817308207136849932) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033385995) (lf 3178833) (lf 990910675612794906) (lf 5033385995)) (node (lf 12550774955) (lf 1144039658134208540) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 981902374564741206) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 7010429358823966933006) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3187075) (lf 1044949473497317408) (lf 10134659219)) (node (lf 11879702697) (lf 117659421818926) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 7674521155976508391444) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 12483354682) (lf 1044942877501194288) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 963869284357554228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909840411) (lf 1022435875286089788) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980484317) (lf 990896381558767636) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 106501) (lf 3522861) (lf 7010483408616565243930) (lf 106501)) (node (lf 99517413531813) (lf 963865983540641820) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 1135009369000935482) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 64328208785445) (lf 6936714439023520940044) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 6936723457217891975200) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 102266124582956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1135026961187274842) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 990876589946519566) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980840616371656237060) (lf 1089543) (lf 7969822192339821985828) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 95665565368366) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1022420479841370138) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389599349) (lf 6125039689778361270292) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020865789331144716) (lf 1089656) (lf 8191210153817619808312) (lf 10478020865789331144716)) (node (lf 11658900734477227950124) (lf 112162668904506) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 139103053766861) (lf 1022439175163199568) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072801) (lf 127558113984532) (lf 2072801) (lf 2072801)))) (node (node (node (lf 57349) (lf 3359035) (lf 6936768489915630878746) (lf 57349)) (node (lf 127005338443943) (lf 14362001436) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 6936804511016068513804) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11745239183) (lf 3391845) (lf 6936804522011184791584) (lf 11745239183)) (node (lf 8707709976289488486564) (lf 9297996777246626889772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730823) (lf 1022413881831981068) (lf 16040730823) (lf 16040730823)) (node (lf 16980484269) (lf 7231871352502177021966) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 810742499852582956) (lf 8191147093527231856678) (lf 1677910037)) (node (lf 134702591025317) (lf 102266661453876) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 124809335013408) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966841499) (lf 1135009369739460666) (lf 7969930291925018607676) (lf 14966841499)) (node (lf 12819325103) (lf 13691191372) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 7010402336126691033100) (lf 15101321435) (lf 15101321435)) (node (lf 3326217) (lf 7674566193072293806102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3195205) (lf 990895282449776666) (lf 1187973)) (node (lf 12416524455) (lf 117653516222492) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1026938369496236116) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1044942875085275148) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 3457393) (lf 7674701306558673305632) (lf 5436219409)) (node (lf 105015105872015) (lf 981879284820557868) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1022401787740766228) (lf 1712209) (lf 1712209)) (node (lf 202317522370608) (lf 990896381156114446) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 14563877013) (lf 11678048302) (lf 1044957170481479718) (lf 14563877013)) (node (lf 12416622761) (lf 9297996781644673400884) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 1022420481317765168) (lf 66526426865737) (lf 66526426865737)) (node (lf 1024123) (lf 990888684977258516) (lf 1024123) (lf 1024123))) (node (node (lf 1297089471455658008) (lf 138547525812308) (lf 7674737355146901635140) (lf 1297089471455658008)) (node (lf 1548465) (lf 138552827412566) (lf 1548465) (lf 1548465)) (node (lf 53332690018385) (lf 1044916486805815308) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293461) (lf 7674638250666331865110) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 990893083158052886) (lf 155653)) (node (lf 1843361) (lf 1135024762902249558) (lf 1044953873959813188) (lf 1843361)) (node (lf 1450145) (lf 14630715482) (lf 1450145) (lf 1450145)) (node (lf 1585320401457315872) (lf 7674521151578461880332) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1384593) (lf 3162439) (lf 990896381961420826) (lf 1384593)) (node (lf 12416589993) (lf 139646433132572) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 119854821228628) (lf 5167996939) (lf 5167996939)) (node (lf 1049465172316979368) (lf 990906276626694156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715085) (lf 3424627) (lf 7674728328156437577760) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 1144008871808794668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 1022418280415428628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958563) (lf 990906276760911886) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 12080685108) (lf 1044936280431329328) (lf 1269787)) (node (lf 34638576115739) (lf 8265060178308352278580) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048106303450790821912) (lf 1022435874480783408) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 990893083023835156) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1138823) (lf 3227941) (lf 990906277297782806) (lf 1138823)) (node (lf 55528894308389) (lf 11543085084) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 17046683768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 6493974566855176880140) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403045515) (lf 3375445) (lf 6493992592248802672672) (lf 10403045515)) (node (lf 12550758563) (lf 1144052852273938460) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 9371972927815693402198) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 6124994650483552600078) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3441021) (lf 127558114082848) (lf 12013723795)) (node (lf 1466419) (lf 11677925422) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1022425977131155478) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 5903651739295679725588) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 14362386518) (lf 990910677089189936) (lf 18143888236557)) (node (lf 1548349) (lf 981883682867068980) (lf 1548349) (lf 1548349)) (node (lf 122610379350227) (lf 138003474792510) (lf 122610379350227) (lf 122610379350227)) (node (lf 69826975096895) (lf 7969876226739257507860) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1220741) (lf 3260721) (lf 1044923084815204378) (lf 1220741)) (node (lf 8412490009117514285188) (lf 98961684070428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504451858438) (lf 9298122885732774887482) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 134706081112293) (lf 7010510422517748121612) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 774698310208405636) (lf 3162463) (lf 8191102054232423186464) (lf 774698310208405636)) (node (lf 103915460059277) (lf 123156845821996) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 9371981942711529554020) (lf 130306960629901) (lf 130306960629901)) (node (lf 892973) (lf 6936696425724523053070) (lf 892973) (lf 892973))) (node (node (lf 98966248267908) (lf 1105948) (lf 7969840206738331500580) (lf 98966248267908)) (node (lf 33538930286613) (lf 8486466139891008454702) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721031) (lf 127558583795738) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 7231844334202947633172) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966595739) (lf 918836587491065914) (lf 8191327247407931654200) (lf 14966595739)) (node (lf 103916399665325) (lf 125356808634426) (lf 103916399665325) (lf 103916399665325)) (node (lf 138553297944780) (lf 127558584303704) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260675) (lf 7674539171474529533974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3522875) (lf 8191147086930162090010) (lf 204817)) (node (lf 1035923583082487942) (lf 983068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 963882478497087564) (lf 5973286981) (lf 5973286981)) (node (lf 135805726957799) (lf 7231970430594467725324) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433743) (lf 3359079) (lf 8191183119025716002848) (lf 1433743)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 1022435872064864268) (lf 13624729743) (lf 13624729743)) (node (lf 909359) (lf 7674638246268285353998) (lf 909359) (lf 909359))) (node (node (lf 3825410069) (lf 918828887084204039) (lf 7674692302657953431590) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 125356405981236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1022413883442593828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 1044925283435839508) (lf 17114783975) (lf 17114783975))) (node (node (lf 855771900466610318) (lf 117653516222471) (lf 8191327249606954909756) (lf 855771900466610318)) (node (lf 2089151) (lf 15033172052) (lf 2089151) (lf 2089151)) (node (lf 14967070935) (lf 5903624713299868942348) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 6125057705276382412822) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286727) (lf 3195163) (lf 7305757412386998288406) (lf 286727)) (node (lf 3422855203) (lf 119855828107354) (lf 990910679236673616) (lf 3422855203)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 1044917586317459468) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1646761) (lf 3342663) (lf 990899680496353306) (lf 1646761)) (node (lf 1400875) (lf 1135024762163740700) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 125352379449428) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 127558113918988) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3252619) (lf 7674737335355692335136) (lf 14027202705)) (node (lf 3288719405) (lf 7527082325669036064814) (lf 3288719405) (lf 3288719405)) (node (lf 15101206729) (lf 1130517865612050452) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 1044953870335934478) (lf 974931) (lf 974931))) (node (node (lf 10404224881745549475850) (lf 981883683739484212) (lf 7674692308155511570480) (lf 10404224881745549475850)) (node (lf 94905178115550791936065562) (lf 981883680853753908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866687688) (lf 1022421581366280248) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436586065756268) (lf 7674692292762348781588) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335435) (lf 3227943) (lf 999920073622405142) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 981879282806915100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571876035) (lf 8043699252721969889338) (lf 125907571876035) (lf 125907571876035)) (node (lf 827491) (lf 7674566187574735667212) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3490133) (lf 7674584212968361459744) (lf 13624369291)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1144031961552978006) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 990874390923231246) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 6936768495413189017636) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 9297996778346138517550) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 138003474464790) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 6936669407425293664276) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 15033475168) (lf 7010609525898806263864) (lf 33537051025421)) (node (lf 33539064438813) (lf 1026919679140855860) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675210) (lf 1022431477910601798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 990900779605344276) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 188423) (lf 3473717) (lf 8191093043734633545754) (lf 188423)) (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 981886981401952314) (lf 15503794375) (lf 15503794375)) (node (lf 134705812644005) (lf 6936768482219049484300) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918828891648401540) (lf 3375457) (lf 7231916398394055458848) (lf 918828891648401540)) (node (lf 103915728511117) (lf 138550008840236) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 15571116155) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 990879888481452046) (lf 8389501005) (lf 8389501005))) (node (node (lf 1252047977019793414) (lf 123151744991239) (lf 990906278237306916) (lf 1252047977019793414)) (node (lf 93091568025196665124454420) (lf 981880384332185646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1022413883174158368) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 990879888884105236) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819112079) (lf 981886982408585274) (lf 7969849227131725791292) (lf 12819112079)) (node (lf 16980091061) (lf 139650460008506) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 127558584352862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 6125039690877872898070) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 3309885) (lf 7969822186842263846938) (lf 598041)) (node (lf 3288670247) (lf 963872580610506780) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 9298140910026889052236) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288167) (lf 8191201122429109239820) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3391851) (lf 7305757417884556427296) (lf 3288473615)) (node (lf 34637904994319) (lf 8043744281021662281772) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845455) (lf 1022399588314824718) (lf 16040845455) (lf 16040845455)) (node (lf 17114718439) (lf 7010609502809062080526) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 1035922479140667399) (lf 7674701309857208188966) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 127558583877668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440164409) (lf 7010510426915794632724) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 999903581619536014) (lf 123151745449989) (lf 7969930293024530235454) (lf 999903581619536014)) (node (lf 1564857) (lf 16912449620) (lf 1564857) (lf 1564857)) (node (lf 1827035) (lf 6789068428839538032652) (lf 1827035) (lf 1827035)) (node (lf 3260687) (lf 6936723451720333836310) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 8191201127926667378710) (lf 548875)) (node (lf 12013838499) (lf 123154228772960) (lf 1044957173300052048) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 126459138850916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 6789095450437302304780) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1812045835) (lf 3457357) (lf 7969930273233320935450) (lf 1812045835)) (node (lf 3959808043) (lf 119854821228572) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 139646433427540) (lf 1794251) (lf 1794251)) (node (lf 909411) (lf 6493920524759159963662) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3449251) (lf 7969930276531855818784) (lf 1812111379)) (node (lf 3288702993) (lf 102266258800686) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229187940496) (lf 124809334915092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 6789077440436839301140) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 1144013270325116980) (lf 1044938479454617648) (lf 14698111123)) (node (lf 103916399583387) (lf 8043744285419708792884) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 127558584041528) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 1044938477575569428) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597603) (lf 3440941) (lf 6493974574551758274586) (lf 1597603)) (node (lf 99517413499043) (lf 1144008871808172060) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 963872580610719802) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1044923083875680268) (lf 1859779) (lf 1859779))) (node (node (lf 42333143965709) (lf 3277145) (lf 1044925284241145888) (lf 42333143965709)) (node (lf 33538124849165) (lf 8264952087519248678956) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 9371972930014716657754) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 6789095451536813932558) (lf 1859755) (lf 1859755))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 1044931881579446308) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 9298077843139431333934) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1022405086678351898) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 8191048004439824875540) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 15301910628) (lf 8191201146618365050936) (lf 33537050976269)) (node (lf 68723570810925) (lf 1135006070466347060) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956382669815962) (lf 127558584156230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114833121) (lf 8191327227616722354196) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1237127) (lf 3227961) (lf 7674593216869081333786) (lf 1237127)) (node (lf 10847144904496058220550) (lf 12482723868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 9371972912422530613306) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 990888684440387596) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1215997189231337478) (lf 3490145) (lf 990888685782564896) (lf 1215997189231337478)) (node (lf 130303739076749) (lf 7896044227642150830124) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989003) (lf 1022401787203895308) (lf 14966989003) (lf 14966989003)) (node (lf 15906676941) (lf 6936714440123032567822) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429642899) (lf 8926461980) (lf 6936768496512700645414) (lf 14429642899)) (node (lf 103916265447589) (lf 1135002771931463726) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 1022424878290599968) (lf 135804653084887) (lf 135804653084887)) (node (lf 138554908639412) (lf 6789140490831622602772) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14966546583) (lf 102263507845178) (lf 8191237177614407335996) (lf 14966546583)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 1576329145255452758) (lf 6124958620587021942796) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3227913) (lf 7010483406417541988374) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3350935) (lf 7231970438291049119770) (lf 1253511)) (node (lf 3825606697) (lf 112158239719452) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1135019264605880396) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 8191210129628363997196) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957261) (lf 3375473) (lf 8191201133424225517600) (lf 5435957261)) (node (lf 97318524477583) (lf 9298122878036193493036) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 1022431474152505358) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718383) (lf 990895281644470286) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 1144008872412823596) (lf 7969930279830390702118) (lf 14563877015)) (node (lf 1405154423310975000) (lf 8043618184630142189620) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526426882133) (lf 1022431475763118118) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466033208) (lf 6936768486617095995412) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 53328528777233) (lf 8053751813) (lf 999920076306759742) (lf 53328528777233)) (node (lf 12685090977) (lf 125358687682646) (lf 12685090977) (lf 12685090977)) (node (lf 17114587351) (lf 7674512144379207122956) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 8191102048734865047574) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 7969876227838769135638) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 126451891093511) (lf 127558248792158) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 15436021862) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 7674539165976971395084) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9597722763) (lf 3211601) (lf 8191327230915257237530) (lf 9597722763)) (node (lf 11611234443) (lf 126451891093532) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9298140915524447191126) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 7231790287708884205582) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3219847) (lf 990910676015448096) (lf 10403094675)) (node (lf 11879702673) (lf 119858445107246) (lf 11879702673) (lf 11879702673)) (node (lf 5704933443) (lf 1022408384944848918) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 7969669061156398088212) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 13691297868) (lf 7969930285327948841008) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 9298122882434240004148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002698) (lf 972880881860149308) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980484285) (lf 8191210134026410508308) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 172037) (lf 3457327) (lf 7674566195271317061658) (lf 172037)) (node (lf 125905692598437) (lf 1035923578652311580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1144016568389894202) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 7674584201973245181964) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 7305658338692754096160) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1144034160576233562) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8191048001141289992206) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 98959536390151) (lf 990893084097576996) (lf 810731505810817156)) (node (lf 33538930286643) (lf 1135002771931168814) (lf 33538930286643) (lf 33538930286643)) (node (lf 12544308434414017740820) (lf 1022431474957811738) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 6493974571253223391252) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020867438799912972) (lf 16912523388) (lf 7969930289725995352120) (lf 10478020867438799912972)) (node (lf 11658900734476825231388) (lf 12482936890) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 139103322218701) (lf 127558584238160) (lf 139103322218701) (lf 139103322218701)) (node (lf 17047716064) (lf 1044957169273520148) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 139271) (lf 3391803) (lf 7010555466210603302938) (lf 139271)) (node (lf 127005338427555) (lf 14630469660) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1135019264605585484) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 7010591487311040937996) (lf 1892455) (lf 1892455))) (node (node (lf 1187983) (lf 3424613) (lf 7305739403486046912544) (lf 1187983)) (node (lf 8707655931444491223180) (lf 9371783753541599313964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027382927) (lf 1022418279878557708) (lf 14027382927) (lf 14027382927)) (node (lf 15906480301) (lf 7305658328797149446158) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 11543085061) (lf 1044931881713664038) (lf 2214797335)) (node (lf 134702591025301) (lf 12080283700) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 138003474546720) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819030159) (lf 1144016568994218042) (lf 990906279847919676) (lf 12819030159)) (node (lf 1564859) (lf 138552156323916) (lf 1564859) (lf 1564859)) (node (lf 15101321431) (lf 7674485122781442850828) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 7969714098252183502870) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3227973) (lf 8191201130125690634266) (lf 1253509)) (node (lf 15637749927) (lf 123151745450012) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 117655797940308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870067985174806694) (lf 7674737324360576057356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731956877) (lf 3482023) (lf 7969849211738563002400) (lf 9731956877)) (node (lf 131403384938639) (lf 9371927868729675431980) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 1022405086275698708) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260282928) (lf 8191210130727875624974) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12416458905) (lf 95666437783598) (lf 6936804530807277813808) (lf 12416458905)) (node (lf 12416622745) (lf 9371783757939645825076) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1130506872374657072) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040507) (lf 6936804515414115024916) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 139647037456468) (lf 7969885260326791331908) (lf 1297089471455625232)) (node (lf 1548449) (lf 139652339056726) (lf 1548449) (lf 1548449)) (node (lf 53332690018337) (lf 6124994649384040972300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326229) (lf 8191147084731138834454) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 8191183113528157863958) (lf 548869)) (node (lf 15100813457) (lf 1144031962157006934) (lf 999920076709412932) (lf 15100813457)) (node (lf 855787295642878112) (lf 138553095848026) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1585320401457250336) (lf 7969669056758351577100) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1646737) (lf 3211591) (lf 8191210137324945391642) (lf 1646737)) (node (lf 15637815465) (lf 981902372551442460) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 1135026961187029076) (lf 6107521091) (lf 6107521091)) (node (lf 1049465172316979368) (lf 990910674673270796) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 3473779) (lf 7969876233336327274528) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 9372080991117006307372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1022420479438716948) (lf 14027432137) (lf 14027432137)) (node (lf 958547) (lf 8191291195521168441358) (lf 958547) (lf 958547))) (node (node (lf 50029725442067) (lf 837768495663366196) (lf 7010609521500759752752) (lf 50029725442067)) (node (lf 94905178124558541550665770) (lf 918833288083767348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 124809335144496) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 1044936278552281108) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204359) (lf 3260709) (lf 8191291199919214952470) (lf 1204359)) (node (lf 55528894341157) (lf 837764092583575580) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 139654889193596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 6789122472035066576908) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476787339) (lf 3391829) (lf 6789140497428692369440) (lf 11476787339)) (node (lf 12550758539) (lf 95669054717996) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 9298194958719975735382) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 6936651389728249266190) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 3473789) (lf 1044957170078826528) (lf 14161207443)) (node (lf 3959857203) (lf 138550143057966) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022431474689376278) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 6125012668180596998164) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477275) (lf 14630821978) (lf 8191327243009885143088) (lf 33537319477275)) (node (lf 33539064504365) (lf 9298140896832749518900) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350171) (lf 127558584090686) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826438225983) (lf 8191237155624174780436) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1351813) (lf 3309873) (lf 6936714446720102334490) (lf 1351813)) (node (lf 8412526037914533249156) (lf 981883680853491740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497987) (lf 9371909862027747311674) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132933) (lf 7969741114352389636108) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918813498284261508) (lf 3244383) (lf 1044926383752790048) (lf 918813498284261508)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1144039658134372452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 7305631307199385174030) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 102263507337244) (lf 990895283120865316) (lf 1237015)) (node (lf 31339638464533) (lf 963865985822670894) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1022407286104293408) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 7305631310497920057364) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805764239) (lf 102263507550266) (lf 999920075904106552) (lf 10805764239)) (node (lf 139100906021045) (lf 126456320278586) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295948) (lf 124809469722718) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293443) (lf 990876590483390486) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335889) (lf 3195197) (lf 6936804518712649908250) (lf 335889)) (node (lf 1035923583015338118) (lf 16912449564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 9298122895628379537484) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777095) (lf 7674692288364302270476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3408231) (lf 1044936279357587488) (lf 1187857)) (node (lf 26941189349415) (lf 963864884029325356) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966939791) (lf 124809334849548) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 7969786151448175050766) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893717) (lf 94566926155820) (lf 7969840207837843128358) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 126455917625396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 1022418281489170468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 6494001592850987663380) (lf 17114783959) (lf 17114783959))) (node (node (lf 999887088542466190) (lf 117656804573268) (lf 999920076172542012) (lf 999887088542466190)) (node (lf 12819325103) (lf 15301640276) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 6051198665889813790732) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162383) (lf 7674584207470803320854) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 7674692293861860409366) (lf 548871)) (node (lf 2886000675) (lf 1144034160575987717) (lf 1044953874765119568) (lf 2886000675)) (node (lf 14161584323) (lf 15033368672) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 5903651734897633214476) (lf 15101321433) (lf 15101321433))) (node (node (lf 7379454317793767374980) (lf 3375437) (lf 1044942876024799258) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 1144031961552699420) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1144039658134208596) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 5903624714399380570126) (lf 893027) (lf 893027))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7969885240535582031904) (lf 7674638256168252850316)) (node (lf 3288719401) (lf 7896017207143898185774) (lf 3288719401) (lf 3288719401)) (node (lf 15101206673) (lf 972858890016981012) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 127558113935374) (lf 974899) (lf 974899))) (node (node (lf 10404369013426366930962) (lf 1008905281503756340) (lf 7969840213335401267248) (lf 10404369013426366930962)) (node (lf 94905178124557991190806554) (lf 98964100251700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 1022431476971077688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 7969840197942238478356) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3260711) (lf 127558114000918) (lf 1597579)) (node (lf 95119098552483) (lf 1008900880973791260) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311491) (lf 918836586618650682) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 7969714092754625363980) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7969732118148251156512) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 6862999537914772619308) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 8412724223781565628506) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958091) (lf 8191029986742780477454) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3383707) (lf 7969786163542802956324) (lf 1220629)) (node (lf 12550840499) (lf 9371783754641110941742) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1022439171270885398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 7010456383720266088468) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 15033171975) (lf 7674692312553558081592) (lf 18143888187405)) (node (lf 68723570860077) (lf 9371972909123995729972) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 1022435875957178438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 7969930269934786052116) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 319495) (lf 3506485) (lf 6494001596149522546714) (lf 319495)) (node (lf 56628003282983) (lf 98964099989532) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 9298140900131284402234) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 7010555458514021908492) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 3408225) (lf 7305703374689027883040) (lf 1171471)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1022395190134030348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 8191075022739054264334) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893331) (lf 125353251864604) (lf 999920074561929252) (lf 10268893331)) (node (lf 101716973740197) (lf 9298140893534214635566) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 1022418281220735008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 8191075026037589147668) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966595727) (lf 1008908580172857402) (lf 990896384243122236) (lf 14966595727)) (node (lf 16980091053) (lf 13690896460) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701911) (lf 5460875833932270125068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598057) (lf 3162431) (lf 990893083426488346) (lf 598057)) (node (lf 3825541159) (lf 102262634922012) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 9371927886321861476428) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 1044938477038698508) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3457387) (lf 7674692299359418548256) (lf 5435957263)) (node (lf 34637770711055) (lf 8265105209906579554348) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065159878) (lf 1022405085873045518) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958119) (lf 7305757407988951777294) (lf 1958119) (lf 1958119))) (node (node (lf 10268893333) (lf 94566926450732) (lf 990896382766727206) (lf 10268893333)) (node (lf 1515577) (lf 7527109350565335220276) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1022418281623388198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583256) (lf 7674593213570546450452) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 999903581216882830) (lf 123154228576340) (lf 990906279982137406) (lf 999903581216882830)) (node (lf 1564849) (lf 17046683732) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 6936642381429482881036) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 7231871356900223533078) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 1044938477709787158) (lf 286739)) (node (lf 11476983971) (lf 1035953267681312868) (lf 999920078051590232) (lf 11476983971)) (node (lf 1613893) (lf 15301804132) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 6936669403027247153164) (lf 15101305049) (lf 15101305049))) (node (node (lf 1812062219) (lf 3490125) (lf 990906277566218266) (lf 1812062219)) (node (lf 11745468587) (lf 1144034160575987740) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 8412697199984778100822) (lf 1663115) (lf 1663115)) (node (lf 909387) (lf 6789068429939049660430) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 3473785) (lf 990906277968871456) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 112161863598126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 127558583746580) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 6936651393026784149524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 1144013270459334708) (lf 990896383437815856) (lf 12550627467)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866572952) (lf 1022431477239513148) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549853) (lf 7674701299961603538964) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 6789122479731647971354) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 11677319196) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 981886979388637242) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 6493992581253686394892) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 3342681) (lf 6494001599448057430048) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 9297969755648862617644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1035947769116541018) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 7010456380421731205134) (lf 2056363) (lf 2056363))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 7010591500505180471332) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 9371864819434403758126) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 1022413882771505178) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 1044919785877618708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10477894764999764770828) (lf 15301927012) (lf 1044938479991488568) (lf 10477894764999764770828)) (node (lf 68723570810909) (lf 1144013269855305780) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977997) (lf 1022435876628267088) (lf 123709890977997) (lf 123709890977997)) (node (lf 2089213) (lf 1044953870738587668) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1368199) (lf 3277113) (lf 990883187821690906) (lf 1368199)) (node (lf 10847144907794660253702) (lf 13690830876) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503909063) (lf 1135009369001230394) (lf 15503909063) (lf 15503909063)) (node (lf 8707908163813707907236) (lf 8191147079233580695564) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1215997189164187654) (lf 3514795) (lf 8191147090228696973344) (lf 1215997189164187654)) (node (lf 130304812884109) (lf 8043618180232095678508) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415695) (lf 1022405085738827788) (lf 14027415695) (lf 14027415695)) (node (lf 15906676909) (lf 6789149494732342476814) (lf 15906676909) (lf 15906676909))) (node (node (lf 963853893275631750) (lf 9060679708) (lf 7674638259462424887334) (lf 963853893275631750)) (node (lf 103916265447573) (lf 1144009971320422446) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1022431475360464928) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 6936714443421567451156) (lf 2023543) (lf 2023543))) (node (node (lf 12819062927) (lf 102263642062906) (lf 1044942878306500668) (lf 12819062927)) (node (lf 69823216705583) (lf 125358016593996) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 6493893502061884063756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 7231844335302459260950) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3547567) (lf 7674692296060883664922) (lf 1384583)) (node (lf 11342766245) (lf 1135019264605519900) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1144026463994839116) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394278) (lf 1044939576550342668) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 3408241) (lf 1044938478380875808) (lf 3288604689)) (node (lf 131403519221927) (lf 9371909854331165917228) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065127054) (lf 124809334865934) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958063) (lf 8191201123528620867598) (lf 1958063) (lf 1958063))) (node (node (lf 10805780629) (lf 11678031918) (lf 8191291208715307974694) (lf 10805780629)) (node (lf 1405189058262794264) (lf 8264979113515059462196) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769431) (lf 127558583894054) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264353848) (lf 7010555462912068419604) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1297054836503805968) (lf 9060679764) (lf 127558114328638) (lf 1297054836503805968)) (node (lf 1548473) (lf 126458199326806) (lf 1548473) (lf 1548473)) (node (lf 2089183) (lf 990873291277369356) (lf 2089183) (lf 2089183)) (node (lf 3227925) (lf 1044926383081701398) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 8191237156723686408214) (lf 1138821)) (node (lf 1351717) (lf 1135033558256893959) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 138553901154406) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304993) (lf 7969687071156861091852) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403029131) (lf 3244369) (lf 1044953871141240858) (lf 10403029131)) (node (lf 11745452195) (lf 1144040757645852700) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 9371927891819419615318) (lf 44535388921925) (lf 44535388921925)) (node (lf 614443) (lf 7969660050658608447502) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 3375485) (lf 8191327234213792120864) (lf 12013707411)) (node (lf 11879686313) (lf 123156980039726) (lf 11879686313) (lf 11879686313)) (node (lf 5704933395) (lf 1022413882503069718) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 990874391325884436) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 1089620) (lf 990906279042613296) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 9371909858729212428340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 138003474776124) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980353213) (lf 1044939577087213588) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 303109) (lf 3178801) (lf 7969714100451206758426) (lf 303109)) (node (lf 125906229469349) (lf 95665565057052) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664485213765386246) (lf 8043744288718243676218) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13134604257418382426148) (lf 7969732107153134878732) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 81000834017453136398098436) (lf 3473755) (lf 7674593220167616217120) (lf 81000834017453136398098436)) (node (lf 97318390292621) (lf 11543412780) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 9372081016405773746266) (lf 130306960629957) (lf 130306960629957)) (node (lf 893029) (lf 6051252710184853962766) (lf 893029) (lf 893029))) (node (node (lf 83572884127876) (lf 229381) (lf 1044936279626022948) (lf 83572884127876)) (node (lf 31339638579237) (lf 1144009971320127534) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486509076) (lf 1130517866014703642) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131093) (lf 6789122476433113088020) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805797015) (lf 16912539772) (lf 990906279579484216) (lf 10805797015)) (node (lf 12685107381) (lf 117660227125306) (lf 12685107381) (lf 12685107381)) (node (lf 123160135155916) (lf 120960775381080) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162371) (lf 6789095455934860443670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204807) (lf 3440955) (lf 7674638252865355120666) (lf 204807)) (node (lf 783718705347707014) (lf 15033171996) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 1144026463994544204) (lf 5436416071) (lf 5436416071)) (node (lf 13208400242012121219142) (lf 7969822179145682452492) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11745222795) (lf 3457381) (lf 7674674284960909033504) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 7896125292435443646508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845521) (lf 1022420478901846028) (lf 16040845521) (lf 16040845521)) (node (lf 1957999) (lf 990883187016384526) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 11543814188) (lf 7674674288259443916838) (lf 3825410071)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1022439171941974048) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966513807) (lf 112159112200268) (lf 8191291220809935880252) (lf 14966513807)) (node (lf 17114325179) (lf 139651667968076) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 7969633027961332547596) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 990879889018322966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3260741) (lf 1044938477978222618) (lf 1384581)) (node (lf 11879653541) (lf 125351037141020) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1144031961552699476) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 7969885229540465754124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805715087) (lf 3539313) (lf 990896382364074016) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 9371954890327439704108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 1130491477332590612) (lf 5436448785) (lf 5436448785)) (node (lf 202317522141232) (lf 990899679691046926) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14563942553) (lf 963865986829303854) (lf 7674674293757002055728) (lf 14563942553)) (node (lf 101716906541208) (lf 918833285667848244) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 1022424879364341808) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007707) (lf 7010591491709087449108) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164750401552) (lf 1008923973335646294) (lf 990900782826569796) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 123159932829786) (lf 12416589985) (lf 12416589985)) (node (lf 53332689952801) (lf 6493929530858903093260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 7231952421693516349462) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 7010609507207108591638) (lf 90119)) (node (lf 1335331) (lf 119854821228549) (lf 990906280519008326) (lf 1335331)) (node (lf 4765294659) (lf 139652607492186) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 990874390789013516) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1384601) (lf 3227975) (lf 7674728324857902694426) (lf 1384601)) (node (lf 15637881001) (lf 1008923970718318620) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 1144034160575987796) (lf 6107521035) (lf 6107521035)) (node (lf 128108541313192) (lf 1044953870201716748) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14026940557) (lf 3506547) (lf 990899680899006496) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 1022424877485293588) (lf 15101206733) (lf 15101206733)) (node (lf 958515) (lf 1044949472289357838) (lf 958515) (lf 958515))) (node (node (lf 32437539397643) (lf 918833288956182580) (lf 7231970450385677025328) (lf 32437539397643)) (node (lf 94905178124558541550665754) (lf 9371864822732938641460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 127558583975984) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056379) (lf 7010609506107596963860) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3309861) (lf 990910675344359446) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 94563637493788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 918836584202731578) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8302034753247350751392) (lf 6936696424625011425292) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3424597) (lf 6936714450018637217824) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 6862972516317008347180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531337228) (lf 9371981935014948159574) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941675) (lf 7674521152677973508110) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 3506557) (lf 1044926384021225508) (lf 12013756563)) (node (lf 3557187619) (lf 139649654702126) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 1022435872735952918) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 6493947549655459119124) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 14630838362) (lf 999920075367235632) (lf 15944730714125)) (node (lf 33539064504349) (lf 9371927873127721943092) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733439131) (lf 1022435875822960708) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529118) (lf 1044942875622146068) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3375413) (lf 7674584209669826576410) (lf 1613957)) (node (lf 8412526040113556504708) (lf 1008905279020367900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 8265123232001670463546) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132901) (lf 990883186882166796) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046280383705464964) (lf 3277151) (lf 6789194540624220913696) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1135033558257041510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 7674566188674247294990) (lf 7315693645) (lf 7315693645))) (node (node (lf 1252013892092182534) (lf 8926167068) (lf 8191201135623248773156) (lf 1252013892092182534)) (node (lf 33538661720085) (lf 9298122879135705120814) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1130493677161185312) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 7674566191972782178324) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819112087) (lf 102263641767994) (lf 127558114279480) (lf 12819112087)) (node (lf 139100906021037) (lf 12483231802) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 138003609256030) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3244349) (lf 7010591495007622332442) (lf 598033)) (node (lf 1384489) (lf 17046683676) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9371909871923351961676) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 7969840193544191967244) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3424615) (lf 7010609512704666730528) (lf 1140973581)) (node (lf 34637904994343) (lf 94566053740588) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966907023) (lf 1022439170599796748) (lf 14966907023) (lf 14966907023)) (node (lf 7449927727) (lf 990888684574605326) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 94563637493767) (lf 990895283255083046) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 12080578612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1022420480512458788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 6789149498030877360148) (lf 16577781975) (lf 16577781975))) (node (node (lf 999903581619568790) (lf 119855693643860) (lf 127558114312252) (lf 999903581619568790)) (node (lf 17114325179) (lf 15435874388) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 6124985642184786214924) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 8191093041535610290198) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 7969840199041750106134) (lf 155659)) (node (lf 11208532131) (lf 1144034160575987719) (lf 999920077514719312) (lf 11208532131)) (node (lf 13624729795) (lf 138553498501216) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 6125012663782550487052) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1138699) (lf 3391821) (lf 7674737332057157451802) (lf 1138699)) (node (lf 3020251171) (lf 1008926169741606940) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 1135033558256894036) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 6051198666989325418510) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3408249) (lf 990900780410650656) (lf 1204243)) (node (lf 3288719377) (lf 810743598491795502) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556937) (lf 1022435872601735188) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 10404369013426366930954) (lf 1026919680013271092) (lf 990895283926171696) (lf 10404369013426366930954)) (node (lf 105016045559963) (lf 1135006070466052148) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159866687640) (lf 1022435875017654328) (lf 123159866687640) (lf 123159866687640)) (node (lf 1711436586065756220) (lf 990895282047123476) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1044957169407737878) (lf 1335443)) (node (lf 99517145063587) (lf 94566053412892) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840344261) (lf 9298077849736501100602) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 990879888347234316) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3178841) (lf 990882088712699936) (lf 1155085)) (node (lf 26941055082509) (lf 7896017206044386557996) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9371954915616207143002) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 6125012664882062114830) (lf 1958059) (lf 1958059))) (node (node (lf 46731190542357) (lf 3408255) (lf 990888686051000356) (lf 46731190542357)) (node (lf 12148170915) (lf 7896125293534955274286) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1130525562327777302) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 7674539170375017906196) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 15033491552) (lf 7969840217733447778360) (lf 33537319477269)) (node (lf 68723570860061) (lf 9298194940028278063156) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 124809335324742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 990906277163565076) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 581639) (lf 3178809) (lf 6789149501329412243482) (lf 581639)) (node (lf 10846892702916925472774) (lf 1135006070465789980) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430036163) (lf 9371927876426256826426) (lf 14430036163) (lf 14430036163)) (node (lf 134705543946405) (lf 7674638245168773726220) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1215980696489771014) (lf 3440993) (lf 7674638256163890004000) (lf 1215980696489771014)) (node (lf 103915460010125) (lf 7527109346167288709164) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1022398488668962828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 1044923084009897998) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 125353386082332) (lf 127558114115620) (lf 118207768879251)) (node (lf 103915996995749) (lf 9371927869829187059758) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 1130504672277626912) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 1044923084412551188) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111055) (lf 1026922978548154426) (lf 8191210156016643063868) (lf 10403111055)) (node (lf 139100905971885) (lf 117661435084876) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 5903597691702104670220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 6789122477532624715798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3244351) (lf 8191183115727181119514) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 1135009369000722460) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1026932873280389196) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 7674701295563557027852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 3506539) (lf 7969840204539308245024) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 8486466138791496826924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999913480043151502) (lf 1022413881966198798) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040911023) (lf 7674692289463813898254) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 8191210143922015158310) (lf 10805780631)) (node (lf 66524279119913) (lf 837768492375031860) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1022420480646676518) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583224) (lf 990883187419037716) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1318945) (lf 123151745449991) (lf 990910678028714046) (lf 1318945)) (node (lf 1564833) (lf 119861129461846) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 7010429357724455305228) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 990896381692985366) (lf 548883)) (node (lf 12013854883) (lf 125352379449349) (lf 127558114541656) (lf 12013854883)) (node (lf 55531042021443) (lf 138553766936676) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 7010456379322219577356) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2885902347) (lf 3539277) (lf 8191291202118238208026) (lf 2885902347)) (node (lf 11611234467) (lf 1144037459110920220) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 8486484176279750525014) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 6936642382528994508814) (lf 909355) (lf 909355))) (node (node (lf 3422773267) (lf 3506553) (lf 8191291205416773091360) (lf 3422773267)) (node (lf 11879702701) (lf 11677630510) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1022405086409916438) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 7231799298206673846292) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 12483338298) (lf 8191210149419573297200) (lf 14698111115)) (node (lf 105015911211163) (lf 8486466143189543338036) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 972880880249536572) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 7969849205141493235732) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1089541) (lf 3506477) (lf 6936696432321592819738) (lf 1089541)) (node (lf 125906229436579) (lf 95663149137948) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 102262635135034) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 6789140486433576091660) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 6789149504627947126816) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 9371756731943835041836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 9371981937213971415130) (lf 130306960662733) (lf 130306960662733)) (node (lf 1663147) (lf 7674539167076483022862) (lf 1663147) (lf 1663147))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 7674674287159932289060) (lf 83418980840614172431630340)) (node (lf 837768498751226002) (lf 963865983540953134) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544182333624451366932) (lf 1022418280818081818) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007157) (lf 6051252713483388846100) (lf 2007157) (lf 2007157))) (node (node (lf 10478020867438799962124) (lf 15436128358) (lf 7969849224932702535736) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 9372080995515052818484) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 124809335406672) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089185) (lf 999920073488187412) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1630343) (lf 3309881) (lf 8191102050933888303130) (lf 1630343)) (node (lf 96218610196643) (lf 688156) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 1144016568390189114) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 1044931879968833548) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 96216999387275) (lf 3375461) (lf 1044931881311010848) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 837764096744439852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966988999) (lf 1022407284762116108) (lf 14966988999) (lf 14966988999)) (node (lf 16980484301) (lf 6936723447322287325198) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 138547525812252) (lf 990888686185218086) (lf 1253401)) (node (lf 101716973625493) (lf 9372080992216517935150) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1022435873407041568) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 7010501419716539875348) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966546575) (lf 1135009369605242938) (lf 990900782289698876) (lf 14966546575)) (node (lf 174826577149998) (lf 126457528238156) (lf 174826577149998) (lf 174826577149998)) (node (lf 15101321435) (lf 6936615359831718608908) (lf 15101321435) (lf 15101321435)) (node (lf 3293449) (lf 7305631311597431685142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3178821) (lf 7969840201240773361690) (lf 1646727)) (node (lf 11879653543) (lf 1144026463994478620) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 981902372551442516) (lf 15638077641) (lf 15638077641)) (node (lf 8781695141208057757862) (lf 990899679556829196) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 3441009) (lf 7231979448788838760480) (lf 5436088337)) (node (lf 96218744414351) (lf 8265123224305089069100) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 127558583697422) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 202317522370640) (lf 1044938477172916238) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12416393365) (lf 11677319175) (lf 127558114132006) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 837768494790950964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1022418282294476848) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988130136120) (lf 7674638249566820237332) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10625756950164750401552) (lf 138546787287047) (lf 1044957172092092478) (lf 10625756950164750401552)) (node (lf 12685025441) (lf 14362280022) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 6936768487716607623190) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 990900779739562006) (lf 1204357)) (node (lf 29140078338083) (lf 1144052852877934716) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 139653412798566) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 990876589812301836) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476770955) (lf 3260753) (lf 999920073890840602) (lf 11476770955)) (node (lf 12550791339) (lf 138546787581980) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 8412724221582542372950) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 990873291411587086) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 3391869) (lf 1044953871543894048) (lf 14161191059)) (node (lf 11879686289) (lf 125356003328046) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1022420479572934678) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 8191029990041315360788) (lf 2007219) (lf 2007219))) (node (node (lf 981886983751221386) (lf 1106004) (lf 8191291214212866113584) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 8265123228703135580212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 127558584074300) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9335178535360133824700) (lf 7305793440084505690132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 565253) (lf 3211569) (lf 990879889286758426) (lf 565253)) (node (lf 125906229502117) (lf 12080021532) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 8265105217603160948794) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134568224772871192612) (lf 990882087370522636) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 112711552835723) (lf 3490139) (lf 7969741125347505913888) (lf 112711552835723)) (node (lf 103915460059301) (lf 117659287601196) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 9371972933313251541088) (lf 121509793800333) (lf 121509793800333)) (node (lf 1024109) (lf 6125039686479826386958) (lf 1024109) (lf 1024109))) (node (node (lf 810731505810817156) (lf 1089564) (lf 7010609514903689986084) (lf 810731505810817156)) (node (lf 31339638579221) (lf 8043744282121173909550) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 124809334964250) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 6936696429023057936404) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797007) (lf 17046741118) (lf 8191291218610912624696) (lf 10805797007)) (node (lf 12685107373) (lf 119859250413626) (lf 12685107373) (lf 12685107373)) (node (lf 138553499295962) (lf 999917871176597592) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195139) (lf 6936669408524805292054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335879) (lf 3473723) (lf 7969786158045244817434) (lf 335879)) (node (lf 8486285992611741450374) (lf 15301640220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 8043744298613848326220) (lf 5973286983) (lf 5973286983)) (node (lf 13208400242012121219110) (lf 990893082486964236) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1171595) (lf 3506533) (lf 7969822190140798730272) (lf 1171595)) (node (lf 8707709974640019669132) (lf 918828890037256236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966988943) (lf 1022425976460066828) (lf 14966988943) (lf 14966988943)) (node (lf 909415) (lf 8191102044336818536462) (lf 909415) (lf 909415))) (node (node (lf 5972893719) (lf 11543085063) (lf 1044936279760240678) (lf 5972893719)) (node (lf 134702322458773) (lf 119858847760436) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 127558583844896) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7969732111551181389844) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966841495) (lf 1135019265209892940) (lf 1044949475376365628) (lf 14966841495)) (node (lf 1564847) (lf 14362001492) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 990869992742436876) (lf 1843423) (lf 1843423)) (node (lf 3260685) (lf 8191075027137100775446) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3293509) (lf 7674701303260138422298) (lf 1646725)) (node (lf 12416524453) (lf 126450682986524) (lf 12416524453) (lf 12416524453)) (node (lf 5167996995) (lf 1008926169741606996) (lf 5167996995) (lf 5167996995)) (node (lf 128108541542600) (lf 990900779068473356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456911) (lf 3359091) (lf 1044939577892519968) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 1035922480349102124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 1022407285298987028) (lf 6510223433) (lf 6510223433)) (node (lf 202317387923504) (lf 990900779202691086) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 14564139161) (lf 981880385338818606) (lf 990893084902883376) (lf 14564139161)) (node (lf 1531963) (lf 7896125296833490157620) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1022425978875985968) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007675) (lf 7674674278363839266836) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 117656804851798) (lf 1044943978355015748) (lf 1319065)) (node (lf 1515697) (lf 125358956118106) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 6936651388628737638412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 7305739397988488773654) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p37092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dae28f85cf0b394ad63c6892ba56a24aa9b4c5cf0f4d4d9e7ce8e75035a43fa713c8591c4e069c81b4859834206b470a47938f2621629b2c54f0e69237646e88fb109520ce46d8913106549869308714a6c708946b3536184d235d29afc8fb11b9033e02480cea6bb1b9432e535b83f6227c478881a8fa7242c3e9806ea6b322840fb887310394cfe037933f044d4d5e46d891312454d562a8855903d522be45787fd92321ff2480c92112021c529a9c1f726974d2c40047f392361fca9a8c81903f91fb642288c90fd94aae08881488fb74aac3ed534f97924d1e9a38c249207244c48187149163242c458534d902a1f9648c87e4a697242c40c534992361f6a9a3c3d516494d16084808ca687172c64a5341914614e299fc8210fa11f5603787d511654cf602883069047242c411533b820202323c5d2230e861a3c3c55339866a0ccc979533790c621d446048ad922622b299ac10b011949963bf818924c94cce43a886291d323ec474492b925621643d4c77b0f521c341c25331919a180a997d25512394cb628f85c90b354cae97586b8a653248446653278eba1b943d3532589261ae2976c8d325d94c8e37a86b8a6433e640d790fca63f1224262521f88e6023290ec787243a0e7c90f8333066a4bda404c91910114c7640d931b8faa01ba90ec7870d6e0a8c152921c90a7242c429531985021a1a42bc8c910ad4c5e3368684a62b1b843d348ed91da1a7a97ac7870e660ccc19a92f50b654b163a18b8c8f8f1f1c48f48b9816a3a223e6c77d125624bc3e687c7123a22e4962868f0f214c4e3c3829f07b20e7295ec0e309e522de3be88d325da22dc3d387cd0e024af2988c92d116d4bb63be859f0b3a1a54976524d8f0e067424c924d26211eb63bd87aca6231e1c152819d073d49163c3924491a71de4495892f0f9a1f1c48e88b926211f2e3e588d2a55f01bc9578376a623167c2ce868f0e0a1e2a987c7a10f75163e1b683090809162e2c580890b1d4ba63c392e8a61b1e1c1ee87b0a6171e1c0cc92e68ad7095c18345658ad61c942b25309892a124401a53078ef61e2c96593058ef61d7437287a8a6070a1434246618c5a1982980c6310dda11543b3867aa5ff122496e52fd84f609d432952fb8c6218d412f48bf8f9622fa97cc92111714bde24c92f5892e00d2979c48f091600d2928d25111714bc61e386d905b14bbe4738930a5db1c2c3d352eb8c6618d401a52e987b60e82973c5230bce16ca449c8fb11254b960ca8034a5c71be4970c91f124223d296fd22111e54b7636d928ea5b71b8496cc77b0f514b5e317874d0da2194a96ac21704c94b4e071829f07ca0c0a968c29f06054b3e06684f0a59b18bc36a928ea5974ad449548e79226239a964c6af0d560f041cc48eb91d61a7a963c69f117a23ec47652c58efa166c382878ea5871afc960c7790f154aee35486a125751e9e3bd87a6a57f13e437b52bd923a1e2a95dc74d0ca522362cd84a3111a22da95cc92b111b24b444652b7916e4ad6496891c907723ec41d52b384ba1bbc13052b180aa09743779270a55f21543eac8f10fa90bd602a866705ea097a1b5c04504ea083c122436186c21c7c1b540c380820b2c06141f982c2044c09981f9255b1fcc955c91b102d063e29185ac831b063c007818ca55303bc0fa52a7823e047439a52a5865a0e6294fc7270e66158a886d29f221a117488952a3a1ae09cc87252a1a23e119488c529f88be1194885529d808605dc046529b8cda11b49405299841e090c120875106c94a5e1078242a52b0d941b0875105021a12949c27704ea0b62880d10108ba116c8815101a21611848805109a222116c884529188ce11a4262528f8f0e0a6435c528d8dda4a2e24486b8a167431413490b2a513010416984bb018d4a0602a9280a50f015413c808c8277046c09d528584e60dca941c11b02ee04ea940c2610066115a93fc05708da023293ec2cf24e949ee08d8357027549e693a80c50db60b6293bc4770d0d49d602080c29043246c410526d80aa49b2938c27524e149ce0088001044e1b24115527180aa083c130526f820a041c867526d84c20084046526b80aa09dc13152698026001c000806f087a1f3c441c9191105499e287808c8f271f3448e8792a4cb0e2c38985a08f9308941d887c8a4c711dc04652619206244c42e525f833249761ed8860a4b704640a047c9883e1d1c05a862b0c82236c3e48833112248cc34e84a4a4b31bd427b52578326065c01a5255925a2162929d2410c0149463e3892ea49f1e142f585aea49b1ccc2d946818d0216ca925c44f006921863c38299077e0e7242dc77b10b621843e387cb125e22fc3d386950b3d48ce3679232a4931b641e682dca48f0cb41b446518c5e1942922c39b073a1c7c353879ea4571e1491545b18f021b5c246879f0e3a16c2921c3b1044a04c47aa5241a442232a91fc42d006948f63c285230bc6124c2d5523b8f0a148c2f184930b6548e63a286cd07661e3291bc92f246b248442d5233816a0ae2918c325070948be2398686a45b1dec45b88b90f9a1f1c48e892f0f161a2c3d348998fca246444c522b8926148c2d952298d3e24bc475c92111d5489e39c86cb0f1948961998260a4471df428c859aa44324b4495521f8b621ccc1cf521d8b621a06294852b006919fe33f808b0d01) (ReplayFast.packedGroup 6 0x4c7698e81f4a7ff1f4c3f453fd81164fee0438594a6571adc16e439784f2098a0cec19d03360e5c99553f988a200d29fbc0810a254fd61968364a7e70fb43d843e187c21ec29f8c7f30f9d4fbe11f93ed8daa19629f5c0810b294fa634792c0a7cf0a44192838aa7cb1d7c2b887ab2482180a9f1c29907314f861968734a7bf0a441c5433f914e23244818539067e1dc29eec7570e7248b29edc6c50e824b029ecc29927a14f5e04f9274a7ab08cc16c53cb8a324f2a94cc48d25314f4e22a84eca7a30ef495253c5881a10c2916d22d0b361a3c34a93c4a7971d0c9cc922d0b3624bc9e553cf90ea22729e6d2210b364f2e34a87a6a79300ac19b53c7917e16729e2c7a7278724bc3e392c0a78315bc3b653bfa5961e329dec6ef0ce54eee109824081af0a8406b8302a77309ec12e53b7a5f2166a9dac74326d54ece210887300dd4ec63b6889f12194ebe369842f0ca14eb614f8306a7570db41b153958da24e529d4c7c7121d4e9e1438686a6634e6499853a586060c1414e8260908b21143e853a382ee04fa9d0c29f07314e7e1d388fe926f1b1c49b539d847e0d8a9cdc6cd0f194e6697c87c70f154e5e0a487fd0f854e563a68650a727141c24484eca7230c6c18c808ca71f1204471538d8c764e0629a88ab11bd4dae36592c0a6bb0a4c1d7878d265e0e22996c4810b354aae21d865ca53316d42d5527b867e14e293cc31f063a0232932c8a71175488e39e85770ed940c62ea85230b5524de20f863a925b15d43b6492185260e3248dc2850d0d13be35684ee9233102422b49138ae61db2488c481244522363be888c92171204932478b8ef21e2a0fcc1a103f11a063c286809213011494c4907808249e2482c62d270121660d7885891ff1dfc81848fb80964aaa47cc62d26b923c63bd936a91c71df4996456b853a15aa46cc17724f50e263bf83888c7718ac31d4133807604ca32ec62d0cb908a601e8228845700f41154227807a089a211c03f0845108601f8420884b00fc21240bb807202ea05bc039016d02e601c80b8817b00e405e4149809605220a5c04b0295051e0258146826f00ec09b40d18092034206ac04901a9034e02480d284a301341284253809a094a127c04d049d04e601d8138884f00fc2134255809a095209ac03b026910fe027843e8883013c220443d809e10f2221c04f08851eae3bd87aa90632484418480d92422032447c921111d229649088a491ab248446c47d7925a1f5a44fc92d11c5006e478801a90fb23c443e482d91e220b2412c8f110491f7e47887de908723c442147eb91e21faa444c8f1113d221e47888888f83242c3e0487b921621ea415c90b1055200648588008feb242c3fa48759216221a41cc8751071204e43a881291572354455489591aa2252408c8d5102123b647d88ec91b723ec47c48c992262442424c9131091229e48988a69103244c46d487390e6220245ac8731169228643988a0911721cc445486b919221aa422c8c9108920be464882e904f232441347bf92361efa43cc91b10f1219648d88649017246c40547bd92321ef2461c919118521b648c886c90532464414471592121c52477c9070e291f6648287148faf23fc38a469f91de1a7a037c7d900dd1f463eb806e8f9f1f4403747c38f9e01ba00dc7c300351f163e2801a8f831f0400d47bf8f7e006a431c86310ea24dc3d7538b8dbe197e316865e870b1dfc1c2438d8efe0e321c3c77f070d0e2e3bf838a8f231de43c852278ef2489a3d7c77b0f5d167e3be859e8b371df42cd459d8efa16722d0c77d0b4118f6315863c8c7f18ac31f46418c5619023e4c6cf0f914dd63199374a5ab015496a42f584ee0bd2958c27525614ace02a92b28187041406152fd8c5e4bf2978c29925e14b4e37a92d2a5cf1e14973418f8f0a063a952c78725494a5e13a9296a507010c941529b84f64a6a09dc04302754a260839288a4df040c9375277850e49da12ec05504b9097e02a825e84c30154130426580aa099222bc05708ad1ec63c187b084c701541314243808a090a912c055244916be3c285ae8b5b1e142d643a18f0e0e822d9c7850b6516ae3c285aa8b6316e42d840c980820322062c0410189086e31a821a882718cc20941418086050209ec043027919ee318867aa4b7010c92d415580a60552063c041018d032e02080ca827f010c09f41438086050a329c62f0ca5195e31786568cf318c433c46778c6219da33ac6310ce919ce3188672848301141204249808a0922122c0450489091e02282468867011c2194431808e10c221bc047086d10d602384348873011c21c43998f0e0e621cdc78707350e763c3839c873f1e1c1cf52398ef248e232ac62f0ca9196631786588f3f1e043cf4cbd8ef232f297dc05525f51ef63de801a814f029c35c538988ae18cc2088734a70f1acc15282a30e6a4e16292852700694e0e35986b1015a4baa9c0c6e50cbd4dfe3648225056932f63be877b19794df602b8564a6f71d743af8ca4a6f31ba43728b50a6ef39c47cc81ad21f94dd6235847108254dce0d081ad1c3d4dc67db81ad1d111e4e3bc8792a653488446b491fa652247a95ac77925694dbe3a086c50f1b1de43c6536d909620d647d8834a46340cc79d81a71c451e3e3bc878ea0630a4c9184e21a06238840d38f38a09f413c7b381a1216d)) (q (ReplayFast.packedGroup 6 0xe62adfc67b277219caadec65905021942822d0451c72069c7aa55bb8da610b432c55b98db60b7aadbc179027556d639d863aab6739ac8a382af232156c62bb87572483490430155af80a601440f655ad833256a697a95a8ab5712342da85aeab530664ad383a0a5eb1ccc97a55a78d6e0a8c1528680aa7354e448655a5891a16aaad1c27f049156863b39426a66315dc998559f921a1dc2aced3bf0f4d566e37885f52619566635f875b0aea565e9609579aaf2248aacac65d0eda10ec2b78562ab2700bc12e55918bca1ec2ab5d56b0ded563e21d84f909d9563644f891cab172494ac4c8db0ded4bd62d9849925e9561e2918562ab0b11543b38562a6d31d7c9b453518fa64d42ac1c6d505b94c2e98581990d6e0e82ac0c09d073955fe0cc839aaafb148caba528d8c624a32abdc9312af323243b6557787920d8aabac19929455516aa2863caae7175494c55718fba02da41fc0f1062a02dc9a4883eaadf55143b6556d8ede55ae46488f6aad304a42965567844a1f649af863caacb4f1421884090ac5558e9af88bcaac3225446f555f85020922aaec8bf124e1e42aadc6e10d8213ec37b555985220e12aabc3090df154c637087572a624b62aaac2d905be0c7c06253ab926624c49af88c90c7a1dbc10e93aaaa670c24a9955538e4e0d8aaa8c6bf0f21553ea9e8932aa9b17542b1554b865a491c1b181770279552611f86d505b1235646a88f4a92b525449855478c7a1dbcaa2c8d5121d550e91092d891fb20e447e554185c20b74119829b006954fe1d78790aa7b236c37c48b78b96060c45b553ba65218f2a9cd2210f4d54de3a283a90f19490692087a6aa6b1afc3a292c0aa67087416c540b8daa502aa13c787284d54c696f86f6aa5f1d0c960552d8a26040427b414f805e00a40a79476aa574a9ca88552985da093aa93c345044d54969468456aa470554a90c12502461cd2a78c4890dea53c200bc017001e033ca8fc43d0fdf222c3f7487581da02e43ee88750879547612d951b8dde0bfaa8cc533022204daa8bc6a10d5a1322267c4cf0d4a131aa8ac4c309621ae29acc0f726b2140aa89c33305460e7aa77c45b080e04d4a778420aa2305d409e487f88c60d1427a8227104e21faa87c89d0a0554360b8827906f94a2e21a84310da64a2aa85c7fd028d503e2c58595010e503c3435509807203cc3e155078cd2155c22b550582f603f490f5503835a04d2a80c113034204d2a7fc4790d0d088e1118424a9fb1d4432c54fb9116201a27ac533080e1082277c4ef09e94086027804b204153e637587b0a9ef042c28954f58972144a00ac147002a093aa79d4f30aee15d457254f395ce15c457854f18db650b2a77c8730ff553b60be8592a9d71ff447d549f8d7e527aa74c6a50d6e0b62a73c3790809539636c94e38e9e1e7a25dc4ab09761ae2a70c2872879537e0b2811129bb151c0a454d7a9ae033aa6dc61f0a255366093809d0722067aa6bc7f50fd153563268434a9a7049c39a54d18a1a164aa67c21304890d7e140802f254e0d7ca66c64b0489532e13a825ca993193434454c78c2616523f0c06b00ce01b411388270ff21f84a62c133001e02daa25c06b00ce004400a944aa98715640aa54c18c3e1652a5fc11b027952f63368686a9771e74873544b816e512c09a54b989b607aaa5bc09d018952d604880cf017252ce9a487e6a96304cca2a8148a95f024406854ad8c9210d23d4c77f295a23b442f89330f5152b6384871129574b64a54d2370709529e04f94a5820e0312a51c4930bd616ca925d38528ee158c0a9924aa94309f4122549fa5c64b02a4ec27f0485526e0ad9487022a1fa44008148a43f011c90f5499a63601bc401888b0292005c21e54978a46159aa4ac8c90edd524e2e793dca9231d1c3a4873b1719523e8f191d90bfa43ba656c5cd0b9e32b2a46c75b17f1522e3eb890ca91303ac07490cea90f0254067548581ee03b476054839002051aa40c03b007e00f47ac4e9b807600fc74d547f9a4a15146dc547d8a3e145c643547ba1a6468c2ff919ca8f351e45da874b192551e639e873f172151de9c28566a8eb1d7498292ef11f151ce39387330acd0bbe14982ee9233119c48c5471852e1ae2a37c8c9126151b61048226a8d70b1c12153439a2a0d1c6b54ca38f2a1d3421a84c4993f328c9a18c9ea8d31eb4a33d2410c0951961db94638d9a1e42a30c1790285517e14c839ca8bb4b2c3c84327864e087c1a5545b866a0e7aa2cc5710262145c29c54578206032aa2ac7f30ffd514e07d80caa8a31ba43d7544f8e721e3aa26c743273519063638640a8971f7c3fb44a5890212929c3d387073151263658790a88f1c2c34a859aa88b02d409881b8a887020409e5441825a0db41b2543f8dda1d9c22a8672a87b11e4344543b844a1d2431e5439875223faa1bc3bf27c550d63a1878ea8671d644815431852a0c0aa17c7510e6950b614a86b8a85714642ce4641883e1902a14c23f06d1509e196938725494e763a8939ca84b14e4452892ea8471d9c39a54218a0e507e24493d38dda4f4aa0ec6d328371d4432854198d32166aa0bc6f10f61505604d8034a8271b34960540787b2501aa08c7392581503e3b3867aa81b15cc29a540b847e194aa04c2a50739501e14f93d0a80b0ed4a01c7450f1d500643387f50265) (q (ReplayFast.packedGroup 6 0xce41b2811b25d6023c434965d9b3e06c4674565b9b1206c466d486990d2367a6e0c04500820b7a433d64512ee21ac36c871b079a1acc398862f0c6a1e2403b807f0112022c4338da71b82500416f8245297e0d92434c789077621a43ef8ce901de02daa00c2a9058e0274af292eb021e367cb2c8d9302c233fca0083ba9b83367c0d79659297e3702b2cd5e51a29369e35987310c5e18d438d82dd05b257946d34867ac8a25dc1e68867294352846cf5657805204f2a50c1a51a85219e045964510d6219c6c99303879a59144bb886b05521e2439886b3073e18bc31a8d9f1a864c0c1228d6b068229041f683811b494c0e6cf87310c5e18d438d833906c60eeca35886919d21f7c6c5c0ef012602da433c6b3079a022cb22897710d61b64317863505521e2416c82450672364c0b38d9f1b0e0eec4338853250925de31786311b1625dc981965112ed4fee3178635294125de31786d90e360f343cf89770c2a362cb29873110d60d94359863505b24fec122565382f216526c5c62f0db21c6c1e6897710d61acc3988635010a02240458d8b2ca60b7416c80c5048a00a4b2ac13d06c9594e23c96509b1725dc23c808b0c5e1b6438d83cd10d61acc39886351b160d9412282d92ca3100c6af4d8b8c6618bc36c871b079a25dc6b686b108ea132423c808b011221ac398863528c252fc1b1946b0d521acc31886351b16098417f8d36ac9f03e40758cf29b170fbc6af4d6d88e210d24bbc6d9079a1c6c3cf89771b1635b26d3c3650489362e201964c9adb1acc31786332c5a0b724bbd64d08060fbc4bb4d378e621acc1cc8d9f1b0e36946ba96531a8525de39886b3079a1b6416c82dd0c6218bc33f886b0e361e7c31a8d3706ca09141b5808b04ce591c4bb8d930c6218bc33f8d150c6218bc33f83431b3d25de318862f0cfe370c68386310c5e19fc6c986b30d520bfc318862f0cfe05ac6d48d871b4a35d46dd846305ce25dcb284d378db21acc1e682dd0206010416c886b0e361e7c31886352c9205b40ba94bf2c42544419c80250052098404680c508b212e469886b30d520bfcb1a87310732369cb278d891aee35b46c58d372ca70b9c1c08b12ac9f057c02596351b52361cb278dbaaca303e4aee4da78096363c6da8da71b060574b27c0f9007e57720b6c16d023204f2b26c6310c5e592e33f8d5e99ff592c682834119fd592e1a183451acd592604382390285591e30c94f490d721acb22c6310c5e19fab21c407279d590625c80c4a67f082499f4cf9ac8206bc0d28cf8ac8334140d08d3890d71004435413982721f3ab1fc0ef01ee3382b1ec7d30f9e1f74a62c7f3298904e63f9813890d71b641e686b310d60ffc16c562d897e10da435c6d90e360f343cf872f10d61864b1684b9020e52dcb1dd4a30b79341e01d803f1a0d58b635983ff05b921ae1ff886aabdf370466e81ad1a0937060d7962c90d7585c1ab833904fe57bc1e686310c6a0aa413087891abe58d46dd8d751a2a01340b0803b01ee36cc6e0845d10d61f42affc02300e20312af7c6d90e360f343cf86b32bde57fc1ff82d92c1f0d5cb0b55ef80ae1acc31886330c3211a422b94f505be0b74022827f021657bcb07808cabff1b641e686b30c6218d4aff9633a5260982affc3ff2bfd58b60d88cceabff1b6438d83cd0f3e1acc154878905ba0b6413f9617067258b4aff96372c6558e66dd85ff1b8558de6dd84651b8558ceb1796351abe58cc6dd56359b0e09ac6ba563381ee345401d81610fa6219c6e0cdc11b3d58be0268d74abff11acaff562d8082015c35486b109e603ec04d92eb018a126c2dd962b2c5a11646ae962e9b8306bc1dd4d5d9b72355c6ae85f91aa936e66e08db50bf636e26e0c5ff0bfa3702b18cd0f0bfe3422b17cd151abe05846dd8d9f035e4d62b16c0570e4618c43198457029e0232b15c17f08d61652b14c8030291589e476885f0715589635e9530ac472a046418189186d58860ba8142ac3f05244578580a79f150c9e7561d82360502b0dc7db03ed5866a858814ac2f18bc31a95e8908f4954423561580520312b09c15b02915846027804b1a45583e0b8960d8e461cbc2b484d70acd582e06d84f2ac1318c431a8260ac0f1a742d0538d8d8e107c9c64d539aa614cc6ab56058312580e2e4851f0b3958063178633086957fe31886330aa2115aafec4b308de10caaf2c0432bc957ee6b58d15068a364aafcc177028557deaf38a42abeb11bc08384b50a2534fe6ac8ce5035a068c68995b71a7d53d608394f4ab9f1f4cae755f3908a0c52af7c17f011a0a0caf755f186d60bfaaf7c27f05b557b60cb819325d557ae35486b100a2015c27b55e984fe0912af3cd4d1a8a0d1467d4db19b6237042a38d2cabcb046c04e92eaabc718bc3188089010e1a0aaf0c74d0f3d577e370875725b1502e3a8940a987f173c2e58c3e988f30f42e68c46a62f11b498b47d58faa16029e7c4650bf210f49e78502abbb1f4442b928491671a8435383028b07117c20385330882160c44388b2abb7085c19b55d986d65724aebc6d50ca1530e0b994c2abab05cc2ac846b0b214c5e13d9316aba7102421a55d1892613ca2aec55d0ac21cd2ae7c81903f5573613c8260ab9704640b68154ab93083c12055c7820a49d2ae2c2ed22a5570e122836b050219d2ae0c3330546) (ReplayFast.packedGroup 6 0x16442c5817d0bee4324b7b873502524d4ab7bc9091fee01940939353a0b206849a9444192123fdc0368069021e14fc220888b100e0522b7ac17d2d2558ae018822322f609c4895919329aa461c7b9826d22a624247fb833906620d9494a87170e3a1d3c336812b231253148c6962b0ada463c30a96f6ac57162c30a918e86b70b04a8a80c486af199c343422392123fdc034806504ce043c018962b2312088c19c833123260d5c7b9835b06d253548c394c5231a05fcb6c84790a7e1654b5685f7040a5bd21adc3571ee6464c11183392c5646244848ff700621d44b749187298a53848c64357a326088c1988267005e35e46bd811f06b60d5c39a96fda2a65bc63358260a98b151c03495190fe2220cb7841fd83fa531440b56eb897e463ab47c02924e9088e8c9968f2c5646244848ff700da099c01780312dfa463411186372dd609848a98269225653548c384072e023dcc2998425884a21dc3fe94deae0305dc1be56eb92123fdc8c482672dfa46342a3806d00d2043c32d84431116201ca6e422392123fdc133802f006235e46bd8245225609a48a982610cb619ac9538f7304465baab7ec17f06f9088e203806d0a8e110444287f310f2088ab47d62b231224247fb806d04ce00bc8c9837d011205fc0bb918d1ee6151ca66912b04d2454c130865b0d1218dc3249187080e14cc220968f08495b763368260ac575b74b15918d00d20194b7f81fb102a1ff4b7e56ff8bfe17ec8c584d723215bf64848ff700d25bee0878146adf309748a956f78b4a16fab15c9091fee01a40328267021e009400f817f08d658ac04685910bee081429f96f5a192584cb79d34b03f55bc603696ef880e10f2111c06d00d254642998222addb069cb6656eba30e5ba62398434adcf11b422b56e58482575c12256e3834e392c08196e1897e0312b6cc17f08f21642484c267121245ec0b896d8acff040c062543d8a8607248c84909a326099c017826d22a609843369189006209c48958d791af619aca90967f29aa461c20383390cb609741b68119024624243338f7300da01a4087943d231a14cc09b87f1110611042a1919103be0774a18543d84e244ac8c98d791af6099c017826d22a6098433595210c9650f2b6dc1a121915b661be817123260ce408c8f7302424164133810f004a007cb6c96db011a080486456df820649d2b6ec40121915b6e03480650342543e09987f32a1d5b660368069021e00a4042846d08ee11e42399189231646348c38533026e1fdc43e84f50936127cb6bc0c51c950d36092802f2a420d34a6656d58a665b4e2189186ada310242338430ad9f11c42c656cd812602e22f7c7650bde505ab65c40122f55b2622e843cad8f0a1c046545590ae201269cc15928aa34e2b62d18b2d87136c77056c18d4a13dab5fc09101ce033ab5ec60d23215aee0908154ad7343240fd88150ffa34e2b5bc09b01f60312b5ac4db2312101c2a5843cad670a0493f435784da09a48bd835722555ac604e8906ad5f046cb3b56ad803e009404656ab84260cdab54c01d004602321acd2a702790d361ac834d0e695a9e22e8502a98b4d24a6256a5810202142ca56a380964c72b50c40b08655a7e25f8430ad3b013c20393b2ad3711dc30c8512ad330d34122550182c25402050c09f01421ae2a6ac47329a9572613a95c890cf00ec4335697807605942328866ad2b03ec93a56938082040c04644d589aa138435c54db88ea536ab48c45b080e10f4210968f90f22212b46c7390f1953961e794e4ad1717ac2d5568989c613a435c568788b2021443b84f509360312255c10709560284063568582260d140995683855e02eaa5ec087011252f2b40c26d06e5532623994c8acff192c1b5567d809a59ee3e8967990ae0dca9a9c15b022a4d4c0a3567782f204f2b3ac269041208aab39c28704fe194aa2ad455026959c6443931b000a10f2ae7c0f52b9d4ab60fb92ad0269498e0859262acdf00fc231931aacdb11bc2598430acd702540684de186b657e242cc8591bc206946f656698e9e1d34122486990d206c40d28cd2accf1acc31786352cb203140418105048a0b62b32c5471a61598e6e185fb1b95598605192eaa93703a4a4d56598d66596267fccff1aca36241a38d02acbf03a4679565985be4fec16e561999f605946ab55eb85ce0c52a00c34302c604ca9b0c1591a7304440a34d0f9b5211846dd4d07a6c235aa4bbc34728d921ae0b481611a1d219e98d87f702690eee1e682a90f1221ac4bb964510ce341c69c8d9302ce367c6c38d4301ea4c0c698940107762194a87c81703e9500619c834324b63452981c167022a4a4eb0c81f49a730f34a504d07879a219cb228977294221ac43396451b260c7498148699a72068c66e4867879a1acc36c886910ce0b7c13e82dc90cf1b6435983cd10d24a4c1338087010601d4319862f0e361e7c43384352c8a25dca5b95e5093616ec25c8d070b2a36ec6ba96372c7203dc0268d1502c2369e3e9950e90d31b6438d83cd0f3e21ac359873110d2008c01280711b4e52dc2dc819f07320764af54da780e6009436c871b079a1acc398862f0c6a0b7cb2a824490d31b641e6886b1b4e59144bb86b31b821e2443494011b3e06bcb2c54eba9d61f0a434c6d9079a21ac317871b2c8a25dc3598dc10e6218d415482df048a)))) (q (q (ReplayFast.packedGroup 6 0x227409980b9068a02448bd8ee12a0a43242ff8502869b02c40a6912b1ee6463c23c80311af235ec1a68ff702e616442ca89092baa156c2fb861321924624a90918b02c252b422e9187093e4d621a6c15908f2043c48490c901de0d7c099834522f605fc2ca834d0bee5bca1afd5250fe10d3648490c90c361642058c14d22563dcc058812f02620d343258e4b034e41648c781210252049c7fb835f100e4634484c61702fa1652403c35f009600ec111802f006235e46bd85332daa461c2598435231618dc32480f308ca1cd43e788212cea5bf2325c029004a040c0628583231a14ccb7591868b0711e4b7a434d825e00ec111810f005200c486481a1035a4164725918f0242201c7fb804b06be05ec8c6969f230e0d348c584612636206c40196130a7e162c2fb81fa869b041c25c94a7120d05ee29996d5097e461a058c14d22563dcc01d8223021e00a41a685831fee056405890c9034206b482c8e4b231e05ec8c6864b2312201c484846508c6462c8c384b3294924260ac804b0076088c98d881b2dfe07ea403c0e501ee52dc25c918a8c97012c22f854729ba200c403931b116a07cc2c0461b8a7e584a0bdc159021e05ecb7d817f0ffe45ec3f98345026d05ee0ac96ad0b2a03942fb96b881633dcc1a685831fee0534895918f01625ab40bd8909231905ee084918b01ca0564025803b0446043c232931b0fee04dc1a296ca81633dcc0a6834d0b063fdc3258e4b231e0564025912b0076088c087802f02fa05ec8c6917b06c20d1409b87f7104a02c4113946d0032454c17096dd23110b8622f94de8163088c05880b5263659bc2329187231612cc30d8b830afa2e1216bc2d70d4e0b82325c1592256088c0878029004a00bcb49810324ea05ec48382a922f60a541a281370fee2094a3696f88b07009409090590342069c8648e4b02de5a4a1a6c08508b211b423b847908e646248c5918d230e05941af8ff702420d34b6d905886bf11e48c68473230e11b48c4840708ee462c22c854706be109644196c8869b00ec1118029024241640d38e4b038a0314770849b252905367b9803b044600a401284251fee048482c864b029a43240b7834d2512160c0d38e4b231e5a4c08181c5018a12e4b71846d1dc2126c8c5918723124a56076969ca51305bc01894d5230e14cc8c6918f08f2242630b85948b073dcc2128ff7069a11040a690c902de192c111810f0052009400f858310ce461c072808d24fe11dc8c4918b29de03cc24d96d6869b35e46bd816502c646348bd834d0887156cb6c4441805e4a220a6c031088210947fb8025003e2424221918b08ee05340465289809e01348c496dd22a5110e2128ff7024241647b980f7251246340b9847908854a2607b81a102c2043c94449099ee610947fb812120b206840b0864b021e021404080e51212462c221918d251314cc2ff92ac88873dcc0b084251fee35e46bd864b02463dcc01d8223005e57542c891890a7e156c0279521069a1f0ca6692951106196c221490981ca0204042812120b206840b08223021e0404770804910ce14cc8c694c7231d192e2128ff708b224248c48583230e118c230918d231605cc2ac94d12d5910967b984252312160c8c3864b08c2462cb61815908c64634087803108c2462c236887721925bec40187eb0ffe541c0338029005e35e46bd96c51c964a2426884d9290e1ae482c82c10252049c120942f04855b160488419835a019c9a487f301721064a81487782fa0424b56464b884a46247b98159009600ec111864b2e1221daa92c7fd2df521de0ac804b0076088c00f927f2df6200c98d817d2de1192e21291890b06461c7b9802f231a5c0432582412e16191c31b853308da0564025803b0446043c01480311af235ecb86842710ee21e43fe87cf2d8a0b0406295250a7e0522b62ce4b01e6039cb62570d8052126c0628e4b093e463cb4d918aae170564025803b04465c2608780e52e0f542c3e1570581020df2b81c0812d260424725849f2315192eb80864b0c6e3dcc21291890b06461c2998159009600ec1118029003e0ce4198823f2a320d943fb887d2636109c072849b24fe031c0bd8e4b01de4322b80c583230e3dcc0ac810f005e091419c95192def542c3f856f1a19203dc07496c4ac5703cc8c554df8a8e1fc4441843c884b1094484c45b0b06461a212cf7302b210948c68583230e537c484962aad7b03dc074918b09be3b82b43c4b9231d58ae203810f2989537e203810f0a7e53160a493539006221c21e49098a965af42c5458380625352212c02f00621094220d4d5230d1096a6f87ff0fe6056421295190c6e0ce4122435f82b2012c111802908ee11cc8c591872a125a1c7254223805e099c03689091fee088c8bd82712256464c220846d08f211cc8c4918d230e0d7c7b994c50672091431b842486bf088c8bd919304e244ac136915304ce00bc6bc8d7b06bd1106111917b232609c4895826d22a6099c0178d791af611041afd6f106bd1106111917b04da454c133802f08820982212c533080e1092220c031044645ec138912b232653548c38f7304da454c4848ff700d2196c336918908824634a62854706de160a220c031044645ec138912b232653548c3826d22a619b48c48407005e099cb15866b0cb653347b989091fee01946bc8d7b0882) (ReplayFast.packedGroup 6 0xd6e8bd835f0161047e3698652823b0d6c01884411ee6047408f93590236416402580b10106088c08780291af235ec32491870292200c3fe87eb263659c4a849487007a46247259275018a3b8489584e909c61304a68c2c10d7119261ad804b0446043c956962886b702c41ad861b8c36454a1adc10f1af603b477080f31c9635e42208f730292200c4438805104e02c4041802924ea0aa40438223231e5b848c38649231213a41ad912b28da0ce40a14649880e5b22220c04b0162088c0188441104a19249569187232609ec140828722a644ac8bd8209068a08ac31b96e88c9303cc7258441104a53443249152a9a302c4a68912b0502464aa68c0b10106088c014929506be45ea94ac34528da0aa493a46498162186e13d919286bf0a1c8c942e18096088c018815b06be4164094812702363dcc01d82e1231603dc9ac94ea8883200c47d42e186be416408d8f73021e584c0ad802905c2200c443803b009602c4043808b044600c43248ee101d2110498d918708c6186c8c6464989b64624a68918708b64a521afc10f2c26200c443949b1dc219248c5835f00ce4a54a689186a9ab082412754c78976031294ac4df2d6a46421afc6492316012c0ad810f2c26200ca4d8ee1044653448c3803f2636116c1af46498096056c0879613100619243ff93490162022c111803101ee463c95691872d3e392c94a8430a55b00fc230931a8c9302c40418223005200c40d081a31ee6392c8c7811d023e19240629187097200fc8c580f726b24c6a058d2ad219202c408d9059298e46340bc94df29aa3b8408c8ff7293614fc2c854c7a55a4324a6a8ee101d2531c8c580b102323fdc0ad811b20b2012c1118031231e59b48c3803f08c613d2a6fd2ad2192535477080e9298e462c05881191fee056c0258223021e11a423a846f231246348c394dd2cde200aa6ad4c723160404a6a8e4b2d0e5adaa6ac0b1298e462ca77918d29aa461c08c8ff7255a43240ad811b20b2012c111810f01de068ca6f81f72cde200ca6e96ff231153be012801f02f211d404654dfa9aa461c01f80b102323fdc95690c902b6012c111881910361f4cb378459231a05e4b5654d5a98e462ca68c0312cda463aa66c46b0119531e8c980310162047408f9359255a432407b81191fee056c0258223299a531c3e154cd806200fc01e918729aa44aaa63c10f016204647fb92ad2192056ca85535988b211748c99359231152960d1803901ee50be0ad96a2a6b335e46bd846108ca461ca52918ca55b02c408f811d004a00c46bc8d7b02ea4ab48c593592d5a5a4c725942f08c2119422e9193230e46348c494a5a95a541c39a542f8236416408c8ff701fa3b84049803901ca012c11180cf0fd2463c3e9815f231a185cb295359a6b2463423c9192a6b34d648c4846d23254d6605892ad23164d648c3847323254d6620381191fee151c0af810f29ba53ecb6452ad816205d4012801f0212023423b9192816302c48c9529589365b32944c04f26a11f8e3f188a10a052e0e0e490c890ef14cc8c3918f08ce5b440bd84b32c56392a43ac49b0a05201e259918e8c9712d40624649adc2463a2c1c4d709ce462c0768ee089eb4ffca4344418862126c25a94b51c950b860d68e4b231e05360839640826b024406740b19ee6009417080b102c205948648583231902c61708441016205348958f730076088c012801f026a463423c8583219213d4046859101ca03ec083853f1dc2462c30d88fb1fee04842ac90592312025422e93ff019d186e3fe881503ee17dc2ca44f582e605fc7fb917b068a043c221d6f7026504d617080b11ee6088c0878031069a04d43f887f7105221f4221849b2dd6461c23184f5084e10848c48637003211b498b868522a6196c12944439ee602c422082e100620d34b0a8223021e0394083969723150d362999187231e11ccb4f42e19ee602c42208e4b069a0b84221918d02ca201c08781350fee088c32586492d5a46340b280ef01e6039c864918b0c363b82403c223021e116423b962b10cd192e0878165026a1fdc220822301ca1926b3791870c921a22221c10f006211e4a56918708863fdc0ac81350fe21ff40ac96fa888711e42208223021e009400f8173011a0394221886708b657548c4444382424164049801f08f200940b9808d00d605840b190c922f621dcb8180fd2db2462c770853f0ab24624203887485c33dcc6bc8d7b05c205640b281631fee46348bd84432a410b86725834d01623dcc0878025003e04d417080e501de03cc07390c923163b8423b8877011a463430dc16f06be3fdc3f887fd021e5372170ce4b069a02c40878f730882053489582230062219c22c82e10936186c23196d28c373dcc0a6912b0162392c1a682e109361104087822310ce116409a87f10ffa00c48c696d308b200c46bc8d7b08b64624a8395212df63fda20dc49b08b218dc20d8433230d0b86220810f0446219c22c81350fee20943ef8025003e00c46bc8d7b0172004400980930122416477081210252049c7fb873505c24634a83918908ba462c080808d02fe45ec1a2822b0c6e1a22170c10f044604d4b4b82e123160d7e26d9188869b1104058814d22563dcc01d8223021e0094018834d231a05942999187231e11cc218849b0966462c079846526361f3c3e987f72692)) (q (ReplayFast.packedGroup 6 0x52be07394aea8d709f4a35548981da5222a42c0f9290924163ae890491f7056447d48f98eba23e246cc04311b1537e04d9694a9a705d4a5f54cb88ce574aa56c4712c011d8e3b194f8a7df1d449f752b1841e4ac294bc045252d526637a80e3060d48a63169229260922161988884a89706b47bd543d847e4fbc25f95b8a83706242cf53e1a66e0e2a3d7d2510f5d1a46345869129554d6623c8594a68b09f4120529588ee498e14286888ab7156c0aa4de182ee378208fc431023e10d28c4c46501f21f0a8c3c1070195454e36b879e9bc337841ac46798ece19e2805c04f0a8e3efea4c9671000658a278ac02f02a937fe025815f0fa535ee120941b048535e62f885649a73004c0684d2185420bec0534d1f8d4a13ca45ac6f509e122660b587d290f704f40a180292d5a08e493a47df807e21ec3e9800d0841106608282e0826b226428140a58d5e1adc27b406b814a4024231900f08c2403430f84191bfe1f7c052900908c6403c03584590b2a05f47e892a9102a1f94052900908b6402c230900d00ce136c09a8ea48fc3512c3f04419814a4024230900d083222d47df47df88323efc052900908c6403c230900d1a3e05f47e887df1bfe22d68088807820e12e4a5b4419814a402440384191e2a118c80784592ca5201e052900908c6403c230880720191066052900908c6403c230900d100e02948048461201a1164808841929ea37fa20cc0a5201234847e8811300d6116c8058461201a019c04984190fce22d2690c0a52012118c807817d1a3f02948048463201e11642ca48078c264042052c0a520161174806845f201e187c4034b838d421abc16c48439086206a403c0a52016405422e900d08be403c22c880720224facb4d4807814a402c22e8807201922d626d80cf1d4921de14292628c9702ac05486b88aa3042c14283208213042428940a590ee02922a7c1070c950296b68840908b20294b4f9010814b126c2048459201a11948079015295a541c0238dff202212b425e88b5014a18542c540a59e2a11948078459202a541c03580671a42347c2a785510e6a404c4848fd10fbe17f4a5a8ea5014a04a47df961b2dd9029602b84e90d7208640528034916b11948078d211a3e05e41ac4885865e00d243bd6d1100f12cc80847e3841e532a3efc1a3035a3efc78a90112d5e403c231845f08ca4024805900d081259b20b7c16f26891efe3c393e08c930cbc19893088c374b8437d43058fca1ff4067800f028d0bf618286af05f9160e36895e089eb1c7c3cf44e3a54a1d3c267c6a70f3d131e14a831711660b72091c1230989110611a821a8837131c26586d32ba50d6e38b872706c90d3608182e1813a49d2111c7392b3905ee05f8137853602b2091c6db24ea133a08ec1111a71035621896d1081613b2058c0b10116021c06a853f09c6035408e8ff702323dcc09090590162022c0188123026e0b84b6a85712316126c8c7817b1c9603cc3f196ec8247117c0919188826f03541ad811d1fee04647b98223021e04dc8c4804f0a8646441a688672d7a50f4864434d823a3fdc08c8f73024241640d08b82826f464c018811d1fee02c404580d50a7e115c32d835b02323dcc111810f04f60a041439153225645ec1048345026e1fc4414825281ab0d6c08e8ff702323dcc01d80b10116088c08780d52312048c8c9827b05020a1c2209153225645ec8c6804d068a0d3409b87f70ff64c6c45a85830b0246442fc918b231e591c72584db01ce3b821a6c0b1232609ec8a9804d01aa4624220918d02460d6c08e8ff702323dcc01d812120b2022c111803110ee0d34b6a87cf1c96126c9a496ec8247464c018811d1fee049409193592316019c1ad81191ee6048482c80b10106088c087802904f60a041439153225645ec1a28441231a0b8409b87f70fbe2094a3696750552106cb7684631c96461c25a80c688830474aea8ff681ab04747fb80b1010e022c0188d791af6035422f845b231a461c8c994ad0b22156ca9040d58162186c02780d51dc20d6c08e8ff702323dcc01d812120b202c4043808b044607740a981c5232243240d0918f08824c6c40d81f70bee17ec2c6918c888343240588083005203dc07784412315035608e8ff70242416404a84f501d243240e3918505da192406a80192a3d13d608e8ff702424164027835b02323dcc01d822309e91926027835b023a3fdc08c8f730076048482c80b10106088c01487bf087a101c8c9918705020a1c895917b0c924c6c3e887f7104e5a1494a81a71c9519260588083005203b407386488f7f04747fb812120b20254027835b02323dcc01d80b10106088c0878029110a220c3df87c3080e03b407391870c93462c3258e4a86b704747fb81191ee602c4043808b02ca46340a98590823b02c4043808b023a14fc1ad815f09c50d6e08e80b1011614fc043835b09c716448c641298252534a1adc11d0096088c08785470a8a46248c8858309ae462c232835b20b2046c7b9803b2e0d0d7e048835e86b704742a291910a8e46242738ee10b06043ca4394830fd104761ad811d231a057c0878149100a215c08e918d02be02c4043822306e60ce48c9828122560d140a18f7285c302c404580310a665b544039186823b0b84864811d0c424ff40584441ac82392a1afc0e7017104768c5811d02ba) (q (ReplayFast.packedGroup 6 0x179c0c756f5ae3a5bd2be1c58b17a62fc405a85731ccd5e262f385230f0a159c0e8978925cd5f060d08f8caf7b3664bde57bf808a010c1b457bdaf16399abddc6f32b2117a62f49416ab231d94ac857b988aa1d9c37695bea4531b9491457b78e4e1ec2bdac6d529f95eceaef93292e855ec607182fcaf5f1e3cbba891caf5b0664b2a57ab8b721e7aa0cc90325f25062bd4c5cf27955e9e37492d8af4b247491095deaf471b8435f93beaa87550c48e57a181c607aa05dc09101ce02eabcfc4710b295e7638e856c898317b41f3819909814c363b285f326195e6e24484c8af3311bc21c44438222056422157978bea505ab9ac64b2e6938360d98e0caf2b5b6cadf579391d25d8aa16c6d9077650b21f0c6f307c1234646d88d0af231b4432c578f8bea1d8abc6c5770e7a5d0cbc6935f0e1624543b643e18be60f82b8ec047008a1962b7ad6f52e395e3639e841f27025d0ab9cc309043a4bc29f5d4db08ea4faab93c5172e4d50ce3169432a9fb08fca7e973928515e2e05080c8af134bdcbc3c6b10e695c6eb8d838aaf0b16d4b9752f7865e4bdab7cc5df2df15e0e4428734af0313e4313418b8226062abbfc1a71c5d5df60cc839caef71bd427956f98a0e5be2bbcc3e52d315dde3b6852f29e95dd692a93110a320624ba25773834214e2bb8c523247a1854ac2576f80aa015c33d576d8d6e0b6abb5c6df0df15da6491878eaecf12042515765a7de2f0abb1c6df0eb2197abb0d35f2e855d7e3b29586a69b1a5425141f7a69a07da29dc03b007e14eabaec7590edd1d863168760a54f4a9c0a0575789265d5abadc49325795d663a3935f126d5d5e2ec85aeaeab04b429c575381b20432ba8c7590cb95d3eab084a4ae9b22ac477574b8a461cd2ba4c033085a5a52489c73d12255d1e97c92352e8b168434e8388adc71cf4b71540d8a2e5032992c6f526495d0e20f94f4ae8302c40d081ad20b2392cb9fc09d033d5cf60c49702ae7743a40d68f88ae731054096853aae6f1bd427649138eb6244a47ec8fd0df55cd6094819eae6702240438688ae631764b33572f8bb256acb339256ae5b3dccb7b8dec91ab235437b4837836e204441b572b834241b2b94d06d2c3a3e0ab61c23f2e3e00b4aaa4827852a5b2cb6192b105b11d863b089028f8b209c3e25659865e5962b93c5730a715c962388430acb30a5cb2c570b89125c2ab91c04500820b5ab8ed4fd2e3a194ab90c40d2e395c7e9f7940b2e3b11cc21854298ea250a2b7dc41f2df55c6e38888ecae33537c0f442b7816a1b3c15b571786c20d9413e875104853dd67ba905b034e3932b8acf8f1cd206b48785713836643c2b88c177297d5c3e0d49034ae1b0a6419683c3073d5c2e28384f2ae130a7c1ce55a7ab4e4bd41cf46518ea21942260c3a10d5e1adc3d887250b6512be25784c10d715c0e28c9702aa8f1af4aa35707835e06c46fc570389021682b80c0a101895bfe3f29188adfb555404e82deadf71af4a7a88d50df15be624492bcadef041406555638d421ab4262523f8e8e1af428c841f090218ecab185a0899f133c1cf46518da6194491f8652adeb08dc01a56edadda4322b79d6952d3e10c2205c40b08615a1e1f29686ade340cc0d58e22addb392c0d19058add711946d356e38eb615cc3b856dda1a63de40d09060adb7015c2298034adb31ab42d952c7a58e1682b6bc10705c15b5646a943aada7227c47956cb85ba5adc17e56c58a321682b61c2dd2d6e50c2b5ec05300a207aab5cd6d10ca25ad623692baad471a1c32952bbab7a1a1c3284357ab920d5c95d569fad2a022c23982410ca5047e018811e92031df428c8900ad3b06642ec95a8ad33177cb4bc0e303d148fe11b923ead2b1964ade8240ad271d5c3af8c7aa57b1bd495e5655853e0f941d053b7a6d2147c2e793b7125d454e04e80c88b7716ec8a9549d865a595408d9247293a0d92b2ac32d2a96090c043827f2ca9554e38b9552a7ab0a5c9ea568b8dde555c17f5687853e4a92b42c0db09dd5a0e3ab8be8ace31b143a0863cacdb12342d752f78e660cc497b85b28b5b16b42d7852b093200d2b33c529092e16aab2cc2330435499e2889266ac83553caef830d061e24ccb20883b009a01241785641abbe24cc9af94f512622324aa787572c521db40b5966f10aa4a12b15c29905b158a6a4a95deac4f1dfcb13561b850e1a22aa7c6e10d7a553caef5615851a4dfaab9c5232ae557863bd86e905260f54476885f117a0e3438985a0aadb55b437c55d580560a5caaa5581816a0ec471c409f8192027cac055d3a8de577a9dfd3bf25b150e6a9b932f2871556619283a52ab121fe138887ea81f11e4a074fbf80963efa925c5f124954e1e3c39386833b1e1c0ce52298ef648a2adac71f286d402e22f900aaa4f013cb384ca38dae328a9f2c5cd27c94e2602b9388911b1204446543d8ea250f2623c081297d088e3ab8222987f30fc62355258d46599a0a7c07b029d53fe14394fe83f300ec0fc416f80a605baa90c0ed290d547e0789682aa3303b4067435784f60d5aa6ec15f29b925de1348976aa070584a8154b581ce52d2a84c15f2a31541e13895268ab705cc2ad44e3878a138a0bdc48f02f5541613f9698a9930a04a6454fb84f65b72a7cc4932d1551b6134946ca9eb1af4ada54ef8d4659626c5c1a31b15) (ReplayFast.packedGroup 6 0x2974347877f0eae1dac5b083cb025e302436881bb07aa2c742c185bd0e9e06243708327117a230445f88e9266624d4b8d980108fa171cac880e318164aac92c43278a3216842ce847d0b8e564495e850509664aea0ddc77f0eae1dac5b081890a321cf4aef8931125e229c97c92352e8e600c1d5832329fa2b0a097c68f17821dfc00d8bfd0eae29743b58b610796062437086bd2c4a4eac91f83d530024da45e98b1d0b8e2fc4ac880e30912302c95e925909f210ec37b96d311f1006e3ab8bc10efe1a3c37084a718121d34368801b07460f341e58a5d15862d841488325026252ac58e81bb17a60ca4c0085c7025e302cac8858b10262fc20ddc757091a16e4bfb98050b5d061e93095de80371a3c2538c090da21d3431786e10eae2f043c097ab17a629743e283d5163a5b1456183ab00362d8419283293002171c0978c0b0dde56449cf412f82620c9405a83ab052226a44d6877f0e7a18b4097880f109624543ec81b906920c9c3b683710a3a146c0c3836f0f7a15e40dd84fd0f85006e34784a7181229745e0874d2f561b443e283d5163a5b1456183ab17a618bc37087570f02006c19498010b8e114cbe1915328ae5a5a229ca5d17a62b0c05a83ab0c5e26bc4d589a9135a1dfc39e84532d72302c316812f122a1f643b685310ade5cb40b6856488a71bbc241980d06570cbc97b845324ad0ca61d58291126624bc41a923524660adc1c5821d0612060c24980e30bd6194c91d925925360bf200dca5d15860eac14883d5163a2f4c36086e1135226b43bf873d0e220c8c1c183290656006cc0085c708fe302c3778483273f5e2cbe144838a46508a23fc0b5075604bc407891503725104bae412f8d82605200dc933125e20d4476880d025e11fc241801a8f8b2f4c3608a5d18121b844d489ad2bbe24cc4978835246a1ea456196c5163a10ac9cf8b608857577c49888c90eae1cf4b8f93ef047e10acb1489130eda0db45f8856f2aa6178cab247a985220eacaac87a924660adc1c2847f0906082c137822b06561f12253cbc10d1e1cf435e8a5d094e0e8c1e683cb15865fc45b0482782622372253ca5d0dc22f0434793ab2bbe60041ea85c7163a5eec5e996fb094e0c2456186d9104d5eee24685b92f561c742d544a78d7a5d0c05a841f11be5d6c44a84f9094d4eae35e87570e7a5f7cbf3832316c21d3c9d557af86f604f2bc9d15324755b1618b8826ab2317c4071981081b3020c06c93a48d1f1cf4bd78bc10d1e303c35f92c127bb248c46489130dd717bc5f8468f8dd61dfc39e8c0f17fa304428c83d527ba2c742e385cf0f4a56445f880e3124a248c48e981111b64c44605943307065b14347975f88fa4afc95e46eb8e7a1bac3dd8c0f17e21d6cbaf9591af9a2972375cc0f0e7a605cbdd95910dba1bac58e8c0b0d7e4b04a4f892505ce5e4ac0bc73d18220f5435f86e1163a179c9608925302b236c37b84f92eb5604e22a980cb0231bd4a1f845524b2029427784890606603e23b94f6b01b1d9c2f385230ada158c339980b82a24d621c6c86307195ebe5e097af0e7a1eecc058c0f14ba2fc4be685730eb655e2c05c5232f7656442f286ad0b66060c6078a5d163a1afc9ae58098e7a5774961580785fa09ec9d25549852a5522bafc925124623a4464975f18161d8c2f29805af962fc2bafc73d0dbe244c32e876d17e210ec2b785e52ebd600e0c49607ac0e0e32bd7c73d17fa303c52e97af178155beab794f4836f58740a08335073504be05a82b7037206dc07a812f03f54c2e13d8262a5eb06642f392f5261560063ab9314afff22ac29c525191e249449b457ef87365704b0e97eeaffb1b849b457fb8c96067aa0cc77d0f4e24c4a0c892eaff311542b2571b87560a44361971aafef16e491e537fa46e577a419c6bd061650ec419937eacff0274b3f57f591921cf43b645af90ba24c41c587a70306171c2d7572d9f1a37b4b9685790af6515c18895cf1e7d5fce1ea95deafe304c419288dd844a50ec46e834aaf571b5cbd54847864a0a44112838b108e0d2abf7c247112f08941d88f54902715cc9a082218f3a36f20ddc0b502621b3c39e85790af606ec44b87150a5e129a0ddc0b5102620e40dd9233056e0884ae757ed8eb64d02bf5c3250eae52ae1ea86e9052652aa9a0c73d0a2e15cc3eb9340afd30c2c37c57e78d7a1d5c39e893312625f7c9af88c90c7a0cf43b756258eae1cf4aef96292a9e589449989312fbe09cc07c935f11920c94a7a97430eda118c0b597e586e62154bf1c8890a05509628c873d0ae650949b457e1920622ec2cd57df8c561d5c3bd873d126624c49af88c92eef5ddc48157dd81c61bd495e97db8d6e0c0aab3c7570ef618acab356d586161b8cb6a86f8a4c324bc91a95588ed71464098873d064a06241d3876b0b421a7434c926107155a5e2f596968037006c40d57d98d5e0b72bebc9232fab229c29c57d3885a104a1b8c73d0af60dc43b857d187a21012be7c69707111b963728660af5f0ebcbd753e9a5f21f1c9f496c4abbb5f2c49148ef85260e2a424c2732bb91dae192873d1176230445f88a710924ccc29c834907161dac34d88eeaf9b0ebc3c757cb9192244ab51d75d0b1e1be2a26c3ad28995a7e120969f2d455f2611a82daaf8f1adc24b84991b8200d2927c493249d5f163ce8e84831f))))) (q (q (q (ReplayFast.packedGroup 6 0x9342bd892512460b9447488db11da229c464865d0dee121429d8425181d55fe1ed957eb08f1afcc1d9307308b0b9ca4f5843889e15b2c20c3bd07354ea69d493b4b07f1d4460989b12cf94ec63ac93b1120960f63ac86bf2b2d60ee35f97632b1b563496058398f4e60deab58930acfb1d3c3a88c168f5f173c3d788f0a92b1d5ca4a980093631afc39b92c12b1a1d6436f865d2ec61afc39b92c1293e2494491935f11b6232437b876f0eda03e422e857b04d601343a883392cfa59c44d88848b06b6004c19c4fb24a560c637884ecad8f11dcb63582f89265892446c6cf016a2232c16c5cd30571d7c98a58298e721db2c13c0e3257a49642858456b04b176494c522d8ebe48b2c11c41308de54b225bc801096e608614e9324b03f172c9e552418eae172c920581d82fa0234235847509dd49b622484ee8ad71774071923b0926200437a975b24b207ac14e856b08d214340a8926d2931606e1f19416a67f00ac017819e9003038c2f8849324ae113c92c426984d24cfa00ac80110560052165c2cb0831606639a81290b4e067ac0bc2c52b9160560ba813aafff155c277574f926e107cba7484daffe2132c09c5c90ae6243c48b92f9114a1f2ca15880f0342180ac08c0c922a60a941cf580d810204fac02c5f923594c8e14f9322b0071b7c32e534da69a1bdabf8d67126ae4f6abf7c48111d95f363a197ccae2706b4b8957498da65d220a7c073029d0c9e1e4832689071e1424146418e8e1902372c75d0dc924de3a38936aeb717acbad543b8d9250eaa82c2132a095f9e93f808d00a213ba19fc73f067d59f601e967caeef0de4bbb57c381061a22bc0c3a707562ada9b8d37122411a6e45d88c112064ccc34d838aaeef0a041b0469787921a5abb8c21504c95d1e18482b6ae5b0f8c3b157278b8a53e2b8ec5c9031250aab8bc5b92e0b1b5ca7156f58a32145c64e55b5ab6a4f6ab62c6d12e395a8e3db801aad2f08e416c56738dda604ab12c0e324b1538e1e594e290e71b7c439561f8dbe1bdaadad3a9244555ae4649222a9630f8c2f74873aad6488a3fdc8730ff604caa45c62b29165082930c111296131fe3b3926098ef31fc2ba8c76ab23036c086532d8e1e4cb2ac1c5c5249d55ee27d86c10df555be37086f695c31b04570432b8bce0caaab3c5f70f754c963c29324aacb057cb0f49018e7a2402aa4c1af1e3953f631586c728595106b39837ca87b124c2eb85b2a85b1dfc374829311d950962f89584a84708ccaea4c0b8efe0a4436188ec8d2f50f411f8697053656ec1ff8c0aa8431cec3b653f58306528a9eec5eb2f754eaeabd95de8dd71e04375539f8e761b1c31e538781c60f7c18b86f528614dd62ba8600935b080c4d65341887623e2972c0e306014aae38785a0a4c311542b6523f9cb243640d190649a1b020cb8242c98ece11342b142bb85760b2435c4c0f8df21bdc8c4876c981722149ce4bf18bb650822c7c6bf2582248c464876f0b1e527a4d7c76d0dee15bcbc041bb8da64bcc0dd8034935b0f7cb4c49ab887615324d4c2992b051ea646191888f2706c4742442b8bb25dc2195c5230f0a1d9c241832b0ac50ca636f96a2837710b4262401b80360fa452e89ab0f6a30443c98c090da20ca45fe801b07a606ec1ed8bc0865326ac21583288f2726ac00d83d32756577a215c9ab135226b400d83d30dc2577c499892f275620d491a8c090e9a5eac52e8bd30d821e4c5e087a9158610ac5b083a711fe0f7c58e49ab80360f8c3dd48d98ea25bd2425c8c90e7a18acbbb48138b620764bdd479387b6006a375c6f528591a6615881b11459120e31884828d2f08fc9f784bf05ad1a461d582b68a3724bc23fc7c727b50e1634893bf0d2e1e4c1c244538e7a107cab74349adb619ea00dc01b0dd6303c3da8c110eae0f04ae089af13561cf41a48bfd0a322974370845316c204c4a128bf108fe1b64a1b88612b6a0c8c3938733066a06543cf9419006a16f42e3848b2496113c9ba856d094f05442ca447f836e2d8452e95c1135e26ac561881307621b0c36b8f8f0f2a11fc19183352ace302428d974925c911fe0db8b6110262b0c52e95c1135e26ac1cd9387032a06443b3847f2fde3022229c7b518221b843ab83c12b821d3ca0393d9065a2c74561839b06161b0c34c434980361bac60787b518221d5c3bd83c1094e297422985b91096162c5f8857306922d840a0813110263434a1b832326810d261e083489097006c4d589af25e9204e5e98a5d1586027c1d880b51bd91bae409884b16c2297409894051246229c40786ea9097204c00d873d27b22b0c9ee941290271e243dd480f8e7a5c9a3e2c13107623e3a28dc6d32b820e741cd86af054a1c7c39383350a351dae185949e8d335274329823d0d324fd41b6956c8d33046ca6988d9027a1014347c0810641194e19683690236552a28dd71d2e92146a2d7d2f90a32168434c89008a6306642de451d87fe5c5a28dc47f2ede00d227ec44f0825129e19a819b073511fe369971d2d3e5d2403a803488a7006c0cc924e86e3014c02881e286df16542b44349865a55fa00dc68f00360ca63da8c10864f0c5caa4412f8db25b1200dcbc10efe1a3c3ab801b17fa1b8452e81890ed62d841e5812f18121b442c185bd03760f5458e925117e20c9c561829528790c9e5e0801b17fa) (ReplayFast.packedGroup 6 0x163a2ebc4b73011163e464852f8d8a1d5c370851b29ea1be437b94212ce21dbc20e826f01f215ecbf2451dadf22f3a28dd74326ae4ed225bc6e90b3214d43a7851b096e0f4c5e487570bad12de28e851b093a045c2cc85350e9e006c2e584b71899147628d82030dd216643ab874f0e6e14741858ab90792163c5e4451d8dd2527c5e4451b8dd2127408b85990eae1d3c39b83bd07b6146c2e785cd0036080c2c78c048a3714741de83db0e3e57041cd8191032a4f44357851b0406045c2e396bd0a5e0b8c24e85990e9e1c5c60289a52f2a26c4600451d8e2e166408b83bd07b61c7cae093d927a20e6c0c881950d5e146c0c182030b8e5af4297893705c61d5c39b871d0a3a539c202825d06da1d442b381cf13c2243c3b749e1822e12742e3874f0e6e4be49f497032e162f6a3a8c36d022e060c24e85c70b321d5c29a87510e9e1cdc38b856f29c21dc433a8915121e4fa460e8acb0d924e2a49bc71d0e2e05b409e85890acd14be24e85990e9e1cdc5f7852f17f210945fa452f85c61c5cadf89a327f1146e24e81170b3214d43a7801b0b96301425bc7572b69127608b849d0b962f8408b849d0b9a17dc38f851b0a5e4e643a7871d0e36271c59489c5096e30ca297c71f0e9e146c29793991871146e08b849d0b9a17dc28d8bdf0e9e1c7438d8b17133e267425bd72729465d6c25b94f88a37166429a874f17d61d5c374851b07aa4b6224ec599126e14d419c873713c212741ea967c893b127408b85c70e3e2f845f1899f133a2eec2e783db077a2f7cc2093d12b8206440ca8035089e50b40e780a493c324dc58b449d893a24dc58b852f8b321d5c29a871f0dd2146c96c83d50a5d24de3a78beb17c624dc29a89e117c24e1cb7c8abd179a1b842408c0a93c3501c5dd4937926e2f8ca038bbb0b3214d436287570e6e1c74a1e818314ae4f6c1d7891d277e4954be74937822e1e9429a86c527b6249446d92bf2eb52276a3a9305087624c42b188c9278114ee1ea954e8a5f4e645dd41178b32600429a851b022d11fe23f890e822f045c24ec74f17d5045e2cc8535090e127408b85990a6a1d443a7871d0e2e6094c00946f0bbe24cc2b7857326be326ca7a8bf10ace14cc33f816d1f75127639b874f0a6a166408b849b090e17dc28c8757082e235c45188f3121a14ec489876d0af215ecc0086bd0dc21bdc37c89330c7a09bc07c88e90a0622743e98c0f143a2fc45004487841651ba20bd3112799045e3d0874f022e1eea105c5770035045e2cc85350e9e1cdc2fb849d30021af4370946f292a24cc497816b26be236c97c94f50c7a1bdc37c803f04e259cc4fb97df126e105c297820b13c231ac2cd859d2312121c08b87bc93ef1b8435e88db0dee1be407c935f29ea118c01f8c5b13ee32143ea8b3b89024eda24ed6730e3e4e642cc85350e9e600435e86e112664d7c46d94f50dee13e4c1f8c5b18721274a7e975b167560fe2cc980112664d7c29a96730e9e24dc5ed56738a6a59cc2cc581f968e2fc45a85809977e501c58d57a9889e13b2aa6c71d0e2e5532bacc3ab159559f63708b1705265902b39c51b3001581e36d84c4a8df1d5cc00946f28414bb60c485cb25d924462f88910aa5f4b2c3d6543586120c0aa16c71d0e2e17742b649b58bbe13ba2ebc51b25b116665f485991806175c2e3871d286a4a6460685d7136a17345fb871d0bae171ca1a848d0b6626d429a942d27b6249494c86c52ce64e2c60d5435a85a14d45ec943527694e2e370871d0e2e23a446d88f90dee10ec27c856d261f073c277470d87aa2d122ebc9b50f421d3c3dd85d70b32300a2ebc9b50dc214d43a7871d261e24cc497935f0f8e175c94c93db0e194c3e3d3875f261e10ac5fb530fa64e306a2ccc9b50b321d3c98753078ebe5ea22cccbe90a6a50b436287370e9e26d42cc8bc7280e1b8459193db124a2474474922126d250d45fb8bd917e2306c3ae9307308a4e2aa16c74f18411c3649b8c728b3330845f486e10d8a18ac28c93db124a2474988922124aa1664a1a8bd92df22c8a2ccc3d5285a4b643d6870d0b32581a605c62b075a302c492936eaa1f1b843d65435aeb224925f2c11302c2543a4dac9b5184514d63a88c150a6a1d445f249b58e2e0f8cbcb4535acfa1d44c1f85350eae26d400d981f0d7e54bc48e9221305a2ffcb398bf2a7330ef4abf49b5b09250d448e9221273214d43ab983f0ea21ba496c83d307aa2f0c3a8871f0e2e0ef41cc95c1073626d44d986af301161263a89399163d602e24985b2a86b59f439b92c2a7330f7cc1f85352cfa1d4438e86bf0dc24e6448e9221040650d45ff936917e62fc4b4c8bd52e5b060c95b5435aeb61864a7c5399acfa1cdc9604535b09214d4b51533188da0a043444535a66214d4c2487510bda2ffa998d83f2e5a6122488d43f284a1e2ec058c7e8a6b6124c1f972d0a3215dcb3e83390e6e171c998878b1246247445393110a7214d40d0942a8f171d44b3e85c70aee4cc428c8737286a1e2c45d88a70a7206bc52f47fb8d7e54ba29ac51927321e2ca1589110b36233449184850c02229c29a853908c2044c0b087fb08454adeb8192b7276961263a88c18b0130a94adf819127f124ae374829307aa0ebc49597cc981f013c02686e4884b1b9c3ac862d0a321de435f983b307a4b04a4f9809009a)) (q (ReplayFast.packedGroup 6 0x602602186350c66028c08d803498b320540fa4a7194e20ed41d38c5894e32a8c1d48a70acb75f7cb2d57e9afbe18bc31886350776091c33f965b9b4a0fb4b8152e58d521acc9724d899b1235340d7965b2bca340abf2c6b30e620fb41fc8398afbf1acc1f586a907fe5f3c17f96451aea361c6d297d585ce2c9aafec62f0c6657f2be7c6310c6a5732bdfd7872ca95eaeb56813c9aa7354c67d5787832206549754d019a02360abc1cc2516d60ea45e5577583b20e7aba9d753160a28cc1d78adaaea75d4c62c83b714e15d4e1d683ab15455d3e142922cae9718bc31a9686ae8f1f1c9b757439a8a35341a08d50ae7709dc97d57038d461acc16c97031b0d358e13882731ac55c0e38d873106c6364c6b58d9f06820ab455b56d9896a10ca6bec3b326c5340668085331af95b0604280830d055ace27d8afc8e831b7c3a0949e9967172465942c58c5e18d4162968784fa090ab30c1212cc145161a1834522894cee99d8c0c90670a34419567d95422ed40988c92a84f045cbdf9426a677006c64452ef88ea4cea372d32725de1b92b39d0af21a60abc71756418036303268fc6a11a3d582e00d89ec81ab11cc06a559f8eae172c39e820b082e567aa5dd4bb21f957561009752a927147ca4955b58d961ce4ac5936aab2b1a84b60460dab2a2734306805700a256d2ae9c739307956d630f84eeab4b148cad255a18de2122427b55958bee01cc03b85948c1b17c4306951380ee01cc2c954fd88d611d427654e1a57a4cbcb1245adacce495c2d654cd808a5aca7decfbd206a071c8335399865a4e62a54c6d5046a5752a2dc05300ae15b2a16c16d2d5e15929f5c31705b51cde9f585648983066426087270e661cdaa14c4d909a21ae29fcc5f103cd4fa602b94cca79b343420253c1865a61029dfc3c12f561c7c1cc4d398db21e7a44ed1cd1ce206cc7cc449d8a46124c24e443f80de1f4c44587e91a7210fa119c23311394ede1d6829107aa37863748de0a71b0a44ba3538b835a39829abc4892ef514a62948451304523f636086e3061623f415b534182625f52997c46908ad4afe08b87850d621264bc152b58f0a5e1c2d95299892a037c27b522d8c6218bc34251a3a6be50ea6f0d2b51bc21c1ca544de1a5b21c0495a4cc1906a24943c84c9b822e1f8c12e827906c531aea89839b073a1c7c39383350d4e1abc15296952b7e102401a4c6586660a8c1d04c5b87f24b4a61cc24306c530be24b84129817147c2e7922c96a31d2c098834a96670f6c2024b2b82825874a2d4b2985320f6c1cc43c387865c3419694292e224e72545c3db27b1287604e803494031e14ba548638e261c2c1ea88631241208e411878c93ef082c6608571195527860f380a303d526c6284960a926f045c19697bf2b4124b608b83631bc20da244ec237109f4a5c33d93310ce9208e997838a8feb46343ce91a28f830ebcbba478b8fea1f0402e81328ea316fc90a474f87d217ba113c26f062a210441187d30016089a134c04d04d118ee20e863a8e6f5b643d84117822e1cdc38b981a8e6f17d408b46c7843a5fc22ccc6e32fd110963ad892c822f045c2128bec8b1f03e46d3456b8d4213b229ac7592b6914be10882a688ff1d64aca44258ad611fc29a85990a5e146c08b87370e3a2f74c128c0717e25be460f8425164d15ae23f852f022e166439b871d041660f44888c1e88ff11fc08b8bfa8a5f045c3a78c2488ff045c3a78c250a6a166423f8912896f0ffc1b0449d8dda115463f81cf09ed114eb9d8e6288571d5c3634117896e045c2e385990eae14d43a7871d0e2e528c3a884530856127460e856b0d7a4e2c2b389150ade508224ec599093a14d419c87370a5d15ae25b871d294606f40e88053022e171c2158599093a1d5c29a874f1376307435e858f27160f5448a8b25284215ac1054453896e127408b85c70b321d5c29a874f06721cdc38e878b0ae6173400d92990a5e114c5ed478b8a5e2fe23a8c49d0b3214d419c87370ea214be29793da8ea312dc38f93990e9e2f22215d43f2b0a10ac3c5458f822e171c2cc87570e6e1c7438b889c896f12742cc853506721cdc25b858f0ea2213c9b7852f924a248c9af88db119224dc2fb852e926f1d5cada801a909f0ebc52d47518a6a163c2cc849d27b6249449188c911b64d7c39b81170b960ce429746c7aba650822ebd50b109e4a122c7c1170e9e163c2e78bf90b32127408b858f0b96006c25b85350e9e0ce439b85d717b65be459286e905260f54b2045d7822e1d3c24e85190b8e14d42eb87511839163e3a78c04896f1d3c25b858f0d8e3134a038b4c8d8f163c25b849d022e16643a785cb0b9e006c49b86c71362501cc0f8b32936326c424e86c7096e163c49b8519022e171c29a874f0bae501c5a849b1896e163c49b81170b9e1d3ca038b468d8f12dc2c789370b32127408b85cb0036173c29a874f13622d1cb4396f9078631945798a8b0d8e02d4ba749b1893a14643a88599093a045c2e5801b0e9e26c4b7c8b249363501c59947518a6a166424e81170b8e1cdc38e87170ea124de2cc849d022e172c00d85cf0a32171c29a874f0e6e1c7438b8b2b18865be461785d7178a1d46ba1938d11ae15bc44f93410ac5175e39b871d2b0a15bc9c6458f893a045c2cc853506721cdc2eb85cb27b62494491935f11b6) (q (ReplayFast.packedGroup 6 0x144020809b25d6043c36380b71a0e18d4317946b00b6018c033806503fa00fc39186a90c52137c26d8dcb1b6634c46ba8d431ad6332c203982303b6082468a87b11b4a068432f87a30f4a0fc409987f10fee220c40487bd104a10f404c809724e659d42a485cf11da18e40c683830fb10fc668a86350c5e51ac6b583472bf60fc46cf4d0788ee5d3a679c09b00a20104975810f029a336e0a2806300ce07f426f84db1a2636bc0a4840726a51b1e07a80f70d8e61446c0809b029a36123edc5f10b25153e35886a930ad10de22e931a83fb36a4a568da90c5e18ccb7481fc86a718bc31a963528d6341a0feccdb086e01a40328267251236a4c2695fd0a9e18bc31a96391a2a1f6cb0b824306720d4c1548d9f035e33cc0fe8ce899e74a2421b87db0c5e18d4a3597cf2c69336e21b92892c1e1f6ebe78d06886f370c6d4984d2bfa153c967854f19e64a246d4984d2bfa58dc3ed96d902d218bc3198cdb00761f3c03793490fe6222c21b8da9309a57f43ed854f0bfe36ac24d84bf19c206b405c800f0026540c2b8843c99b7153c67985ff251236a4c2695fd2c6e1f6cb6c816906da18bc31996312c5a05dc21b985b19b6338424d87cf26925b32679cda90c5e18cc6e2984d1b5257f4b1b92890fb65b642a7816906da36a4afe80470c5e18ccb00843700ee022425f963f19b61f3c03793491142140c6d58ce12d9a616c69d81ad01720d7c9348cf30a8e598469256cd83465b3266dc03b007a00e466d8cceadb35f3c6b848678342219a967c0e52cbe58fc04d96e0a51336a4c26862f0c664b3c944962d19d1219e0898866a59f099c31886351b2609b41308d74a5134b3c2a796d91b526134afe96373092153c07780391b5218bca6592891b6561262a78da9035a068c68a98491a85616e68494bf1a754b3e2a78da9309a57f4b1c47dba59e36a205ec7db0179616613782731ad6583c6c940118022093a66dccd72c1e336ac2bc05709e1608e0299822b09b61346e4484390860c52c28c0f501de3362693c16902b6349a6b8c04f009a35c2b6cc1691b1f059c6c7565f81ee597ab32c6a90d6207842764c399b8659946d9454fb09a3724b6c854f309a36a41fd840108061c6c02386b30e6218bc35186350c666144b1696012c420b740458c38b0a31cc438d836530a633fcc288d14b0a71acc31786a30c6a091c67282dcb0a3367c6c386b30d460b646b594df055a33a40d98a208a9f61342a78cf6b09f0454ab2584db0a236a2b6ccda90c6618bcb748d5e9b8b126c21b42cb9a8a02dc6a4810f19f61cbc35987310e36345c09582cb2a1635441b483990fe2207c1a3897702660eac5ac4ce58c6a18cc028809b006a1cbc39881c5037e04aa44cc45f1131153e2a78da919ca3712682cd050352069c66e4d05999e06ac68252cf8c5e532a6e2c0cd0d621aa46e284f108de58026e2c6b30d6202b402387230c6218d402b8919295a492a672c0cd1b521aa4358863119ca371448c85f109e537163588da919ca1aa49674ce58c5e18cc23796d88a9f03346d486a90d62613cc26985319ca02742a784f29b5b0fbc3d84d139b8a36bc2a58d2899cb03346d486a90d6218c46d681bd09ee246429f8d1319ca34a46d8c8fb0122039c40187eb019d36b60668da90d521ac4afe84f29a4736c46d685430a8a348a6d6cdad0a96349ac29d84d019a36a435486b130a613ca50ec05302422872c29d5fd1ab161366d498532bfa6132c2ac6a90d6213c2c29c0cd1b521aa4358863109e217c448c58518c5e18ccb74584f9b52612608d9848b09b070c6ac584b8d5213cac24d601011204f2c22c7230e5e014c02b8568a82b0144a0a584182f260fe23a8592b0470464975581fa4ea1322b2bd65724e9606e1c08a52b01312e48c357e9820649d40149510afcb1c6c1fd879eafbf0144c04532f8c6218cc99757d588ea594aba3c4b90b795c0e08c804300a64bac35486b1013613ca97dc6a90d6618c431a81c1037e0c0c1324a1d8c6a18cc0208a1c816f09dc17992fa8127024c07880b6ace30acc510565b88ea1652b23c0d3002a1fa2162c7310e360b141b293faa6df1164ba78d0ea6c70b3ca6f40c38136030a6d4d6451b514b8618397bf060535f66c98d6b0682367a363c0e901ea33ba362c6f925c21e3a32fd7df0e621c6c32f86c507762b34ba583f92fca0d8c3638bcb074a2daa362c65f2fca0fe43188c1f1afa2c9c373862f1832309436283092fbe1cc438d86f911ee23d444087c72ce24dbc10e83632f0535f632f97df0e621c6c18b8acd2e960fe4bf283632f061b1e3178c192fbe1cc438d836326c5197eb238c250c62307c363865f0eb2308a363d6451b0e1b1c1e986a90d660bfcbea8d748cbf18c460f86df0c5e306412592710cbe35f447283a32e8d591eb2286c707a65f7c35486b30c620eec5668d8706162c9c17f92711ad6606cb8146c78c5e18c433f86c69afb18bc60c97df0d661cc4351871b1af94d8e9b18b6a8d8f18bc60c9647184a36941f486c72cb5591ebef87310c5e1a8c31886350e360eec3dc8acd0cfe30446d283e907da0fbcb2d879f2fd2367c6c38d5f04860d94158808b2ca633a4b2396389afb0b641b18acd1afa2daac0dc62f18320eec1e58acd044a2daabdfc6310c6a09dc130533daf7e015435486b307ca4cf4bdfc7312f7d) (ReplayFast.packedGroup 6 0x1b646e0405980aa014435b86ad060d002e02690211fe60e0c00586d300b9002e0248ead2042002c817813b00be016c704805907060124756804d1fe609ec3228647203a3f9c24f8963055e3fec07f8320827701347f9805d2041017e810804d1fe6017c1c1405b870601347f9902100b6017e36a805da62e40ba02dc04929be3ab202cc0491d5a01347f982f307061a9c1f8927105f2016416b80fb0136241a02cc3f705f20aa40268ff307e249c47f380491d5a0bcc7fd82e300b2016c02e806100be0fcc7ef405f8bee0be41c182d51c121b6c154804d1fe60fc49388fe700923ab41798ffb05c60164003805b00ba018402f8227107e0ce40d181ad1f8e3c7c09d96af0112020481485130bfe40921fbc2f905520124756804d1fe60bcc7fd82e300b6017402f83f71fbe0ff642181fa87ef0be4154804d1fe60fc49388fe700923ab41798ffb05c6016402d805d00c20fce1e483f3044e40141a296211e3d0be60268ff307e249c47f380491d5a0bcc7fd82f9055e537c70442f987e20124756804d1fe60be41c186a1204225ac1fb89710f621d9494d902e87ef013402786e487e3408402683f11fe5002e26d902480130164006800b0012001c02d834703661e2cab84383a04201347f9838307e319b48174383a04201347f983831a5e01247568d2d2ee25a221c1c0491d5a01347f990211a5e34b417b96888597064419a965484130ba418a41f9a56650c412e418da8c2045c1ac411f810e022c0a1813d022e047a099c15b252502ceb208a7a812f0af49eb4067868a3e4a031c06500c6345c0338d2501f2100c68e4067812e01940318d1700ce1c8c39787310e3602cc40384b928ae0eec2e085eb2569044635197e48167018c694409780ca018c68b806703fa105435886a30c4a34940768ceb2d6e1874262406380c6025c3128067012e04cc8c384b929be02cc0884133831a025c0998d071b9104ce031818d03f204cc04b806701ca044435186b305b20104398871b04120d94c294209ad6e05d4282887a83f30fec031418d8776025c033872f100e12e4a5185c08267100403141119b0a03ac67a4097812e02ce2018062812f025c03180670082339405940c3a71213b204bc06300ce0394398871b012e030c01492752c4255dc0338063012e030c08d80e5005249d41dd86a30d6207f420a80c5098a18bc31a946b01661874391872f0e621c6c2df81cd2569030e0ba87310c5e18d438d8099027e02cca3583f706c5025e0318067012e02641fe80b3ac9e33bc0768d80812f583c031806701ca1acc01483f307fa241a031c06700ca1cbc35987310c5e18d405980631a6604540888d5501da03e46768d4b0132537ca3580c302560aa41cf80972bf23544ba18b59075e28fa088c06500ce0444032813300cd018e032806700c606346aa406380ce0194031862f0c6a0822059c06700ca018c3178635016607e46aa820981da03e46768d4b01325f7ca3581d5059507e603380b300ca06364038d588167019c03280b3031a04ce04c8ced01d604ca0c6c0b300ca019c088c029029a3562059c0651a660454033872f0e6218bc31a8d5501da03e46768d4b0132537ca3580c302560aa41dd80b3012f01946a280b71a920ce4a368097103d02ceafc974316d1026602086350c665052033c06701e20264088960d265e07e46bf8d1d01e2360c2a381fd080e039c67780b32fbe063469a40b381e207f420a8d0114f202ccb4841f98222341c032965082230444033409980ce0264088c0f300ca355407884031b0102660fc806701e2039c67784db022205f423a80990e461cbc26f856d0b1907e6201811180ce03c40328d4b00ca044204cc06700ca02640fc86210c2635620fcc0f300ca188c6aa40998e461cbc04c85db0acd0266033809901e2019431281339a9604466838d5e8133026403380f300ca1aa43588d551b6e182c276409980ce03cc032932f04063552033c06719be019466a8099199a03ac0fc409980ca335426d820880cf334404c8ccf022204cc2a581fd080e019a099c06519aa339c09981cd199904ce673809919a204cc0328cd501d63364667806303860fdc6698cdd1a0a498419c834727f6335a099c0ed19c2339c0328cd50c2214fc2a38ce302fa60fa04cccd100ca3354099853f0a96151c6738ce30c1e026466680ed3082338204cc06519aa0264104cce101f207e62018cd8826704cc67080f919b201942018cd4826707e466680eb026633620fcc1fd080e3344bef8cd3031b0454033406581de1b1c032963f0267341c674409989b6337c2a584df19cd019636380f700c618bc3188635008251ac032965f018635a4028809b016e36549758d73021e36ec09982091a760634c1180991a121fe41a3885703f25a040ee8d8d29fe36e2104c6350c5e51ac6b495e51a1225dc1548418831b03dc03286c71b76597c028804101364bac0618d9501ca1cbc35987311a760e7c09581a5031a606c6d0418d850a0104391872f0c6218ccb3281e12dce49fc0bc8566826703dc03286350d8e18bca358d692cbe0144020809b25d6043c0618063103e20943fb80992a16349204ccd9500822874c118cf91a120d1c099409780c6542a033c06300ce5312032c0e90d8e01946838cf680cb01944038051143a010404d92eb021e336c694406599e6)))) (q (q (ReplayFast.packedGroup 6 0x1f639c949e80cf37540d68e92808f3b3c17490c4808b1adc26440378616585200ec01d137e26e4022804700fa01fc01b83e30f6e5e5cbc787170d0e195c03389b3136e14d44ce4037806e26ea03cc3452145019eb058a1280bb06b40d08e10806f1ed401b4043826215dc7d8404180ce46d41a38f84806f00744df40218f3a438200ec625003a00841e78991079a1b646e0829913a600dc1d38952806f0f84312801d00420f3436c8dc10532274c1ea805d14321af4b918309079e264437488ff2a7a217a00ec02112da0f8418583cf00422644010896d0c4a008401b8079003a01f41908045044a01043fc912a8083189402280411c6a010c7a883a307820fec25b81ad214500de02e8a188043189401b83c100421b6415b4021806e189401083e10dd20f3c3ab807d00fe017434483c1030e01e400e832107e60104022873b0d7a44ccab68e5723260d0420341878c4a0c241c183e10616257201bc07d00fe189402e86890eae0f3c1f08021008601140c3830906160e0c01b896112b21cec1ea84872c520d041a18f62830f189402e8757079e0f840108187079a14ec1fb898f090e0e9c4a6453b80fa01fc312805d0d121d5c1f086e900861cec35e954f0df255b41ea88f7130a2204033863c830f0f84010801d00f201f41908187006e14ec4b0418780fa01fc312805d0d120f84010863b07ee263c1ea81868c770114aa7913307aa08944c243cf8c4a0f843748021008601141e583cf06c20db44dc875707e6257439d86bd061655b2312c021137518461a383451cb112de1f089452fd6254a243c32529550f662d4819e879f010c02283cf096e5c8a1c1c3cd2e45019e1a08066860f0ea402d4021803a25d41c1802107b20c1c00e861112f625944c48745090d184600e874312ba25d4243c6e10ed50f66020804505320efcadc402187b2121c1e9899d133600844ae925f10c25cb44d24021a76a249441a830713060ecc0104487933a266c4dc97a527690f8600e897487b300744ba8383932e1afc02d83af127d016e1ea805a856f0a646e0405b85263782010c01d12ea0a3403e802104ba010c020893f00b602d415b82e71bcd0c1e0218045022e0ef4923407ba62a017e96592c280b724fc0988982806f25bc02e8968803f1b8437c401d933a016c00e801f0d9a0f844dc87390eae00dc49c805f132e5134492892326be232431d807b0dc250843b7949f02d60c1a03dc7570ef60c94425405f80b6007c00e9407130648e48d1892480b726cc03e807b07060df402f891d24aa248c464892511b6007400f86cd05520f844dc87390eae1e2402d837f133a260caac83d30eda082c37086f904060c24be8405b87060074022804700b6195c32a871f0d4e1b4c4ce8487130a261c1ec83a103064adcbd6898a890f017c4938811003e00741d9899713360f641d08183288a24fa02dc05f124623241f0801d13721ce43ab876d00b615cc4ce405b80be248c464801d13721ce41f087570eda15bc48e9221124a236c02d801f0d9a00844cb89b713461bbc14f83d90dc21be4c00968b0612171ca7d8303253e15940e796548707017c49188c9124a236c00e801f0d9a0f844dc87390eae0ce43b7876d02d600dc4ce89390af21b8437c83078626212202fc01d003e1b34a0889b880b7007400f86cd13721ce49e1801d003e1b344dc87392582249447487bc803f267400f862512b9007e00f83a300be257200fc01d13721ce40208045003e258414a831705b61e3c36d86d5124a270cbb089ce803f0f8400e89b90e721d5c3bd8041008a257414a805f062e0f2416d878f13061b544928923064a26cc9af884a803b007c00e805b12b9007e00e87f1008201144ef896f052a1b6c9f5401d93761fc43ec83e10f4226e400e801f0706171c24389872f761ee418344878e760f843ab86c900ba010c020804500fa01fc1b0868906da1b84aa3956d055a0abc736438387c226e400e801f07061ee424383e087071cec021804513ba262408b971706c216ec1c1836d2929007e00e8043008a007c44b81311339007e4a3801d0f72089419c89b900f601f41be807b0086011403f859504163d7c8a183432271007600f801d127d007e1e58225130500761e58983078226e402e807d00fe00744e281310d12010c0228f62803b266c1e083a30e761b5c40f86110f3a010400f801d008a011c2668e3f091a069c0cf90488c23010c02286111012279a40fc3250e761b2441348098b723d823fcc3b112a51fc64dd83f31372016c4ae899d07c21fc44c187c9127d1fc620f805d0082011c03e807f07961a2437096fb1cf20ac48ea47d980ba26ca24ec5e3093a48ea3dec3e1264e4c1447c89050b8e0f4c2c6c43b049616323d2c5f103d11e2e38593148dcb172cc0046c789121332322c2252b0118a615891308c4b0efc02f4623a14a0d1c86c46219e965dfc81f405b879a016a308c3b10312211a1f0c3e1137d183e6f68f3f03463caa305c1671f01163607180a5293115263b2949687c326e44ce96a3133a0f8449187fb0f6a26ea203c2b312b10f864ce88c907c10fde4e7805d13ad0fce4d9805d13750f8639e9223084a1d541f089a287e31d64911438393ce172c4f64307932626342e5898a85f34ea44894227a63621c209dc20b3079017e18b972280bb1d34b62405b852a) (q (ReplayFast.packedGroup 6 0x1f5c455927a92e71ed456647c58efa4b1a2dbc6c30efa0a34371830b0df623d497c92ab11d516c692f87b517da1ee43da933b078216dc4ca833912e616c414f8b2b0f8a299a4b9c973119f06644ef45b18b060ce446785b12c3a1f1454c8a350d925b52467c8cf18e22ec454c4c7182620ec405a8f8f1a7639a2467ca7718e22cd41d888328b6f16dc3da88cf0b7226543cc925f1912317427d8a830cbe2ba41d88e791cf64c9459e4e7b851a23f273cc28b053e23f459e48cf8b721ed45ee88cf1caf1ed461148cf9c7e26543a581310b6e082c72b88cf003613ec30086070b8e07bc1ed96bd19cd395e45397f50e1614e271fc7b514cd2ec6bc68aa0932b1ed44ca9399172126563da899527322ed24cace3f0f721ed499d86c109f621cc1059399132a2ec472b86010b8e0f6c6734e57919e2324489849d173938fe3da8e3f27322e1a71fc3c1033216c271ac6d70db238d48c3879923b538d63cc8e689c1302249fb4de185020a1c1b34dd18d8213ecb0f46cb8d9655749c74dc580be60b2220c2970881362e1578d8a9b830a0c13f82d69b730d8c197825c9b6f041c16080a1298d22be0fd934b028d16160af8585115e0f826d7c7570b961e9a6d4c60503465d9a6d2c6950d265f824cecd810b964f1a3d6c3bd13391eae2e58d810f561eb445f94469b4322f446093331315365613596469b1b05e4b674d8587aa51426c1c27d06c536062e589352a1d0e1e38983869aff05acb3d4d7388ee144a3b9c73b2a8a1dca335c66b24e1330636583b7198248ca468c60111a21bda6b4d38f03124f826acc20103fe02326a4c77d2fdd351624584129a7703240658029288534d636987870d724b741529749006934be01c803d007e00ec7b08de5097e3d62694c9630e9634a2696c6bf28ba60b2694c5172e9918fe35e863e99a700f401f803b1eb619347cf4cd187b6334231fc03d007e18fa1a5c71307150ae61a5936d057112be36d8785091a16d4a388cd2886700cc10884af0865175e0ae85d69a3b03d4099401d803a4bba689c01d2cc1342600e933c9a0b0074bc34c6b803a31aa680c01d257d33d600e93e899e70074ad445ad803a16b2400c01d100133be00e981c99db0074bf34ceb803a5e521a4c01d06910cae00e832a837700740dd4ce7803a56b2672c01d2b4d1a5e00e869699c3007492b4cdf803a4bd266ec01d2f11336e00e978499b30074b6d4651803a1942669c01d2e5d334600e969c999f00749334ccd803a4bda0b7c01d02dd192600e8648910b00744424877803a21da665c01d2bd931de00e954097c700749254a7b803a51da528c01d2709286600e9390833b00740ce4a13803a4e0a4f6c01d24f1279e00e933893bf007490e49dd803a4c224ebc01d25e5274e00e92ea8d03007434049cf803a4a1a4e2c01d24fd00d600e8034811b007404647af8dd21eba4e1c26b04e645724dfc26b04e63b524ddc2b1055a37424dcc2b1055a38ea4dbcb2307aa2f1a4d9c01d08ea4cd20a3c15d028d047e08f8087011604f40a18031047a10d24d8c5f72b3d26962ef9826934706bcba04437809e10da104c0eb041104ce08a81329133013c44c499d865a509a134c03d04d1266e00d8be28f5f1d7c3d748438be2210a4cbc78726450c6e18d95d490c71ba443149938e7a50324c8c4891361251e39c983a8227044c4a345e588b65bba070c49501c1002615980088a9317942a4498f8bd660ba260c3e7098113f629284fc8f7f045c3df4363822e0d8a1b4c11706d10d9608b83648ea7045c3a9400b8096002a4c6c0652605262e3bf971a93130a54b654987822e5272439c75910e5261636a96c293075804945497b841631da329c1170ca525d635297c692e31cecaa3496f8eae58a24b6c15f20151f7e08b954a83ef54642fe81f681730d74c0b407f84e6573a009c49f0fbe1f7405c8007002601fa21bc0f7086d225e5da967d16062a8444b8cc492d70edc1d98a5092d3468c49949658dae4a324b1c74b28b12586c00932929e90dbe039805700a601dc38b871d06dd257635086a509e121161358845041125667179115093e441a3fdc7fb259660b24a9c4eb09ca1ae24a6c2d1057e5a224a3c1a928010056173826b00290d9e08b8366928b2514740845f1cf5251622e84651cf9024e15881ab0125221e00e96c6887b1fac44380cf002610f249fc6bd0d7e305a49cc26f05ce5352482c49f2a3d238601c80e70f8523760bc979e9093461c06282cd0141211e04280830d0d0f9607186f507ca4eb2421c01d0dea1d9c22a867b2c4a4a6412d9309270a054c2b6483f8eae1d7465a48398e721d0c64148278e721d149624825ab565ada40fc47529ed202623091fe8ff300ec01c8de2831b05e40c647f18eb615d4a10437584da0dd43ecd45502951ef617582e922d91c167738edd05ce3be231dc4fb271e172498888cb26e9189618b943105fa4ac45c142b58d860a3418582b48a7b323411287490d920c9414883a52876237446b88e124aa20e41c582b9034e2a0a29dc61d0b7914de0168031033d12de0af815d2381101e36d829b017e0b6a1fbc01d0e4e1ccca2d84fd0069061e0d1818687e7045c198836887c3057c0a440e18542038405643cf8a7a1c1429b43838db20b5c16e821104890ade07680d2830f00e4077942e80ff00fc24f84612765) (ReplayFast.packedGroup 6 0x14c1ed86e10f0e0a64430943703060c8c39387330ad227a450596410eae1cf494692bb082a12cc27785c7300224c449788a7119216bc4c983f1192d282e4ff9251141527a64f2925113d112b61ed83c11d26160c2988e270e9a1b4431784ad13ae4a4c4309437032a1ccc01a97d3085a237c9ca44ad9d2618bcba49695095a34d401a86af032a0e724d8c519136114c61e085830f7214c492f85bc8a630f6c29852c78a32267242cc60f03622162298c3c10da21d34ae085310f725bcc01385830b7a0f042f58ce48a630f042c187b90a61389e1ed95c09bc706a40d58de28c1f389c3074d9585d236521bac15d06e93fa613582731fd1004e2308012869f38fc1a7821d257e1dfc23f8323259e24cc46d8a632592160c3dc8a5d258e556c52a52eb91b6556a967ce3f08fe577c5314a858b962a12964ca5f14c6577c39d86bd2a754b1e3ab85b914ae296c39e92c58a32172c6d29418a57f0cb4529447f865a11fc52952b782a246d2955d2cb282511fe23f872707a65e5a684c46f0a25192636c87ba8c0305540f1447f8c02299453383d5146a11fc52e8a630e721d5c6e2807b14b2171c955447f94c618045328a6707aa28d44a1832f06461ce423f8a5b0bb2336c6668a5503064dac52b891d0a36495452f832714460eb49ef447f94ce11fcb7c8a5488ff1ce437089430e661c9c9b58b3b124a248c52c85df108623a4464847f14c1180630087b914b918065338a6307aa28d4684864914b21804955c943065e172c52d8801199918062fb8a670c02082c52b4601b00224d43e589430c0119264a185750b9a60b449a87cb0c03180427c8649257934265338a630b8e600449888c90be229644898a56985f067c617803488ff1b7c23f49979a12265a94dc6c12b114a4e4eb92dca5170a54944c62f0daa1ae2943c6cd276d49fe3be84fb09021bec47a92f9265a23aa00ec051003949ee23794f6a4f30b0410882408b0b0454232984f04161612939c16502d205ac79e5269814602a41815267807658f25a8c04b060a033c00087c28c9b12fca5b42f5841e0bd402a84730c9a4a5c15d89d72d411a3e043868e909b0c94098884d16a149860178029054d44fe10d8034a0df15c4c1685cd24a5412e2b8982d0b9a60ca814c6f52051385e7969039035a385a7acc02b227d09867ac8ab8842f085c1304f33a28e29a26b4cec7217a0ba48674af7a0de3ccc1a2904a951f1e8492b8a8e95db022c2894a8f95da2bda543ca870b9e2a3a47ec2931ad10a3614684fb11f9495e92b85cb0b9a2baa92bcafb0b922bd2925c75d0ebe2fd2923c3d517b9487662285c9189d33b6b428ceca3ff069c0d18f40a36b07fc0c051a381fe02328c9c9e1033d45b6744909f034e3eda8aec4890dda13c28a3c3d5162d44fe0148336a273232c3015131842a5ee2817c05504f60232814c0e3274901fe0b3807e9b53224c97c87cb1b514086929950ea03b0c945df4ed382521cd49e4819e937326e47694edd836606c47a64aed8b9e2bb25cfc50d0a1602325cacb950b9617345c94b95973e173c5ca4e558b9617345f74ba997522e9c2e48b9c9c8356cc314c629055a0acc72a46298c5239024cac9951c52439c0d98f40932b3b740d78994a0171d1c31e50059cd63e440d690f29ff7012ca754ff391ee007a7f3c08501160c82769d141055e39926ebc2af1ccd26ee4dd8ed3055e375a7e3c0e3116514f65c88ae90a7a30ea7accf59159930466088bc107aa2c727cfc18924a13d7e0c4899c9eb75aa4b56819e9eb30f54552434ba46a4be40c4941b0b3a1a741a544cf822e0cb41e284ce9e3f0e9c2434ef9a27e46ac1a28f869dbb4e2c7c34da989021b0427d8da90b3d3ab619782429cfb086435c4e798e725662680c923119210921c4c29307aa0e22635c4971a01247e302891f0f212cae4968117010e09fc1ac83648a831d6c47388c9286619742a0876c8e930ec456d45b18b621ed460383db0e92501c3da8b2713820cb41e095c1073250dc964839b09c61ee43cc86b7054a2b340c18b2b0ca6261c749823d0ca239f434394c91cf12cae5ee8c6b16551d263a487b516d53a4e19a8191073539f601a8651085a19f473e85510a1202340ff837b080939f626494df08a213c273cc84708ee0b842644c8989f616da638c73b1102232431e876f043a0db41b1474987b61d22635cbdd09f630425d8cf91068a451a571d6b315c52cae24085b6932b3d040d88dee8e931ed43a48c2291bf1994b5a48d7832a00d23a4c5b10f6a301c1e087490b061ee42d885bd0f6a4cec19c94790e9a1b443c08bed2b820ce432f85190416270453381310a7222ac2448997122e0fc460f928d0dda0a6469a819118d51dce36084fb0dfd1d263da8c190f6a308c3b98995043a1ed453387490d7a18f446f88ab11ae2fb24efc6e30ded235e3da85b1180e1d2428c813111ad26563da8a670b62301c3a492f106120c5c5f686bd164e146409886e30f72082c29c86f911b622a246bc5390f72082a3b9c5b10f6a1dcc6034895912a12823b9c7b50ee614645f647738ee61ed45f647d7aac2128a3b9c9730f6a0f043dc8c19044a308c3a5877d0672197c3c0820b0ee6307c3eb8bdd0dae299c1d88489251a265c15197b9048e162c8a147d7883e4e0432047738d920894315874b0eb250ec3b988d711be))) (q (ReplayFast.packedGroup 6 0x1ddc7a34f519ea244aaab0c88506d136ae0fe9351277a116c6d55231832a0ccc01a4e239c4643e2894c21504b9017602e92309ea344a47b883411ea14d8607a9360aabb06cc70d554f834e06a473453818db60a5c16d46ff8dfe4e02aa5c3451a69551e0758d94a3eb479c850838123e946f60d281a11f25455e393812a9c1b452c8de8fae8f7b024406746219c1a1882382c7bd0e0a455c8ca55459de6069475c54ada22a3ebc0d68e829c4739bc0d68f949bd3388ca568de903623dca711d0c91c4606cc79d5541855e42aa265c4890dae132aa90c15d1b2952b60d681af1c95131604e80c6808b1a9c022448fa95a1312056c48f015951de1969810a5534aa4a3b8e69034641e2a3bc1a528ed53467dc81ad1d155316a9090d29c675314719405da9a201740d18de8aa7706840d68e1aa86750cc74f55219ca606b47bc44c58d461ac4262550b8d461ac42664ead9d5a0d924f4d5c11d2627a2756cead06c1540e88a91db03623a0aa80c5d7231d4b8635992e0a2af0bb48ab54ff8b4a17029f4c7310e5e4fa2a7ac1a9207d53ae4428364842f49c410b836296eb53a42794b6d96da13ec5ba5129a2560d1c1a19128a9ab570401a53c987d21ec29e3c7b70b154dce19783668b2311e434380870b214a3e72781ad1eed450604891409e474f249e391829c1b4dcc79881a31be9378e947973490b33d1c0d98e2a8c1f21643078de31c1a3c8aa68c05d1e4d531e70981ad1e515316b838e6d035a3e4aa4fc1af036237caa4ec3a7076a2f22a4bc1a1034637e2a44c6d525750a1614291a2a8ef06c470f52a9a1e238bc0d5903e9e3b381c0d68f1c817b02f495447bd8f7a1c1275fc7d310820c5417382eb1d7d51c67bb81a920b939fe0d68e7ea8db059c95742df8d461acc16f545d9c5606ac81d5459857a0b3435c54558d461acc16e5451a2463a2c0d891e6a89b048c06254479f16068483a5445a246479c0d78fb8a6571a9499554438d425f62771d4431dc63d2aa21d715036206bc6fa4ee3ae2638ba719d0f51e9e06cc7194775a22a1dd484a41599dc605623bbc1a71c551dd60d08fae8e031dd43808776a86706b46ef5431ad7607aa661c62b0c5a330aa17c211048d509e35e873b2a8a5082895d12b22f60d147b9540185a653428b5c6a52ed9450606882e905d645aa311c6231e6e3cf41a08f3e9ebb3d74a008f8b068a45028dec34523795056a0a8f4680f33cec03c90c69ebb50041a183411eb92b8635f86c315c1505686e83452155500689b8f7f068e46b276dc04f009a012476d531988f24c629cad39508f24f826f8c03b007e00e46f85353a6a65002904c8092412116c9004f5384e609bc7a9415982b23c3c0ae8f3ca827099c131915aa7934f1c9e4540d8c62592aa04c04d00963f2a9a9c0f526a550069a980f901e238aa6f2c03b007a00e46f2521ba42217f490d53f784fe0df2404c45d1011453e8a791c69f4300ec01f8fa0a7d7025406750b784e609ac85b53e98256274a751c04b1d454f86343867f05025e429efc4ef0922115a9dec03f01ee4ef27f7c04b1fdd4e9607a80f723411bfe07a86fe8de71d8c37993a4a7034e0437f4ee382c23b8a852c26f04e642929c0c0f927014f1e1378273278e44f28ccd19923414f2689993c784ce57648ad519988c24662899c27122654ef62309350a76f23843f294ae9fdf013c0268fee9d4701340248ea2a29f09c48a74ea180963a82311c62306860d148534f859f0a09c47b153b587c610129d9c5fd0bfe46929d6c23706d14bc69788568a7531a9c14e82951af53a860248ea0827300ec09c460ba4e6182a9c8c0912a3105660b1816102b23f3a8d1c051234542d613690b4a71708e41bc8360a70b09f41418360a6a74d4c07780f71c9d4d4e71180f3219d3b064ee92588dfb1bf476080e71c45376e6ed935301e603b46e753539c56039c7634ddb81de03dc0748dda845f08bc1b34ee382ce056c7894dd580a203ec04646ffa912521477146fd81de03a46ea468b8dfe1a2c37e46c58d7e1ce436246c78d8e144a78cc16126a5029e15080a706012ea67bf8ba91e314e0e353821aa70303ac7634fe580ae119c0464fc3842e49c41b44e038ece49c26c5ce031fca362c7e1536d82c207d29b5d2110bfe485a9b0c0eb01e2373a9a9c16502b23f6a067c0cf0fca31629a5c15b02d23c6a684c1c3014904060808d089753175c7974a9585ce0bac748487d820e144a2ebc1150bad219e20480348fef17342e48a9488430584a8088670fee003443e8420972b2e545d4533d88d615640b98592a67711b42765339807e4eca99ac5f70f061e043dd532d838a13ca994ce4104c14c961ea8b1aa6471a8c35884c88fdf54843f785e4a61303cc3e187e52d7d4c0e71681ab207945fe08b83510e69457e02680491d7d42ee027804d217544be897917f04de44ea897c27104e644ba8add15b260609ac8af5303a306456e136827322b54bde871826d21854bd6860826d21c144d61a1834722694bce67a847927794bc60e98562a5df0bcc967c27704b94b2607d94df052e241a92fcb71173a0f545864d3582b24d84505d45506e527a6a0480348b5f1d3436896b5272914c672094f2895b16c41e085830a6216e4713874d0f721b44256807500a2015c2d796952d3e12cc8ae45af80ee01cc2ca805700a2) (q (ReplayFast.packedGroup 6 0x1c94771879f14ce1a8427b846908ae144c42796410c52173452c565fa97e5874b828e08acb734e436c871d07da07646db56558ebe2962b28c6bf0d8628c2b27d783293a592c1ea8b0694e329c45bd83af176d592ea4e8b58ac8f041ca5b5641810a5f0a9b5d24b0f4d44b69b591229c7b38f472882b3225938f615882ad1c793b96b2080f501d23b92b20d0d101d63b22314c62929e6486287ed1ef0bf643f28cfc15d1fb545de8bb85770ae22d128bbcb390aea2cda576ce091a1a2bb41be502d9fce53da786d1a922ee3c346ca902c94d3467c0d8911a948706bc7d842198a5e0a9c10c8362946f17ac9054487ad2628dc5218a690752121ab1fc46f08d2104ab1ec6b9014214ba180c25b060158de13c9128955b0edc5565635875a288a520c3ad07662902a57ce69295e3bcaa9cd1ef23da17fc87e476f8eae54e43b74db78f0a16ac90586ad1b6e53a2a92d525013a53bab18cfdd221e151c88d559f8dc249424fbc9f718fa400e2ba8571192512de80184b71fb956668f090f10bf64792907d1e121e217fc8ed520bab32483c2fd85fd2415566688d91210bf24452a19d0d3055a42ba907d20f0bfe48526dbcdb7265523863f288e0a7d7491c84c8f092b32409a974c15b019d491e0b485ff212a4fac781519f9d0a454c84c5175ae1a07649ec422f86f208ba842c05d1a8e09cc6f54f9b8d661cc468292e89ce742147cd81a71ce540969b882e12b3d08be197822e9e3b3c747ee4f059e0a467c8ba8d952049449e8608d951d95428ea198eca9c8f391c7b781ad21813abe7578dd29ed709bc13591269ba73dac17382eb1ba53dae8518dd89d5f2a540d38e999d320b9c1758eae9d333ad41749050952b2a547b582e91d312cd659a9247186156b6bff95acac5b1b4cb4a562987b6079ab0fc6cd0522208a08ecf4b023a3f728fec45d08c247f2b0ad61521a603c4717561581ea03bc729560b9e720b9c7a0445b83fa116c6d94b8f8e7e1cf45c756018d62332c97355fd80a2015c27754b383d60e3c0f24d85a46e3612a52c1fd082a343c6af8dbb19d2350ca528d3086bf0d7ca5994aeabdb113c01a54b58d7e016a971c6bf25c6554230dcf0d296a3a2a2f9c6bf0c365542253c5f3094d457622a915c9eff06847bf55eb93ba5cdaaf1d4df05c207b22f9c79d0be5576647d843d1005575608a9612ab731224c1855b586162b6aaa0cb1b0b962c9a715ce2b2a82433a99ed33d09dd004e079801283ef03dc0fb4801900248eaac0c3972b0148c60c892308c17058430543d981560f62a9ec15b02951666361859891c30124470420984d60822970c6a925c144ce1399132a7170f249c5534b82c24d2a245c48b2fa5207e30f881e9a27014468944c18bda130227ec49109f9522e371953c908b0134422534d8d824d32440c73b2915212e440884a82771cf409d55b38dbe56d2675c76719d51a5e08b869699bb045c66e43498ece0d22195c11706554f260f596bd024200d29e2d0c702c63cea3b2c04f00923bfa253c4a70be71d9437887ba894f17cc1fd84a71305486e07a80f72339260e1f483cd29be15522f9c3fb094e486c4c183e902da079c2f987baa437260c1e59460a14305b40f247658f761d942f993c88f231e443a197d693070fec4c14ee7a78a5b442b64983894e18842f883e903ce0544b2d9359130515560f1855503d136c638b979c94bb0bac3f6417d82fa165403b808b19dd266e4cd8c0c8fdb03ac06983158fda0c52363cecb1e963f746d88e2e8bdf1bf47298ee70f7a434a253c4a703aa17bc85084a72d5e1eec3c0879b07820f3491e94df014606fc0eb8537033e00bc3638a5d08f24d6404395e30d0e1d9c0944a5da9be44ac4c1d12324362972363d6a508ea1b1c07184e1054e260a253c3fb094d56b627795a926c9129e25383e926ab4d54ab155a98d62612aab1c5f109dd49f63c3927c894f0fa42f88475094e07aa93ec3911a0a1cd23f5c0032c2502ee47d87ff10064d243f580bb061652ba852cb3d0b9a2cda851c2e91c853e56244956309d939fe76594b51c5d048e24481228ad73e548b5856a9a9f1bd4bed88b495fb03a407a8ee691ab235431e4a8f951e495c57e4d47a14a428c13890c69a333f348638f3b00f234d267ec9b7184532fe67e8d191a9e552c6a34cb39cfe3eaa656c2cf24fa020c1214c9f993e32b46598cbea5bf4b6c96f801e9f2b45ac16d86af09d93db61f4925b03cd2a5e35086a705fd2a1e54380f701ea467a543d0d501f2445a542cf771f2a57ac7b647f7950a2a5c3fb8a8c950b2a1c3fb8a84ab4f479484f81a5224153d6ad394f51e96069479854f5ab4e06bca7a55a79f1e43c40d09078a007059c0ad9002ab3f427c7db81a122410d3e1b0834f06c956660ad93eaab1336740d28d40ab031f8c132832f06c555deb55833704320b62ab8c4191dc53d867c78f8306823d828f3c1611f0542863cb87ba9f7342847dc51c78d7a1b0c5624fb99f7247d48e391e706862902ab6cead049142867dc90a123cd08560158215120d54ee43093d70739534608d819ea98f11e495d867e9ec711e448d4041808204c47b15361846a1962850c1a9214144aea68912294eb1afc3608a749c6f06b471b4e49835a392237ed3610df937aea6381a3034237aa3bbc7771e5e54ec81d47778eee54ec0d18df28eef) (ReplayFast.packedGroup 6 0x48540d8965f012102568d4920b2b32160c2378439086a597cb8286d7006614dc771879f07b61fdc38f921527c628a412382b322990056007920b2b321eec22b81072bea36dc1708d3929ca1c7c00a90fd240a4854048cfb70a66005e78a8a80802b1fdc5ca8a43074e27dc5948c3e801f1eec3c0800f002a483c1f69539002e075c0ee84e709d613948ba92452552449c04885ff01ee409c0999098802f005400783ed07fe005c0f1816d019d005e00a800f07fe483c3dd85830306074c78184b7009202546ed84cb01a6540c77180e70db2257453485ff08ca3f7400b92f5262e44b2073d4e32c39034e17a811b0239025600a845703a6003c1ff83ed0f76160c04e8de3020a0b84062812323ae10a4b74912c802b003c3dd85830f02134c26e84df252a05c41f6801503c605b41ff92a9248a0d3c7dc40158f02160c26984dd02160fb4069817109be135c94a85c703a60ffc8a780950f0205c43b28583252a0054073818bacbe3b8a073c583252a453c25b878102e229bc27c81f5103659bc073818b0936186a0c5d4f724f640b422c8e771dfa0b8c9db40e78612160c18b917713ee1ba43144015a3c21e4c00a4095a2363b2c71780e7012905c6085884881d3057c78440d384fa0aecb43929706420844a4c40959fc225b48884017860a2d443e187e90006520a00ac15b18b203bc0ad8f0b0f7a3162007c00f241e51ec00a81d303ba077c37f8f032a72572c17594f501a61f9c3f2880b102a005c81f8f4b070202540c54017a6da491c7d840158f76003c907801503ae07842739245080a54e400b94f5255205dcb5b97050285005e00b8091a07e58c41c08a6a802f51ec90d81f5102a1ff468e85ff2046425473f9206802b1eec007947b241e160c37f8dff1e06012400a81e31d720f7c1f59115223640fc25b90e11b2a521c13987e30fca3a848c440158f76003c7818583241e37fc37f947b03b254e417580d30fd2005422b800f241e06bc0d880170bfe540c6f18fae802f3ec46f18e84801f171c3dd858309a6137426f800f03a6077c20295cb070653d400b82d7012228a4b3981690bde0c2c6ef409185ae478471e8fce802f05c49228107110e47d4529400f89be135c007911b1fba3b2c8699631221e03ac22f843d1006005c1f0400f89be137426984d70f76160c3c08afd0122078c00783df29ea4aa40f88eff217e34e436c94e505b21c5c0a182972b7e021c12e867f1e1902460ec84050122213c22b87bb09a613740ec84052002137c26b8de3020e0b84b588547270e58dc521870522ed024622b87bb09a613740ec84052002137c57e81f5102a1f94074809105ae05a451485ef1bbe26ec17596bf1ce103a622b87bb09a613740ec84052002137c2c1810701d20b8436b8505270e586c51b4f158aea29e21c1c1710b061e0413f90bf07063c5412150bfa8023bfa7e7cfcf145d3bfe0838eff230d25ee4bd8c82945328bc2ba8a28a003160c3c0827f20020e0cad1824309c64cfa1c1c58329ca0e0a800c09d020e500493a4fcf94663a2ea378ac49bff51ec37f8f031bfe54e417580d30fd21f9440a81f5002b446c7ee815f002a4304745836b29ca4a5a745d0af286609bc3f641f59d1607d26ffc1d907be0fac6ff4f0982d63f3a772cee521a23b2486f8fdb2a4242fa0adc16702b640026ebc2eb01a5024674290271e12024497444c59c7a450c6eb918c81d3041c26294e515d9033e781920f29ea033c81f911521c23d2c04a80ed29ae044a067c0e9019e491c04a9098819f03a4067924702ce4702781cf031e1145d6a2c94dea24f3a0c84a9115204603bc09948499092516477fd3d709753ae60d290990bfe42526cacd95224e3f726cad545034a3652007ce8b001d36567e290611b2a4152755d5891ab5347688d90271a3a42626ffc4b727d640fc88a911b1fba4384765846504e63654a4390c10fd21f8c6ff8ea1807a42ba007cafd03ea20543f287fd1d42033ca43800f21324244a6e8fc49d433ae47848eab1dfe39fe08a94dc9b6f046c04e96d7033e0f6c9ec961c85eb12dc6db8d5b222a38bc73f911b1d963a8487084650072256417a93089bc7076408d809d033e389c4ee8de322ea06ecb0e93d9130d45d608d9153296e45d4c064de389ba5b5c96e96468d8f510c6f1411d9b6e1b1c88d857102393c0e78185ff1d95290e521911aa3af10140c089eca1e330fc90e45479f1e3bcc8f090f123ae4044074845f0a8e576262ccddd1c0a03a41828c58a3533a2474285fb1c5d0bd613892f5225a0bd48574e8b82d2056c8134ddf8dfa17bc0fa88150fca52bc06982b11bbd36de25b8ddb03ea20543f28db70bfe408c1828f029b6f3a14b5f8f08817b03bc05e4a6f81de03a46ef4a3785b258dc3829177242d16ae5378a4f074a28c222bd24f08ae16ac6db8a372dae213eb888ee28b5728dc6db87bb0b06115c3c284932dae17acbdd95990b560ffc38e87330e4a1e7c3508aed125a213c511927723520ac47454db788ae1eec1ff86d91a721c742f58db6a1fb44840d78fb6902743f48f94457946e1eec2498457080a204c9ee85eb01c64964bdd846929ed4f769ee902c90271eec69c871d29f118a653386291266236c37d86bd14bd18a6c00982d1511115e24987bb0b06596cb6b81d910260f7c0ea96672b3216ac816965f0e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbe0c4848105de57821c4cb311f3e2cba177c7030b41031e28e8bc913361edc28e899b05de309437096f917b62fac0638c0503125cf42409387117a2304999898b1595031e1c48493018e269430c973086030a7418040c7931e114402b83df135a338414e80c68713038c2ef92bd2eb6124424a820307be26b499f93c885df266c28e82ef0f5e141c6128bdb17d6177c30c924f2cce060c0cb9347137a0e22177c51d0f5e266c28e8203184a12bc9bd8b25268e177cafe8f1f16d20bbcc1285b519b614ac313802b0ade16443288b1685df4dec96d893310764d7c3748beb17b624b406696b705de0c241858acb07920b5c10e823f0c82305a496d37b25b624c446484ef0876323a257c5df0dda5744afe84930c6213b406d844b095e11446129347125912be2da95ab095e0b8420d492d8bbe124c06f8dd30dda18c45f5878517b65adc1c48183294637bc38e87330e4a0fa430792a7046624b21c4cb250dd23084a468bf90e7a4b6478f83892f66145c4988b6907460eac60b88a7110a5ed45654c8fa8ea32946638913191d37be0f481e702da209457e4ddf874e0eac55a4dd399c21a0261ac5cf17f12f461fc86191dc52c5e1ea8c210856305a3d7cbf9184a2c9460283d503121eba28ec99b0f6e147458b8c4518761d0c96189231192244c62b4b179d422fea568c121033d147628e8ad1177a3a2460592c3186a57746254ad193362ef410185df0ebe3a2458b83b72586248c5e888ad07be4e1c4c797a115ae2b4421d81450a2e15cc2a64bd1876e3a243af85df124a248c48e88e9114e2324910982b25b60f4c67e82612d7a377c5e286310dda12bcb258bbb1772264c28d84152ec92c5e744875f04061b8435f85df0f1e5e8c49283d311b65af458b80e32eb64b8427c86fb06123f1c30c8dee962f3a243c7892311921d7cbd18cfd12262eea28ec99b0dc21afc1d7805b162e14747cf8b1b0dea20e45e84b178d7e0ebc02d899b162e2f7cbe689251632236cbad84f92add2c5e1d782030dc21afc2ef875f1d725e8c3c78b171ba60f4c49289ad2eb65e8446d84f92d761bec043830920513ae63a1873917d1374e318875f075e080c37086bf0bbe5e8c3c783d3124a5af446d8b17135a263cbad8193032e114427c80350df660841848fc6962f0ebc3c7892311921d7cbd186bf00b633f44898b1692172cec616451d8d7e0ebc02d8dd3123a4c4492a8b1917de14749c3890b05222afa5e8c6e11f3e1d7c10183af0bbe1e3cbd1892507a64c9441a97a12d325be49c38121033e2f44560938d24d13aa63ab875f18813a263a18739186d1c463ac858d8dbe5d8c2c6865c8e1f1d5c78f45a18e1e1c24388869b0b412ece3ab97a696a70c947444b4d974a3c7c5a648ff97662d4c1d388fe9d43308c5f695dd2f993a2609897ec8f8b147c24087c4870f06241c397449cff5b4c37b4e77aec60b9cbb54e758db650042644e7187be1892521c3d5148538f60cc95829c5f3a243ce8e6a826b17ac67340ed81da04d4a434e178912265a6ffc5c707a6339a6fbc7451815339e0cc95af19cd37bec1085ac9bdb0c9439f869b8efe1a6a6f5c24b2f61378e35f87390dc21e3cace8925124623a44648dde87130f549bf83889bbf23e42a1876c9ba70ebcaa84683ad821a0c4e2847709dd36de670980a9b4b1bdc18484f92fb929be6f58a6e9387079c0f495cb138536560f184df03cd36166d292509a3b0f6c1e092449997332c0d281a91e9d332e79a81af208532be83e91bd21e931661ed93c098a333e46a84bb1897e183a47fc3d51b0a23fa5c4c6210f3a183a5a8c7272a452ca65d891b295fb385c8ff8e29034237ba569c5b92cd9213e3978723109d29be79e8e25034e40d2534d3710f3a28de51b900494875e9c91b8388946f3b7471881af1bed270ea6f860e92db50c40f4495d952a06b46e9484f8e62332c95a48499dea46cc809919122d2208e075952090170bac1769158897742fc25d97710511035e95980d68fcf41c47c381a71cc11ef67ce81b31ce91e4e72c8f7b034e4192350d133227a09bc8c14629995e0624628461ba70e1bd49eb8302891b1e1435286ad091a5c02308d34b1e323d22089c03b27e2044a2f7c46d297a40ba2a3c1fd082a4c8a273d0e11e960d1485744e5a8aa45fc16b44d3807600e46f644cb84fe090225bc7312e960da2255cad70aea2b4a22bcded0c2238e221ecc370aea30ca21cc4390aee15c45cc4439971215d45c6440b83fa1054a854295a5160a54af843e1a08217e481d438384de09cc4e195c9226d0c16237840a85eb012c0248ea8857711cc817421182be05940b58f1283eb0b9c13595f283bf013c0248ec483bb0a5c6ea902f045a086a007c00f0e361a8c3cf87ba831733341b24171813a5342007c00f133504ce39d86e130025254499836d11b6555c202411d82da0d92085d5271035039e36a936081a70ffc1b140cf880a37041be40c784b65262048c3a9296900563a283251045003e22b87bb001e005404892a90fee031a048d20b2b32031c3fb94f502da0244b1494e5172a0e9c87840c7ab4e485400b8577012b15c45444091a4ae0244b82925b172a58a41d290f0812312ac0838e0910fa514c063846909ee00a435094e3027d0056007920b0f76115c00a91a9012a02440c587f68123482cacc92052242) (ReplayFast.packedGroup 6 0x23242e6875f280a23f4485c73f08491c5619f83c705de111c58786e124ba060c38a8c0b2b3e2e9439c8dc48e2b1b84605959f17450f1e1778489088e17dc19f8c4d186a1bac1e38cab173a32746228b490e7e06241d3832511de15064fb8c7d10ba5bd49a043c7879a51e41e38b7b176a2e9c5c8875b2e3a55ac45d43c7a8fa17dc4fb858b07121dfc1d383251b2e0f1c3ad87151a524ccc6438b3d031223ba1e3ccbb19265c7493289628713313c62b8c3b3026109219fc2ef0bd630d41e697ba85df111c2a0833f078e4e1c1c485f70a520bbc5ca8b9917262dfc2d0cb3130010bbe37083a705de1d5c78f8b2f167e172c5988dae85df32646318b450d820bba294c5f7187e3aa461e8c2916624c521c4c5cd0bee1b84c1689350f960e2427a857526ea60d45b68f9f170113d65bb8f9f17450e2637085cd0ebe13d42ba983517723c7c1c444f58ebe13d478f8f9f169513d64858c4a878f17dcab386d9078e0f6c2de84f5286d0cfe2a084470bee124c2f585a1186a1bac19f8b5d15a20f343ab85f70b16124c37583bb0db21e145aa83a71e3e2cbc4be9177166e13ec36091d910e614a45a14b558bee16845de4ad189261bac2fb85a118822d142488f1e867f17dc2c583cd067e281621c8a050b9a1d7cc169835126255ac5be4a05971a412c5c2433f8b9a23fc2ba8dbf23c60e9c2ba85cd0ebe1decc1698351262309c28b833e91ff1d7cc168931114e258c61b8f1f167102466208ca901222d1247ec8ff18a916865688e3c8a83111c6268c350a824e1c47e8cab173a32746338c4516921cfc1d383250312120436082930dc61684b1348fd91fa2ed45d3863b170d23f650283a711fa31b463a851f0b9206243ad8ded0b3923f650283a7079a17dc47e85750b1616f48f048fd864a0e9c65d88fd16a928166278c310c76315a2a0cc350db21e04626865f088e17dc2c589f7079a2dac2a08cab140a319c6228c7d09f61b041d3887323b214a4653454189261bac36c878117961dfc1d383251b2e32142a08b5516a62cf2642c77f18ea2d4c62e4541a8f2197c2fb86e309f6476470481431f1a59f409889fb0a5232442a088f71ba114a62f584930dda1ae414d82970a52374a626c5b1186b559c2234b0f888e1b6c3c3829924ba4a340c1924b161e2fe2605c75f0b9a1e9c49787c71262229c4b1940524a232125cbc3251a5118068a994570c012d3e17487ec969b0ed46ef8b78876b0ec41d383b515b12cc6499892f1b5224d2595cb4d18992c461fc9194961f17dc5878b951726234c98a4b0f8e8a01ec57dc5cb17dd270e07183df131e5d6c23489c295a30a640cc9575078e1ccc1cf4ab5864a0a440c4838b266e580a4b5cad112d60ed455b4aaf85d65312142c28509e5270e704810912d926961ed8ce68d371a6cb01482783924cb23d7c6bd11a91d861f681d503a20fa41f58ef3202246c48c7882322cd1b9e870972b1f0515467c190e1035a397a285d6f1034a06c4708444793361ee420644119cb2512c86c440f83ce496c5c4438f8c420e3c9bb440d93361edc15ac99b018e0ad41ed85df04065af41de8e9327a20a9415180350d6e1acc35786a7065a50dc62c94070f0e326c20787690f7e2cac20684110ca613b46bd850b0d0d103eb5e84510cf619dc27b84ed0e4a036c2a8841329ce10141bd921e867b18b43738d48856b031c4cd844705690b2e7f3891a856b0b2c6128b690bbe080c1ed8b31067a4de415a925d030630149288bf8867b103c15a8b9b16222e9455a97fd0d860c2ca458932856b2c9424883db180a2b2c1d8830b0ec21ebc5fc83b10dd2147c2e79369126620d461082b50e7e0cf4a0c47af8f5e0fe461a91b28f5f30d48c042cb85960f923b0c3ff07ea343405889c327460b846f444918ebe1242223c0c7088e0f943b086e10f5e2694413876b161a2e64c238b96934b1d14a028c0b124a247447488db24421b8492592d916322fd45fb86bf1ced1ebe4cd80c707ca1d841ed8b3116be0ed441f8c011806378c5f743e587b64b4c1f283f9063226923b0c99b018e0f6c5988aaf16d62fec593851f280a248c3a283db0ef21ebc3b08c1e8f5f0c8ca1b87af18452abe3bc8c9d197632dc5d38b4f0e721b7c1da94050d8a248c185854115f60c8ca1b49a5a44a4e823b5c7390e8a2e62223c99b0bbe031c10182cb081e111c5fb8b190d7e2abc39c878d124a236c2cc8abe85970f6c2ef82032d7a0b2c07183e52ef2096c0ca93c908a23b02223c99b0406177c063840f088e1ce43b58c0b164e1ebe39c86bf2582249446d8c0b0b322b323b5c3db16622c6c35f8739134a1e3449288db0b322b02223cca50f5e1b8c41384470ed62c0a413c82718151ebe5aa8df7161d103e1ed96bd0dda18c497f925d286e1ebc3938333081e48c2652c3db1662300a647c73925852abe1da83b7155d2ede1ed8b318bb2339a58bd463289e512456f4ad1976e0ec458249a5876e0ed455842238dc21afca0282231745180606480cb29be00a4040860093171bbc181492d863e4f32223cbb50e8a3322207c3bf2b7e111c20792cd2b860b5c18e926304ba19d23d7d6b7296e02044b647038bbe5e8456896988c833c7c59b45918a6e55a228ec0e30dea0f7c9e492e10c9512be1b6939c892b15ccbf68d1128c236f2063c99b0f72031a248c75717ed)) (q (ReplayFast.packedGroup 6 0x30142e4858b0ea10cee2fa89a50086501449188a712c617dc2c585bf17d215d490a85c917c1088e01b85f507c64e1ca0b87270e4a50dca4e822317f22ef419d81830312602c5f7433ba80a247492a8bbd064a23bc58c42238bea0f8cbc794170e4e50dca4e87550086088ca4e82b90676308439f833f18090cee3a2833f180630042ba95d284470f8c2fa94170e4e50dc39187252f1e010c37887830926528c0c182230db61ae414582b9064a0e2c42e9333114e24a44b1940517d50ae65e2828d978e15d4ae98bc884470f8c2fa94170e4a010c2fb972684431f8c935839705ae59fc20240918e7e3402021c99b0f66103201bc091006e30d40218b5c82630eac1a54043888e08840218131051a0ae45fb87570e7e2bec5f782230dc26004498892f114e4be447e8c3285730ec436b8489095a0f6c1e089971c4e06dc12382b90676172c39f86e1300224cc498892f26be229c97c943b11fa31e219dcc9510662cfa15ccca1248631ea146d25715e22bac39f86e1300224c449788a725f223f45724131808608842238131051a0ae43ab8bef0b96088c29442b99932310463185cb03121b842408da10b3d0a3609884ad07b60f043008e27048e0a3415c833b0b4231844b498008677317c3228c94857317dc2e58c9f0c8a317a146cc630c8a3282098d25715e22bac2d08adc808708842238abf00860ec40984043888e08842f589a5157e17dc2c597bb15a61b5c2dc83fb07f20fa40c981972c3a599c90588132d7a00d44e985092dae608481294c50f4623c4021830b214904c62f589a50bee270c55f81310eae17dc2c587810d860a3459b8b2f22ee02d427d87c910e62d045a186d10dda1904bde428d9e3e0a34614413198f6310463186c30e9604c41928291016a13ec73d87c905722d14650821d131e1b443a696d10cb1088622385f715ea32ac2d8870d0e7e31141928291044232740c48541071508866558af5088e17dc2f5858b13ee31f402183c718cd010e56985b92c3a010a03dc7570e7201ea01bc091044230d401b844708720cec2e6875f092a147c27a84170aea0e2224ac4ab06770e9c1d885cd0ebe125428f84171146258c573875f0b9a147c20b890d11961dec2ba873f067512562e68af915aa15d42568e8a806f00dc2238091044230d421c85cd0ebe17dc255851f082e232c27a85750c061a4c37084951f3e1cf45b7469387b60f042c581b71f1a0684acf44f58ebe1dec370959f09ea060c25683db07820e6c5d5832329224b145c644ab8ebe60b43b58930806f111c0488221186a00dc39f8495088e10e4c168931114e258c5f044958ebe15d42e6851f082e24343b64037887200dcc168931114e258c64196232b3d00de21c84ad07b60f047138247305a24cc4988835114e258c24a84890dae265c6458ae7006e2ce224ad82d12664d7c3708601092a2cec56f943b18dd125657c8cb10c8a31a221cc5cd0bd6269421c83a32f7628141d883a709562b3cc1a8ad6887317dc2c585eb0b9a125421c8692892b17dc2c585eb0b9a12542ba8693a3c61e7490a44958bd626942f587810b9a23fcc1686f5131e5d6c4978935265e13e477f92350f9641bc3028e2f186e2b9c0d193e68713232c30181a52b3d0cee3018771034a0cec6c242ef875e2ab2110c091088e17dc1778c350b6208845ca8bb5174e2adc5bd978106960624148890f2c062304999838b0e0e1092110c5b10e1a0bbc22384950eb61cfc110833f0e7e0e22110c44705de16c438684950aea17dc627877f0b16321c5a982211b2d125665d8c57156a2c0a19fc51f064a062434d42ef888e17dc2f582ef0b16400cab397bb0b722b4cb0e83fb24165b5c88d8fb1035a46a2177c5eb134a111c2fb82ef0b16400c19f8b7b156e2e1cbc083c7816a19043498e66867f17ac4d2870d067e17ac24a83c68e1b5e043a443c7a006365c3498e67078e32146184693a8ae461ca474495867e400c32083c7186231743bf832502621e7424a43c7816a0f1a320c64122a65f12320c79d249d0f1e2fb8ae915c62b6c4b1877f16a622a4349929a867f51e463a8c5719262c0cb3e80b52f020a4419289630f921b3c15c88a3198a087492a86d10e9a4b5c32c838b2e424fd2177c44712d617ac4d283d10bee162c2e2900323c1088e1d88291064a062442d838a81230f1c1778489088e0cfc04886eb04461c5438686e10c811c362fb8b9517262dc4586925f0312218c4ce46418e1e19043858ea90eae1c347af46418b961e9c498892f114e4be4478873f11fa190461948fd8b9615dc28c942b2ee656c2478cc411e3e2d12387cc3d167e1c3c64c471587761e0436d829925fe497494686dd03062fbc2e5936b125e4be4a158bde8447122437582230b9a1d7c370982d126224d445387cb0e2a10e43b5959f1f3e180c27a8b6f0342203a3b5cb8b2ad62e8a38ad82d1262232448588fe844717343af83bb0f021b6c14c92ff095a497494686dd03064dac498892f114e232497c88f10bee088c4b18ba10fe22e8a111c97b190650846404091867e0f1c2238715270e088c5f785cb01222e645cd87570ed601ea048c0910e7e1d5c03d8c431e3e2d1a111c5cd0ebe1b84c16892f25f21f1c56888fd0446524c7cf8b7884472dcc59583af044523f62e6875f16ee23f49768ba295a360b449787c71262) (q (ReplayFast.packedGroup 6 0x10a43de8cfd08ae509c5b1445799fa082c5ad4429874e1ef467e8429284e2f0a214ccfd0423082c5dd41f59d4602c44608211140a266c67e857d03ea03c473640bb88ea2422020d33f2d2a091c4cd87810a7e1594b06846908aa13649f097fb0082216455583ab098a2dbc2bb8b76808302c40208aab137639b480a80bb1f2501065948771133610a42e5804104162f82020c041190510a644b820b0a790ec600e81bf07f6100c48583b128864cac27943b192160fbc1d884032fb90ec634d861d0f761e640ff83b12f3e1036bcd85bc876b4cfc97d82650ece3b4a1d8c01d267e06f40df81830d3618743dd87950f321e041fd84030802242c01b85651336069c1578b0310b22aac1d5834596de2dcc9638b7a855f1c5442485f911821fd20d3c2650ece19bc2f9413799fa30442fc8aea803b1a6c30e87bb07f60fbc2018401121600dcad7801d02a616f409b84ad1c4e4974989839d13d20e6c4f3942f0d5e0a942928ceb25aa19fc1448d59085258fc02241378c3a00740e283ef121656bc100813702f74ff46774137806e007434d861d133616f40e2925b0f761e543cc83fb07de100c200890b034e12a4259813707620b8c17e95c902f6216455583ab12d239020bdcdf10f2610341da904504e605ec4cb89bb098a0abc02480eb02d63854731966b08c64ffa0bdc2730956115c1a2816b01e23cac7c48e972cd6118c4704137ab5e054c5098781249205ec14b9577026e29442ae8d44876300740e2925b07de100c200861d12161a6c3648b031ce63dd457387e70762216c55347e7932e0c2c58446c98c3a16f425984a909f200dc00e869b133607141f7890b2b5e054c509925b0f761e543cc878107f6100c3f3840d076a09842828d592b7a209c10e95c9285e3abc35c8b1f0dba524436488d4904f26ec1759540834f007430e85bd038a242c9ab890b07de007492d869b0c3a266c1fd81a711fe100c4138b0291ff39cc58685f915f5209ea21932b104d15a60d38c110fcd00761f7890b2b5e1a6c30e87bb07f607fc01b81ed0b7a00744f4839b0ad21494393823b89b615b200ec90b0c3a07fc100840107de58842de81ed0d361eec3cc83fb080608ec9fe801d2f3e5e6a11dc037133607b42b284db0476038c0d38b031ce62c342fc885911fd2c367cb81a921012c0e58182608477492416b8045299608ec7f24b0387560ec45ac4aeb98222bac3709241264a13ec6154afba0fe06ac7374af58dc24b6449988e915ea0e9c47c8b6495eb51d45e24aeb966a13ec6084ae9854e5a22573c3a70756265a557caaf23d12b968218f4f035243d2571c09d15592b7686f8adb82c6059c7a4496b9bba25ac7644ad588c2480a569c45f08c647e2568c7e325624b4255bcab7159e3dc41368f64959f23ec6fe81ad1f992ade1398fe904d623ec7b34ab588c64802559c8c123192ac601d803f1f492abe7dd81af22491d263a490ee955b4cfc53d8153033d2a562fd8fac940b20d48d5496992d22dea4e9ca370e1a17f42fc8e2d03663d224e1c5ff035e3eca4cec04b00923a924cbcab71566172c558497ba1ce41c40d08f8692d706b474e49698b962dca386c38b0bfe523a09bc1ed02a604dc01a41a78e1a10342fc90771cce069c7c640ed8bee3b0c076903692c7258c79f816521dd258e0b481611f1924a6a2390ec921b5f0483b490b8be200da3b5c4051a1a1dac17048ff8e1a51c45d481a92ab923f6a5b892d22a521661d383b115710e261c4949f10b123c64348d508e2b46b4806918b0e2a3bba3b5c76b286d232e7a38347215523068d7900f1de2208c8b248a98346399a431cf29034a3cf242dc85b0fc63a640d48a9490b7216c175885da26a3d5c1a08f7c90b7216c1a183411d1d216e75981a91d2920d67759007104645820fad5f303ea20ce1758ed68ad312b41ce839b008a1c9c399979f299615a2386d0751f16069c73243899f161c341c447f39e8e3f6488188fb22261fcc3ff481383523cea3f9c7f32a111fbe3f7945d034a06c470d47ef9cca41d40d183888f9340dc76190e90fde43aa3d1c20f04291dc625591ae8ed75414b154495877612523a8c28104811d267c681ad1ccd1c5641191628e1f1c3c0d281af1e5d1c3e81d81a91e8d1c360d68e648d3752c401b4693999632ba322c67f1c650e3e771838f21460fe45574641a2ce47341768ef28c031e7c771871f013a0e640cf45f38c62192c094981919d60f6473e45a1a1be3e040d68e5c8b3f11943ea4541809a012476a4529a0ca3dec0d090d88a3f545c2e1414f82860504a30814e89eb17ec2fc90ec89573e341a29142892b0a6436c944326561ae221cd5c51dc1103683d8f91034e39aa04bc105012e54521e3c1a71f1d0ed67b98e4b034e41621c5c38909f2482c3ce90f30bf243ba1c4d1150f3a43b21a5d805235d008601090d8867f11a4084433b882e44e218ac34b125d0ae618a80d084473ec488d81ad1d0904ee8ee85ff21e502461d78d2c80870c2c2f94037806e1ed40488b5d012200dc5b483e32f1e010c5b385752ba62d92048c037044602445fc83e32f1e024402185f717ee2f7c09d8bf481230f8c19d809107a217d4a0b87552f1e010c1da8c210aea17dc2c582b917d6366c6cb8b968123010ca028091280a248c453896317d10cee19d85f5134a010c2fb8c210aea) (ReplayFast.packedGroup 6 0x2ab439087232d11119e07c80f71a3102c61f680ed13c253440f3406b803a119c20283df07a60e9c01b890b0d361eec30a856500ae10ec058933f15c60754b9f82650eaa043c08d84c702b21bfc75185650bee14fc5598715089201ac133868722b501ae232806b0953126c2e1406b80d6369c0fd803b1e7d03d65c18b7481630074233840507a60e9c01b890b0d361eec30a856500ae10ec05f85f70a7e079422784492d6e126c254814f028605043aa808702ae1a1c263810f016203d403581fb21e901ae40a881b0ffa22240a4806b0a064032254c0df01b646d404684a9045a4b22254ca5117c6455c01a4467921600741f597a1006e242c00e869b0f7618541f581e7267e159402b89e1155a1d9cae687230eaa1c841d38d0d296e12c40cf95f903d60ffc21d80bf055217dc29f844909d24e9ca00846714e2593c57a4467816247447b5846701eb03e407a90ec88cf258c87a81fb07fa205417387fd1fd623ec7b443a7806e242c00e869b0f76185405f83a707ea0fe41f497a103ce27840cf811b236a0564087856500ae2ab4391872103d64d4c2fb9591129a11247ad826708ce168425488af1e3606b470244a99e9242b4aa58fda88cf079c2b2805713c22ab43b383a30bee170c36d849b03ce4cfc13289e1033e046c0ac935322d634bc16d84c90d5e119c4c88f5b04ce12a423285031b4e2284a04881d03f512a67118cfd269e513c49288db0d7e55bc37b86e3164d0e9e48580bf074e0fb4a21932b0952075427944a9874e0fac1f683d3006e242c00e869b0f7618542b2843b017e17dc307814f0e421d543b384a9098f29c4a4e92db126623a447c8bc5075e2eba254c60f006e0fdc07482d72656510c9a994ef0a7e170cb2481411cea043c91790f503f620543fe814920290e9e01b890b003a1a6c3dd86150aca015c05f89e103ce2ab40cf8767023603b42028dc106fa02249d38e3281db07ac2b283ff063a46d422491a2817f1a6c3dd86150bee0074485803707a20e9c0a9925b05de258c05f94df2e7e07a449483ed290a12a423285c3093603b4255c1fb2fc6206a254c90d21dd02fe00e83d1074e496c34d87bb0c2a0bbc4b1803702a2054c02985f70c1e07440e7933f033e0f646ed808f0e92134c254840508224d1425582e30636286418c84590b86126c05f844d098e09c47aa90a7035a38e2263c4c703f6205440c87e51132034477644c7a1da077c6d340bf87a202fc264921f1c6512ae00e83d1074e496c30781d1006e05440a984a9080a0f6448593d3085112a692d845786fa0a1c71944299fce246c71943a787a21a6c3dd86150bee007448580370aca015c1d383df07da0fac21494df03ca1bfc8a982e1267e2b8c24d84bf0986020c0408c470e2e1c843b3962d034e1a0cab6815905de3a8c5598715282634bcb754429874e0fac1f683df0d361eec30a80370bee00742e1849b17e24d4c1e882ef08524cfc0ea961d04ca26746f481590e92134c208871504e65baa214d353006e14fc30783f7028605040748089010e00bc08780b10d0e090487a81fb102a205c40d87fd269222240a48d8b00d6140a074c16901d10fde87788a920ed0bbe5a6949d05dd0e9e34d87bb0c2a242c01b856500ae00740f589e103ce537c556933f033e1c8439187670236170c05f96f915d102fe1e886d30c89007634d861d0402100c1fd87bb0f321e5400e80bf097221f4a53814d230e57d46b9808b05b200acb7240bf803a18741fd83ef0402242c01b85bd097e12c405f8e272a763a4c04e834d07ee50da05fc01d0c3a00dc34d890b07f61eec3cc8795080602fc0a981c5074d0d2e7ae8b290bf212ac1a543a78f020e9c1dd83b5aaee01021d3d6df1eb213bcad4855c817f007430e80370d36242c1f787bb0f2a16f425f87810402578c1dd80bf0852067c094876708ae00dc34d861d0f761e0400e890b07de0804af183bb0f2a10a41fd85bd017e067c09487670eaa10042018527037e18941da8127133612c40f784ef2b5a13cc21d82af0dba2e0c10e821116ce2d945af865d11ce23a449889151b5e0fc45c8421193360e9c2548211178d10a630e80370d36242c3dd8795003a16f425f941f0852115e9ca85af0ac910a648583ef0d360fec30e801d0402266c2de95e30962100c0f784290ade242422b94fd0dba2e0c10e84a9098e2d9a254c3a7178a2f1c3ac84a92482509c62444a98eb2509c62944578d36242c1f783fb0c3a007421489090ade16f4201867f03da08044cd95e3096207bc07194fd0dba2e0c10e84570952131e5af8b6524821d64a138bac89531cfc254875724822c6c80e94ab177d12a66038bcb17da1464426445799fa4742214c67f12160fbc0f6869b006e18743dd8799003a07fc10084012bc60eec3c084030aca0a26b4480e308920b04bb882891ba901062ae84ee803b18741fd890b006e00740de80411c4e06440ca84290b7a02ec259856500ae07d2214c69b0c3a1eec02084ad003a06f43cc83fb07de07fc48580370b7a0ec4bcf94cb0ac90ec602284c90732279c393873328b507d627e8034808300740de81bf302a1a6c30e87bb0f2a1e643c083fb07de100c200820103fe242c01b83b10b7a126c25484b31be202ec2b2960d008211a422a84d90d8e0aa426382d71eb649c49f085af2ff61d5410e826703ea)))) (q (q (ReplayFast.packedGroup 6 0x4344b2190cc844f07ec40a881b0fca222414f895d137e0adc1c140f59be23b6c12c93530fa6206443781fb07fa388c86780b12179017612c810d006e05449a996bd0ac253342ae915b17c603d46f8805d22be04fe95087c321ae21b49b380b12189017607a8df1021a53348ad825900b903d6327875280bb4d4c0fd810d00ba205c43c88190116116412487d30c6e00342e1849b05a1017604682310ea501169a983db06fe4974632805d15fa132cae482410ea2096413380f50ff24a84710804d044e02c2003c06b07b6242c01b800707f23a4c022814f027e1c9c043808127424f8c190404580d60f6c00383f91d26389c00e890b2d7a1a6c3dd8615006e183c0ca803505f6007400383f90c1e073c34d87bb136a007400383f90c1e00dc03583db1d26389c48596bd032a57b2003c0452c3a01ac02281950322007448583db2d7a00dc34d87bb0c2a001c1fa8e27006a095417dc44f0ac909560358045003a242c1ed869b0f76185400383f5039e09541cc86af0d6e13ca12ac69b121600743dd861500d6011400383f5006e0f6c0ca96bd1c4e019e3938be2800f06540c883db2d7a3e6c01b878706fe10141c983bf0722019c2b294b3000e09542e142bba6a60bea12ac4bd2d11001e2b282591bca4d4c2fb853f000e095415d92a303ba0bee7a78ffb1fc1030645887d300963f6c78780c11fa90aee12c9353035b07ec40a87fd2a7a382c0d68f2084ab17bc3368846800f159412c8de526a614fc10d8a7b006a336438b85c32a2e56ec17f867f2826001ca0481dd0f861ff47a788fb1fc1001e12c8de526a607ec40a881710321ff44369349000e466456787d300963c42003c2591bca001cae7831b1c460f5c0a582e71fe1001e026804b000e3f8c6fd8ff1120a3fb2033c259006e05440e7810d00ce0bec20382bb2542435c2e1849b0bee351c6f2935304aa38aca0a8aaa84ab140c6d3889b0092001c9a48dcf2a3e3af205fc2b71d9d019e01b82fb0b86073c08681510bee101c15d806722663e1412a8e4880cf073c0868151057609649a981fb102a1f9440c8de5017e019c02487d309564a3a05fc1cf021a054415d849b04b24d4c0fd88150fca379405f84ab1c46375c78344ab88ca25ac9c88e86817f09640fd881b1112140c05f440784364f2420489b485f70bec2e143a1ad7a086c5f142fb839e545cb85429f8a064a3a12ac26f1ea609cc71b40bf84b2573c0248f06808b00749a9890b00d60f6cb5e803706fe1a6c3dd86150bee079c63281e902a6496c307877715fa01741fa8259210a095402285c31f36275c25e80be808b01142e142559bca03d4710804d016221bc436882b231224e485640f583f6101c40a886d016102fe3c380bf053e0bec35c40b185ce0f5a022c03707b6079c0a98c652d7a275c24d925b00ba2bf43bb93530bee14fc02284c907421b4c94f80f5135a02c207ac1fb102a206441488b101ea19fca7d865b080e0b9c12a4407880e379c0d18f24880f06b40d08e0e81eb0c6ca4b909d211a3cd4060c5330b0102c63bb8de526a607740588e21017f5ee413240b1809a369a035c69b0f76185400e890b006e02fc035805302a60544058973f01820fb40828317058e0af44f681e901365adc5f884492dc249ac94f84fd227d030601b806b02a602c4b9f925b02a2014c05f869b0f76185400e890b01ba03d4167840507be076c3f185c3059e03dc37f82590bee00dc29f849b097e030434994cd0502023422c84ab080d131e135904e880f3b6c07b86ff04b21f2419b90b707fb369c1b5c03b007e3d0a19bc813206503de387892881eb242c05f869b003a1eec30a806b00a600dc0a9815124b602c4b9f80dd01ee0fa40ed80f485a31f4c211804d00923b6207bc1e9080a03ec04d96b705860b54b708d2f135a03da0eec1dd2226118c88141dd88ca118488240f783d25adc24d8099013603ec12c85f7006e2fc427e803505a21124b44872d03ba35841b580f726b60cda1b5cd3d0342342a19bc5030637119456a42d1840e0aa401b853f253e086c985941305a20dac18d93a5066d0dae07c80f721ad0b4612c82d106360cdc0fd881b06d64824a93436ba11e06847d44337a226442c88190ab10fe3d1a18dd0691efe4372168c8091b4e140c02788a1103a07ec88840dd87d60fd4686837d03d209fc04d92c92dc207d2058c06b006e054c05f869b0f76185400e890b01620fd41fc83e901ba073c99f819f07b20cdc16889b50b86151c28f84f285a302a468f82da857f25741fe42598c1649cc56e40dda4b600dc0a8815300a607a453784c705a21d9c20382bf0a4a0c6c06e951b2a3a1bbc12c836b19b219cc33e808c8a4b1f8c980451f8d56545c2ae864f2995134e3b386790cf6532428f4407a2d64f4a168d25b00ba1ddc57e81e9006e05440a980530bee0b442b084072b22037c2248be3095308b404644078b8645ac36d84072702219c26443a78b3e447a168d3530ad60b4493882a9074e5324bcd85c2874f0e9c01d80391bf10e9e25483a6898f49cc56d43a784e60e9c0fd83fd10360b9c21b9170874f4a8485d8da6816301ac02980bf006e054400e925b0c1e074406789ed08920074035925b0c1e073c34d89b50f7501ae05f869b0f76185400e890b006e159402b83a72ff202c403583e905860b540f589e103ce) (ReplayFast.packedGroup 6 0x41401b890b003a0fb434d879d008e011404d96e129be0b1c32c83170f025adc15e928d0cfe0eec04b86dd2d120c7415483ff0f724cfc0b881cf04be15940ac856f1336055c0d38f5d16be2dac2e59212834f07cc33f88090bfa069c59481af1f75069e33f915104d245e20abc62316ce2d7c9208b6a808f5af40828e271d2654ec04e864d03e9010600387b90082011c09fc17f27fa0df2023c04128c200dc00e80070f3a1e643dc879512161014023813f03ca03dc06d80df2d6e5b84a0f899b298e2b942fe8aae827f0074003879d080a075401b8799001a0104b9f81270f2a1e0448595ac80cf0274b529274808f001c3dc890b03b64cf2020c037003a001c3ce8799001a1ee43ca87811216011c1ef83eb00820aa41dd80670aca5fe409f817103ca036c06f84492d125b849f082c12ee201b4144899b02ae069c0f9822723be0694823905320d20d0413442278e1a17f42ff81a52135069e89291190bf2447a09fc03712160074003879900ce5fe42b280410776011c1f587950f0246d409f81e501b6037c22482892dc24f8209fc01d008e0fac12c890b006e019c2b28057000e1e743cc800d2ff2010415483df07a602bc3dc87950f0214fc99f8ae303aa5cfc0d387550dfe043c05f8415097e1934423915b027e0abc0d6806b035e2a5478241ad9dca03742fc926f1d8e35a43f6413f806e14fc5b08bd3155e1b0409f81fb102a230c2e885d3094a4ae496d413fa1ea43941a18f4e817f1bfc12c85af0cfe266c8ad806d017e01ac77285f901bb3f7c86a90e32186208c76640bf9d463e8498d880302923a9c7fc88451fe1019e00380410776011c01b801d0f3a1e6400687950f02242c0a981db0769010602383eb07be0f4c01b801d000e1e743cc800d0f721e543c0890b0d36537c02085652ff207940c1933f2e7e0b840d3811b108e266c1578859155e2b9c1a24041808e0fac01b801d000e1e743cc800d0f72242c0a9925b03a2010403384bf0b79019e3dc87950f3219642de879d01ee1ee44cd806b15ca507c33f4041a4b61e74a6f87950f025aac033862f0081019eab68247010600ac93a4047806e0074003879d0f3200343dc890b0a7e5af4202804529be03ec04d96b705525b84a0f95f9008e15940f385af267e5cfc33f95cd1336043c03695e91a5e02fc06e8067150e07cc1c5813f11961fca09fc0f90bf2434206ec1f11e3218440af8f0e817f3dac85993b313463dda033c06700d602fc026804b1fe102fe3e9931b1082200c5428149035e4032035c70d0bfa270a033d40907164c6c3e78803104201840a48f0f12ee3f22023c15302a2073c06e404583d607a40a9973e801b12b41ed876b080a3434a9d4007803a242c34d80370f76185403583db2d7a001c023815302a200341fc81051c4e54ec170809d286e27b401a8445253d00363dd8615008e17dc0068044808f0f6cb5e81eb13c2537c1df94371c4e1c9c53d400d87b65af47cd878706fe054492d800d077e50dc16984050e3e5104a82400dab92537c0f482e122a6020c686849b097e12c426192790492096435c863700ce003401d803f1f4d0036036915b0dfe00340fd915f21ae1f4c3f49119008e02fa036c31b156a4832006c81710f220643e9800d05a1019e12c86ff108e196c332813f00ce06b403681fb216e4bdc11890ca835b0e0c8aa826d22f901b640d888900da140a033cedb04b21bfc033910d03f6205440d886d035a2b4c8cd91eb016245ca0d6d2ad086e11948fd413f807600fc0028fa11562334c9e78fa280cf3b6c37f87d3103207ec1fe8ec7221635a421f404587b61eec30a805d080a0efca6f81eb24b6011202ec3f51a1a54ec17082992d6101161ed96bd1f361e1c2fb840504b20efca6f86ff03d20274a6c839322a60b8424d84bf0962130c6979515008a017432a87530d42157403382270fa620640fd83fd2231019e02780491e0101763338846808b07a4b5e821b2792294420985610741001e035801d12160f6cb5e869b0f76185401b8007008a0fe413e8e2704822184a1b819500cd0116035801d1216011492d961d2c5101160358007027e1a6c3dd8615003a242c022805c827f0fd413f8e27048a26a4120405d87b600dc2fb935306fe14fc2028259236a0efcae4805d22b604fc3fc9409254201bc3e188a10ffa21b403081ad0bee21d42e141ad9c4602c4867413f84b206b207ac1fb10321f4c026804b1fe90176ae48259006e15949a985f70a7e5324a6687512abe211c10386370b86196c24d805d00da2adc3ff87fd10f220540fd90b71e76432c8688533084d01766f8825926a60174a0481dd26361f0c401882900c2094407a8acf1e7503d6030960b05ce23ec7e940619f9623ec79c405d83f6205440d87fd10520174030814b04a63fc2030c061255a1194a9e901a80bb205c43c88190fa60134025800d08463fb2022c00700d60f6c01b801d02a201142028e27019e132a022c06b07b6001c00e869b0f7617dc30a8045039e2b440ca935312165af47cd878706fe0fd41df839104b2017476d80f522b609543fc813e84ab456c76d825926a607ec40a88190fca09543e984ab128a46848a08f0684ab00ec01c80011b9a54646f9422790122b4c90640f5806e134c12c935329920a0434384590b86126c07a8227216e4bdc86590cf0463)) (q (ReplayFast.packedGroup 6 0x52dcab882cd057a02741f6803d0d361eec2c18601006235b409140c580ba001c062961d1dc503160238419059a0414a5b809d00ba00f4003869b006e1eec2c1879f0e2e1c7497894cb024501761fc8047800e011c02e8ee32c3a4aa202ec05d07d2496c01b961d27f1017601e8037094e1a6c01e87bb079a0fd40238007298a15441398259295a18849a980370a7e088c02e920b0bfe075c0e9822b2b92089a02ecc0d003627ac4f7859e808f00f4003869b001a0174a7a87bb0282050c018802f005202240438081018a49d42c18d39048a011a02ec00d007a1a6c01b805d13061eea02ec00d007a001c01b83f507d2042c1e694df03d2078c2af925b2dba0964373899b04e654e43ba876500b9042e01e80678d361eea02ecf0305d601742ff8fb10342426202ecf4b22360adc01d96fe801b027401e80070d361eec0858583001a017429b933f00ce34e4b5293fd1ada5134b3494e880bb0f6c202817f00b90036003803d0d361eec0858583013a00dc0a486d91a72003438b871d06de4cfc57192f103b2532c20295e929d224b4a264149800e00f434d87bb021600dc8a982e10dae01c4006879f0e2e2b8c0ec93cc821700f434d87bb006e0fa41e683c129be242c022403d800e00dc2ee862728c200f477183f90f7200f49a980370bba001c3139461298a188477185870bee0fd41f4855126ee09cc08582a9077e0a1c4f08159033e0a240878127029222bc78e41498c4e51843108537298a09cc9a98d3f295a161c2fb87f91ab60a7c160843112b20522160c7f905825312143c621039e2974851410b806e17743139461298a154413993531a7e52b43108ee30b0e17dc29f83d10f0e0e4414381cf02b20a2414f82c3021632ca161c0370bba189c69f94611dc60f443c38621072217dc2c38551050e073c0ac8289053e53141399353295a14fc8878f1d08ba3efa160c27326a652b42fb849b02910a7e2ab9364851353141399353295a14fc38b8db105123b9c78e804b0296200c3fe92ad102a07ec88342898912106a143d355006d042e0fd845d021500f601b85dd000e189ca30803d050e0fe4a7a42878bba189c2c38589083209561f696bd13d900f63dc803c84a7012c40a88190ffa1fac3e94047a9d2328a01ec0370bba001c31394610bee011ca7a87752dba0fd41f480f90dce079c2aa81532986537cb5b82cf093600f40b381fb10362224b538fab0342424201ec49b2dba1b9c139877501f217dc01e81499e96443c0b1804f04a5011e01b85dd000e189ca3085f70a7e011c0a483df07b60fac0e881d52e7e056437f810f04aa07ec40a87fd2c26097eaa4901084ab4cfc89193b9044d09264118ec2844f3b2c8608fdd21c2208c8694149808e00dc2ee80070c4e16242c39461080a01740228dd5050e511202ed3f700b9011e01b85dd000e189c2c4858728c217dc29f83f507d2011cb9f933f07a20114087815305860b5416796b71baa056424d848f04ce2fc4b7c8265044e0924b448fef09360564697921b03f620543fe8149203e095481142499b22486c4578d2a844f32fca049689049200f4113825582b2119c129c45d1b4d00f601d803d1e6d089e1138fd884933f5c7a290db2a9642a2115cfdd09ce438469a8f4a844f3d1ca0a8d3521b9011e01b85dd0c4e0efca6f9354808352043b2912f003a07ec40b881910421f4c8fe8e0d0456452a00ec16702c25ca2003c03712160074003869b0c321eecba38227008e01041f6933f0f3a587412484750b2a05440f584db25de1384a078e328493001c485801d0d3618643dd80372e8e089c02383ed049209460d381ea849300dc00386190d361eecba3879d12160074113804707da5874b5e8151048321dc7194227806e2e2492d9461036f07940d3c4db0ac9011e01b80070c321a6c3dd87952e8e00743ce961d121616f42598041267e1e6402383df034e5ee4a638e32834f007401b80070c321a6c3dd87952e8e242c3ce87992c3a011c0e885bd09661594234845502af4f847194047ac3a00dcb5e8405008e07ac26d813f0ac9011e2028d0d006e0544a208887287e1912020c037000e186434d87bb2e8e1e7400e890b07b6389c74996bd081e065401a85bd096613f2003c041000e1ee42de804727fa0074485879d28c21e6401b979b283e11c41184047800e0074020890b02ae0fb4207879d008e069c92d811b2325069e3dc81a6808f001c00e80411216055c1f6840f2d7a1ee43ce8037095a389c7498195006a29440db804682af010400387b90f3a0074485815717121fbca30899b0e1a089c98183e10bf207d60d58e3082af055c02080070f721e7400e890b0d3607d41f59283071204fc4ca89d32fba30420fac157267e010400e80070f721e643ce8037080a0f7c0fa946127fa103412e8471260208c63438e3283eb0074003879d121601043dc961d034f0e244e9899a82af010400387b90f3a00744858037095a0f6c7138e932d7a101420793a3032a294401a804702fe5e7c27e40478f3a1e64023840925e21d9c3224047876216f2020c0070f721e543cc879d0f020074485869b006e01041ff83ed020a5af4023804529be026cb5b82a907760c5c16382bd2dc2025c32c9689251a1b7433f81f503ce054492d899b24d627b407b847b0ade055c0f881a683eb001c3ca87990082) (q (ReplayFast.packedGroup 6 0x9cc1098235045a0afc3a981370aba116434491088003001c01b85e70002002eb0e922a800300dc29f80070bce17dcab982030c2a186400085230ace1d9c2b296d100f2002c3dc80c100fe0fb4076407f8bee080c3dc86150c32002c0008037000e55cc2f385652da214fc34d85230ace1d9c03c80c10c1e16a421d8755018a26943c282d7288601fc10e8a7101ce07544ca8405019e0a541b6808919fa52744b8948916c5039e0f583d3293a51d45b240c1806e001c2f385650a46159c3b389a50a7e0bbc03f83ff07da4adc0f5842901fe0c644e28e3280ff114c3a489631be2183c9a98de900fe07542028e3308da4e9a03fc46303d626741f5841104e601fc3ea85331e7d01e62cb96b703ca07acb0e94b707be0fb41f5808301ca211c12c8263282601b403c80f503f600ec01f82531e2d01e6751825901ba3b942e888c5118e0304b37803b1e8500060058007006e185430c87b90bce080cab985f70f0a014c0a9925b2c0201e497380f70c1e1a9435b86ad092e1264412848d2f16555401a808501ca0c7c6868235041e084c21982592c821d4c8ad8ae500da15740fd8edb102a20643f287d30002546474d4079800e00dc00586150c32179cab981cf00f2039cb6884ee81cf080c029803702a20744ab988fd019e27b40cb81530bce269429181492b0e5534617847b0ece039c33f414980a600dc0a8820303a255cc47e80cf089227b203cc2030c3200dc00395730016074447e925b02a201e4bad849d085101e692d84570809002e00380370c2a18643dc85e7134a080cab985f70a461e142cb853f07f20fd41f483d12d7a580403c81e703d603142b385652c3a5adc3b396d104b24d4c6f8894d27da19fc350806d029207ec40a881911861f4c2e8800a829301b46f88259057501e61018037000e179c1f496bd0f7226941e883f507f2185430c95730bee14fc0a9815124b65d6c91d8493093a065c0e784f309de347c05686af2da211241038079021a12a416d40798dfe096415482cf296e5204041884704c6504c036803d03f601e48af90f91e8243ec87b8533074d01e6a4086ff04b207748af81370fa201e4b3c90c6826f457c75f403d902e206441087d3009a01242a08ed12a0e3a42003c0072c4200f2088d5af13d20e7422780a4821700d45289842815b57f4af684ee800f242c003803d008e1a6c3dd820107f602b408583ef080607fc0f780370b2a4d649fe807708ea1124238943f19de40a46d88f95037e5adc69c8d1d113a2c0c0a4410b80a607140bd40ad806e17c401b8007008e1a6c3dd803d07f6160c1f784030222014c0de81c50216532c2779595014a5e6425a846f0f3e02b421a871700662f8a088c201006e159406284490f3e34e436b8fc70196042444e8d1f037e34745818568821700dc00380470d361eec01e83fb07de100c20081c5026e044408484692b2a042a088c1c50b0604443c082010dae1224282879f099a05bc38b871d0c36158ca1284d90cfe12ea09bc0470d361eec003803d037a34740e2805307f6160c088878107de100c10081ef006e5f742778d1f08aa112433f8d59263e052490881ef02b2227409b916c82b3266c0f794572e022e0c36e821d04ea084438284fb161505268ed91e5026e4732085c79f0e2e1c742b140c58e2e1c742b340b19cd20f1c83c4047840600f2022c75d183500f601b803d008a011ca30925b00bb17c40db4047800e0114023869b00ba1884a7a94df079a1eea02ec007008a53d401b83e90f49011e022803d000e00dc2ee861f008e53d492d81b6808f00dc2ee80451eda001c01b85dd008a188401e83e903d2141cb5b4045ac3a00dc2f8803d008e001c77196d7006e1a6c02e80b1270e591c25a84fd008a0f6c99f97b904ca07440ea83eb07da060c3b08227035e097c7bc8f6f2e52208c74f4045adae5af4062973f008a054c293823a818b48c4a1b40b18e2e34e43dd405d8a0e591a023c3e90d3600dc02e87bb0782011c92d811b033e17c44f0404780ba00dc25383f5006e1a6c01e804700ba1eec1e083cd0f361e5c1f483f90be200dc00394c50aa209cc29b933f0d361eec01e8a691336031437e810b2de6091c11180b10bf659ca085c40b13364ddca628537267e1e049e480ab0c961334237843506ae0bf4130830b2a8101761f4803d006e177430f805d24b6094202ec3e9006e177401e861f0d36011c1fa83f9000e53142a8827300ba0aa41df933f0a6e585405880c5839e069a058d3772792428c04782eb0571017601b8007007a187c02e869b008e0fe4a6283f50aa209cc95b83e926ee1774b5e87b907a20dfc3c38391032a34140628565039e44ac23b810b21460e3c0a4927d0ece1a1c13d82fd1c8e02c43f68b25160e2c54147821f1981052600390a3007a11dc1bf9377298a00dc2ee96bd14a2081c0588e470a1a40ba058c2732a5202c44168870821711dc0ca8391072606442888ccf205e0a0410d803514a25d2493e87670cfd031601b85dd0aba52e202ec037007a187c2ee87b90e2e1c742b392f102a601741df819f015202ac38c875309b24a2202ec0370d3600f4023871d0c3e1c5c978871b0e32001c3dc83d1072650a43a986432255011eb2396d7079a141c3dd403d800e00dc023805d007a53d492d83ed27f100f602e8007018a56dc7718047020a) (ReplayFast.packedGroup 6 0x56a2003c0070a8e182438d884f0b85001e00395e507f21824b81829507ea182415e849b0e5e1c8c2b3815f0476098c12a85f703fa00fc35487310e5218c4319871b27265b9c9c4808b2c1208d43e18da71a861ff46aa8d251b6a51fcaea400787f21824391872f0e621c6c1fa8007143a4ad4b22800d26c60d9c12480472bf624ea124d36304761cc41b3826304a609542fb81fd007e1f4c40c804703f60922006c3e9143a07a2003c3f505760afc2da862f0c6a0274656823b0e620d9c13182550c6219fc0068007051e012c69842bf8c120af6b5b95a8857718249f483e913c10ae65ca8a8f074a30fa15bcd9304da35d2157c1790e6218bc31a946106c651ac13e974b13660eec2a385c4854f18bc3188a4914961d04527413984e204e2147c1fd007e0a3a14fc2ad0562335a14ac62f0c6a0b3c1ae8246851f4c74144c16102ce340a05bc06526a1013e02780b71ae10a1e299842084931cc41b382492bed03c60328d4b01e23352140c1fd082a1a8c31a827f1af5098e0328d5501f2352a12fcd6704d235ba11dc23b1ac609bc6b2415f9a4e057a120c2411b1e355a027c04f009233c212ac1fd08c2118c6da425390d65862124c1fd082a354a118c2311aad09060b581691a9908ee6b18d7682bf355c0af8d16846b01340258d1a8463338c0d88d98845b314467c8d33035233ea115c86911e233540d58d32845317dc2ee80c6844f01dc038851284475004b1e421f8a1214147ad421b84e642d210ac02500e604f2109c20b087905de0bb83792f5508464dd8260840f01dc03a922c83f3000c1e585f50f75077e17e86711a9d075e08b8b50838314bc9b982a6836f1f6494241ad8792000a0d3c4612cf5049e39681272ff5068628596ec831f2c8c58c8575163901b6036923e82ff57bc66a8d51036633ea0bdc08901160df20adc15b066e06940d78f2682b743247b981a120b103a6074815b233e437a030c4590d0a01820b7c3f702cb4c0c0d881a51c39058ea21932b09e1056646b89e880d301a421c415782ae05840b48fb482af447c0b28f4e829307cc0f8939680f301e4294413faeea0e6209dc29927ad04de224847a820b2be41858b4a81ff56d459640ed820a03b207ad4d5033d03b604b970081cf4c848e640e582860504040968e819f0fd42008ee2818b03140b391e6818b43840b18f4a818309e40fc40bfa36241b40d58e5e81770fa4954407fac02608440040458eae0112036c07f00da389203fc1a50362384a03cc863035e5c3a036c1ab206901ae3ac8c1e80d30b9c4194067a35620d48c2406188c64752020d48f09ea04ea01ed3b90fc6085201bc273098d007686490b904923f42003cd1719f63534af38d348007001c01b923d006e001c91d801d080600740df8007000200dc2f381ff0402000c05d93fd19ea13ba001c007007a000401b801d037a179cbfb83fb037e000c2b2833f0082510cae84041800200740038037007a5fdc0de85e70aca0cfc20087952da2148c2b387670f325ae433f8f230d3606640e0899b07f606fcc0a85a9000601043de92bd160501061579271069647a45558041098a17e44dc40419fee3d447b98d3522f5007600180072c3a007401b8061008212747b18e328083000c003803d2c3a007403083ed006e179cb5e83ff00024adc4cd8241008101860308003003a001c01e961d006e179cbfb80012d4a4ff4a6d813f080a075424e84ef089208c2030c007006e00f400185e72c3a1e54bfb801d0002266c0208aed080a12740e885652da211a40ab404193a60e2201ec00100cd0076000869b0f3a1eea001c007006e000c081801d25ce1ac4246401d8006001c000869b2cfe16e43dd4003800200dc00385e70d361eecbfb96b72bfe580401e80032d4a52dc00e403da4b658740f24003800e00dc91d800700021a6c3dd80370bce26944cd97f72f260aa4b5b87950f321e7429f8193100e52dc47e808301ca0c7c68681d107be55dc12c856509065b444238263282601b405f8ea3055e000c3e187fd007a3c140208fd924de018486e88231d8d01060d78a94807b3434b5b87bb00d606b200ec48d25cd000601b80072ae6179c3c28203134a1ee40009031031e1a9435686b12c3a01fc00e803d0b0e162412a80411dc645ac1f496bd0b5a08d41168689225501061018037000e179c3c29573134a1ee400090310d4a1ab4358818f2c3a01fc00e803d0b0e5adcaff848d03d616b404183e929521a24a22403d8c4e13442b2401d800e1e1401b95730406179c4d287b9000240c435286ad0d62063cb0e807f0326599c0298151039e07442d6820700f2161c30f94c32e4a156c4f6801d22d60434254401d806e40c435687852ae6080c2f389a50d4a1ac40c7961d00fe0aa40c981830bee123447e80831a1a0b3c02086370ea61a245008f232bb60074a4086ff00d207ec904803c80d31bfc88090ff026e435a020c2a9006e063cb0e81830082007600e8069278a03047468a5d1e8103060b190e0808300dc0c7961d29021bfc15481830bce165c29f80410dfe44040ef8d4726361f3c463882104521744858407f87a25e2c7714079800e00dc2f3800100a616b40c781d1039e587481886b10d5a1adc3dc89a5040655cc2fb87850c4e0c14b238ee317a24ddc6f883f507a2531437e83030aa20964154916b0fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x11c1dd80992c8a030c1f78063252e4b94a69824480c7011c0618099000e00243da865f02ea3e6c20083bb2c8a018c00687230e62372c1b18d9f029e0ae204cc0470f3a0eec04c9809012659140068007016e02f6b318d5e816f361c6af8ce90d32367a04cc0932c8a00240038d5f018605a2049c009001a001c391872f0b16594c235816d0ad9018e004800d0d621cbc05e4047800e003412485be801300242018009008e018c1dd80992c8a02dc6c38d9f053e1cc41dd80b706d2000c049409987761cc43178635069a10041b282472c8a361c6cf8d6b1a2a350c15681a90125018e004800d000e1c8c3548dad0f75011e1fd8009801a0024023809900c605fc06983bb2e9612dc11d40d3808e018c0bf800d00120264398862f01a60b141b28cff05be29245108a4f1b3e050cbf840d387fe002204cc6a90d62341c99d974e808f0024317863528d6018cb22873106d207f420a809908326024116936f07fe33fc49d80468133001c006800907761c8c35493f30f75018e1fc80098d6618bc35196450186018c16e817f01e202dc6af8d871b3e0a7c562829f03fa35ac68a8ce9268609bc004816124ce10743f04093a6862882031d6450186018c04980b70776001c9da87ba812759140618d5f0d661a8c16c800d000e60246c38dcb1b3e36ec6b58d15055a17f40d78a2c80c7030cb22800d000e1c8c3548063016e0eec3dd83eb0f61018e06196450e62357c1b4806500c608b46cf8d151a864d0c5f24063813a04aa023cd9f1abe364c6b58d151a860194144827102250036049840302be59140498731001a018c02383bb2e9660241ff83631b3e35ac6be967119d1011e0318093001a011c003815f2c8a034c090974b2faa135c027812127f60ce4120845b03fa00fc18b8d5f1b265cec03282b72cf5018eb22800d09ae116c049804f008e001cbea815f03fa00fc398862f0c6a000c19c80d306c60904a35974b0456362418b973b056e074c031967a801b011c0af96450126001c0fe84151a1e026406982af0482357cbdf82b72c5e58e4006412186121cc41b18d7d054d034e1ff80928133057c04987310006034c1dd809881a7000c023815f01261cc4317863503ee08aca3580d2808f057cb2280930242011c09c83bb2e9612dcc04823b87fe33fc5108d9f1ad6050e1598ce88273024c0af812106121cc41ff8365058a08ea023c09302be04e41dd974b0242011a09cc0070126057cb22813907fe0b1209cc1fd082a343c09087310c5e18c41b483ff19fe24ec5238a4f149a29245258d5f0a6a01941448d151ad604e46c941218e6218bc31a800302fe51ac1b440938242050c2e38007012607bc12984f92faa07243da960d0cbe12444cd86e128ce1e9a129c14302420eec00380932fd2151c39781c32c75024e09080070286591412983bb301203c426b97d50f3a171c0fe803f0f6a197c12a840503b2361c6cf8dc31b2633a46d98d4330b222643ee809284ab07f4317836d2c1e357c6c38d9f053e2b143708d6b19d218e40d8876f145d094e0038143024259143ce83bb04a6594c0bc96af02da0214b2b8d8730b25292129d64d02d305a4a5095e52cb905a60fe8d871b76370cb1c985902d2252c9de42458c6218d41328d36846b11e4b2941f7800e57942a394fe828704840af83bb0c5e18c433f80b70285057e3ce8120816f1cc43178635016e091a0a1c6b30e621a8c1b482d90006361c6cf8d6b26860ab45104121800e16fc2f687ba81871e7400385bf07d21c8c2f487ba800f186400340bda97e16ca003c615000d02de1408364801b07f401f80b6800f1ee430e800d02da001a04cd74b01a5004e0fe8dbb002633a2003c609001a02642a380070d621cbc31a863302fe094c2e185b31a26048401a808f2c8a357c6dd8dcb03ee33da006c0990c1202f400686090a8e1c8c39787310e364ad42e140bd8c1202642a380070d621cbc0bf85c30b66030cb2280bd2e96011e1ff8046817b05fc0af81fd1b3e357c6dd8ce91b0e0ac424f80bc8187151c39894552a4a0ffc1b2409981321824b8186090132001c12a81fd007e1c8c39786b30e621ca431786a30c6218d438d806302be159c06182450cfe51ac1ff83632c6608d415b87c30ffa050c0a08089021e4e246918d5f2c2634c2122c0070132579430480c30d661a8c16c960f048a59146af8d431a6226346c942458d66182439787230ace1cc4af2839f0bee031a061d4df2b51026600387230e5e1cc431786350e36026450e822d0c124ad42e1849b01860c24a35836907fe08ee67f82a68187287412a81fd082a1cc438d826304760d94b228f23018508ee1318a1d04aa07f4be7964506a6030e6e18d5f1a2a0a1c6a1409984a6001c12a86b30e6218bc35186310c6a018c04c80c3061219fca35841906d20aa41ff8cff2c66097c11d82a681871cbc3918007013218242b3809d04a617dc35486b10e621ca431786310c6a1c6cb22828f06ca0a54122808b01850a560fe84150e620d9438d8f2300c600fc39186b30e5218c448380852712367c6af8d152c2206bc6d5428fac8a018c12982550bee07f401f862f0c6218d4ae6823506a61f4c40c81fb2819092638d884e82571accb0b812a8477357c0d78d148257343448340998e5e1cc409580990c1256a2023c73106d233fc51f400dafbe) (ReplayFast.packedGroup 6 0x330c35f806512060c8c6388c18829f2b342cc8b268287315cb7c8cfd0f81050619683bd1c4e31641ed8191286e04ac4c3842d09f90486ae980132ed61bdc07c93ce81b71ce43a18c9280031edc00085c32da2036c2ea814081b700040a785c302b2299cb6884150c12299409089251246247447488a724425954249975b09da1b7437687a725b2050c06d899314d60f5451c40db94f2036c53f415999a2170a0abc75714c504e635f8b17282204e20a7c7b7000218242e185f7056a5b440a0c5230aca4c3ca5140098bee002209cca2f0766293209bca41144a0ea4510412bab82056207ac92b1789036eae985430025035e1ed8c59077a065407a40ab82d20f4c4db8703135a02ac95e40bd8dc254bcaa840138eb2600a005ca5b0b9e2962000c00700160004009816d025a035c2e186090f6e2a845518a771506048428d814f124a248c54c811711d2229c32b880f06a22a3450084830aca1d5454e843b3005002e000801302da170c2ec80bd001615941958a650876048449288e911f2298205ec12d14ca048449188a714c629644078a568003004c0b685c30bee182405e8cd10002031c29185490ace15941958c250eaa10ec027892511d2600c60f40bd802618240b685c30bee1e846688001056a0cac29185670aca1d5421d80bd0f4230745e494752eb64d1a05ec43b02da04b40278925123a249c474922110224b6c1e981e7030602f447c8bd7178a2f9c1d7851b0372304c05a93ef158d02f6bad89b6809f554409592c28027004c3db8a67002629d402781170b86035c2cb85f714c602f406d853f14ca24f439c8121124a248c48e88e911b6232491098012bbe295423f84830272298206dca6314ca048448e92212bbe11fc09b8a6109261bb427695d10896114406f80db1ba608bc046837b03020d9c0e782330e4a50f205ec5d90b85013e00987b714ce170c06b80130c1229d42cb85f714c6013c6688a65127a04844928923123a23a446d88c92442600452a80bd0a7e148c09c958514c104e660795d3128e5dacbae95b302ae09b43d485d0817b048448e92212bbe0f4c49188c9115a229c3ab8a59026e02f4249975b0dda121c27685170ae6203cb71843b0a9a051422181e70686294c51a8183148504deae98a570ae62962089c3431f2d02f65258bc5060e5d6c51d401381ae170c2fb860919a20004063832b022602f4b5b979303d20f240098221032e064cb2c80ac82270fac1f4835b19b9004e18b83c927163f0c00940bd9c660fd41fc92b70a4613f405e9591045e04dc04640c981965bdc04180c881e3124cbbd40d78b86044c304817702c21edc30485c301e25954370814101ae04e20a0c1412c3a14aca1e417782da148c2b385650ece11b4343922b010e52fa0b0c7b702bf17dc15a412b875e3a2206bc007022e1e141de812b065a194c06b85a7297e16a439a97330ed2191c331819c829f0504b0e852b301504ae67283e919e5044e2e18cd1029e044c3db85c314ce299453a8121124a247446d9221003e0c24bad923b09fa127498581970326338433f80e502be0f4c09588d9110a08dc9c1412b87a204ac0bd840482bf007c184867f108e1b5491d84fd296e338414b97c8822717646688001065619fc291815f2eee044c3438197032611b494f93ad185d057e195867f108e148c1f483f5256e057c0cb819302c2073c27e8d1f11b105a6aef9305183505862b385650e4e37844e2415fa5ce079c35284970932054c46c414f8b8633442fb80c70f6e170c07896550dc204e653281392a8604820a1ca6d07aa28f209cc0f114ca048449188c92eb633f452c89131e65044e00381170a46333430785b30906044a095d3a71236101206bcce50b4e16a406b4121a5861d0c39c8a8081af001c926819b0f7e570401a87690cd2104a064d6b70192032c17e802b01ad044e423848c81e32a845518a8d14ee0be454140e5a60a2982069c2cd2ded030e0bb95f8802b0ea400a40bd8bd636da05bc5f713ed02662bb9834812757f4af5400d81120032035c6132fa901963ab806a80c71bbc180404f8e722e3a023c6c124fd006e9e481e880272a5c4c4400d81164bca004c5db0569001e318862f0cfe3724391872f0e6218bc31a800700ee01d401280090026185ca8894ed28b600341dd8243128607e41b48002802700343ce800700ea18d431783bb04860024398801b08020d8c001400d8012001c10380570046014403a81fd082a1cc43518635008e100420183fb00060d8c6bd9455029a6152004c00700e601dc004804f0fb6004c1dd80070012013c038802324ea003400d4013800e0024009804f840e015c02987230e5e516ca898d23017a27f2009c047000e008c009814d0019011e003862f0c62255c4aa894f12a2006c39c93db0eb215bcabc400d8012001c039807100ea01dc359873103f208ac09f800c80376114103805700a630e44a44013800e01442a7400d8b4a3d6a004c6a9000e014435880570c1213da003c0630806030cb22809300c6002400687230e62011c1dd974b000e0ffcc04824106c6372c0a7932f2f7e013c22d82b71abe01940fe803f0fa6206498e81fb0bf608c2003c063008e0eecba580c32c8a024c004800d000e1cc46ae809904820d8c0728d5f2f7e0adc606801b1b3e33a40d8801281330ffc031c0090c5e)) (q (ReplayFast.packedGroup 6 0x11f40c194e103d207b401881ff02a90136a5883e32f1e010c026813681af0edc536404d82760134a5880d717f20a345fb40d7809a04ec0c785f507c65e3cbcb828d0dc61b0c3aa813901ae306a146c3ad06161b8c362418f8bea0f8cbc797970eaa52c49e3804d0276063c37186c30e4a30842ba8c1d180a0a34a51885f122a29940c1876d07561c1c477418f86160aa42e4818f184215d48d282cb2431063e18586e3075a4b8a09dd4b107c65e3c3db813a809b52c41f1978f0f6e013409dcb2516422c8c0c795d2809b52c41f197970eaa5e3c0268c1b183a2fd435f813a809b010ca5883e32f1e5e5c09b86e30bea1d540268c210d7e04e406bc0d71249081e0018a6282731afca9f8a6281af23a446d865d1ba21bdc21d820717b1013602194b107c61bc4bc797970e4a04dc37193c70bea1c9c0268acb17f226f42ba8139122a23a446d828d2ec65d446e8893f049610ec5ed84412b724a64245848909f2374c3458c0505ce035a09cc4250e7e2da41e48138851b23a446d97511ba21bdc21d8bdb040f13e4adc41398aea1fc438084af182d013637186bf0e72251c961807d2ba60134173824d12460c3c2ba857d287223244d08d7f2eb904de5e2828d1779035e2e491f0808717d437883e70982566c986978f0e4e1c943db94370086264409b80d714c504de378930d2b361c9c1f387b71336130409b94372f1e0f9439c86bf0272060c1cd8c590746000c3c68a35124a236c53095d30b3228a209cc6f1261a130409b80430bea2644acd872707ce1edc4cd94372f1e1d54392813901af035c00141398d7e1ce4961891d2622081a021c6f1261a566c39385f507ce1edc4cd84c1026e50dcbc783e50eaa1afc2e0813927a20ef49e0828b03060a5c14f813b0d7e0a9c27d82af00860a8c57f42af96962aa41db86ca854f2b7c63483b70b924792151c6df0c5a13ec02187c515f1010e1db8042853f2f3c153829f19322d141518af0854f325c5a18aef05471204644429f89f656ca14bc6bf146a0a5c103c20714b10a5e45e88bf124e4b0439c8a9314e60cf454d4207852e04ee2ba8206827350dc0018139123a4c4409d42979526580c544413b94b629649c78a54812b082c04a41378de24c342fa83e70f6e566c393899b286e5e3c1f28a65000604dc37885f513224c341f387b72b361c9ca1b978f0e4a035e9e883bd27821a9c151813b1d2616fc1de8489099a246427b805101ae122c4c341378b822f6c9e0818309f630142408137168e16dc57941378b9218ec09b42958b9622f4499878b0b350a3e0018a4c851309cc37c428781420382140d301287e5904817427788ca05ac3e8426f800628d2131c5450bf2161212fc7d906e5096e19c8002825304a4b9f42558bfe470a129c5fd0bf646ea124c30b2915091e376930101564bf4894422b83123d7c6c0870b0e2622fca0d869d0d2a0e3209bcc73153e0cb41de943728ee22e458040118fca20a400880d081db0bbc09b40d384ee08aa04bc0ed012e034a122c4752981090e029937c8203126c20a96d1094211f427b810109d909061e184ac84771af43ae92df2a66402a11bc52318d64b9a111c223056908ce39c87572f4508c60008626845f14642e5833a845b08b411781ab20b63f0475a882320a1019e02a897900d21004033422f9c9a38046ec88231c8508b672d81ab20cd08ae3f18db8844b28ac5228a91044a509a111c003099e031a110c7591bc504de09b85aa840f1ce4acb41fd94ce07de52983d51469075e3c482ef026d00d64ee97a90069024e293825b0125074eae5836480871b8c02140018f720002093c8db0015000630c8000800f001c09341b9800e075a0cec00715d1025e003809681db001c076419b800e39d20c8c00722fd06360039820830b001c77f4181800e088a0bfc007280105ee003973482ef001c94940a7800e029a0b4c0072ff50586003895282bf001c0c64159800e192a0a7c00729e1050e0038d208143001c0504141800e1352094c00702510486003835881eb001c2ae40db800e54aa055c0070d71017e003873480171afcab7400586f20dec5cf40018002001400585b514b5002e3db800514ca182400280010b6a295c3a18a670016507cb7c8a3514c61afc9618925123a23a446d92212bbe39dc530400bacaa002c9e5404fa9be5e6a002c7b7000216d40028c05000a036c0af80010282013c499892f11d248d42ed8bf1008a000cb7c8b25184230745e488f903122fac9a38a43124210ec39e896f07460c8c2b2836d0239013e5f880452df24d3c96d4005800216d4027883900be057c2ed804f000216d406d8bf1107e050437080050f4d013e000815f01b616d40a080ab125e1f1c02740ab8bee14fc2ed8bf1008a050c002cbf109365be402789231192249446d88e9000602ac19c8005164203d45f340058e721b8435f95d3128e23e460781212ed65d74135845f0dee001407c8d7e828300040a0815e82874f2c98a87cd11a606940d48185223a445c7a684652aca05b47ef40db81b630920a0c1410005036e00080db02be16d4961892511b6050c6438cbb0d7e283c506849b0bee2fc465b86df2ba6251cbb586f70af6053a0a1c00102be050c001414f84d615e42c7414397e2036c961891d124a236c49185b5197a05045f6851902865be40a786970792) (q (ReplayFast.packedGroup 6 0x1ee4532421594c215bcae9417388aa05ca026c6090c32187430a820c802b0054026420f802a1eb2106c0150461075e00a8236806b005401a4005802a0012000c015000104ae00a812a831700540c5407f802a01fa085c0150215070600a8d5883770054467400f802a003a0c7c01529d505de00a956082cb0054760414d802a05da09fc015173d03c600a8842817b005463540a5802a24da048c0151001023600a832a80ef00540dd4075802a1a5a039c01512e901c600a8ce080cf005466f4059802a194202bc01510ed015600a8c7680a700545f14051802a2942023c01513d9009e00a8680804b005494e4023802a0232010c25304aa46fa00ec7390d7e4b0449188c9124a236c474862d0dbe251cae987592ed65d7400e82890dee05ac23e918911da20a4172820d049d007636f98032b1e1bda00ac05100ae005427789430006007419685f50122005402b80510f760f140c7813e803b01c4011801d24ea01cc012802107de076409e8046804300841fd80f08043007403a807100420c844a1802324ea17d402a802500a2014c2f5819f01e21004033822d04c20eac4cc4021802a0f7c02c401d9286000c028801d079239c200ec943000602441e480a5029a0fb41f580bd02ca26f400a805500a6014438a8027133601cc03b8593156617fc00e802082cb17d4052814d017a07641e981651382250c048899b0b8e08ac2f589a6831f1abc35b84f082cb250c00180270122266c2e380710046276c4e4860d13b253944ea857528de05944e896e127dd02f60a683d3128602f41d78998817b17d42e380bd1381053607880a58bd6250c00183c907de02441538403038607bc2fa801500ae01440b195ff091213c436e8943004e266c03980770b26269c10a81d7161a33f492089c08123250c0488003001208a40ec860909c502462fb8027128617843048222808f250c028805303c60fa43074027802a014402b9562802b01cc038807500ee024400a8027008e089c05285f12fee56bc0c78f5a814b009c2f880912d79011e3dc8014804f011c00a80911286000c12182271336009c052970481e301cc038805100a601d403b81e32d7a17ac7ad40a5802a089c36b84891286000c3c0809109f2015c02a802500460144029814d0b721e740cf82152b5e0dc42e384dd03de100c20080ab0c0a0bf4153836106ca0704466822d047e0c8c393820f19fa19ec032899f04f62402013c94301220054121899b044e000c3c084f900ae00940138051065a138c1e280f1254a1d5405285c703ae16c4370828c8487000c2fb80c70c32138a023c0150f6617d40234043ab165a3200ac0150122250c00482032d7900262f08008802b26f4021801509f2015c02982430c1a276c4e68d79139241bc4e3424392860ebc02186bf012213e401280232aa2249c3e58243033e17acb5e829703de266c0eb86068487024427c95af0b8e0dc44cd81ef123d010e02187ba831f250c02b805100064f4468493c0812313e4039807100ea01dc157818f044e0a8c0ec80471286000c24480572c4a060c1e98199052e5c5c4a1899b0122287c4ed898113f61afc3a1935c8123250c12189e513f202444e34243928641bc4e4897d1256280a0c7c5f7055e250c012802303b20f6c0cf80c7031e090a157c3ef042a0fa44a1860f29ea12e4aff42a780a60144201806685470f6c7ad429f87ce031a14bc07300ae014c03b85e70b2a1592146d2530f4d016602b805100b222d213dc62b0c5a2852107ca1113960f544bf41e9b0021d5cc1b41d783ae27d42ba89e483af082c2b889fe82671af4099418f8c2648f202dc6cd00b628d20c2c757275505ce0c2818f18fe05cc9ac943e831f50fc9ac85270e3a50fc98087670dda5dbc0c784ed283e035435289dd041e1964b99418f8e561c74a1f93010dda5ccc70484890da613dc05582f7048d0616a1f8479260209ec3b386ed2ede16245cf8cec8273464c0f341378f6a0052078c7950b7214b402f40d78e724e6c9138aba809b045c442805e808f014402b95fd2b42089a00ac7b713360f8cbcb87170bea5e3c37894b10f6e010c3c1804d05c64e1c07180d7031e011c07880152052601c06c97b10116021c13c92710a2625b424d83fb2aa606140eb80031cda0d7c77b40158bea0f8ca58978f01e2038cbcb87550e4e1edc1ff83f908060c64bd081e912da572c0c180891c120d94ad0928129320a2c00a828f026e2d92078c0e3257a5f749ef8403011225b2023c5f529620f8c378978f2f2e1c5c026938701c6063c06b87550272331c6548b010dbe0a4414680f126ae5f7465c8c7306121724023428d8bea52c41f1978f2f2e1c5c9c380e3031e1d543db828d1c1225b42018109011640a2146c4f90dbe568421d8e7f0cb904e63bf81391839063e35d8ae1238e4d5c28295a112324aea09cc58d11ce23dc07181392ed60a2ca1a413b8da64aea09cc62d0dbe163447288e711d623dcbaf40d7809a4e1c2fa83e32f2e1d54bc78043178a1b7c06b8ad918aa1b0c2c688e711ee3694bb540d787c65e3c5e293870bea5e5c3aa813701ae2b5a09bc6bf0e7256342c640d78d7e0f8cbc78bc50dbe038c2fa97970eaa1bc4a588c4101ae5544492891d11d2236c9888137189657444c784f908761bec33083091bd504de07183e32f1e52c42fa88e32c06) (ReplayFast.packedGroup 6 0x2fccc168c09176e031c52f41fbabbe30520fcc00314bd076e1bd83790045073608d83f304fe0d920e5c80b1dbe0b9c77441bf84f209d41b141b98506360a039c15300e5050e0018a3e814f0a840538143060506ce8c68273235d06be8a2913b068e46c2079c299036603f414c967f04060f6cbbe93e301e616fc0d741b387de0e720d7c32d06660cd40818299072a59fc0df96b1029a1894958870504dd06a60748ee5156606c47288e051bba551c72241a7867e13da07ec1a9034e03f40d6c2030f7506a60d48b32835701343dd41a9853226a416b950507d60e620d3d44307ba5edc9f1400fa47a003a0d1c4fb14a905fe0598a5b0dd2298c39c92ab1b5d05ce22a81731af105d69c38a3482cf0c34187931a804f168c01340bba2de465c1748efa816302c405d414b8d7a08920a3c1af12f504be1e6812e8247089c488411982b20a1a088c5cb045503f63c3849481e74efc00f40ef8f022592069c72d03710036042800c818717c408840bf8efa4b1205dc04714a502e65298a3f07522992058c0b1075e5d62058cab9076e2f2204dc85d1df1011eb1a8a6480733ab409e802f2d0e0a5a01ac03929be06b401a803929be5adc04d80fb0006045c02380bb0172079c10180b12106473480b91f303523e6405f81c106f208e4aa980da817f141409191ed08e2098c8f740b18072537c01a8003017602e409b81e703fe080c05f945f01623f1484f80e3013603ecb5b8c11018637542828123212a11c42fc90988187068c2e485cd180d02c601c8035000602ec05c81e7040602fc19c809b01f65adc058901123ca030c0e0826706f2051c8d840c38a0a048c8ed847104c6478205cc1cd0bea02e205fd6b72cda17b40e680b881630e0401c8035000602eca6f833928be02c43d080b9039a080c07187a118222efc2e5902b0806100415940b9a9be517cb5b809b01f653d40f38229017102ee0e2816d29e902e66ca93f9045a048a058c3810072537c01a945f026e2f2a023c0030072537c01a945f2d6e1b6c07d87830f0a35046d18eab1b3a0e040e681c5040607fc02393350c51011e6e387850e561c8435a8c3f0ada159c67a84032d2d00d6001803929be0f24b5b86db01f6072c0f081db07be3aaca7a8489016202e4b03941f2b02596401a856509da05e423886af10f6011c16c4035ad6e1224a6f83c90db6026c07d84e9252205fc01a80c3052d02e6b5b84db0a0e1414b29856481635adc0e5848929be0f24a7a83e3013603ec0d585f7001e3634c20944c807302ec01c903f0162000c954835520da059c1ae904904e2387c077833906e6214c40c81fb0bee0fa405c81f9213d02e681f8d410b8e17ec0f390990232156c0af403981a6000c058817501fa080c0e680bb213e071405f8fc500960ce470f803902ba02e42a585452122426426d8cf51b1a4254133908b01e6069a05cc0b91f89034e00180b1017607147e2853f017e02e619c836d02ba052c4028857250a0dccb4090610172034c82a41a38672099c1bc906d02ba097a05fc40120d902e6136827104e6415482480b920c102ee05f81a3017506ae14f822283470fbc05f40d385e6034a05fc1a30802000c0d181c5041e0ce420180bf03660aac0d59500841f0fec0d1c0b100064aa4107816d0345083e0a281e703f208a410780088347381c0d18fdc836706cc7034147822a057450581468567469c2eb91c4836706ac80840b18c4206cc1fd80b12a9e06ac6fa41b39e62387c09680af036602c41fd86208557381c7298e1f0bae397a14bc33106c509560d581a51c5106be12a81a5035e3cb2144d2d91bfe1e9a095ce93025509ee47b85988483000c53342278bb6089cac2420f809a133a00fc7b904821af42d8820f17c2266c2e5827b2d064c54499935f11b60a2439d863d2e72007a144c20f0782389c1208637052d09ee2d8820f17c2266c12086370782389c13d86d705120a5e1538a808513126c2e586bd0c561b843bd87571b5e1ceca378961126624bca4a85750afe15f420a935f11d2236c97c82890c7a1bdc00f84f90a025a44c01829708fa1214264933929be278c8ae89f0852f23b42cd82ab0a42259c99c427b93360a8c5e64241841e2f843dc824105662f32120c3c1041e16c43dc8e27056e12b41208a5717c2266c2e59683262a24bc97c893311b6389c15c940707b63a4c62c8183052e580c13d8b368573166455e42b794fa0a9e1ed82a6856716c44cd82a38dc213ec240929b052908963ab877b10963fca107c5b107820f6c749812b005a1ee44cd82250b0612b4120940718b216f40c18059041e0a8c2e585cd14b609ec5f742a38dc207a43d38933125e236c97c942b15f216645a5420f8eaa083c24842258f72266c1e083db2b82089415185b100060ac653182af8b9607a2112c7b913360f0411283db2b822a4c153c00305474f644c38c58844b16c43ab83c10aee0a8c1ed95c1073650dc4c3800304490a8e196800314b50a5e0ca8059130d09ee1ed8e930256000c3ef94c909f902560b99424802f266c04a801684ab40e40d48f4084a718ac20f88950d3d093686a85f9219d008601090df21ba17e4871424380061fda11bc75d07aa5e9c49988db11d21afc183873900265d8cbb5818512de0934187823188be35fa116cd8d001d085610a82278bb605ca10aca63042a)))) (q (q (ReplayFast.packedGroup 6 0x1c08d81cd031e0ffc1bd80e32052087c0ef403d81e2091a014c011206e183c25c80f70bfa17c483d40278926528c0c680e1004d008e00f8c4a802317c41018015000604dc059801114b6299c1588a568023004409b82032fee1eea008c01102e604dc00a800307de0fec1018403005228d401e813501e6008c5338a6502fe288a01eca35016607f452a81a30d82277c479922101ca299a014c01102e60fbc101840320525f7404581088047019c00f4015826e008c2f38014804700f40d6803307de0fec00884030be2008c0148063007a06b40198203133610041f783fb0a7e0044ac08cfd00a646e480c837522dd014e2e58c02805f298c015c111180500a6611802383de0fec10181ad006600f42f8878108020fbc008840303fe08040298a6700c600ac1b18365043a534c09e81ed005e00a401a87990a761224034856509b61124a6684e9033a008c08f819a80d301942b793590b2a11c4a13941d183100ae008820304021c9c399832f0662159c015817c80c740a4bd88fc70dea038c0df800703d9014e4cd85f100a6172c5f0873d0416070460093b1030a092cbd8932480a71b84c0095b112662f8447492410ade159421d801317cd00f60d68781022e10041fd81ff0ece04841b28733024500ce9cc801e8057037c0854015a476004429181970f0a00ac2b6844f002900ae1fd84010e4e534c1b2401782ba06da008c3fb006607140e3840300560bf400b81bd002204dc06181fc802300440e281c7080600ac17e8017037a0724101800318b2100403187b500a6026c01e80690702070204dd5411821018e09b81ac802307140e384030056005c0de81c907f610040e582fd146a000c62c81cb162628d4001805303962c6c0c480111d75014e0b6818a807b3a6482682ed1d61004682b906320f609ac008403383fe05540198003038a071c201802b05fa005c1fd8e93026e07f2019c1ff07f61004063402b87f6071c0de81c90806080401e87e3005600cc3b1839704ca56043d18c650286496c3da82d701da2ca2019c02b007a1f8c00b81c7037a0724101840303fe0804019826504ba09e402981fd000606fc1b0872d0e66018c06382972aa613945c18ceb0c920282031c7e306c20984bf48e4080a70e7474986af054a33ac0aa40338fc61e8c63282d7265100ae09b803d0fc6005c0e381c50392100c100802b01e60b5c3d180c102da0d8400181fc805700f400b81c7038a06f4101840303fe08043f1805304f2543412e8033005605b40bb40538fc605b41b08003028628d47a882eb00a60994bdc80bc80a71f8c3d18c65042100f60e381c50392100c0ff8201007a008c4e7825704ea018c0a986f502ca0c0c2ac85610542014a031c1c7038a18940de81c90406100c0ff8155018e00a409296df026e000c5118e412946090a01ec1c7038a189420181bd2e12005c0e4820303fe022c379840100c6000c0a1925b013600f405ec24302aa0494a51403d811640a44c586b50079026eae48af730362ca2031c08b0de6031c3dd8781042e00f645986ef00c61d9c22680a7001a01442b140178802005c00183fb03fe00f4063401181d600441d5883d041100f60e281c7080600f41fd81bd002e072410181ef013604dc00181d705fa31640a280d3017a41447de905b1d323ad41398b1307562d3a05ec00318b2075c17e80bd017604740e0cbbf1782172c5e5411d8312301c5fe8c0326020194aef89311192488c5f04113a60232d2069c2fd20e23bac8c2916105d202f658981891635026e1fd801700061c9c08e403d802e000c1fd803d0136380caa9409b807a005c00183fb039205b41b283610e6609d43f1927103820034164403d802e000c1fd81ff018d005e1fd81c7038a06f40e484030802005c01e80bd2b96062c04d40bda5ce148c04d86b70d5a02f418187e32aa5026e0a1925b0226026c31287e2818f034c0e9403d802e0fec0e381c50392080c2018201018e07e431287e305ae00f48fb41f98392071c1fd8017239e1004089816d069e0d9402392be8227050c92d95c90135031e09b80c70165005e10180b3038e07140e4840305fa28d405d8137002e031e53385cb14b5005e0e481bd038e0fec101840102da062c0a1923b002e162c8db8113239501ee03d8137183101ee0fc81fb123a305403d8c8f182d01ee03d87b9181101ee0fd891d14be01ec370820f018e007c60a8bff178636bc08883d512660f4c58f88e90be208920fdca5f00f6488444f8223181230540fd83d30dc21d5cc0086e50b8e2ffc1448228844748840fd83d3113e297c03d85dd182a088c5db822997860f541128b1e8447297c03d8c150bba48840fd83d3113e089458f97f31786007c60b87390445089607887111825088e961891d2442248c464892511b61afc37083bd280e2c7c1118225181230545d983d3014a080c1948c12844b0ef4196957f18b222dc5ff422394be01ee03d8c14841f305c49f953f28ca2f0c5458ac480f7000c5f986e104461734107807b17aa305cb8b8bff003e3e7c5e142238f4230243dc82b4818f30540638bf314be000c3dc971717aa3024107c5cd0aea60d2063c0c71266236cbfb8bd50f72556c60440c7982a1d5c37080c703f60a24bfb83d31786297c5ea97f300062c7c3dc83cb025e302456284fb016a0eac71a807e818f) (q (ReplayFast.packedGroup 6 0x412c5fb85e7006e064c0cb807100761abc4c296fd00f608743a387ae807730345f4904b17ee13ec3608ceb008a4b6c4998893020213f201bc5e700224b9c03981e6805f001c5ec825b051e4e645e387b9181a13ec360825b051e0f2c01286d907da4f541f583df002a001c72b86e10ef62fa4591904b05262fdc0178253245201ec60d823f2816023411a8360805f179c23e92e70326065c03881d503a2113c39b80ac80574bac499402584b60a3c9cc80070f72303401283df17b213ec5e38ac9075639ec591402584b60a3c9cc8bc70f723034003825b051e2f6427d801507962b24010c0b5075639848c391c8802b001c5ec87b5002a096c14787b91cae4e6467e8021247a1e6403f402197ee30348258be8802b001c72b86e10f72303460185cb17b21b0427d848116620a5498a889311b61c2c38497672af622346a480af06120a2c9248ac8800f096c1479717003e395c3dc8c0d0f6a018c00381ef002a33f40108111186e4f94620402197c24f9464c400780c6096c1479717003e395c3dc8c0d0f6a008467e8025000e060c6018111258e30da003c7b9181a07c40f987b504b60a3cb8b801f079633f4b828e570c1e022c0a384b109fe17fc2fe83eb07da001ca87836100f2056c376893312621f8c01b88e9114e0ddc349803f10aa4c6401592ad00760f3c4f9402580c61ed412d828f2e2e007c1e5802119fa5c1472b87b9181a1224012858b09224b6c49988e9000e1bb4ac0802f0c1e022c0a384bf07d60fb403c836b007e086c27f802a807f303c50d402f84b60a3c1e58021004a1ed4b8b801f00c633f424480070dda1da408b8781025226540ec802e8057022c0a3850107d609649578078800f5c5c00f86d707961e0400383eb028e265429b809d030205da003c78106c20d940c080071711009612d828f00c6122436b81170f0217c4012802b048e0a040a88172805700943dc8e5704b60a3cb8b9705079600842f88c0d005619fc0299124805f096c14797170796395c3dc8c0d00a628da015c1170276300c25f85cb146d009612d828f2e0a17c436b8505283e49b40128075085e013a012c25b051e0f2c01097050cfe17c4012850524da11242b2847b039e2ec2012c0630f6a096c1479717003e33f472b804525b624d43e587b9181a15bc30185cb0056008a010c06304b60a3cb8b801f0dae395c1e581170f7230343da878102da00bc02a80210ade162cb5293fd2ca608d40af967711ba05e467a853f08b24ebc3aa85530ece043cac98fef19fa4b6c0f381e5126624d4244979b09da0fac1f694df26be1f2c3579413004a00fc30190430b96588c658823b022500fe0f981f1029251b40378fff1ffa222c2f240258c7e285a010c055005e096c147970502da018cb8b801f0dae395c1e587b9181a1ed43c4878100ba12c425f804929be0aa467e802503ce01041f583ed01d20084030803f034a426c2fe9092807f40f40ee911d220a3f6c86891130b9a00fc025811504e614049cb406180c20774126827306ee214442a8865077204445048a0702ce2d2a030c5fb0bfe069484b4025a9be0aa407d80cd015e04b4370828f0b8e078427581610be2543c0c08097051624cc20294e71076009422c806700c245dc0f981f10bfe0bc4134914880cf472c87d81a52101012612d828f2e0a017425f8055005e05b40969717003e395c1e587b9181a078c0f283d307d60fb42e3950f0dfe24c449a88a70f96012417a90210c0613fc035906b20be4224139806680d7588c0d283cf235e06cc033c03f28d9012672b825b051e5c1425f80af00c65c5c00f83cb0f72303403085ff0be245dc0338eb720d241748438049061a00fc231946c80cf588c0d2906f201a526c77740618b8e543c497880d036a588c9f285f117ed017602a802f00c6096c14797052e2e007c36b83cb0f7230343da87810fde05bc2fc85ff2f36018402e807519fa532c03383ed03c2058a033d03904aa52ea02ec16d00ba037c0b092612f5e0862030c04103ea410202ec1e303ca0fb42f881a129e60c2c8bb4055805e096c147970502da018cb8b801f0dae395c1e587b9181a1e0499f853702365abcb8894bf02e2067c0b483d901d2022404384c9014610d46ed80750d1e10140ec92b3035201542e585fb0bf235a45a5405581ba17fc782402f84b60a3cb82816d00c65c5c00f86d71cae0f2c3dc8c0d0f6a1e0427c84b900d600bc29b811b02d21bb426e84d90272159467e83ed0b2239543b4902100aa0644298402f84b60a3cb82806b097212cc27c816d00c65c5c00f8e570dc20f2c3dc8c0d0f6a1e240b78d950a0a0f4c1f583ed01d201b40d0827306ee214442a886500ba45dc187830b29e601d4a2182d70fc65924344802f03ca3a8c2e384d72cde51a433b8061034a06c470c4061a012018483981871cc500be1e98c0d09be136c7f7802f2cde43c41dc91d280c7096c14797050dae0f2c3c083df00c6019c034408b8c1e12e407b40698912053c37a80e30232078c0b6860f0972571c93a84f10d265ec433680d880cf0f7c12d828f2e0a1b5c1e581170f6a1e0420180150802053c07197b100ce1bd406d80a706c20d940c79271252e1ccc228848a80cf1c9caa9876901de077c33581bf09664ea2031c25b051e5c5c00f853707be1b5c1e581170f021bd40b4815902f6) (ReplayFast.packedGroup 6 0x12740c18ac7144602c43ae80031486045c55280912c4a00441ef832f01ea5e82019c02b157e00bcabe8ac080634b2c014402f957a001c56685cb15964f2c3ab8ac8805714fc5668abf157a001c3fd8aca8053518ca278ac8804f001c5658ac90e721afc9e18137159a004c56485f7154a5fcc55c80071586177c3db8acb0ef2256c4af83db1592009c1de92a51446389c35782b52f72007456340278006288a003c7b9000d009677183e926ed008e026923c80431afc021401f839602ea00ac47908ee0832009c137001f001c3dd400d8b7e001e0038003001d001e0198007001a266c00a9717002607a400a801f000e0034b8b8013133617345dc8bbd0d8213ec24e8026803f001c00697170026082c39e899b003e171c2e68021179e12745eb83f1030a24541e983d511d21c4458a4021801a008447b955a8043001c00687572fe9007e003800d2e2e004c4cd800703d20032009c99b179a2eec00f87570b9a2f7c24e8be72ab623dc47988e72442004c96d843b131e451a00fc02b30010056003800d13360f2c0078781002a007c5f085cb0dca2cc44978bcd0dae5c140a78abd0262008410986e50b962cc45e684890dea02ac14e811907be038c00880690be214dc00d40218dca172c5988bcd0dc21d5c146924109f207bc24483df257a01a42f881832b3e30ca00fc007001a1cf41058185000e00341e5899b0416008400a8781003e1b442c185bd09121bd408c80ab053a07a42e385cd17de4af4b128051024612cc2d740218e7a1d5c2e580bf0a3226c4191841706da0d944519754803f0f4c3ab877b17fe008ca3785150e26145c2e3814b17de0254184801129ce40a200ac00d13360f2c0078007002a007c1058021004a4c945df402587a61d5c2e5822f03de04cc03d40218e7a1d5c0108519045e360496388ab2ee500862158bfe803f003400f899a802b00344cd83cb001e160c2de8075002a007e5f0801f02222eea00fd14717750056003800d13361d5c3d0801504c2007c37483d5038260e200fcb1316360eac2e583150dc9005600680151626044458d4015800e00343ab98372f4d003e0078a57001a001c3dc80b3002a296c2dc81e90b8e1734ad28a58802b0abc059400f94aa1ee4059800f001a001c36084fb002a173452c849d14ae21cc5304015801a001c04c8a56801f296c3dc80b30546003671f87b91336007c00a80b509f6003c00680070042000c1e5858300f50036003801509f6007c05a800f055217dc3da849b0b621e740068e09301216f41228025016e399c1d58c3b188a5f2c44888f72699009627d86cf2476178c24e8183004a30ec013c8731789009605a83ab0522399c71792330bf620da006c0150bee126c2de80250f3a1e54007801509f6007c05a86cf055217dc3da849b0b62001c0148e651c76393c1d580ff1876000c10588731d022f142c584830ece0d440068909071100963ce801509f6007c05a82a90bee1ed424d85b1000e100cb7b83890fde3994b5783ab1d02082c61d400f802a13ec00f80b5055217dc3da849b0b62001c10e8025004e003c3ce8029005e399472783ab080630ec1c487ef04165abc740402f8f3a005405a82a90f6a126c2d880071c1209140178e511c96082c1d58c3a805f38241ff902d301e0c6496b80390005003e0178e831ca6207c1fc8403001d00be8c396f72339009e012821d002a13ec00f830b055a009c0014029a8ae454c8c38d3b01ed009e00a801f016a17dc3da849b022e0f2c71a879f164e0aa41ef80c91372009c2498e090b4a1bd403f80e3034e25b2012c0150bee126c01286d1000616f4a7140258b6200543da801f005213ec05a849b004a0f2c0014025855a0aa401280cb230e59048ef402989f602d4367877311ea223c41897670946313c34e8690804b087415689b91cd239b4b20969a80431b0439d87af273e1a543eb401f802a126c00183cb12e61b64a1184fb0d821ed4003801f00425e345f6402197da21cc60c89852e3e0c9c357829b006233ac60f401f802a126c2fb800312e653942de83cb09f61b043da8007016e007c010807b17f60c9cbe58b2711ee277a010c5f7191a26149f7940b064e1abc35b96d108e62cf437188d10b8e54b406a401f89f61b0439d978d18fa109448a88db09261bac37b86e3167900563da8bdd0f72007c03d801f004200541e6858300ea090200ac01500f609045f68acd14ce001c105970507961d344cd85970dae16c43c0818907561224012802f17f600442f88029007a4cfc29b80650a3a55ac13d8b26805f580cbe588ba804b062428c873d025a05b429c88a311564c4448b96050b3a0fc45fd85c702e6307a00aca67002a301a00fc01f0f6a00862d88bca803f1ed45ee801f180e090408b83cb0b76266c3bf800714ce2fb428c820b00422fec011806501e24c0489880ee80471cec9118881284e243c191821d114a5d541b44021b0261fc200fd71704810056b8b8002800f298c3dc8c0d04b60a3c72b8007002a009400f8023004216f4a72402398d204446164021804a005472b87b9181a00bc01085cb166100863dc8c0d1cae1b8400a8025005e24cc46d957b09f6001c12d828f0796008c57c810507be0082017cc0d0f56300a012c015000e395c12d828f07961ee401286d9005e04bc1479423181a2f6427d86e117d2))) (q (ReplayFast.packedGroup 6 0x24001801500160004007809d05c214dc99f801b001a0042007c00b00260024026800f29e9002e009804d1dc6002c0098023009a188499f853721463b8c00483f9004a0fa41fa94c50dfa0bac00d8551011e03443f4885304e6000c19c8013009a03141b94015802614340098205002a004c02686211dc6000c02883390a7e0fe41fa94c5021a15440e780171e390056009804d02060054a7a8019802600240074015810a020c0408dd50206004c04e80030012008c0008537267e006c1f4801187d6063a000c013009a002c1ed800101cd003e00680072e31000600582030002004401185f707a604dcae0812b1d2600b400280030086045c9e093d127b21a9c4c38653005e08f400a8058800317dc1e981370002001400180a5008500061fa800100170ef4005400184060f4c09b8405003a003c19680030001003e00c800f1fce1a3c1e980110bee04dc1cc80210ece010c00040218d6e1abc0208674803b0f4c00784052b824b3a008c0090009003ea03800b8006001609b8001800a00840009399008e001601e8a67000a294c0078a6303ee03c4005400f801e08542ee8011041a13e453381570dc200f496c81271265001600780010bba004410a820d077a0f6c02b8005080900060008019003a00a451a8a3f004e00f4a01805d124900a60008c5b00ae4b4a013c0010032009a00ac0150d0d008e02a81370052066401140278006050c01e83b30039007e026803480330f6c00695c1286e218409b80190b8e2a2c14c80030076009c095892d080a03f4b58827f003e52da00cca8b0006006200fc3350e661c9c38f800d15160a643c386db029a0b64a67848b085a237c0294019826e00340098a8b05320f6c01d925d004e50dc4968e932b820654202804d0bbe03f4a5b89070db6541403b8e170f0e016c3f18141003d00361e483bf0003000c0a18021000200c43a783a302ea294c53197eb14cd0006019800314a6050c192800d01661edc01e87452806247492a8001144600acaac8183135a07f2000ca5300421edc01f8215007a1afc01b80010032473201bc3d307be50e451a403380060122006c137000600f40018a530482050c3a28033064a17dc01b8a5b0b9600348f2403794a6008429194a30306055c01583850032288a019c0030be20082011c0230041001e1ed83df07c60f4c01b8a67009e003c014800700be03fc01987390f1e24749889255070e301a003c3ed07d2001c8c7403787b60f7c1e98037003a1b0c01c875725bd00de02f8037009608ca01bc04506160072019c033061600da02dc26f07b628d49ec832d022e4e641de93d1278257040958e930d4e1abc35b80a91936018c1a4801100260024153805b005f027c01796b9285a3b8a031ca35026e010c2fb801280770efc01d405b80b210b4369813b108e11dcc0f4057826e009e1ff8007004e00840dd804794ae296401e8a5b260e299a013c3ed0806011c05982150bba0834013816d04a1009e02380b3042a1774201820d256e04fc13e9385004e28fa023c5f7001d010602b8284807f0044010403b87b6100c07981c310c100ae1d6961e805317dc0118042804329640148a63007a1ce4529802b0406008451a83d50ebe1ba496c8931119224cc46d804d0d7e177c4d7402b816600f43fd8a5680434e1c01080290ebe294c5118a63007a011c52b802b0082035c02d8517260e15cc19c8a5b12461e444c788ad088626aa010c03d1446294c0148021250e5be451a4021826e008401d80b314a600f41d68d2c807702cc09b803f14661fec5134021807602ca00cd38703f9002e370893d12822984005807d0e722324bae836d0eae60a40b586e111ce5d4422f976304da1afc11b87a106120064af980f92a6200841e983a3080a080c007400b8d7e250449e8237146a23dc498976b0016577cc00830909f20f4c2e397dc80330c44189806300161ce43ab86e111ce2324bb1975130525d7422f816b04ee35fc3e1882f0766220c127822100325b22031c7390eae1b8447b88f511ce23243e3975130525d7491c823080c3041cb23850f03b5017e00e803994c600e41858b228073017c01c8b2280bf000c09b83bd19fa0fa4007804d162100e615481370072003c026805f07da463a02fc05f19fa473202fc003065a389c64d918f0c823f9c34781b9234500e61db803880bb1b0c1244055809a5d5a029c05f2bae4eec32b40518bee111a01dc03b1cf22a82003c0070355013e0039752808f001c023404b800e02c2024c007017100260038008808b001c5924043800e0ad2020c0072ca100fe0038a30807b001c532403b800e2a8a01cc007184100de0038b568067001c5824031800e0f42017c0070b8500ae10381430e960ea4192875b00565774a9b402b8ef2145c34689032ed100a609b8a66804f06bc7b0401d803a001c017802b006d0076003802b158600742838abb09f22b2c56495b3158e03c4013401d804e001c565802b15861de44ad895f00522afc37a80310bb62b1c00e8ac88053001c5658033125e1f1ca9a80291556501c0584033805e2b34bfe8032806f0ad45114033aeb62b02018c227260211542ed8092805f00ac3db8ac2805704dc566802b157e00bc5608033006e001c565849d158e02c40189326806f001c0198ab900562afc0178ac10f0a2b342e384932476) (q (ReplayFast.packedGroup 2 0x5abc10685070006004c10185db009a08342b294732c8e136c0f583e907d6001c9ce836326625142000c0130406004c026800129ea006431040018002004c026800900a2002c0e7853f00060ce401180150a6e003478e8ee3019e0fe42a880172989003605194df001a063c03081db0b0e0832005c0130046) (ReplayFast.packedGroup 1 0x50026080c0098009000600048508003003e004a001c0130f6e17dc021800102da004c10185db0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37092 : (runProg 6 (evenMask 217) (s37092,get4 s37092 0) p37092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h52 h56 h64 h78 h79 h91 h96 h103 h106 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,Z7243,(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4615,(R Z7806 u52 52),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5483 u27 27) u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6755,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z168 68),Z3641,Z7365,(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5762 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6869,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3835,Z7461,(R u68 Z367 68)⟩,⟨Z1178,(R Z5190 u124 124),Z1178,Z1178⟩,⟨(R u56 Z2050 56),Z6122,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2914 57),(R Z7020 u52 52),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z595,Z4252,Z7640,Z595⟩,⟨Z1450,Z5355,Z1450,Z1450⟩,⟨Z2264,Z6470,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7123,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3489,Z7275,(R u65 Z22 65)⟩,⟨Z875,(R Z4752 u78 78),Z875,Z875⟩,⟨Z1734,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1734,Z1734⟩,⟨Z2498,Z6780,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z208 65),Z3696,(R (R Z7393 u46 46) u52 52),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R Z5804 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),Z6902,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R Z7483 u46 46),(R u65 Z424 65)⟩,⟨(R Z1231 u120 120),(R (R Z5217 u27 27) u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2100 57),Z6196,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),(R Z7051 u52 52),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z653,(R (R Z4333 u27 27) u91 91),(R Z7676 u52 52),Z653⟩,⟨Z1499,Z5391,Z1499,Z1499⟩,⟨(R Z2320 u46 46),Z6578,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,Z7304,(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,(R Z4785 u78 78),Z911,Z911⟩,⟨Z1789,(R Z5556 u124 124),Z1789,Z1789⟩,⟨Z2585,Z6803,Z2585,Z2585⟩⟩,⟨⟨Z270,Z3741,(R Z7419 u46 46),Z270⟩,⟨Z1108,(R (R Z5094 u27 27) u91 91),Z1108,Z1108⟩,⟨Z1969,(R Z5851 u124 124),Z1969,Z1969⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6934,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z3991 u27 27) u78 78) u91 91),Z7525,(R (R Z491 u78 78) u106 106)⟩,⟨Z1299,Z5279,Z1299,Z1299⟩,⟨Z2191,(R Z6280 u46 46),Z2191,Z2191⟩,⟨(R u57 Z2951 57),Z7073,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4368 u27 27) u91 91),(R Z7723 u46 46),(R u79 Z734 79)⟩,⟨(R u96 Z1530 96),(R (R Z5424 u27 27) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2398 u78 78),Z6678,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3321,Z7179,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3595,(R Z7339 u46 46),(R u4 Z147 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),Z5674,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6839,Z2639,Z2639⟩⟩,⟨⟨(R u103 Z323 103),Z3783,(R Z7440 u46 46),(R u103 Z323 103)⟩,⟨Z1128,Z5136,Z1128,Z1128⟩,⟨(R u103 Z2013 103),Z6006,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6972,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z557 4),Z4134,Z7588,(R u4 Z557 4)⟩,⟨Z1335,(R (R Z5320 u27 27) u91 91),Z1335,Z1335⟩,⟨Z2235,(R Z6344 u52 52),Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7091 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4507,(R Z7759 u46 46),(R u79 Z751 79)⟩,⟨(R u96 Z1588 96),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u79 Z2437 79),Z6732,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3378,(R Z7200 u52 52),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3441,Z7249,(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R Z4639 u124 124),(R Z7821 u52 52),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5488 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2483 128),Z6761,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3647,Z7372,(R u68 Z172 68)⟩,⟨Z1018,(R (R Z4873 u78 78) u124 124),Z1018,Z1018⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5773 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6878 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3841,(R Z7466 u52 52),(R u68 Z378 68)⟩,⟨Z1182,Z5194,Z1182,Z1182⟩,⟨(R u103 Z2060 103),Z6146,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2920 57),(R Z7027 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,(R Z4274 u106 106),Z7645,Z609⟩,⟨Z1471,(R Z5373 u106 106),Z1471,Z1471⟩,⟨Z2275,Z6494,Z2275,Z2275⟩,⟨Z3158,Z7129,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,Z7284,(R u65 Z28 65)⟩,⟨Z887,(R Z4759 u78 78),Z887,Z887⟩,⟨Z1739,Z5523,Z1739,Z1739⟩,⟨Z2507,Z6784,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z218 65),Z3712,Z7404,(R u65 Z218 65)⟩,⟨Z1076,(R Z5070 u124 124),Z1076,Z1076⟩,⟨Z1952,(R Z5814 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2742 117),Z6912,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,Z7501,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5225 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),(R Z6218 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z7057,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z658,(R (R Z4341 u27 27) u91 91),(R (R Z7683 u46 46) u52 52),Z658⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨Z2330,(R Z6622 u52 52),Z2330,Z2330⟩,⟨(R Z3233 u64 64),Z7152,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R Z7316 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z916,(R Z4793 u78 78),Z916,Z916⟩,⟨(R u103 Z1796 103),Z5560,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2600,Z6818,Z2600,Z2600⟩⟩,⟨⟨(R Z279 u78 78),Z3756,Z7424,(R Z279 u78 78)⟩,⟨Z1115,(R (R (R Z5099 u27 27) u91 91) u124 124),Z1115,Z1115⟩,⟨Z1973,(R Z5872 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z6941,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4016 u78 78),Z7533,(R Z515 u15 15)⟩,⟨Z1311,Z5284,Z1311,Z1311⟩,⟨Z2200,Z6298,Z2200,Z2200⟩,⟨(R u57 Z2955 57),Z7077,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4388,Z7735,(R u79 Z738 79)⟩,⟨(R u96 Z1537 96),(R (R Z5429 u27 27) u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2402,(R (R Z6694 u46 46) u52 52),Z2402,Z2402⟩,⟨Z3333,Z7188,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3602,Z7347,(R u4 Z155 4)⟩,⟨(R u4 Z973 4),(R (R Z4816 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z5684 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,(R Z6844 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z339 4),Z3789,Z7445,(R u4 Z339 4)⟩,⟨Z1135,(R Z5156 u106 106),Z1135,Z1135⟩,⟨(R u103 Z2022 103),(R Z6022 u52 52),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2821 53),Z6979,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4166,Z7594,(R u4 Z564 4)⟩,⟨Z1339,(R (R Z5325 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨(R (R Z3050 u91 91) u124 124),Z7097,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4560 u106 106),(R Z7766 u52 52),(R u79 Z755 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u103 Z2441 103),Z6736,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3385,Z7216,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R Z7253 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4648,(R (R Z7838 u46 46) u52 52),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5493 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6767,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z176 1),Z3674,(R Z7379 u46 46),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R Z4877 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5782 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),Z6888,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R Z7472 u52 52),(R u1 Z389 1)⟩,⟨(R u56 Z1195 56),Z5206,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2071,(R Z6153 u46 46),Z2071,Z2071⟩,⟨(R u57 Z2927 57),Z7041,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4302 u124 124),Z7649,(R u79 Z637 79)⟩,⟨Z1479,(R Z5381 u106 106),Z1479,Z1479⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6520 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7134,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,Z7294,(R u65 Z32 65)⟩,⟨Z894,(R Z4766 u78 78),Z894,Z894⟩,⟨(R Z1760 u106 106),Z5531,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6790,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z242,Z3727,Z7408,Z242⟩,⟨Z1090,Z5080,Z1090,Z1090⟩,⟨Z1959,(R Z5825 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2747 117),Z6920,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z459,Z3883,Z7509,Z459⟩,⟨(R u121 Z1271 121),Z5250,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R Z6226 u52 52),Z2140,Z2140⟩,⟨(R u121 Z2943 121),(R Z7064 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,(R (R Z4345 u27 27) u91 91),(R Z7693 u46 46),Z666⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨Z2346,Z6642,Z2346,Z2346⟩,⟨Z3263,(R Z7163 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3582,Z7323,(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R Z4798 u78 78),Z940,Z940⟩,⟨(R u103 Z1803 103),Z5571,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2607,Z6824,Z2607,Z2607⟩⟩,⟨⟨(R Z304 u39 39),Z3761,Z7429,(R Z304 u39 39)⟩,⟨Z1120,(R Z5105 u106 106),Z1120,Z1120⟩,⟨(R u103 Z2004 103),Z5962,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2784 117),Z6946,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4032 u78 78),(R Z7564 u52 52),(R u79 Z526 79)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨Z2220,Z6310,Z2220,Z2220⟩,⟨(R u121 Z2981 121),Z7083,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4400,(R Z7739 u52 52),(R u79 Z743 79)⟩,⟨(R Z1551 u78 78),(R (R Z5446 u27 27) u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6717,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3352,Z7192,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3610,Z7353,(R u68 Z160 68)⟩,⟨(R u4 Z984 4),(R Z4825 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5697,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,(R Z6852 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z346 4),Z3823,(R Z7449 u46 46),(R u4 Z346 4)⟩,⟨Z1155,(R Z5162 u124 124),Z1155,Z1155⟩,⟨(R u103 Z2026 103),Z6074,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6996,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4187,(R Z7616 u52 52),(R u68 Z580 68)⟩,⟨Z1410,Z5331,Z1410,Z1410⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨(R Z3075 u64 64),Z7107,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z771,(R Z4571 u106 106),Z7788,Z771⟩,⟨(R u96 Z1643 96),(R (R Z5474 u27 27) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6740,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3412,Z7221,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,Z7262,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4682 u124 124),(R Z7846 u52 52),(R u65 Z854 65)⟩,⟨Z1723,(R (R Z5498 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u128 Z2494 128),Z6771,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3689,(R Z7388 u46 46),(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),(R Z4893 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z5793 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z6892,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R Z7477 u52 52),(R u65 Z415 65)⟩,⟨(R u96 Z1213 96),(R (R Z5213 u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),Z7047,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4316 u27 27) u91 91),(R Z7665 u52 52),(R u79 Z641 79)⟩,⟨Z1495,(R Z5387 u124 124),Z1495,Z1495⟩,⟨Z2310,Z6550,Z2310,Z2310⟩,⟨(R u128 Z3198 128),(R Z7141 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3534,Z7298,(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,(R Z4775 u78 78),Z901,Z901⟩,⟨(R Z1764 u106 106),(R Z5549 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2580,Z6796,Z2580,Z2580⟩⟩,⟨⟨Z250,Z3735,Z7413,Z250⟩,⟨Z1101,(R (R Z5088 u27 27) u91 91),Z1101,Z1101⟩,⟨Z1965,(R Z5835 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2752 117),(R Z6928 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z466,(R (R Z3915 u27 27) u91 91),Z7517,Z466⟩,⟨Z1288,(R (R Z5274 u106 106) u124 124),Z1288,Z1288⟩,⟨(R Z2159 u46 46),Z6254,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2947 57),Z7069,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4358 u27 27) u91 91) u124 124),Z7702,(R Z677 u46 46)⟩,⟨(R Z1522 u32 32),(R (R Z5419 u27 27) u91 91),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2382,Z6662,Z2382,Z2382⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7168 u46 46) u52 52),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3589,Z7333,(R u4 Z143 4)⟩,⟨Z950,(R (R (R Z4804 u27 27) u78 78) u91 91),Z950,Z950⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2611,Z6829,Z2611,Z2611⟩⟩,⟨⟨(R u79 Z315 79),Z3776,Z7434,(R u79 Z315 79)⟩,⟨Z1124,Z5113,Z1124,Z1124⟩,⟨(R u103 Z2009 103),Z5982,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2788 117),Z6963,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4126,Z7575,(R u4 Z548 4)⟩,⟨Z1329,(R (R Z5313 u27 27) u91 91),Z1329,Z1329⟩,⟨Z2224,(R Z6334 u46 46),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z7087,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z747 79),Z4416,Z7754,(R u79 Z747 79)⟩,⟨(R u96 Z1581 96),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u79 Z2431 79),Z6722,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3359,Z7196,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3633,(R Z7358 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5755 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,(R Z6861 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z353 4),Z3829,Z7455,(R u4 Z353 4)⟩,⟨Z1172,(R Z5169 u124 124),Z1172,Z1172⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z7005 u46 46),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4196 u27 27) u91 91),(R Z7630 u52 52),(R u68 Z587 68)⟩,⟨(R u96 Z1431 96),Z5338,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2256,Z6454,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4584 u106 106),Z7797,(R (R Z781 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5479 u27 27) u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2459,(R Z6746 u52 52),Z2459,Z2459⟩,⟨Z3418,Z7232,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R Z7244 u46 46),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4616,(R Z7810 u52 52),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5485 u27 27) u91 91) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6758,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z169 68),Z3642,(R Z7366 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R (R Z4867 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),(R (R Z5765 u106 106) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2715 u120 120),(R Z6870 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,Z7462,(R u68 Z371 68)⟩,⟨Z1179,(R Z5191 u124 124),Z1179,Z1179⟩,⟨(R Z2052 u39 39),Z6126,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2916 57),(R Z7023 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z599,(R (R Z4254 u27 27) u91 91),(R Z7641 u52 52),Z599⟩,⟨Z1459,Z5356,Z1459,Z1459⟩,⟨Z2266,Z6474,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7279 u46 46),(R u65 Z24 65)⟩,⟨Z879,(R (R (R Z4753 u27 27) u78 78) u91 91),Z879,Z879⟩,⟨Z1735,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1735,Z1735⟩,⟨(R u128 Z2499 128),Z6781,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3707,Z7399,(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),(R Z4903 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),Z5806,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),Z6904,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R (R Z7484 u46 46) u52 52),(R u65 Z427 65)⟩,⟨Z1235,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),Z7053,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,(R (R Z4334 u27 27) u91 91),(R Z7678 u46 46),Z654⟩,⟨Z1500,(R Z5394 u124 124),Z1500,Z1500⟩,⟨Z2322,(R Z6588 u46 46),Z2322,Z2322⟩,⟨Z3230,Z7147,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3548,(R Z7305 u52 52),(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R (R Z4789 u78 78) u106 106),Z913,Z913⟩,⟨(R Z1790 u39 39),Z5557,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2597,Z6809,Z2597,Z2597⟩⟩,⟨⟨(R Z275 u78 78),Z3750,Z7420,(R Z275 u78 78)⟩,⟨Z1110,(R (R Z5095 u27 27) u91 91),Z1110,Z1110⟩,⟨Z1970,Z5856,Z1970,Z1970⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6936,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7526,(R (R Z492 u78 78) u106 106)⟩,⟨Z1300,Z5280,Z1300,Z1300⟩,⟨Z2194,(R Z6286 u52 52),Z2194,Z2194⟩,⟨(R u57 Z2952 57),Z7074,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4374,Z7724,(R u79 Z735 79)⟩,⟨Z1531,(R (R Z5425 u27 27) u91 91),Z1531,Z1531⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6682 u52 52),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,Z7340,(R u4 Z152 4)⟩,⟨(R Z968 u91 91),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5677 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2644,Z6840,Z2644,Z2644⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3784,Z7441,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨(R u103 Z2016 103),Z6010,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6976,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z560 4),Z4143,Z7591,(R u4 Z560 4)⟩,⟨Z1336,(R (R Z5321 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2236,Z6354,Z2236,Z2236⟩,⟨(R u121 Z3036 121),(R Z7093 u52 52),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4555 u106 106),Z7760,(R u79 Z752 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u103 Z2438 103),Z6733,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3380,Z7202,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,Z7250,(R u1 Z10 1)⟩,⟨(R u1 Z819 1),(R Z4640 u124 124),(R Z7833 u46 46),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),(R (R Z5489 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R Z6762 u52 52),Z2484,Z2484⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7373 u46 46),(R u68 Z173 68)⟩,⟨Z1023,(R Z4874 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R (R Z6879 u46 46) u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,Z7468,(R u68 Z379 68)⟩,⟨(R u56 Z1186 56),Z5196,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u103 Z2061 103),Z6148,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2921 57),(R Z7029 u52 52),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4282,Z7646,(R Z620 u15 15)⟩,⟨Z1472,(R Z5374 u106 106),Z1472,Z1472⟩,⟨(R (R Z2289 u106 106) u124 124),Z6498,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7131,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7287 u46 46),(R u65 Z29 65)⟩,⟨Z888,(R Z4760 u78 78),Z888,Z888⟩,⟨Z1741,Z5524,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6787,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3713,Z7405,(R u65 Z219 65)⟩,⟨Z1077,(R (R Z5073 u27 27) u91 91),Z1077,Z1077⟩,⟨Z1954,(R Z5815 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2743 117),(R Z6913 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,Z3880,Z7502,Z436⟩,⟨(R u57 Z1254 57),Z5233,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),(R Z6220 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z7058,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z660,(R (R Z4342 u27 27) u91 91),Z7688,Z660⟩,⟨Z1508,(R Z5405 u124 124),Z1508,Z1508⟩,⟨Z2342,Z6630,Z2342,Z2342⟩,⟨(R Z3234 u64 64),(R Z7154 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,Z7317,(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R Z4794 u78 78),Z917,Z917⟩,⟨(R u103 Z1797 103),(R Z5563 u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2601,Z6819,Z2601,Z2601⟩⟩,⟨⟨(R Z280 u78 78),Z3758,Z7426,(R Z280 u78 78)⟩,⟨Z1116,(R (R Z5100 u27 27) u91 91),Z1116,Z1116⟩,⟨Z1974,(R Z5947 u52 52),Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R Z6942 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4023 u78 78),(R Z7553 u46 46),(R (R Z518 u15 15) u27 27)⟩,⟨Z1313,(R Z5289 u124 124),Z1313,Z1313⟩,⟨Z2207,Z6302,Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z7078 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4392,Z7736,(R u79 Z739 79)⟩,⟨(R u96 Z1539 96),(R (R Z5430 u27 27) u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2404,(R Z6702 u52 52),Z2404,Z2404⟩,⟨Z3337,Z7189,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3603,Z7348,(R u4 Z156 4)⟩,⟨(R u4 Z976 4),(R Z4817 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5685,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2648,Z6845,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3803,Z7446,(R u4 Z340 4)⟩,⟨Z1137,Z5157,Z1137,Z1137⟩,⟨(R u103 Z2023 103),Z6034,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2843 117),Z6992,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4171,Z7599,(R u4 Z566 4)⟩,⟨Z1340,(R (R Z5326 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2240,(R Z6394 u52 52),Z2240,Z2240⟩,⟨Z3062,Z7098,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z756 79),(R Z4561 u106 106),Z7782,(R u79 Z756 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6737,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3386,Z7217,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,Z7254,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4662 u124 124),(R Z7840 u52 52),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5494 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2491,Z6768,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z180 1),Z3675,Z7383,(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R (R Z4880 u78 78) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5787 u106 106) u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2726 53),Z6889,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3861,Z7474,(R u1 Z392 1)⟩,⟨(R u56 Z1198 56),(R (R Z5208 u27 27) u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2082 u120 120),(R Z6154 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2928 57),Z7042,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4310,(R Z7650 u52 52),(R u79 Z638 79)⟩,⟨Z1481,Z5382,Z1481,Z1481⟩,⟨(R Z2293 u124 124),(R Z6526 u52 52),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3183 u46 46),(R Z7135 u52 52),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,Z7295,(R u65 Z33 65)⟩,⟨Z895,(R Z4767 u78 78),Z895,Z895⟩,⟨Z1761,(R Z5542 u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6791 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z243,Z3729,(R Z7409 u52 52),Z243⟩,⟨Z1093,Z5081,Z1093,Z1093⟩,⟨Z1961,Z5827,Z1961,Z1961⟩,⟨(R u117 Z2748 117),Z6921,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z461,Z3884,(R Z7510 u52 52),Z461⟩,⟨(R u121 Z1279 121),Z5256,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6234,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z7065,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,(R (R Z4346 u27 27) u91 91),Z7694,Z669⟩,⟨Z1518,(R Z5415 u124 124),Z1518,Z1518⟩,⟨Z2347,(R Z6646 u52 52),Z2347,Z2347⟩,⟨(R u128 Z3293 128),Z7164,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3583,Z7326,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z941 u27 27),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,Z5576,Z1805,Z1805⟩,⟨Z2608,(R Z6825 u46 46),Z2608,Z2608⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3762,(R Z7430 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1121,Z5106,Z1121,Z1121⟩,⟨(R u103 Z2005 103),Z5966,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2785 117),Z6949,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4038 u78 78) u124 124),Z7568,(R u79 Z532 79)⟩,⟨Z1325,(R Z5310 u124 124),Z1325,Z1325⟩,⟨Z2221,Z6318,Z2221,Z2221⟩,⟨(R (R Z2998 u106 106) u124 124),Z7084,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4410 u124 124),Z7745,(R u79 Z744 79)⟩,⟨Z1553,(R (R Z5447 u27 27) u91 91),Z1553,Z1553⟩,⟨(R (R Z2426 u15 15) u39 39),Z6718,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3353,Z7193,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,Z7354,(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R (R Z4846 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z5705 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z6853,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z347 4),Z3826,Z7450,(R u4 Z347 4)⟩,⟨Z1161,Z5163,Z1161,Z1161⟩,⟨(R u103 Z2027 103),Z6078,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2847 117),(R Z6997 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4188,Z7618,(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5332,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2245,Z6426,Z2245,Z2245⟩,⟨(R Z3076 u52 52),Z7108,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z773,(R (R Z4577 u106 106) u124 124),(R Z7791 u46 46),Z773⟩,⟨(R u96 Z1644 96),(R (R Z5475 u27 27) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2446 79),Z6742,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3413,Z7224,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,Z7267,(R u1 Z18 1)⟩,⟨Z859,(R Z4699 u124 124),(R (R Z7849 u46 46) u52 52),Z859⟩,⟨Z1724,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1724,Z1724⟩,⟨Z2495,Z6773,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z202 65),Z3690,Z7389,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z6893,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R Z7479 u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1216 96),(R (R Z5214 u27 27) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2091 57),Z6182,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2932 121),Z7048,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,(R (R Z4322 u27 27) u91 91),Z7673,Z644⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨(R Z2316 u46 46),Z6551,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3199 128),Z7142,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,Z7301,(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,(R Z4779 u78 78),Z903,Z903⟩,⟨Z1765,(R Z5550 u106 106),Z1765,Z1765⟩,⟨(R Z2581 u52 52),Z6800,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z251,Z3737,Z7416,Z251⟩,⟨Z1103,(R (R Z5090 u27 27) u91 91),Z1103,Z1103⟩,⟨Z1966,(R Z5836 u124 124),Z1966,Z1966⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨(R Z487 u78 78),(R Z3987 u78 78),(R Z7518 u46 46),(R Z487 u78 78)⟩,⟨Z1289,(R Z5275 u106 106),Z1289,Z1289⟩,⟨(R Z2161 u46 46),Z6270,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2948 57),Z7070,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4362 u27 27) u91 91),Z7718,(R Z678 u46 46)⟩,⟨(R Z1526 u32 32),(R (R (R Z5421 u27 27) u91 91) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2388,(R Z6666 u52 52),Z2388,Z2388⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7170 u52 52),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3591,Z7334,(R u4 Z144 4)⟩,⟨Z956,(R (R (R Z4805 u27 27) u78 78) u91 91),Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z5670 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6830,Z2613,Z2613⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3778,Z7437,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1125,Z5114,Z1125,Z1125⟩,⟨(R u103 Z2010 103),Z5986,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2789 117),Z6964,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4129 u27 27) u91 91),(R Z7576 u52 52),(R u4 Z551 4)⟩,⟨Z1330,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1330,Z1330⟩,⟨Z2225,(R Z6336 u46 46),Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z7088,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4420,(R Z7755 u46 46),(R u79 Z748 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5452 u27 27) u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u103 Z2432 103),Z6725,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3635,Z7359,(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,(R (R Z5758 u106 106) u124 124),Z1865,Z1865⟩,⟨Z2665,Z6863,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z361 68),Z3830,Z7456,(R u68 Z361 68)⟩,⟨Z1174,Z5171,Z1174,Z1174⟩,⟨(R u56 Z2044 56),Z6110,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2883 56) u64 64),Z7006,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4214 u106 106),Z7633,(R u68 Z589 68)⟩,⟨(R u96 Z1432 96),Z5339,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2258,Z6456,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7118,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4588 u106 106),Z7798,(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5480 u27 27) u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2461,Z6751,Z2461,Z2461⟩,⟨Z3420,Z7235,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,Z7245,(R u1 Z7 1)⟩,⟨(R u96 Z804 96),Z4620,(R Z7812 u46 46),(R u96 Z804 96)⟩,⟨(R u96 Z1653 96),(R (R Z5486 u27 27) u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6759,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3644,Z7367,(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R Z4868 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),(R Z5766 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2716 u124 124),(R Z6874 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3839,Z7463,(R u68 Z372 68)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨(R u103 Z2057 103),Z6130,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2917 57),Z7024,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z606,Z4258,Z7643,Z606⟩,⟨Z1469,(R Z5360 u124 124),Z1469,Z1469⟩,⟨Z2267,(R Z6478 u46 46),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7126 u52 52),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,Z7280,(R u65 Z25 65)⟩,⟨Z882,(R Z4754 u78 78),Z882,Z882⟩,⟨Z1736,(R (R Z5508 u27 27) u91 91),Z1736,Z1736⟩,⟨(R u128 Z2500 128),Z6782,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3708,Z7400,(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),(R (R Z5058 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),Z5809,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),Z6907,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R Z7486 u52 52),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5220 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6210,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7055,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z655,(R (R Z4338 u27 27) u91 91),Z7679,Z655⟩,⟨Z1505,Z5395,Z1505,Z1505⟩,⟨Z2325,(R Z6594 u52 52),Z2325,Z2325⟩,⟨Z3231,Z7149,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,Z7310,(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z4791 u78 78),Z914,Z914⟩,⟨Z1793,Z5558,Z1793,Z1793⟩,⟨Z2598,Z6813,Z2598,Z2598⟩⟩,⟨⟨(R Z276 u78 78),Z3753,(R Z7421 u52 52),(R Z276 u78 78)⟩,⟨Z1113,(R (R Z5096 u27 27) u91 91),Z1113,Z1113⟩,⟨Z1971,(R Z5861 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2758 53),Z6939,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z493,(R Z3994 u78 78),(R Z7527 u46 46),Z493⟩,⟨Z1302,(R Z5282 u124 124),Z1302,Z1302⟩,⟨Z2196,Z6294,Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z7075,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4382 u106 106),(R Z7727 u46 46),(R u79 Z736 79)⟩,⟨Z1533,(R (R Z5426 u27 27) u91 91),Z1533,Z1533⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6690 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3325,(R Z7184 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3599,Z7343,(R u4 Z153 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z5678,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2645,Z6842,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3786,(R Z7442 u52 52),Z334⟩,⟨Z1130,(R Z5148 u106 106),Z1130,Z1130⟩,⟨(R u103 Z2018 103),(R Z6014 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),Z6977,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4150 u106 106),Z7592,(R u4 Z561 4)⟩,⟨Z1337,(R (R Z5322 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2237,Z6358,Z2237,Z2237⟩,⟨(R u121 Z3037 121),Z7095,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4556 u106 106),(R Z7763 u46 46),(R u79 Z753 79)⟩,⟨(R u79 Z1593 79),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2439,Z6734,Z2439,Z2439⟩,⟨Z3382,Z7209,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,Z7251,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4645,(R Z7835 u52 52),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2486 128),Z6764,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3671,(R Z7375 u52 52),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R Z4875 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z5778 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6886,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z384,Z3858,Z7469,Z384⟩,⟨(R u56 Z1189 56),Z5199,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u103 Z2065 103),Z6149,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2922 57),(R (R Z7032 u46 46) u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z622 u15 15),Z4286,Z7647,(R Z622 u15 15)⟩,⟨Z1473,(R (R Z5379 u106 106) u124 124),Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z6510,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3180 u64 64),Z7132,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R (R Z7288 u46 46) u52 52),(R u65 Z30 65)⟩,⟨Z891,(R Z4761 u78 78),Z891,Z891⟩,⟨Z1744,(R Z5529 u124 124),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6788,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3719,Z7406,Z225⟩,⟨Z1087,Z5074,Z1087,Z1087⟩,⟨Z1955,Z5817,Z1955,Z1955⟩,⟨(R u117 Z2744 117),Z6914,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3881,Z7507,Z440⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),Z6222,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),Z7059,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z663,(R (R Z4343 u27 27) u91 91),Z7691,Z663⟩,⟨Z1509,Z5407,Z1509,Z1509⟩,⟨Z2344,Z6634,Z2344,Z2344⟩,⟨(R Z3235 u64 64),Z7158,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3569,Z7320,(R u4 (R u1 Z91 1) 4)⟩,⟨Z924,(R (R Z4796 u78 78) u124 124),Z924,Z924⟩,⟨Z1799,Z5564,Z1799,Z1799⟩,⟨Z2602,Z6820,Z2602,Z2602⟩⟩,⟨⟨Z281,Z3759,Z7427,Z281⟩,⟨Z1118,(R (R Z5101 u27 27) u91 91),Z1118,Z1118⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z6943,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4026 u78 78),(R Z7561 u46 46),(R u79 Z520 79)⟩,⟨Z1316,Z5290,Z1316,Z1316⟩,⟨Z2213,Z6306,Z2213,Z2213⟩,⟨(R u121 Z2977 121),Z7079,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4396,(R Z7737 u46 46),(R u79 Z740 79)⟩,⟨(R u96 Z1541 96),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2407,Z6713,Z2407,Z2407⟩,⟨Z3341,Z7190,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3606,(R Z7349 u46 46),(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R (R Z4823 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z5686,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,(R Z6846 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3806,Z7447,(R u4 Z341 4)⟩,⟨Z1146,Z5158,Z1146,Z1146⟩,⟨(R u103 Z2024 103),Z6042,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6994,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4178 u124 124),(R Z7601 u46 46),(R u68 Z574 68)⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨Z2241,Z6406,Z2241,Z2241⟩,⟨(R (R Z3073 u52 52) u64 64),Z7101,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4562 u106 106),(R Z7783 u46 46),(R u79 Z757 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u79 Z2443 79),Z6738,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3388,Z7219,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z7255 u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4676,(R Z7843 u46 46),(R u65 Z849 65)⟩,⟨Z1712,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1712,Z1712⟩,⟨(R u128 Z2492 128),Z6769,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3677,(R Z7384 u46 46),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),(R Z4882 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5790,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2728 53),Z6890,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R Z7475 u46 46),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R Z5210 u27 27) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R Z6162 u52 52),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7043,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4312,(R Z7656 u46 46),(R u79 Z639 79)⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨(R (R Z2294 u106 106) u124 124),Z6546,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 Z3196 128),Z7139,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z7296,(R u65 Z34 65)⟩,⟨Z897,(R (R (R Z4769 u27 27) u78 78) u91 91),Z897,Z897⟩,⟨(R Z1762 u106 106),(R Z5543 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6794,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z248,Z3732,Z7411,Z248⟩,⟨Z1098,Z5086,Z1098,Z1098⟩,⟨Z1963,(R Z5829 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2750 117),Z6923,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z462,Z3885,Z7513,Z462⟩,⟨(R u121 Z1280 121),Z5257,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),Z6246,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2945 121),(R Z7066 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4348 u27 27) u91 91),(R Z7695 u52 52),(R Z674 u46 46)⟩,⟨Z1519,(R Z5416 u124 124),Z1519,Z1519⟩,⟨Z2376,Z6654,Z2376,Z2376⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7165 u52 52),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,(R Z7328 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z942 u27 27),(R (R (R Z4801 u27 27) u78 78) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z1808 103),(R Z5584 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2609,Z6826,Z2609,Z2609⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3763,Z7431,(R (R Z307 u15 15) u39 39)⟩,⟨Z1122,Z5107,Z1122,Z1122⟩,⟨(R u103 Z2007 103),Z5970,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2786 117),Z6960,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4040 u78 78) u124 124),Z7572,(R Z543 u91 91)⟩,⟨Z1326,(R Z5311 u124 124),Z1326,Z1326⟩,⟨Z2222,Z6326,Z2222,Z2222⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z745 79),(R Z4412 u124 124),(R Z7746 u52 52),(R u79 Z745 79)⟩,⟨Z1568,(R (R Z5448 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2428,Z6719,Z2428,Z2428⟩,⟨Z3355,Z7194,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z7356,(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R Z4847 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5706 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2661,(R Z6854 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z351 4),Z3827,(R Z7451 u52 52),(R u4 Z351 4)⟩,⟨Z1162,Z5164,Z1162,Z1162⟩,⟨(R u103 Z2028 103),(R Z6086 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6998,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4194 u27 27) u91 91),Z7620,(R u68 Z583 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5333,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2248,(R Z6442 u52 52),Z2248,Z2248⟩,⟨(R (R Z3077 u52 52) u64 64),Z7109,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4580 u106 106) u124 124),(R (R Z7792 u46 46) u52 52),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5476 u27 27) u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6744 u46 46),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3415,(R Z7225 u52 52),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,Z7269,(R u65 Z20 65)⟩,⟨Z864,Z4703,Z864,Z864⟩,⟨Z1726,(R (R Z5501 u27 27) u91 91),Z1726,Z1726⟩,⟨(R u128 Z2496 128),Z6774,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3691,(R Z7390 u52 52),(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),(R Z4897 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z5795,Z1925,Z1925⟩,⟨(R u53 Z2735 53),Z6896,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,Z7480,(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),(R (R Z5215 u27 27) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2093 57),Z6186,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2933 121),(R Z7049 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7674 u46 46),Z645⟩,⟨Z1497,Z5389,Z1497,Z1497⟩,⟨(R Z2318 u46 46),(R Z6556 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3200 128),(R Z7143 u52 52),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3545,Z7302,(R u4 (R u1 Z38 1) 4)⟩,⟨Z905,(R (R Z4781 u78 78) u124 124),Z905,Z905⟩,⟨(R Z1787 u39 39),Z5551,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2582 u52 52),Z6801,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z254,Z3738,Z7417,Z254⟩,⟨Z1105,(R (R (R Z5092 u27 27) u91 91) u106 106),Z1105,Z1105⟩,⟨Z1967,Z5837,Z1967,Z1967⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6932,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7520 u52 52),(R (R Z488 u78 78) u106 106)⟩,⟨Z1290,(R Z5276 u106 106),Z1290,Z1290⟩,⟨(R Z2162 u46 46),Z6272,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2949 57),Z7071,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4364 u27 27) u91 91),(R Z7719 u46 46),(R u79 Z732 79)⟩,⟨(R u96 Z1527 96),(R (R Z5422 u27 27) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6673 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3317,Z7177,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3593,Z7337,(R u4 Z145 4)⟩,⟨(R Z964 u91 91),(R (R (R Z4806 u27 27) u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5671 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2634 u52 52),Z6834,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u79 Z321 79),Z3780,Z7438,(R u79 Z321 79)⟩,⟨Z1126,Z5129,Z1126,Z1126⟩,⟨(R u103 Z2011 103),Z5990,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2806,(R Z6967 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4130 u27 27) u91 91),Z7582,(R u4 Z554 4)⟩,⟨Z1331,(R (R Z5318 u27 27) u91 91),Z1331,Z1331⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7089,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4474 u106 106),Z7756,(R u79 Z749 79)⟩,⟨(R u96 Z1583 96),(R (R Z5453 u27 27) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u79 Z2434 79),Z6726,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3375,(R Z7198 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3637,(R Z7360 u52 52),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),(R (R Z4862 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5760 u106 106),Z1871,Z1871⟩,⟨Z2695,Z6864,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z365 68),Z3832,(R Z7457 u46 46),(R u68 Z365 68)⟩,⟨Z1176,Z5177,Z1176,Z1176⟩,⟨(R u56 Z2046 56),Z6112,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z7012 u46 46),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4220,Z7637,(R u68 Z590 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5353 u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7119,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4596,(R Z7799 u46 46),(R Z784 u32 32)⟩,⟨(R u96 Z1649 96),(R (R Z5481 u27 27) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2463,Z6752,Z2463,Z2463⟩,⟨Z3422,Z7240,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7248,(R u1 Z8 1)⟩,⟨Z811,(R Z4637 u124 124),(R Z7819 u46 46),Z811⟩,⟨(R u1 Z1663 1),(R (R Z5487 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6760 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3645,Z7371,(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R Z4869 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),(R Z5767 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6876 u52 52),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3840,(R Z7464 u46 46),(R u68 Z373 68)⟩,⟨Z1181,(R (R Z5193 u27 27) u91 91),Z1181,Z1181⟩,⟨(R u103 Z2058 103),Z6138,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2918 57),(R Z7025 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z607,Z4266,Z7644,Z607⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨Z2273,(R Z6486 u52 52),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7128,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7283 u46 46),(R u65 Z27 65)⟩,⟨Z885,(R (R Z4758 u78 78) u106 106),Z885,Z885⟩,⟨Z1738,(R Z5522 u106 106),Z1738,Z1738⟩,⟨Z2502,Z6783,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z214 65),Z3710,Z7401,(R u65 Z214 65)⟩,⟨Z1070,Z5059,Z1070,Z1070⟩,⟨(R Z1950 u46 46),Z5810,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2741 117),Z6911,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R Z7499 u52 52),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R (R Z5221 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7056,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z657,(R (R Z4340 u27 27) u91 91),(R Z7682 u46 46),Z657⟩,⟨Z1506,Z5396,Z1506,Z1506⟩,⟨Z2328,Z6610,Z2328,Z2328⟩,⟨(R Z3232 u64 64),(R Z7150 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z7314,(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,(R Z4792 u78 78),Z915,Z915⟩,⟨Z1794,Z5559,Z1794,Z1794⟩,⟨Z2599,(R Z6814 u46 46),Z2599,Z2599⟩⟩,⟨⟨Z277,Z3754,Z7423,Z277⟩,⟨Z1114,(R (R Z5097 u27 27) u91 91),Z1114,Z1114⟩,⟨Z1972,(R Z5866 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2759 53),Z6940,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4010 u78 78) u106 106),Z7528,(R (R Z514 u15 15) u27 27)⟩,⟨Z1305,Z5283,Z1305,Z1305⟩,⟨Z2198,Z6296,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z7076,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4384 u106 106),(R (R Z7728 u46 46) u52 52),(R u79 Z737 79)⟩,⟨Z1535,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1535,Z1535⟩,⟨Z2401,(R Z6692 u46 46),Z2401,Z2401⟩,⟨Z3331,Z7185,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3601,Z7344,(R u4 Z154 4)⟩,⟨Z970,(R (R (R Z4812 u27 27) u78 78) u91 91),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5679,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,Z6843,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3787,Z7444,(R u4 Z335 4)⟩,⟨Z1134,(R (R Z5154 u106 106) u124 124),Z1134,Z1134⟩,⟨(R u103 Z2021 103),Z6018,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2819 53),(R Z6978 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4151 u106 106),(R Z7593 u46 46),(R u4 Z563 4)⟩,⟨Z1338,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1338,Z1338⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z7096,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4558 u106 106),(R (R Z7764 u46 46) u52 52),(R u79 Z754 79)⟩,⟨(R u79 Z1595 79),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2440 79),Z6735,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3384,Z7212,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7252,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4647,(R Z7837 u46 46),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5492 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6766,Z2487,Z2487⟩⟩,⟨⟨Z175,Z3672,Z7377,Z175⟩,⟨(R u53 Z1030 53),(R Z4876 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),(R Z5781 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6887,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3859,(R Z7470 u46 46),Z387⟩,⟨(R u56 Z1192 56),(R Z5205 u124 124),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2067,Z6150,Z2067,Z2067⟩,⟨(R u57 Z2926 57),Z7038,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4290,(R Z7648 u46 46),(R Z623 u15 15)⟩,⟨Z1476,(R Z5380 u106 106),Z1476,Z1476⟩,⟨(R (R Z2291 u106 106) u124 124),Z6514,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7133 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7290 u52 52),(R u65 Z31 65)⟩,⟨Z892,(R (R Z4765 u78 78) u124 124),Z892,Z892⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6789 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3725,(R Z7407 u46 46),Z228⟩,⟨Z1088,Z5079,Z1088,Z1088⟩,⟨Z1957,Z5822,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6919,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z453,Z3882,(R Z7508 u46 46),Z453⟩,⟨(R u121 Z1270 121),Z5249,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z6224,Z2138,Z2138⟩,⟨(R u121 Z2942 121),Z7062,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z664,(R (R Z4344 u27 27) u91 91),Z7692,Z664⟩,⟨Z1510,Z5410,Z1510,Z1510⟩,⟨Z2345,(R Z6638 u46 46),Z2345,Z2345⟩,⟨Z3237,(R Z7159 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,Z7321,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z938 u27 27),(R Z4797 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z1802 103),Z5565,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2606,Z6823,Z2606,Z2606⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3760,Z7428,(R (R Z303 u15 15) u39 39)⟩,⟨Z1119,Z5103,Z1119,Z1119⟩,⟨Z1976,Z5958,Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R Z6944 u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,(R Z4028 u78 78),(R (R Z7562 u46 46) u52 52),Z523⟩,⟨Z1319,Z5291,Z1319,Z1319⟩,⟨Z2217,Z6308,Z2217,Z2217⟩,⟨(R u121 Z2979 121),(R Z7080 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4398,Z7738,(R u79 Z742 79)⟩,⟨Z1544,(R (R Z5445 u27 27) u91 91),Z1544,Z1544⟩,⟨Z2413,Z6716,Z2413,Z2413⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3609,Z7350,(R u4 Z158 4)⟩,⟨(R u4 Z982 4),(R Z4824 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5695 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z6850,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z345 4),Z3808,Z7448,(R u4 Z345 4)⟩,⟨Z1153,Z5160,Z1153,Z1153⟩,⟨(R u103 Z2025 103),Z6054,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2845 117),Z6995,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,Z7602,(R u68 Z577 68)⟩,⟨Z1409,(R Z5330 u106 106),Z1409,Z1409⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7103 u46 46),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z758,(R Z4563 u106 106),(R Z7787 u46 46),Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5473 u27 27) u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2444 103),Z6739,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R Z7261 u46 46),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4681 u124 124),(R (R Z7844 u46 46) u52 52),(R u65 Z851 65)⟩,⟨Z1720,(R (R Z5497 u27 27) u91 91),Z1720,Z1720⟩,⟨Z2493,Z6770,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z192 1),Z3679,Z7385,(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),(R Z4888 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5791,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z6891,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3863,Z7476,(R u1 Z404 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),Z6174,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z7045,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4314 u27 27) u91 91),Z7657,(R u79 Z640 79)⟩,⟨Z1487,Z5385,Z1487,Z1487⟩,⟨Z2295,Z6549,Z2295,Z2295⟩,⟨(R u128 Z3197 128),Z7140,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨Z35,Z3533,Z7297,Z35⟩,⟨Z899,(R (R Z4774 u78 78) u106 106),Z899,Z899⟩,⟨(R Z1763 u106 106),(R (R Z5548 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z6795,Z2560,Z2560⟩⟩,⟨⟨Z249,Z3733,Z7412,Z249⟩,⟨Z1100,Z5087,Z1100,Z1100⟩,⟨Z1964,Z5831,Z1964,Z1964⟩,⟨(R u117 Z2751 117),Z6926,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z464,Z3886,Z7516,Z464⟩,⟨(R Z1282 u91 91),(R Z5268 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2158 u46 46),Z6250,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2946,Z7068,Z2946,Z2946⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4350 u27 27) u91 91),Z7700,(R Z676 u46 46)⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨Z2377,(R Z6658 u46 46),Z2377,Z2377⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7167 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z7329,(R u68 (R u65 Z118 65) 68)⟩,⟨Z944,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),Z944,Z944⟩,⟨Z1815,(R Z5585 u124 124),Z1815,Z1815⟩,⟨Z2610,(R Z6827 u52 52),Z2610,Z2610⟩⟩,⟨⟨Z310,Z3775,(R Z7432 u52 52),Z310⟩,⟨Z1123,(R Z5112 u124 124),Z1123,Z1123⟩,⟨(R u103 Z2008 103),Z5974,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2787 117),Z6961,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R Z4044 u78 78),(R Z7574 u46 46),Z546⟩,⟨Z1328,Z5312,Z1328,Z1328⟩,⟨Z2223,Z6330,Z2223,Z2223⟩,⟨(R u57 Z3000 57),Z7086,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4414,(R Z7750 u46 46),(R u79 Z746 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5449 u27 27) u91 91),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u103 Z2429 103),Z6721,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3632,Z7357,(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),(R Z4848 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5753 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2662,(R Z6859 u46 46),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z352 4),Z3828,Z7453,(R u4 Z352 4)⟩,⟨Z1167,Z5165,Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R Z6094 u52 52),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z6999 u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4195 u27 27) u91 91),(R (R Z7628 u46 46) u52 52),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R Z5337 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,Z6450,Z2254,Z2254⟩,⟨(R (R Z3078 u52 52) u64 64),Z7112,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4583 u106 106),(R Z7794 u52 52),(R Z780 u15 15)⟩,⟨(R u96 Z1646 96),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,Z6745,Z2454,Z2454⟩,⟨Z3417,Z7228,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7274 u46 46),(R u65 Z21 65)⟩,⟨Z869,Z4732,Z869,Z869⟩,⟨Z1729,(R (R Z5502 u27 27) u91 91),Z1729,Z1729⟩,⟨(R u128 Z2497 128),(R Z6775 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3692,(R Z7392 u46 46),(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5796,Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z6897 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R Z7481 u52 52),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R (R Z5216 u27 27) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6194,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z7050,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4332 u27 27) u91 91) u106 106),Z7675,(R Z650 u78 78)⟩,⟨Z1498,Z5390,Z1498,Z1498⟩,⟨(R Z2319 u46 46),(R Z6562 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3209,Z7145,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3546,(R Z7303 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,(R (R (R Z4784 u27 27) u78 78) u91 91),Z908,Z908⟩,⟨(R Z1788 u39 39),Z5552,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2583 u52 52),(R Z6802 u46 46),(R Z2583 u52 52),(R Z2583 u52 52)⟩⟩,⟨⟨Z264,Z3739,Z7418,Z264⟩,⟨Z1107,(R (R Z5093 u27 27) u91 91),Z1107,Z1107⟩,⟨Z1968,Z5842,Z1968,Z1968⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6933,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z3990 u27 27) u78 78) u91 91),Z7522,(R Z490 u106 106)⟩,⟨Z1291,Z5277,Z1291,Z1291⟩,⟨Z2189,(R Z6278 u46 46),Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z7072,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4366 u27 27) u91 91),Z7720,(R u79 Z733 79)⟩,⟨(R u96 Z1528 96),(R (R Z5423 u27 27) u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6677,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3319,Z7178,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3594,Z7338,(R u4 Z146 4)⟩,⟨Z966,(R (R (R Z4807 u27 27) u78 78) u91 91),Z966,Z966⟩,⟨(R u4 Z1827 4),Z5672,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2635 u52 52),(R Z6835 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3782,Z7439,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1127,(R Z5135 u124 124),Z1127,Z1127⟩,⟨(R u103 Z2012 103),Z6002,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6968,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4131 u27 27) u91 91),(R Z7586 u52 52),(R u4 Z555 4)⟩,⟨Z1334,(R (R Z5319 u27 27) u91 91),Z1334,Z1334⟩,⟨Z2233,(R Z6342 u52 52),Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7090,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4506,(R Z7757 u52 52),(R u79 Z750 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6727 u46 46),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3376,Z7199,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3639,Z7364,(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R (R Z4863 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1877 53),(R Z5761 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6865 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R Z7459 u52 52),(R u68 Z366 68)⟩,⟨Z1177,(R Z5184 u124 124),Z1177,Z1177⟩,⟨(R u56 Z2047 56),Z6114,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z7018 u46 46),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4224,(R Z7639 u46 46),(R u68 Z592 68)⟩,⟨Z1447,Z5354,Z1447,Z1447⟩,⟨Z2261,Z6466,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7122,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4612 u124 124),(R Z7801 u52 52),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5482 u27 27) u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2472,Z6754,Z2472,Z2472⟩,⟨Z3424,Z7241,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37092 ok37092)
