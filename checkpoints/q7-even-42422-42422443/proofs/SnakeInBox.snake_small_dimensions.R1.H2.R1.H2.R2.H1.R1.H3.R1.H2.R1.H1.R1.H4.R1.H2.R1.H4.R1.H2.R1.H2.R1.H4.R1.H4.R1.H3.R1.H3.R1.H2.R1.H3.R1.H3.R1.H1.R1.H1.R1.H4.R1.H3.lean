import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s15412 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7231790286609372577804) (lf 155655) (lf 155655)) (lf 26941189316623) (lf 1892579) (lf 1884293)) (node (node (lf 11476787339) (lf 82473304375316) (lf 11476787339) (lf 11476787339)) (lf 1116994424494424216) (lf 7584194605) (lf 1080981569990950958)) (node (node (lf 5972893719) (lf 96767358402586) (lf 5972893719) (lf 5972893719)) (lf 5973286981) (lf 136905573990584) (lf 17047437402)) (node (node (lf 99517413499043) (lf 118759604551736) (lf 99517413499043) (lf 99517413499043)) (lf 122610110881991) (lf 3195205) (lf 15234924564))) (node (node (node (lf 1335435) (lf 81373390077966) (lf 1335435) (lf 1335435)) (lf 11879702701) (lf 9003056068993060733092) (lf 1135032459349426276)) (node (node (lf 95667109314694) (lf 972858889278554132) (lf 95667109314694) (lf 95667109314694)) (lf 68723570860077) (lf 16175194287) (lf 8043735278220454035508)) (node (node (lf 12550627475) (lf 12348489760) (lf 12550627475) (lf 12550627475)) (lf 6107521035) (lf 140204511707326) (lf 1080983764853276750)) (node (node (lf 2751782949) (lf 8560181070686570725444) (lf 2751782949) (lf 2751782949)) (lf 14564384969) (lf 3490139) (lf 124805710135328))) (node (node (node (lf 319495) (lf 828740400520101902) (lf 319495) (lf 319495)) (lf 12550824083) (lf 136905372803303) (lf 963869287846936620)) (node (node (lf 14026940557) (lf 855766396733489174) (lf 14026940557) (lf 14026940557)) (lf 1556664) (lf 1085498367919587504) (lf 17047175226)) (node (node (lf 2214813719) (lf 999920069864292384) (lf 2214813719) (lf 2214813719)) (lf 14295916739) (lf 3195157) (lf 136354878668890)) (node (lf 15637749925) (lf 122610245066907) (lf 3408241) (lf 1044959919260631078))) (node (node (node (lf 1253521) (lf 8191210130727875624974) (lf 1253521) (lf 1253521)) (lf 1098979476296319140) (lf 2056429) (lf 1144034163662995500)) (node (node (lf 10182981044251920580612) (lf 104463671476246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 954873085387358340) (lf 16712114405) (lf 14363033684)) (node (node (lf 4228046863) (lf 11140562982) (lf 4228046863) (lf 4228046863)) (lf 119311307530437) (lf 3522863) (lf 1022413881831981068)) (node (lf 26941055082509) (lf 1826911) (lf 126455381024812) (lf 1044959921408114758)))) (node (node (node (node (lf 548883) (lf 76969840738316) (lf 548883) (lf 548883)) (lf 97318524510351) (lf 59930430971973) (lf 2080901)) (node (node (lf 9887652990688889487364) (lf 972858889278324756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 11584834534455803985946) (lf 16175177957) (lf 139653413191726)) (node (node (lf 3825475609) (lf 104463939911706) (lf 3825475609) (lf 3825475609)) (lf 7047159881) (lf 2089211) (lf 138553766936676)) (node (node (lf 6641602578041397330052) (lf 12751192124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118211661586583) (lf 3457359) (lf 1022407285433204758))) (node (node (node (lf 1597603) (lf 7010438366023221690382) (lf 1597603) (lf 1597603)) (lf 11879702673) (lf 131407143297191) (lf 131956831477872)) (node (node (lf 3288473615) (lf 114359142055956) (lf 3288473615) (lf 3288473615)) (lf 4228341807) (lf 1974385) (lf 1117012566435643444)) (node (node (lf 14698373275) (lf 999903577189629984) (lf 14698373275) (lf 14698373275)) (lf 52232238784583) (lf 3514795) (lf 1080981572541087828)) (node (node (lf 3288670245) (lf 122059079008326) (lf 3288670245) (lf 3288670245)) (lf 14564368585) (lf 3424613) (lf 127558583386144))) (node (node (node (lf 1368199) (lf 990869989521358862) (lf 1368199) (lf 1368199)) (lf 33538930286613) (lf 136905372803241) (lf 1144016571476688940)) (node (node (lf 1812111379) (lf 999881586956828694) (lf 1812111379) (lf 1812111379)) (lf 13356277955) (lf 2056437) (lf 1144030866067587130)) (node (node (lf 2214780943) (lf 8560036937906308562980) (lf 2214780943) (lf 2214780943)) (lf 14430134419) (lf 3211553) (lf 139653413634148)) (node (lf 3154485291) (lf 9224371956933029609626) (lf 3252619) (lf 15235153968))) (node (node (node (lf 1646745) (lf 107761669537806) (lf 1646745) (lf 1646745)) (lf 4228325415) (lf 2056431) (lf 1144013273075974190)) (node (node (lf 14295441557) (lf 8560226081394077073430) (lf 14295441557) (lf 14295441557)) (lf 1026937276696404100) (lf 16980549845) (lf 16644735060)) (node (node (lf 158331889188880) (lf 11811651632) (lf 158331889188880) (lf 158331889188880)) (lf 134704738771141) (lf 3211577) (lf 15234859020)) (node (lf 90673421238057828838834188) (lf 17114587351) (lf 954862082686615559) (lf 1044959922079203408)))) (node (node (node (node (lf 1204357) (lf 7231862344203410636812) (lf 1204357) (lf 1204357)) (lf 131403519221903) (lf 130307766132933) (lf 1026937269984591879)) (node (node (lf 11610988683) (lf 7674584206371291693076) (lf 11610988683) (lf 11610988683)) (lf 105015911211163) (lf 15906676909) (lf 8412553066105004310580)) (node (node (lf 12416393367) (lf 127553684439066) (lf 12416393367) (lf 12416393367)) (lf 15638012103) (lf 208915598770236) (lf 16644964464)) (node (node (lf 8412526040113757855876) (lf 13288128572) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 972895731106496662) (lf 3490133) (lf 15234940950))) (node (node (node (lf 303109) (lf 8559964868217642598414) (lf 303109) (lf 303109)) (lf 16174686381) (lf 1071983720075411622) (lf 17047535751)) (node (node (lf 5435957261) (lf 693636808134836246) (lf 5435957261) (lf 5435957261)) (lf 12819325103) (lf 132507192074449) (lf 12482887738)) (node (node (lf 14832328845) (lf 1044942872669356064) (lf 14832328845) (lf 14832328845)) (lf 1712209) (lf 3211529) (lf 139654621462612)) (node (node (lf 7046832169) (lf 122060286967896) (lf 7046832169) (lf 7046832169)) (lf 16711885001) (lf 3178857) (lf 1022418281489170468))) (node (node (node (lf 598023) (lf 90169483231246) (lf 598023) (lf 598023)) (lf 1387141674136010772) (lf 9150634525732254580904) (lf 125355869110316)) (node (node (lf 14161191059) (lf 91269531746326) (lf 14161191059) (lf 14161191059)) (lf 14161600707) (lf 2056419) (lf 1144034164602519610)) (node (node (lf 6375612431) (lf 101166076067876) (lf 6375612431) (lf 6375612431)) (lf 1744981) (lf 3227941) (lf 17047683302)) (node (lf 11611234467) (lf 14832853205) (lf 3375485) (lf 124807320944700))) (node (node (node (lf 1812045835) (lf 118756785979406) (lf 1812045835) (lf 1812045835)) (lf 516135) (lf 1859755) (lf 138550143057966)) (node (node (lf 83573018345606) (lf 8560289131788860375062) (lf 83573018345606) (lf 83573018345606)) (lf 8486466154191170060422) (lf 16443416757) (lf 1884374)) (node (node (lf 11208532131) (lf 114361021104176) (lf 11208532131) (lf 11208532131)) (lf 9003002018649834406084) (lf 3391803) (lf 124804099473422)) (node (lf 130304007577765) (lf 14967087313) (lf 126455917895732) (lf 16846094424)))) (node (node (node (node (lf 1204359) (lf 101164465455116) (lf 1204359) (lf 1204359)) (lf 8781442908838841073806) (lf 134705543946405) (lf 136354072313861)) (node (node (lf 81605370723237347941498886) (lf 7674674278363839266836) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1126002723126591642) (lf 7584210991) (lf 16644472884)) (node (node (lf 14564139161) (lf 11140382752) (lf 14564139161) (lf 14564139161)) (lf 14564335817) (lf 139105000128732) (lf 2081016)) (node (node (lf 783718705347707014) (lf 14496235580) (lf 783718705347707014) (lf 783718705347707014)) (lf 1549287205720621080) (lf 3342681) (lf 1022421579353014298))) (node (node (node (lf 1351813) (lf 8191048001141289992206) (lf 1351813) (lf 1351813)) (lf 12550840499) (lf 13282160193960214593576) (lf 963865989312004140)) (node (node (lf 9731956877) (lf 738672804677025814) (lf 9731956877) (lf 9731956877)) (lf 139650796044462) (lf 132507057856689) (lf 15436562490)) (node (node (lf 14765211796) (lf 13288128544) (lf 14765211796) (lf 14765211796)) (lf 16174948497) (lf 3244301) (lf 131956832125040)) (node (lf 12416524455) (lf 1558297154291458122) (lf 3457387) (lf 16845668388))) (node (node (node (lf 1384583) (lf 101164599672846) (lf 1384583) (lf 1384583)) (lf 101716973625493) (lf 614443) (lf 1144030865128063020)) (node (node (lf 12013756563) (lf 936831191234347030) (lf 12013756563) (lf 12013756563)) (lf 55531042021443) (lf 1859763) (lf 1753166)) (node (node (lf 6375563287) (lf 122056797306916) (lf 6375563287) (lf 6375563287)) (lf 51132995510293) (lf 3457325) (lf 1022399588180606988)) (node (lf 12550758563) (lf 16980353243) (lf 3506557) (lf 1044959921273897028))) (node (node (node (lf 10403029131) (lf 127552879132686) (lf 10403029131) (lf 10403029131)) (lf 12416622745) (lf 9224444023323630321834) (lf 8043735274921919152174)) (node (node (lf 117657878806662) (lf 999883785980084250) (lf 117657878806662) (lf 117657878806662)) (lf 5436416071) (lf 136905641107641) (lf 2080982)) (node (node (lf 8338730055520019054755) (lf 936849882932019256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9003002017000365523092) (lf 3195197) (lf 1022399588717477908)) (node (lf 1062946280693907596) (lf 14899970256) (lf 1026922978682372154) (lf 639588115048153100))))) (node (node (node (node (node (lf 548871) (lf 675616912067182604) (lf 548871) (lf 548871)) (lf 91277957943850287122169894) (lf 1859779) (lf 1884295)) (node (node (lf 13624270987) (lf 84672327663636) (lf 13624270987) (lf 13624270987)) (lf 1531963) (lf 8389501029) (lf 1135024765519495214)) (node (node (lf 2214797333) (lf 101165404979226) (lf 2214797333) (lf 2214797333)) (lf 7047028805) (lf 1121530463204868280) (lf 15436906596)) (node (node (lf 125906229436579) (lf 120958627840056) (lf 125906229436579) (lf 125906229436579)) (lf 122610110881943) (lf 3260741) (lf 16845537300))) (node (node (node (lf 1597579) (lf 675618011578810382) (lf 1597579) (lf 1597579)) (lf 97318524526737) (lf 9003074083391570215076) (lf 1135032459483644004)) (node (node (lf 1187857) (lf 990873288056471572) (lf 1187857) (lf 1187857)) (lf 68723570810925) (lf 17114718439) (lf 1035944474608042036)) (node (node (lf 14698111123) (lf 108856349261856) (lf 14698111123) (lf 14698111123)) (lf 14698504387) (lf 140204511576254) (lf 136354072313934)) (node (node (lf 3288670247) (lf 114362497499206) (lf 3288670247) (lf 3288670247)) (lf 16711885015) (lf 3539291) (lf 15234203680))) (node (node (node (lf 581639) (lf 78069352366094) (lf 581639) (lf 581639)) (lf 837768498751226002) (lf 136905372803301) (lf 8412526040109193527340)) (node (node (lf 14027202705) (lf 882787994900365334) (lf 14027202705) (lf 14027202705)) (lf 1556656) (lf 1085498367919390896) (lf 136351924731962)) (node (node (lf 2214813711) (lf 1044957166320730144) (lf 2214813711) (lf 2214813711)) (lf 14295916691) (lf 3277077) (lf 1144046261378089050)) (node (lf 12416589993) (lf 122610245001371) (lf 3457393) (lf 16845684774))) (node (node (node (lf 1384593) (lf 104463134605326) (lf 1384593) (lf 1384593)) (lf 1098979476296319124) (lf 1941707) (lf 9298185928430976794668)) (node (node (lf 83418980840614172431630340) (lf 8560172038198548529174) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1026930679425286276) (lf 16712114389) (lf 119860995244116)) (node (node (lf 6375530511) (lf 118758396592166) (lf 6375530511) (lf 6375530511)) (lf 119311307530389) (lf 3375413) (lf 1022421578413490188)) (node (lf 33538393350157) (lf 6376087631) (lf 139649520558124) (lf 15235334214)))) (node (node (node (node (lf 548899) (lf 936825693675978764) (lf 548899) (lf 548899)) (lf 105015240155303) (lf 57731139018789) (lf 2080775)) (node (node (lf 1206973497100812292) (lf 999880487445200916) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1414163272302936090) (lf 16980517101) (lf 1135043457217167406)) (node (node (lf 5972959257) (lf 114359544709146) (lf 5972959257) (lf 5972959257)) (lf 13490512069) (lf 2056411) (lf 17047519332)) (node (node (lf 8412490009117514285188) (lf 972885277557686332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 122609976533143) (lf 3211601) (lf 1022408384944848918))) (node (node (node (lf 7158066364012550996100) (lf 7305586271203111387150) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16174686383) (lf 1071984270166999238) (lf 16644882567)) (node (node (lf 5435957263) (lf 118757188632596) (lf 5435957263) (lf 5435957263)) (lf 516155) (lf 62129454063665) (lf 9298185932829023305780)) (node (node (lf 981886983751221386) (lf 12751192096) (lf 981886983751221386) (lf 981886983751221386)) (lf 44535523106831) (lf 3547567) (lf 139652339761236)) (node (node (lf 3825541157) (lf 127556637229126) (lf 3825541157) (lf 3825541157)) (lf 16711885013) (lf 3457381) (lf 1859616))) (node (node (node (lf 1630343) (lf 999877188910317582) (lf 1630343) (lf 1630343)) (lf 31339638464533) (lf 9150666052579048063176) (lf 116559775957036)) (node (node (lf 10134659219) (lf 1044917583901622294) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 2007267) (lf 1080981570796257338)) (node (node (lf 4228128791) (lf 91270471270436) (lf 4228128791) (lf 4228128791)) (lf 14698569923) (lf 3244321) (lf 1144046262049177700)) (node (lf 3959791659) (lf 9224362949183415074970) (lf 3449251) (lf 16845766704))) (node (node (node (lf 1646761) (lf 8560181040999756775438) (lf 1646761) (lf 1646761)) (lf 516153) (lf 1958091) (lf 1144016571610906670)) (node (node (lf 117110136316053) (lf 114359276273686) (lf 117110136316053) (lf 117110136316053)) (lf 1468213065706651654) (lf 16980549813) (lf 17047388244)) (node (node (lf 1335331) (lf 104465416306736) (lf 1335331) (lf 1335331)) (lf 119311307415701) (lf 3227961) (lf 16845471756)) (node (lf 97318390292645) (lf 140202699612375) (lf 1026919680013271092) (lf 15235416144)))) (node (node (node (node (lf 1335429) (lf 90169349013516) (lf 1335429) (lf 1335429)) (lf 105015105904783) (lf 130307766132901) (lf 136353669611527)) (node (node (lf 11611021453) (lf 90169885884436) (lf 11611021453) (lf 11611021453)) (lf 1126004372998078634) (lf 16980484269) (lf 1144016572013559860)) (node (node (lf 14563877015) (lf 11006148640) (lf 14563877015) (lf 14563877015)) (lf 14027399365) (lf 1711436585126035516) (lf 138554572243056)) (node (node (lf 1368103) (lf 999913472794427452) (lf 1368103) (lf 1368103)) (lf 999917878962077846) (lf 3211609) (lf 16845553686))) (node (node (node (lf 565253) (lf 82472901722126) (lf 565253) (lf 565253)) (lf 16174686377) (lf 1908841) (lf 17047683079)) (node (node (lf 3288604689) (lf 7010456384819777716246) (lf 3288604689) (lf 3288604689)) (lf 17114325179) (lf 132507192074417) (lf 116560715481146)) (node (node (lf 14832279693) (lf 13153894432) (lf 14832279693) (lf 14832279693)) (lf 1513254010252492816) (lf 3227913) (lf 1144052858045300820)) (node (node (lf 7046897705) (lf 127557845188696) (lf 7046897705) (lf 7046897705)) (lf 16711884953) (lf 3228009) (lf 124805576097828))) (node (node (node (lf 79791760605869320014184452) (lf 91268994875406) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 101716973740197) (lf 9150666052579047833768) (lf 15436447788)) (node (node (lf 10403111059) (lf 96767089967126) (lf 10403111059) (lf 10403111059)) (lf 14161633475) (lf 2056403) (lf 1144039662160740410)) (node (node (lf 6375858209) (lf 936838887815741476) (lf 6375858209) (lf 6375858209)) (lf 51133264076869) (lf 3162407) (lf 139654890045564)) (node (lf 12550774955) (lf 16980353243) (lf 3416479) (lf 1859644))) (node (node (node (lf 2885787659) (lf 8191345238716696985614) (lf 2885787659) (lf 2885787659)) (lf 1515577) (lf 2056395) (lf 17047076910)) (node (node (lf 963853893275631750) (lf 122055857782806) (lf 963853893275631750) (lf 963853893275631750)) (lf 1035945575462789254) (lf 9298276040562678857908) (lf 16107880560)) (node (node (lf 12013838499) (lf 118759067680816) (lf 12013838499) (lf 12013838499)) (lf 8117540287063797563540) (lf 3473723) (lf 1022413881966198798)) (node (lf 130304007577741) (lf 14967054545) (lf 136351521865735) (lf 16846143582)))) (node (node (node (node (lf 1335431) (lf 9395732492) (lf 1335431) (lf 1335431)) (lf 8781505959233624260750) (lf 9003074085041039229124) (lf 136354072313863)) (node (node (lf 783705509597364358) (lf 101165002326036) (lf 783705509597364358) (lf 783705509597364358)) (lf 9224227823600260169882) (lf 7449731119) (lf 17047126068)) (node (node (lf 1269787) (lf 936845484885409824) (lf 1269787) (lf 1269787)) (lf 15638077641) (lf 139105000063196) (lf 17047715964)) (node (node (lf 1035920284480454790) (lf 14764703804) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1549287205720621080) (lf 3359067) (lf 15234973722))) (node (node (node (lf 1613957) (lf 84671925010446) (lf 1613957) (lf 1613957)) (lf 12148170915) (lf 1621353596925313064) (lf 9297942734051098345516)) (node (node (lf 11879456911) (lf 747680004065984534) (lf 11879456911) (lf 11879456911)) (lf 12819308721) (lf 132507057660081) (lf 131953878499386)) (node (node (lf 14765211788) (lf 999913472794427424) (lf 14765211788) (lf 14765211788)) (lf 131955422724240) (lf 3260685) (lf 1135039061855010928)) (node (lf 15637749927) (lf 1558297154291458074) (lf 3539307) (lf 1022413883576811558))) (node (node (node (lf 1646727) (lf 936826793187835918) (lf 1646727) (lf 1646727)) (lf 134702591025301) (lf 1630363545496010794) (lf 139652339433516)) (node (node (lf 14161240211) (lf 999881586957058070) (lf 14161240211) (lf 14161240211)) (lf 11953868501719538221060) (lf 1728691) (lf 2031694)) (node (node (lf 4228079631) (lf 127554355527716) (lf 4228079631) (lf 4228079631)) (lf 1531274456747122756) (lf 3522861) (lf 1022401787203895308)) (node (lf 12550758539) (lf 1810645) (lf 3539325) (lf 15235317828))) (node (node (node (lf 11476770955) (lf 675621310113693716) (lf 11476770955) (lf 11476770955)) (lf 16711622837) (lf 1941613) (lf 1117009267498057774)) (node (node (lf 1677910037) (lf 10335027226) (lf 1677910037) (lf 1677910037)) (lf 5973286983) (lf 136904835801273) (lf 131956025983066)) (node (node (lf 1351717) (lf 12348522552) (lf 1351717) (lf 1351717)) (lf 9003002018649834291348) (lf 3244349) (lf 1022407285298987028)) (node (lf 1062944631225090188) (lf 14899937488) (lf 126456320548922) (lf 6493893502061884063756))))) (node (node (node (node (node (lf 155659) (lf 82472767504396) (lf 155659) (lf 155659)) (lf 91277957943850287122169870) (lf 1859747) (lf 2031751)) (node (node (lf 11476885643) (lf 828743699054985236) (lf 11476885643) (lf 11476885643)) (lf 1414164371881812010) (lf 7315693613) (lf 1117012566032990254)) (node (node (lf 3825410069) (lf 10335256602) (lf 3825410069) (lf 3825410069)) (lf 5973352521) (lf 136904768684216) (lf 131956697071716)) (node (node (lf 99517413531813) (lf 122058139484216) (lf 99517413531813) (lf 99517413531813)) (lf 119311441649815) (lf 3342661) (lf 1022401787874983958))) (node (node (node (lf 1335443) (lf 6789077437138304417806) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 131407277777095) (lf 139653278638180)) (node (node (lf 1140973581) (lf 9932603412) (lf 1140973581) (lf 1140973581)) (lf 1423171021246464044) (lf 16040911023) (lf 1144030865664933940)) (node (node (lf 12550627467) (lf 122052099407904) (lf 12550627467) (lf 12550627467)) (lf 14698504331) (lf 1148555359906676926) (lf 1135026961187029070)) (node (node (lf 3825541159) (lf 8560262136579375169606) (lf 3825541159) (lf 3825541159)) (lf 14564384921) (lf 3514795) (lf 124808529051680))) (node (node (node (lf 1171591) (lf 855761998686978062) (lf 1171591) (lf 1171591)) (lf 1482805) (lf 136904835899593) (lf 1144013272941756460)) (node (node (lf 936845489248256140) (lf 936831191234117654) (lf 936845489248256140) (lf 936845489248256140)) (lf 12752191664) (lf 1085498367650955440) (lf 8043735281518988918842)) (node (node (lf 4228128795) (lf 14898937888) (lf 4228128795) (lf 4228128795)) (lf 14698602707) (lf 3326229) (lf 1135043460169957466)) (node (lf 15637815465) (lf 9224371956933029675210) (lf 3482023) (lf 124806381404208))) (node (node (node (lf 1646737) (lf 7305793436785970806798) (lf 1646737) (lf 1646737)) (lf 1098977826827436180) (lf 1941675) (lf 139653413175340)) (node (node (lf 10182981059645284720644) (lf 107762206408726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 8412670170696942895236) (lf 16712114357) (lf 15436775508)) (node (node (lf 6375858199) (lf 122056931524646) (lf 6375858199) (lf 6375858199)) (lf 121510599237829) (lf 3424565) (lf 1022431474018287628)) (node (lf 33538124849165) (lf 14967070935) (lf 117659422220334) (lf 16845946950)))) (node (node (node (node (lf 77978150488493595035746308) (lf 999876089398689804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015240155279) (lf 1603340847951945764) (lf 2080903)) (node (node (lf 1206988890464952324) (lf 9932374036) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 1414164371814563866) (lf 16175177901) (lf 1144052855495163950)) (node (node (lf 5973155865) (lf 118757591285786) (lf 5973155865) (lf 5973155865)) (lf 14027399367) (lf 2056379) (lf 2031846)) (node (node (lf 8412526037914533249156) (lf 990899676335603772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 999917878962176198) (lf 3260753) (lf 124804636573718))) (node (node (node (lf 106501) (lf 8117243010447808053262) (lf 106501) (lf 106501)) (lf 11879686313) (lf 1071984270166999206) (lf 138553901244540)) (node (node (lf 2214731789) (lf 122055723565076) (lf 2214731789) (lf 2214731789)) (lf 4228341807) (lf 13577312605488510992432) (lf 139653413240884)) (node (node (lf 10403094669) (lf 891820483057057824) (lf 10403094669) (lf 10403094669)) (lf 52232238784527) (lf 3383707) (lf 1144039663905570900)) (node (node (lf 7046766629) (lf 122059750096976) (lf 7046766629) (lf 7046766629)) (lf 14564368537) (lf 3506533) (lf 2056224))) (node (node (node (lf 204807) (lf 1044913185855111182) (lf 204807) (lf 204807)) (lf 33538661720085) (lf 9150666052579048063144) (lf 14362705964)) (node (node (lf 10403094675) (lf 10066591766) (lf 10403094675) (lf 10403094675)) (lf 14161584323) (lf 2007251) (lf 1135024766324801594)) (node (node (lf 6375612439) (lf 96768029491236) (lf 6375612439) (lf 6375612439)) (lf 14698569875) (lf 3277089) (lf 1144052859119042660)) (node (lf 3959808043) (lf 1810525) (lf 3187075) (lf 124806918275128))) (node (node (node (lf 7379454317793767374980) (lf 108861181181966) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 3825524759) (lf 1958059) (lf 116559910174766)) (node (node (lf 14295670933) (lf 118757322850326) (lf 14295670933) (lf 14295670933)) (lf 963880284776317062) (lf 16443547861) (lf 14631485530)) (node (node (lf 2617548835) (lf 107763951239216) (lf 2617548835) (lf 2617548835)) (lf 134704738771093) (lf 3277113) (lf 1022399588314824718)) (node (lf 97318390292621) (lf 139652943790294) (lf 1026919677798285319) (lf 16846028880)))) (node (node (node (node (lf 1597573) (lf 7674638245168773726220) (lf 1597573) (lf 1597573)) (lf 105015105872015) (lf 134705812644005) (lf 139652204494855)) (node (node (lf 774698310208405636) (lf 91269397528596) (lf 774698310208405636) (lf 774698310208405636)) (lf 1126004372998078618) (lf 1135039063399366828) (lf 116560312827956)) (node (node (lf 12416393365) (lf 999890383049900064) (lf 12416393365) (lf 12416393365)) (lf 14564270277) (lf 1711436585126035516) (lf 17047617648)) (node (node (lf 3154452519) (lf 13959299132) (lf 3154452519) (lf 3154452519)) (lf 1777753) (lf 3227993) (lf 124804904779802))) (node (node (node (lf 1155205) (lf 693632410088325134) (lf 1155205) (lf 1155205)) (lf 16174686353) (lf 62129454227529) (lf 17047683207)) (node (node (lf 5436088337) (lf 8191048005539336503318) (lf 5436088337) (lf 5436088337)) (lf 17114325167) (lf 132507191877809) (lf 14362820666)) (node (node (lf 10335977612) (lf 936857579513495584) (lf 10335977612) (lf 10335977612)) (lf 1513271052884049936) (lf 3260681) (lf 136354073329754)) (node (lf 11342766245) (lf 9150562459341049888920) (lf 3260777) (lf 1044959919126413348))) (node (node (node (lf 1106053) (lf 96766553096206) (lf 1106053) (lf 1106053)) (lf 101716973740181) (lf 9150666052578913616040) (lf 17047060524)) (node (node (lf 12013723795) (lf 8191183113528157863958) (lf 12013723795) (lf 12013723795)) (lf 8338874188302428700867) (lf 2056371) (lf 9298239979323086733370)) (node (node (lf 1812127759) (lf 11006345252) (lf 1812127759) (lf 1812127759)) (lf 51133264076821) (lf 3375405) (lf 139654621692016)) (node (lf 11611234443) (lf 1810651) (lf 3441021) (lf 2056252))) (node (node (node (lf 5033271307) (lf 8560289127390813863950) (lf 5033271307) (lf 5033271307)) (lf 1405154423310975000) (lf 2056363) (lf 136351119425582)) (node (node (lf 963853893275631750) (lf 127553416003606) (lf 963853893275631750) (lf 963853893275631750)) (lf 1646665) (lf 136905641238745) (lf 2031830)) (node (node (lf 11476983971) (lf 120958090969136) (lf 11476983971) (lf 11476983971)) (lf 9003002018649834406036) (lf 3506491) (lf 15234875406)) (node (lf 792728653582860428) (lf 14832836817) (lf 139650057429044) (lf 15571116136)))) (node (node (node (node (lf 1597575) (lf 666610812324053006) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 9003074085041039229092) (lf 126459139104868)) (node (node (lf 79174434898054) (lf 882786895388966932) (lf 79174434898054) (lf 79174434898054)) (lf 33539064504365) (lf 16175194343) (lf 1135006070466002996)) (node (node (lf 6107389979) (lf 11811553312) (lf 6107389979) (lf 6107389979)) (lf 15638143177) (lf 140203773386943) (lf 117661971939406)) (node (node (lf 1035923583082487942) (lf 14898937916) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14564384981) (lf 3391835) (lf 16845586458))) (node (node (node (lf 122887) (lf 747675606019473422) (lf 122887) (lf 122887)) (lf 12148170899) (lf 132506789404901) (lf 1144009974406823980)) (node (node (lf 14026940559) (lf 828744798566613014) (lf 14026940559) (lf 14026940559)) (lf 12752191664) (lf 132506789224625) (lf 16644522042)) (node (node (lf 120956615032972) (lf 13959299104) (lf 120956615032972) (lf 120956615032972)) (lf 14430150867) (lf 3326221) (lf 139654084608112)) (node (lf 11879653541) (lf 1558296054712582170) (lf 3285391) (lf 124805710315558))) (node (node (node (lf 1384581) (lf 999877188910546958) (lf 1384581) (lf 1384581)) (lf 134702322458773) (lf 1958125) (lf 8855419034664868462636)) (node (node (lf 46732801155093) (lf 10066821142) (lf 46732801155093) (lf 46732801155093)) (lf 97926681115941660810297348) (lf 1126034062429536434) (lf 16912449614)) (node (node (lf 6375563279) (lf 96768163708966) (lf 6375563279) (lf 6375563279)) (lf 1531274456545656852) (lf 3408175) (lf 124803965255692)) (node (lf 1417261) (lf 2072797) (lf 3383707) (lf 16845930564))) (node (node (node (lf 13624254603) (lf 6789077440436839301140) (lf 13624254603) (lf 13624254603)) (lf 16711622825) (lf 7584194661) (lf 1144030865262280750)) (node (node (lf 2214797335) (lf 90170288537626) (lf 2214797335) (lf 2214797335)) (lf 7047028807) (lf 136905574121688) (lf 16644784218)) (node (node (lf 55528894341157) (lf 108863999754296) (lf 55528894341157) (lf 55528894341157)) (lf 122610110882003) (lf 3350935) (lf 1022418280415428628)) (node (lf 1062946280693858444) (lf 14765719760) (lf 139650460082234) (lf 7674485122781442850828))))) (node (node (node (node (node (lf 548875) (lf 792710503452639244) (lf 548875) (lf 548875)) (lf 105015240155307) (lf 1876069) (lf 2080773)) (node (node (lf 13624369291) (lf 936830091722489876) (lf 13624369291) (lf 13624369291)) (lf 1414164371881811994) (lf 8389500973) (lf 9298140893534214635566)) (node (node (lf 5972893717) (lf 8191210137324945391642) (lf 5972893717) (lf 5972893717)) (lf 7047094345) (lf 2072827) (lf 16644866148)) (node (node (lf 125906229502117) (lf 127555697705016) (lf 125906229502117) (lf 125906229502117)) (lf 122609976631447) (lf 3162439) (lf 124804636344342))) (node (node (node (lf 1597587) (lf 675618013457858574) (lf 1597587) (lf 1597587)) (lf 11879702697) (lf 128108608413863) (lf 139653278654564)) (node (node (lf 2214731791) (lf 108861583835156) (lf 2214731791) (lf 2214731791)) (lf 1564735) (lf 17114718383) (lf 1080981570393604148)) (node (node (lf 14698111115) (lf 491552) (lf 14698111115) (lf 14698111115)) (lf 119860392116362) (lf 3227907) (lf 16644882510)) (node (node (lf 7046766631) (lf 118760544075846) (lf 7046766631) (lf 7046766631)) (lf 136903762043033) (lf 3375461) (lf 124809065988128))) (node (node (node (lf 1237127) (lf 936826793187606542) (lf 1237127) (lf 1237127)) (lf 33538930286629) (lf 136905372803273) (lf 8412553061706957799468)) (node (node (lf 1543675923) (lf 990874387567869974) (lf 1543675923) (lf 1543675923)) (lf 1507504) (lf 1085497268139327664) (lf 1117009268303364154)) (node (node (lf 6375612443) (lf 15570108448) (lf 6375612443) (lf 6375612443)) (lf 14430134467) (lf 3178785) (lf 136354878750820)) (node (lf 15637881001) (lf 9224371956933029675162) (lf 3539313) (lf 1044959919931719728))) (node (node (node (lf 1384601) (lf 8560172033800502018062) (lf 1384601) (lf 1384601)) (lf 1098979476296204436) (lf 1958115) (lf 1144052855360946220)) (node (node (lf 12147925139) (lf 108861718052886) (lf 12147925139) (lf 12147925139)) (lf 1026937276495052932) (lf 16980549861) (lf 131955623329876)) (node (node (lf 6375858191) (lf 127554489745446) (lf 6375858191) (lf 6375858191)) (lf 121510599237781) (lf 3473717) (lf 1044959917515800588)) (node (lf 90673421238059478307651620) (lf 17114587355) (lf 12080701492) (lf 1022435876628267088)))) (node (node (node (node (lf 1138821) (lf 9395503116) (lf 1138821) (lf 1138821)) (lf 131404458762415) (lf 1603340847750348836) (lf 14362402894)) (node (node (lf 9731940491) (lf 7231862348601457147924) (lf 9731940491) (lf 9731940491)) (lf 105015911276699) (lf 16980484325) (lf 837768491972378676)) (node (node (lf 10268893333) (lf 122056126218266) (lf 10268893333) (lf 10268893333)) (lf 14564270279) (lf 208915598770268) (lf 2080998)) (node (node (lf 8412526040113556504708) (lf 13153894460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 999917878962176150) (lf 3375445) (lf 1022435872735952918))) (node (node (node (lf 172037) (lf 8191029986742780477454) (lf 172037) (lf 172037)) (lf 11879686289) (lf 1044962122311188646) (lf 17047535749)) (node (node (lf 3288473613) (lf 127553281785876) (lf 3288473613) (lf 3288473613)) (lf 516143) (lf 13577312605488510795824) (lf 1144052855897817140)) (node (node (lf 14832328853) (lf 936856480001851424) (lf 14832328853) (lf 14832328853)) (lf 100949364644900102929465358) (lf 3178761) (lf 139653413503060)) (node (node (lf 3825606697) (lf 127557308317776) (lf 3825606697) (lf 3825606697)) (lf 136903762026649) (lf 3539301) (lf 1022408385884373028))) (node (node (node (lf 335879) (lf 9529720846) (lf 335879) (lf 335879)) (lf 1387141674337476644) (lf 8855486620552901755048) (lf 119858310889516)) (node (node (lf 12013707411) (lf 90170020102166) (lf 12013707411) (lf 12013707411)) (lf 13624729795) (lf 2007219) (lf 1117012566838296634)) (node (node (lf 4228128783) (lf 7674674287159932289060) (lf 4228128783) (lf 4228128783)) (lf 8043744303020015894674) (lf 3359011) (lf 139654084739184)) (node (lf 11745468587) (lf 68725718605909) (lf 3219847) (lf 16845832248))) (node (node (node (lf 1006739467) (lf 114358739402766) (lf 1006739467) (lf 1006739467)) (lf 4228177943) (lf 1859787) (lf 14362722350)) (node (node (lf 7822230218758660702340) (lf 8191345243114743496726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1035937878814244998) (lf 16443547829) (lf 15302574180)) (node (node (lf 1306066984232058915) (lf 108863462883376) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 134704470204565) (lf 3359035) (lf 1022401787338113038)) (node (lf 97318390243469) (lf 14967087321) (lf 1026919680147488820) (lf 15235481688)))) (node (node (node (node (lf 1138823) (lf 96766418878476) (lf 1138823) (lf 1138823)) (lf 8781505959783715651750) (lf 128108474179749) (lf 17047404679)) (node (node (lf 5301985295) (lf 96766955749396) (lf 5301985295) (lf 5301985295)) (lf 1126004372998013082) (lf 7584211023) (lf 14362771508)) (node (node (lf 14563877013) (lf 1044926379994693664) (lf 14563877013) (lf 14563877013)) (lf 15638012101) (lf 139105000128748) (lf 16913465468)) (node (node (lf 10846892702916925472774) (lf 990910671452045372) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1549287205720621080) (lf 3277145) (lf 1022413882771505178))) (node (node (node (lf 1220741) (lf 7010456380421731205134) (lf 1220741) (lf 1220741)) (lf 8855234388183685070992) (lf 62129454227497) (lf 139654889267324)) (node (node (lf 5436219409) (lf 84672461881366) (lf 5436219409) (lf 5436219409)) (lf 140200551866543) (lf 132507057856721) (lf 119859250413626)) (node (node (lf 120956615032972) (lf 1044943972181000224) (lf 120956615032972) (lf 120956615032972)) (lf 16174948553) (lf 3195149) (lf 1135026967227105370)) (node (lf 11879653543) (lf 1794139) (lf 3359083) (lf 15235055652))) (node (node (node (lf 1187975) (lf 8191183109130111352846) (lf 1187975) (lf 1187975)) (lf 99517816152213) (lf 892971) (lf 117659287535660)) (node (node (lf 14161207443) (lf 101165136543766) (lf 14161207443) (lf 14161207443)) (lf 1613893) (lf 1859795) (lf 1144052856300470330)) (node (node (lf 4228079639) (lf 118758262374436) (lf 4228079639) (lf 4228079639)) (lf 48933972254741) (lf 3440941) (lf 1022395190134030348)) (node (lf 12550791339) (lf 14832853205) (lf 3473789) (lf 1022431477776384068))) (node (node (node (lf 9597722763) (lf 122055320911886) (lf 9597722763) (lf 9597722763)) (lf 12416622761) (lf 1663147) (lf 1135002771931119662)) (node (node (lf 117657945956486) (lf 855768595756744730) (lf 117657945956486) (lf 117657945956486)) (lf 4899528773) (lf 136905641238713) (lf 16913186940)) (node (node (lf 12013854883) (lf 122057602613296) (lf 12013854883) (lf 12013854883)) (lf 9002984002601856041108) (lf 3522875) (lf 16845488142)) (node (lf 1062946280693907620) (lf 14899970264) (lf 1026922978548154426) (lf 16846225512)))) (node (node (node (node (lf 1204363) (lf 7674512145478718750734) (lf 1204363) (lf 1204363)) (lf 62125695688749) (lf 8707908163813707907236) (lf 136354743484423)) (node (node (lf 95667176464518) (lf 936830091722719252) (lf 95667176464518) (lf 95667176464518)) (lf 68723570860085) (lf 17114734831) (lf 139650056962100)) (node (node (lf 50031738707987) (lf 999900278654697504) (lf 50031738707987) (lf 50031738707987)) (lf 6107553867) (lf 140204511707358) (lf 138552827412558)) (node (node (lf 1384489) (lf 15570108476) (lf 1384489) (lf 1384489)) (lf 136903762043093) (lf 3473755) (lf 124805575901216))) (node (node (node (lf 188423) (lf 792711602964267022) (lf 188423) (lf 188423)) (lf 12550824099) (lf 136904835916005) (lf 810742496161595436)) (node (node (lf 11879456909) (lf 82467398877206) (lf 11879456909) (lf 11879456909)) (lf 12752191664) (lf 1085498367919587536) (lf 138550948364346)) (node (node (lf 14765162636) (lf 14496235552) (lf 14765162636) (lf 14765162636)) (lf 14698586323) (lf 3162383) (lf 138555109851260)) (node (lf 12416524453) (lf 1558297154224209946) (lf 3375473) (lf 1022425978204897318))) (node (node (node (lf 1646725) (lf 9529950222) (lf 1646725) (lf 1646725)) (lf 828761849185206420) (lf 1941731) (lf 1117012565898772524)) (node (node (lf 10182836929063844724740) (lf 8191210135125922136086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 125908377182403) (lf 16980582645) (lf 2080846)) (node (node (lf 6375858203) (lf 101166210285606) (lf 6375858203) (lf 6375858203)) (lf 121510599237843) (lf 3457327) (lf 1022407284762116108)) (node (lf 33538393350181) (lf 16980353237) (lf 1026915282100977708) (lf 1022431477910601798))) (node (node (node (lf 10403045515) (lf 7674521155976508391444) (lf 10403045515) (lf 10403045515)) (lf 16711622809) (lf 8389533805) (lf 981902378188619822)) (node (node (lf 3825410071) (lf 91269800181786) (lf 3825410071) (lf 3825410071)) (lf 5436416069) (lf 136905574121656) (lf 138553095848026)) (node (node (lf 88253503491431971867082756) (lf 114361557975096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119311441748167) (lf 3547567) (lf 124804502355988)) (node (lf 1433647) (lf 1876195) (lf 1753223) (lf 78074720927756))))))
set_option maxRecDepth 524288 in
private def p15412 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa6e286829a878b142c1e243cb8a160f2a0bcc40502f10b5620182d48143011405040f9880210c207ac04701e903de02380f8813f011c07b409d808a027a04dc04501350256022809c806b00d404a40ef806e03ba078c04701e110761ff841c88430ffc210442f880210ba216c401085910ae200842a831300e40c44191807206420c6c0390319063e01c818e85c700ec17142e180760b82173c03b05cd0b9601d82e485d300ec17442958a1a0a5220fc3ff083d108e1ff84228a37141c28d49b9808a28ca4dbc03b1371078e150811d13b626da0efc1e303be204a041c09b0102020c23c4a3791fe24640a1885283b711c40ed81d909ba0d1c1a4802a8737041c019839a946b04fc09c8079012928ce05e8a2e94630b3c1774a2f81060272516c4e1088613f2148c29108f128ae242817d03cd106e27089cd083517e6271839f0a0117c61fe805d876217e202ac0550be21104273862e80ab004c02a805d033217dc3004a298b4e158c206824f086609cc27f45f7880217da513c5670ab317142ac49f792aa2294125897a8fef0c7c4dd47ed839a0a122fbc4410bed1f76220849d098116262e2858887370d5c1cd47cb84861372384c1cd05520a12348c24f0b5716ac2e285668cc7157c2b9464782fa1eca321c40b0fe918860d087c08c1f014c310808c8bf7127c29045f7893a10b22f8c4a104561302299c5c50b55006e00d85090c1113262e4853300a511a62d485cb0ba90806088806c8037006c10085f108d2130c2fb84c9046a0dec4eb83b30a0117e61d9806c8be3011402585f109f617e43f687e506561dda2fcc4d3008e012c1c8860e8be3011c3c985f104da1f3a2f8c0490f8517963c9826d0f85080600d85f70672080229ac5fb053e17c2100c4c90bf2140425e820113ad11d629a805284031f2c269847508d2011c022804900961ddc3e18219072208042f2439b873603842c985418b9e1502311c645053e19221cdc3010735188629b85308b2b16542e486178a9605a22fcc449074617ac28486168bd70ecc2efc33900d914fe2e6853e8b17162c29bc5cf0a6d006e00d85f708d2130425f85df007200ec3fb87b908161f722efc0c3099213fc0e18a270a121344234806d13ca10b4318401b8bee134423484c91452177c22184c1097e106c27f841d0386030c01d806d0036070c13d82310311177e2fb84690bbe17ac0e18449098117de23484c9088e12fc2f7c31909f917ae2ef8a290bde188428687d5046a17aa2f7c5df145211d4234850d09861c243ea85eb018207e413d85ef0c8e1a422f7c29f0c8517ae13d85ef13ae17dc14f85ea8bdf17e414f85ee8bbf28a426484ff0892111c2ef46218c42188c1bd45df8faa27dc2ef829d053e1aac33149f78a1a27dc16345df89aa11d4264864304c600dc2ef86231455177e15080370d56177c515c37b058d1aae11882c68c8717bc35585eb054201b41bd8643012607e2514c4d50a1a132451384430faa09fc28087cf022e098c3c182490d561a4416382a10462190a513c4c909fa046427f46478546191a512c79d02821e4a4fbc5f90bee0dea29ac53501c216f42a1462780a627dc2cb45518b921542312c6250c4e01b2511c0bd00d9288608c806c943f08ac162437b846a08cc036428983960a84144437386e613341bd42b78a12129c15b4a1d823a276c4e545778aee15fc2d14a1b8a12128c2904a198232070c50bc0c300d928562bf857694270aac1424a038ade17424dac0bb0139145e2458516889b0c5c03642998a1a113414c89b5047e0904501447793ee014a226c50d08ee07640ed844c9423152c2b5c5c90ad5283e2138450941b128426145b98b72116a505c49f0a3d14661e98519099a0f1214bc50d03ae0ac414b459b8bba166a1efc4e907be1462504c49f0a4915b6029856d04e9281e06980f8940b143414b45b786820d0c01542b7856e14822d0c1bb036a1072296c52d0b6e116a294c5290b41174e28682988b3b174c2ce4a03864a0c8c015456188061014015452b8a561582101c1cd04052806236845d03ed0a4e2368469052527fe0e6828c93fb044c07849fb8b3617742e8455f8b8a157a079c0a1013e007c03080f293f3032c077456d8ada27de2de853484cf00e40da81710319097e12f84cf04cd27d602481b7041606624f9c5410b9e1522068c345078d033e06880cf09b927c611c829293df0c3419d49ed86fa13724f5c0db06c20f041a749e9806e045403649e7884e0c444f14937880210a423c493582e2062a497c04b13cd24b649682f905ee24ba496c93505fe24b2498c9e9126e0bdc49849e985fa0c0c49649e7859e0bb248bc1a30362245a4f1c04913c5279602481b900d9278e0cd802905e127864a384ab1279277e0da804902e2066a4eec20b009206dc0ce45878b9a161a273c50909cd276e2ba85290b420eea273c4a7056a1482247c507091e139c28b49d98a0e0f7426f851893af09f413f806c93ab0c6c036456f8bba15ba4e0c4851381274e1ff841a93a303b409c49cf84f6098a4e6c31509f9272e08e828c9393137c4e3c5070a31271624382a30a2115c62e985709387141c28b49c182fa103a4dfc50d052526f618b845293770f3c1dc49b985920c2c27084e305c926de08e8288936b0f2c26d8298889b0f2c1a5834d0055112e225806b0899) (q (ReplayFast.packedGroup 6 0x2144205824b10f2216427b8ac08aa70d5c000804d00a2091407185458a8a154c1cb425d85ba010c4368ae90082214c01b825d09ca13bc428852510d2160c43c81bb141d160e205861e8a4b0b2417242dd808621b4214838507160c341fd400380060134028839705ba160c2cb4429885201a404f44298bda21c4021886d0082214c2928879085203d4087811110421414309835714aa21a2214cae9008621b4013802501960bc44108429083213bc172886906ae184a20ccae90082214c56088590c2617cc1ab824b10d2214420c82e48853010c436804110a610a427289b709c229ac434885106ae102c30845ed808621b402088530a4a21e45748113061e03d41da80cb09ca26dc27c84e1104221a442c826710a2092c20585ec95d3010c43687770eea2ba4089838515850e261c484dc95d30104429804310da1ddc3ba8aef0712137406b81770c66066c03380f08c67010c436838b0082214c5748a570c652bbe3ba877715db035c07b49e380d2019c4f14aeb8372066a574c42709f900de087803695cf05c40c44a6b831a099c0e0842c847f08fc5354a4781f2291c2154ae5884607044e94ae3897612d423c49f9856627e2570c23109812b7e24e8441097d2b7656e850507620ecc263c37b098b131c22e84c495bb0ce41f9833713ae141228bc4df0a2d2b6e28789fb0b9d2b661598520948b14a423f8a44954b044404f46178992185a0eac1d103aa2a92068c3e501a12b5e21e849d097d167e299859e939b0ba418b89cc95ab0f9c2184ad3862e0b8a568c1cb05092b3e0b88198959b070422740e7847a039c1314acb853e144220ec49108392b26224805500d92b1e27a84dc958b044427c8ac381ea035e06b80d509b9076611f81d90ba52b0608881b90501109621282ee896312dc2588478957f09640774abd862e2aca2bcc48908a114f616d85790a792aee18882f2957313ec2294ab7835600c401f80ff08ed2ad60e3831d09f611521b4c36106d21372559c41105c52a8605c8aa09563105c1714aaf81b21372556c17303192aae20b84549553037c0028088954f032407045b9859216e421f82e4954b08f4015409980de0262551c07701720252226c1bd031900ee01d844c954301dc01a488f805e00cc018888e8b730c2c2dc416d82da05fa54fc1ef03152a7626785d2953705544224a99835a11da502c2b3140a11b4290453b8a76150a54bc0d301e92a5624989c295270c7422a4a9182fa1032146c45905192a3e14f87ec94e70acc1498a7313850236056808c951b04741454a8b875613f2544c18704c929b60768a6c88b714ac22d41db83b6174a543c3a314fd168627085a094f3121c53c4a85812e21dc519890e95070acc2914a81830e097a2d2c11d0b4929fe272827b0a0129f608780f094f708e42e9441d830e107253cc2a30a290dde27880ed06ed29de0e582a11425081604b849b04090a5607b89e701aa0a524e7c4e5139d0cbe18f809709360cba53ac113013d29ce22e85208527133c1498520894f129c2904a7189e203b41ba4a6f86ea0dcc27682e294db13c41314a6b83b226fa534c23904c5299e0c38a658922108a531c1d3137d298611c84dc94bf120c28740818102028252ec3d507ed296e16682e094af128c21845c38562170a2d0c43f085f10ac217845d094a168452b819894b305cc0c4429982520a6252bc1710839295616482ec94a71444501828694a3128c187831d0855293e25180f9085629360dd845494970cf41b84a4982822382523c1bb033129162ec850e888b0c3c18884fc8837111420d4a4380fe026a520c0cb01e128fe0698a3d822203c251dc1c7089d28e60e985d2946701fc0504a3193f61452517c4870a29170e0eb89be874f019c1d385050b8614024dac07f1369287603f8094844f08a4113806c8b5b0ad428fc4a70a3d16462c885ac941727ec28749eb817a0272307c84f029620ca2f5c4df09fd17760e2844e8b9f0c7c1dc45cd845e08b403645cb804e03c22e4c0d301e10d261c9838d069203c22e2c3e5068a0f122e1c4e1089d16f60e284528b7702ec04e45b985920bc22dac02d0c1d078e0e581e28107011404145b3866e17aa2d4c2ab1439106e1ff841a8a33142c28c40f3808e03ca2d2c2a913fd0df61be89ea81bf00bc06f417f806205fa16dc03305b50b7601982dc811300b4044408b805a022a046c02d0119038e01780e2813300f404c41978082065a072c02f01c9038601780e085d7010c175416f8bba05ba2c1c5bd0b0514ee2de853a8b3316f42da458d8b7a1632006c5c9001915fe2e485b28ab715fc2ad45918b4a16422c2c5c50b7116062e285c28acb172c2b2457d8b9616a22bcc57d0b09154e2be85988a9f173c2c045318b9e15e2297c5cd0aa5116e2dd845a82df153c0b740538a62014a293c52f00a50036293800c9413012c5184a07808a28ba4fec04713f917ee28485fa936b01144da401b8a0e006a4fcc5091411145e283851693e3142450543df8a0e0f7a2d0c3ff0b4100de01b89f893cf011c50340d18a1603424edc50d13e124d60da89348a4b06ec4f34199809206620cdc04903350bc602582f085df012c17742ed80960bb2179c04b05e5148e28485228a431424290451f8a121492218c5090a3d0676024819c831700e40c543c98a160f221e3c50b078d) (ReplayFast.packedGroup 6 0x2a8c09a4b1389960ffc49a8260962305cc26e4219954608621a2c34508d62c22587c3eb13e10a2650182888a1f0f3c2874b0d90be05444934acf89422b3a1a3c38f07260d1c1774b0b927e21c40a488ec96130fac2184b07894610aa174c31505d104a6094813a93f727ec52f4b05879e1c02581c06906752c061e783ba95ff0f3c1de418989c206222c2c3070991140e26785028937126c2c24afd8092012c07c4ae5879e173e1f185ce8b17162c199441f8922107a544c11d0b7d250e24b84ac8f97009c01487ca8b2316442074179847605e24a0c4a30859249606680ee8cc7198c102491f862a0b82426c31f077907464a1884d02c6232a0bcc1d102f10f1e1e3812a91b704ac066813e83fb299c0fe804c91ab009c09548c794aa04aa445c4ef1511217605f8034909304b40fd4841908622fc0b18924904f2124463816312812096412882711b520960a6814910b908f611e891f117a058c420423d847a23540a88824903b21ec44581631039203640687f902c6200a2dfc3e3063e0efa296c13f017e28d2165c2cb05c1108e08b80ee881b044c07a42d385a60d3a1e4cae508a6274a1e3c023069d06262118ae503110d3629685be869708c4192c48d0985027e552809f021e098a191c4830819013e1ea8323009e0f1c1e4834d064a00aa191c34b06460f12168c02905a2291a0bcc18102f1284e11c8a388a2314445018a1288b70c7c22d820495af12340e981f695a3071c22a4acf839e123423c4ac987aa0a6255fc3d307ce146628d84630a31177e19b85de951f2b2c5018a8e95730a745684857888e2b220edc50d03b511ce239885680fb045403e43a780d20e9a523c4a3148d12e60e284b8832f069c0cb4ab3838e2ae22dcc3170b71096e18d8ab2837f06fc12d42db821e0b6a30fc1c10c3d1f660dd87d882db06840b64425822a2afa188c31108492ac62448ad68133029404c4a9f837a2a7a1bec2cd06f906d60da8ace800300f40004a6789de299a504c30d1411006e230801a926b00e449a485794aa021c095423d8292053442b4107847a2ac2070c10701c10cbe1f1832e8aef15dc1454a218386288257dc1bd03112be60e2845495ef0c641da44b9897207c411b4af5817a2872579c10d09912bc605d8a4295df12a419d4a4f949e112a574c01d05c52b9e06080348be707142f94ac5810e021423c482782a2209a560c0c3038a12f411b4ab1847600aa530c50d14c12abe09281210ac12aae05d8082871b100c20084d7071a2aa618682ee94d7110428242e588060ffc1724345868a0fac1e24a5581b62aba520c06f014a022a507c03305fe11da4f1c30f00d9275627c80ce936f01c43bf41fd862e0b820fac1f508ca07f23f4c31715611f66213819a8faf0c3417640eb831203ac0c647c7823213ec18e83b48f830c4417647bb85920c2c170477f8162022a3bec07101151dee22184890981001e17f80070a9d1d9618782ec8a9f15240b442db819603d200bc1c7058d001e29b854f05b6001c045401180220064036400f801e005c036441d8a6e1072319c2cb05c5096e129818c80fb03bc12a825b09b901ee03d807d08f1189e1c182108c4306d45734475805e11d2274c4e9138d08460898a968413082410884788c3f0c5c55545458192041c1aa80e18a8a0382309c0d313f918461858a548be7030c4ea45ef86360cea2f6c07f0ac1160e2c187b10f9a09343be45e98996270a2ccc249020a037a2cbc4010e19149629287d905fe1fa22a9c5530c421ed21ccc0b90731164e0388088889b0ffc202844c8b07160c3bf82470ef5160e124824b0f65154e0d681a70f5d149618383030fad106620c805289ef02b405a8764885313240298539083b150455444198a82039212cc25900a10e6603b809a87130e243e381a30f810e260d881a70f75099e1878266870b03241cd405187fe1014028436f8ade158a16ec3ff080a07040c642678802100c1c082f083730c4c171412787fe100402d8059089d038e265831b0bdd01460df818c809f049c091802a809b13bc20e4001807e000441940038c4e0e5a000c7770eea010c020886d10a601342138003000213f427f83851589000600084070082214c3ba8777008621b4026800301ae109c43c8051009e10ec2cc859707320b7407a4001800201044298ac110b2099c42885f3048e217a001c04310da0104429804d084e21e4000800309c613b4560826710b2038c42840eb8922274a026c04110a6010c43687770eea01340cd802502ee03ac1c489e301e903ae021886d0082214c02689df10a2000400184e309da2b0442c80e310f20c4422840e389da138c2c188690be60dbc1258820809b010442989df10a2010c436806b00ce0134438838505e2009c07a404d8082214c0dc88590376019c00083950a0a17cc1258a41104100063ba8777000613c406b80f10082214c3ba8777008621b400184f100020e240bb838500ce18cc0cd4001800609141a88001009a106407582dd1042164c2a080e28833000c27887770eea2b0a16ec00306a20134028811305b90e660018351008621b40268051070a0b761cc887084bb0c3c1da400395d2010c4368429070a21c416e825d1042000c43489b705921494277841880070974410804310da10a41c2887115d2010442983570aa617a4001840704ce))) (q (q (ReplayFast.packedGroup 6 0x85e23384710802277c2268216824f09a4200847104320a9c4ed812714bd09a610c82a700aa119c23884d90802132c134821713be0982134c219054e0154110846708e213642658ab304c21ecc10b419b8f621ed4134819b0f5d15861ff840109962d9427f42858f0e05543b841bb83960a120cdc401080a06ec0cd42bf8c461b5c5a886ae843310042f48753057e1a2402a84d9099615843e682190bfa098c559898d0bc517f6200866507fe1d24202818f0c8e1ab210cc40108ce11c422f822103ee07e44ef82188ac3100426c85c30d7218bc318805508e2117c26582a1053e199435682210ac117a622f85e8857f0afc2fac4010c5e18c44e242bf857e100435c45e38f1a09b43de42bf80aa0a0c0ff82bf099601543a884ff0a020c74139840109b20ffc2ee82310f6609841ff84010e9219942fe86ac84e7132c02a843309fe1d42093c2a90d710156093846708be10043a6805509821d3a02ac74d08021e6c3a781c3145e046414084d908e20aec4df821d0996117c4e1812704e6119c1ff84bf046208d402a831906f6189431b85e30f0a17d23cdc27b0ea11d36265845f13861f44233847107fe10143a8827d04f606345b787c514be289c3cd821703ee0a9c3a68b688f37132c22f89c30f36088455747c58ea209ec5b7840507fe09f40c684cb08be270c3cd847109b210043e282bb137e1f4c14f86b8955f188c3e947c588e2117c0fb8b69155e0a8c3e24aaf843e2da252fc4010d1128be09384cb09fa1d42513c4d90b85215e1ff840303711f46200840515d51e6e20087528ccf1fd43ed840b0f6d0e163c083850f35049e3e8871904f60b741ff840110ae28ec093847108be132c4e181f7144e1f4c1ff8666944f017c4e2c47109b22aba3e8c8570e3209ec1ff840114760c6c27d827305760ffc200874907fa0f34265845f1386136423889bf08021d4c35686b914be0a7c33287d104420aa434448578e32117c4e28a2704fe08d442b49c5938a289e2008630938b1c6413f846708be130c19c88568ccf199c3db45fd952228bc55c45f58bea289c2fe47b387fe10145b346678c46199c35746238c461e1615182a10d250b9e1ff840305cd1dbe3c2876f02921e523a6c3ff0f661b5c333874c8f670ffc4e282a30ba21ecc2b7817d15721b4a5b9c4cb0a012dc61b582e4959727145658648955f2abc2e9474d853a1eca333c74d02fa199a5b7c4010d592db601881ab0c2d2dae14f824e8ea310043a84b6988021992172c31505c91f2625587c896cf06f40c54a27839605f45158a27049d15860fc80e7012215825b2c501063a17722f6c0d30bd929f618e844e94470fa429149e38632288a1cfc39f09f91126223844900d926a64d689a9065621da4cbc4a315f926360658a7c8097012c4f148a3931a228c1ab899696c7070c11b48618286218250fc2b5143d2d5620083ff08a128465088168859f03e421682cf0f812cf60e0818a931723740a4885e914322841ac898a95c3216446b81491241126e24d85730b4912362468ae08b8b0f542e24ae583d202bc0f34adb857613124fdc3e30e0d126e0e6849a8fef12341188b3c8e0f1fdc1e78a3089e30acc2fd44ef87aa0fe2275c3cf15b5139627784eb09ca1c5a277c4e509e213bc37446fd81860cea277c4ef09ca1bf45aa89fa89df13bc38384e515ca1b6a4fdc4e50e311c1e1e789fa89df13bc272870696c3127c56a4b55899a0f9c5aa8ad4945b0eac27185008887138424f844294330fa4218845d168d0bc618782f08ef708c458d44438912110c3bd8a2d083612fc50c84fe918f2b144634b5f80fe04aa5aecaa310bd0f4643b814911e50cfe19f83d107890e4e1d1839296b324cc49f835711190a6e120829a964303b4278826494bf29e4151817d16421752234c32308d2297a0eac0ed14ce2d6444582df03a92c4e0638474956713645894a91890a2a42545c31d156506fe2718a8a82e705cc0df4b5384ee2d4a5adc221058d2d6624880ed14ce061c0fd888b05be02440834691890a2a440be869096af0b1c1188a34967b0b1c261827716792d561ea846b0789198e0e686630e112d4e0e0825e96a30a743334b4d80d22d321a5c49f06952d3e0de82c694ef121c53b4b4d80c20cea5a5c3dd16892d261f489f087270fec1c9830d068d2a060768a808b3b0b24171428d8ae2167414649d1890619421dfc3db13a10a3614683be968f0f7428d4b4589d6271a5a1c3dd163d2d0618a837896730f6c59c4b3f85ae0de259ec2790bbd14661e9851896770f6c19e839d14e12ce61ce83f6966f2cd41634b31966604641fb4b2f87ca0f545988b2e966b018c030828096670fdc57b83f89663030c1fc4b2f87ca0f541fb83f907420cea596c2b905850afe15c82be96570b1c4fa82c0965303342114b2784560ae2592c21d058d280e0e68284887b127421e842a81ab035407b428594060a1253bc2a114ee280e50185149647124c28d43cb899a118c1e54b218aca093a14cc3d905312b5e0e189e893a7018411b47bb84622b5a217c9d30f7610ba4e5c1cb139516ae0be8a910b5609421b7c1cb02fa0a2c1b78250941b08ac5064b1f8916146a517c56f0b4d0a261508289145d126e18f849a963b08c41614b1b891a07e2546c56f15192c6609c813f00f204aa58bcac502692a3e1568a8e962b) (ReplayFast.packedGroup 6 0x2a605480af0ff1185600f803486270f6c18945f591ea052443c45e982a205244784171820e00ac0b8826482f305e404885b686272c94189811901da04fc060813906a22cec54b85f502320c6430a824504ee0394009804b122e251c49c88cd109e0bf405485e88beb2c9407681390626046459d8a9707e62234456814d11010c4e076813f027201e4538837309b60d041898ae711160b8a23bc04308ed039608180e513e617d231bc1030c6d085610a81b48eaf0c242b64753871603da073c0e701e11d46272825709b919960f7885c8c4b05c44fa461d88f20f0c46345e3870e178a2f6c10916d916160d985848b6706dc0cc453d916623dc0a4883687370e6c0ad814502ae208a1cdc5ed02860504414432d865218940a08147105d0ca619486250c390ca641a88b102c623e2004c163122900161cd8357000a002429e41e193520cb4194886c83bf19940ef81e08b0f09ec516445b817e2d8a162c45b066e0ce42d9842b04660b12297c3ff092211e2009c045002510a60178428801714bc2c3800a8bdf030c25e85ee8c4b050c312474d80ce274a121c02104851d2605d806c8487007c12146a5836619460848649942209d2205c1e50816194231ac06500d608da2e1c901121612ac48840558d4a196402a86c88aef00cc018802d10210d961b282e88427084c4dc847889bf2cf4130448f8476062a231c3db07f9116e19c83370856141425e82c4888b09ec16043d981420274010806303310dc61f48430835f06bc30b42a989ba0dc416b82e68533062c13b8b4e8393123c14c8a730e020f7c1ec82a909be270c23d86490a2e29cc32a87150ce6072410f84990ce60abc22d86de87b30aa426f89c308c629cc15885c3052e08fc26d8241139a0494161860d005615dc22282d4855329cc38c429994e60a641ec89c90c69017e154805e86eb2d041ba473384c208ec0cc473185c20b8c27683748b33031c2cc453d8a7a1dfa2f5c4df08821f7456f8afd0bd613f418c81190c0115de114842b0581115e1e7831f0b3a213422b85768e5f01ec01a472d9426074c11c888b0922061c424472b81820cea384c33907f91b5e05f8236867f11ac19f46d3819e108a357c4fb058d1ab613d82c68d3b150c06f40138026278a224c0130891012e009804a8887004c22144c78026131a349c0130fed1a460098b5683ab004c0ea429980260a62027c013009d14b6009852c8d1f004c56445df8026177a083c013020d17ce00985f28d13004c56e41db8026076a113c013044d19f60098a348b9b004c2e645f1802617c202ec01300b916ce00985b286f7004c1bd45b7802616da30ac01313c900ae009802a80db004c03641e1903607844aa4087810e0c9a307c4d7167e0b9a2f1c4d709a6133457645d580260c6450b41618c1e05840a788cc8b5f010c2f1439387d20e4a167c46b059d0dbe14e836e81bf03ec06f45ab8472098204dc0bb0135156e2728a6889e7139453040e789ca039a132c4e504c9098e272826288e71394279409f89ca027a237c46f08e5037e06380de8a770e0c53a41118222035c078442b8026275a166c36b062a0b84166807c873f0194031845286ff02b43be41e785fe0c1c4d040c989c60e7a02ac72d02fa12140e5829d00aa2a442d586910b4e16bc082856f0ab60a2c57281e90a762a9a02ac0550e5a12140ee873305061854565829d039605f424285d70baa174429985590aca15bc4e081e715ca2dac128828b060606bc08280c880ab1cc42838433053a1cb40be848509be1a2402a8a2909fa13742b787090cfa1cbc39584a506fe10aa344c72d0e620a740be8485099e28a42b782ab1571098627282608cd700c454c4609802601b451081c509fd180600980c30be6288427f42018026011c100459d879e28c457f451388ba11b40fd42ed879a144a009c6090026180202fc29f1405005623f8a8e80271674009801500be291c52b83e905d919964a6881703ca25a2324c4df152917a601f85e88c63110427e446982fa11a2312c15d02aa232230ec84b02b2208a2f6c8f7153623022cec4e70c1106ee24381ba8b170f744e344f787ba2c8a18dca410656162a185c30b0b39066e3d58039815a029c18d84f70eae00e43ac8af50c4900e6056831b033613dc1758767014e1d5c01c80450bda18c201cc2e707fe100401c861d08161d7a318c0ad06361d6c18d80ad0336029c3ab84f70c6205143b14631841a27aa18dc0a715461dd204dc20d01350bae18d82ea833718c4551819a8beb02cc0b442e78fb617d4173453b8a761df223bc2fd08ed191e10683988c6f03942a0854e88eb0ffc2028389153e154a0cbc0bb032d04f63e8813c8193032423a42e78fb618dc1ed82e68c7f0bec30b46378fb6215c1fe4631816602b43b0462f821603f43c7462582821d6a09ec04300821efa03bc07700fe04f22fec1c713d117d61ff8403062a0b8a2f4c0fb16250bae1ff840105d5178e17d8af285d712f42ee428587fe100c56942738d1e1a74150863e84d31fd43e487ea84331bfc08e86be832f0834521400b832e002c175421781da11320cdc0a701661dca093c2850282050c3b64055843217d409382a708e2117c15582af0cd6085c02a822103ed015610c82a7024e17d415782ab0cd6085c34983ff04d20154324817d04e6066a134c2ab0da5)) (q (ReplayFast.packedGroup 6 0x189c1598b19003217341ba45c385020b1a2dbc5f5128d15b618e8a4e8957234c0a5896a88330efc1f383f307de13d4255841885bf0b7c03b8616883314241d883b300f204ac20c8019058e17342964419803213ec27c8418895713d455183bf0c4e0acc0b0437586ea17d408384ab03a914f6519816089eb0fbc09f43c785ce185c0c082f70fbd0f0605380ad0ffd0d3e434814911c90b461e083c682f313d42848a55056e0a3c56382d1069d036606c803b02f113561df84d38c4e058220cca55083209a20eac1d51279129649088cd04da2462093c1270edd02a605980a8891f03f408488d6883f07bc20f445596962c8c30a80ee819f13fc067807c877f0fbc09c82db077e04ea225c2b5046d10de10685ba883302fc304431386ea170c0a0831302e212ac47a4411882223ec4668157125510462088909029622da208c14514910efe5518154875f050c431439b823a294a0aac155073620ec0a488b68737050c0a0883286f302ec304437593c2247218bc5e906e90b2e03c80348317033c12b818b09ba00a41a7426384c6123c12f406b84ca185c2f48316807b00fc01e4067862a0b2a032c06b00cd0186032806107690c3e18e845300cf019c1da42f3862a296a140c119050107160e2804c844704242b64049836e0124111873283f7117c23881fa8307117c23881f880232944008405b8306016a125c30f05e500462848941160e24bc49b400f8022003a05bc8d91326058c42d40b1816e02c444f824b12a502de0588249048e2242058c94f113209344bc40af805e00cc0168800808702c4057403d808600f202dc05b10f603fc44240b1816602c2057c0b1016e02bc4054377804623521bac875029a20c21a0c06b0501079e17c81e6862f0be4435430b8996183a177c85d0cca2992171c4030f95099605a83070c2d060601980b50301094e0a0814b029a241a0c1c1030305090e4628253108d0616562802a83030bfc30b4179848604aa075c44d037a2c440754049809206dc0364171920224740a088d282c30584431892b02922382004c83d001222ea09bc02f083102460d9875680770f6c01d408f80420094095407b8736058429e4077816a023a02dc105020603ec45e400f801e04aa02bc4370e8d01360228748807703b401d807b009a015c02d813e80af01ec076803b009a04fc049817104ca060404884e500ae01dc1ba80b902320b1a02bc0ed00f600ec026813f012605c4048813900ae04dc1634171830a09dc12f4077808a01dc2db409181da07bc132405b812203b4538837306820d0c0b882e300b605e2132c4e504ca097c26d811906f20dd4574806c85bf0b7c4d782fd13450b7e18382f9135502c605880ad016a2052058c8070162246a07ac0f5107e02944034285850a0b7c05880ab0ff10b7e40580a5108d0a1605680b5014e1ff203dc28500f5002e17e800a82ab23ec427815511990a1603180ed0cf901ee076807b027d094e0b1893a83ab21bc0a488ea8307042407e887c826f28fc08340b9808a02e4036408f814e21ba03dc0ed027201ec02b8b3b07520eb454b808f00da02fc05c810681eb02b405387fa80f729c426d80ed06e604fc09c826500f2023c03d80650cf9023e076876680f70d042db818305c500ee076803b00f604fc07684e50126023c27d831d075e2a0412f8a6d0382136c0368379003a2b4a047c0ed14e20dcc26d83410fd2099203dc03b01da139413d89cf04be136c11d8379082e2cf201dc4a900761d8c1298ab50c0a075201dc13700f603b402b84a904f200ec26d8343067a099407a83bf027e116c0478a43020d00ee3b18a8b156a09e40e380ed09ca0de430f80ed04ca14b401d41378952094a083c855123a0524469407b89521d8c18e80ed09ca2d4c22a8453020e0de426d82650826060c03d41078ec60c740768b5308a6129422a84e50c1e187c2088265020e135409b877c84a703b42728a6d04be136c3c24057964a09ec02b40e5862e0b24185843f05dd015e02b825306c212a40728b25156a299c1af84db01da099409f808f0cf9094e1ed80e509521d8a02bc0e5164a071c10e84a900ae2ad45458119050a094c1ed803b81da13941bc813f05be00ea142c3db095203b407284e50ebe0de202bc28501ca2c9410e80ed09520ddc30f826504720c5c56882df038e26f430f80ed058609e401d81350ee60ae201dc03b00ae1db201dc3170076003c57e8a0100690a161ed80e5164a071c142831d16aa12a455a80ed09ca0de4208844b020e04fa142c0e5164a071c07684a906ee0a1418b89bd15a2129420884d309aa1dfc0838b1689a70ddc225c0e50952187c590407b89ae134c252878d0b6e01ec09bcac5026d0f2650d8521089611741e4478f910e21fc0a4881e8eff1e3c225877f13791e3e252877c820f135422a845305be12943c6807b020d1e362528afc8627242c189893c8f0b187c1bc477f80b20b7c083477d862e2bf408382c905be293407c47738a12071c0768285062e187c4de8ad104ca265c251841105be2b14083477188221252047c06500ae023c56881830b6d1db604781068ecf015c33e476381da29c41b984db0ebf187c132475988a6265c0364313828223aa072c31301da09141a889e10eb212ac07288a88eb706a42da4759915e03944f04171809205c201ec03d1055) (ReplayFast.packedGroup 6 0xaa20e0c1c10051055e10481568473083415c421786060bdc4d24213842605144304213920e053c41c42098412094c45a8153116505660ac815f1181084647d884f02b624aa0e2c4b5038908260a2814111bd07ce45188a106a60d5444e415791f2055c46441c5897608c40e24091821a02420f3c0c10595078624389d083a3024c06241c581821cba0c8c49f0649019e033830305ee21aa0c2c08f06ee034c0c2418b863a0c64262418985ce0c0c17b87e0830f281c1044183808a0de20bcc20f041603e2035c82700d623bc0a4887282bb057442240b1943a016e058805b07a1058e5b882cc81eb209442040eb86c20bca06cc11b065902de15589ca815f122c2f540a986321802041c91911a20524429406b829a0544416406790ce0bf4432402984c60642008c01111f623340ac8944802300a40a0814711e50026008800900ce01ac08b8b33025e0b6c054808280d700241b384a9002201ac041c0670012045c0418af70952004452b830f166604bc16d83128107002403384a901060c6419d806301da170a041c01100120d9c1fc4067802202bc00482db00ce020c097804880cf02bc0088066815f004421885090012119c08b82c70d5a27541d580ee801329d400440a981060122033c4a901520fe202dc151029a20ca004c00900b62a8c098815480b7019c18c80110012016c577406780220fe202dc0c107f1002653a80110012295c254824b01b204fc1ed83d5061e04d425480a901060a1401e805b02c202dc05882b30576019c0b48377047a152c48f80af0b0903660088a570b5a002425480d900c20c3c04e80eb07ea0dd2075cb3316060fe206cc3db027d02de18b81d0816323344a28163109d02a618c86fc810710dc28f85ba80d70fe41d486fc802f084c0414009801209ec00b405b91d626b40b1886e802f0044218845d001213944e18467002e295c2d6824b0952097c27f855b03820c742278187082e0b1c3a686fd038a016c32986f705421ae202dc825016d005e28481131585003e05480f48013005c008843108ba295c12585230a1212a409a821101b2065c09f83f5050a276415982bb13ba016c07580af047a002441283b107660f540b4808f001e152457d81890a821774035878f0162166435288e880d705a42a5803d03ce01ac2c285ed034a2522004c23d00b6210440e8243001209240ee81e104e5003e117822d001d03ae18a8a5b06ca247c27082e280130a1401e892d1082203440e82490852069400440b7816e24b4142818a81b3004409f83f5026a16b45198211058e13ec1ba4067820603f444040578206042444d404986520cb4014c8b7029a243a00bc0110a4604d4271843108ce1424159813f06be0f5c06c84dc80230efc008812d002e0fcc1df8011022e00a403083b504ba287417a828500921da43ba87eb06361f8a024c3bf0c4e004408b8017005209740308a1d07e6033407783b5062a0c7452882f500ce03ac2bb84e5084200f41ba81d500920aec24782df00ae17d2075c02900ce14741df8011022e033407784e50a12095c26e8ad905a1019e1df801700c228742694029877e0044066817907ce00441b584a9002e0fcc014840107fe099c2b68067042e09a2014c01106c60db41b584a9002e0efc28484dd075200a40c183c880530efc00883630a120db426e812f09d20dac25480eb084207cc26a84950a3a00a20f9c3bf0a2614840c1c28f01b103ae1df801106da0d8c1b583f30c4e142426e825701d60dd200bc3bf002204b41df8011002e03340bcca33056e0f9c5af401782f210142008011077e033408b83ab01de005c1ff84d90306109427d82e500cd060e27284df09fd05e61df8011019a045c1d580ef04f600441df83ab0a120b3c1f983e7002e1474066811701de13940f98627095213fc0c1826109b608e401483770ee212543b2843f02f207520c5c84310120c6c4914179807a0a143298ae103da062c247834f03020bfc0d5817910a1062e48981e5101d060e27280cd04ae070426e818b05a60b442098290802f0044254801703f6060c12c8560802f0efc1678011019a045c1d580ef095209ec00b41798292201418d88e680930a14407884f063624e200bc50907620f9c28e80cd022e03bc27284ff02f2231c1688377092213743b2801703ea012407c85dc82f3139427f81790e5a2b342d542cf80220efc06681170756111407741f3825e27220f6c98b124d019e33387028053137414788c6802f095c0e08aac802313d455183bf09ea04c425480110832005c18784a31436019454983e700c20efc27a80790a120b2c03381ed0a5e0c9c167802913e9019e00880170f8e0b1a00bc30b09520efc20c8011063a13d403c8509002e21742de81ed15f2286c251852f09da0f0c23782ef051e0da200bc4a908320c2c1df801109ea01e400b803500c60e7c1f380671435005e20c8011063a13d42548093075a005c3ac4011877e13d4098801080cf142415982c716320a042728a5480230fcc1df84f500f2189c008885d06e900461df84f507e6189c1ba81ed03e6019c008824a80cf13d41df80790c4e0f9c1f985e908322c8c1ba86650a12135428e806705d2223c23981f30002019415982b50576023c463819900b6066c23a83c70f55019e0f6852f00ce107a2f4c3bf07ce13541d483ad07e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4965a483d50e69017e013801b07aa0f6c1e689f107e2110c2fd82a713e20f845a484f109ce08fc1a5844103c20494121805e824b07840ac81250d71056635b80190c9d006e1ee871b0e32009c1ea83cd047a006c0ac8b1d0572089410441598cc229dc368401b804e006c11283fa8037009c00d823d07b60f341f883e1141a11ec104815903320a9c2228623042106663608655023a0a220acc6c90556056200dc23d004e0ae400d82c507f5006e1ea83db07e2006a0acc6c903c6196200dc2b900362c74387863114d611042fb84cd04fa13140cc8021004a023c42e81588487192c0f186b2847b009c112823d0e1d08fe56d8688847b29ac22084c5057608f2112c2c506720cdc0588224847b0b0c1608233046a09fc2248243099e03944df422389c210fc248842e84231c1c36f415980fa04d202fc6c50cf2017c3504027804e08440fd83d50dd900ae15981591409009e108802703f60f7437b4027804e1c44108802b03f70fa452b83fb169a0d241868aa90b960d1a015c02704220f3404082230e1a295c1f081fb023a00aa0fdc47f03f5088e1ed86e081030acc50282b705860a5457881608057291458040278422009c01586f2804f0fa452b83fb07262d340788349004e2aa2015c47f0422139c53f83db079a00ac040821b824a1ad20fdc4eb0d61049610b869681031acc34a805f0cd900ae2738a7f07b60f341598a0515b2286c29182c305820a4c11f811b02420494236846b07c20fc40fd84fd0056136c55d82d5139a02041dd85290bb2193453c869681270f8c38e408189c21244280841b04fe10ac2e6809303a202040fc421184220f543804217823a0a7c28a859d0ba21164546421387c61b7a108c3dd07b61bac38d871508fe056c36f420184ae0b1a088c1cb0b520f8421840b18bde0442008c0b1002107ee15d89be800b001425841f7800a1d420e2c005038906160028184802f001400b40cf800a033a0e9c0050c39070e00286d28377001446341a1800a2b120c7c005159d06260028aaa830f00142794183800a295203ec00500f905ce0028ae281af001406b4167800a27b20b2c00508f1057e00284dc82bb09dc13c85de82b70f8c275415993ce14f2088c2bb0a090396232846d097d032600285f901920444072839082a7279c0b041458f7608c40e98173058d04f62dd80050176061a086c157021a059412988b28267054c0b24127824e04cc0af815302ce20d2099c127042623e40ad884a824f049c099815d11ed04ce0a38151106d049e109892881ab0a9c0a2409f81aa027a086c14702b10416086810481c70c0410b405187ba1152025c299031d00e600f885c800b00142cb4019854206ea009c1ab0445001602883ff080a004c26c800504c22a7c23885610ef61eca002c039000a006402583ab0845012e028844d002600e42c185e680730144265801309fe001418e856107660dea009c00509f6004c12c84cb023201441d183b103060b6c01c812d024d00e60fd80e2802709ec009403785760582009c03700a214b4028844d000a070c08c81fb017e00e418c801304020fcc02d4039800a01440e1844d03f602fc27d87d10aa61eac01c8119009604f4173803307620f1c10081a081c70b9c1ff87d30fea1da420587b6806f00141fa80e300a2113422f800509f6119c25f87d10576154c0c480370072001427d82e705ae1494019840108060e8c178813d078e04cc07e8a750ef1062623384711542086c22d40e380a211340fd80bf0262001402881c30232132c1d883ef03060804024405180a2132c0fb84ff000a0b9c019840108060e8c1788189027a1f441c487ab0072185c07e82db0f210146071800503ee117c23384c100a20c64395813e81c700141fa805183ee132c27f80e304f60142071c26908ce117c26183ff01c61c120fbc6af0009068608180fd0ef104ce17380330265066e53a805a826700e4081861681c70b9c32187b6806f07ec17383ff050900165b98133000a045413d8036800b038c09f8005099613f4175845f026611c40f381f704f60b72071c00507fe100426583f109fa038c51d8339071a17fc21541338996140400282a9022a0ffc20084cb09fa038c0e38a3b0672177c1008045024d001626580050a0100de06684d101de04bc11e4005800a00dc09783fc806f04cc09d83db000a09ec12c82910802101401b819b04e62bac12e82cf059a084415d81a1029605043cc41a18f1206843c542cf85ce00cc02986170a6e1e943ca89b70eb904ce002813307f90b363cf81a10f410846173803302d2185c2a482110a6e1d841bf8796800b00141fe813105530b9c1c287ee84e718bc139429185ce0bfc18087e6800b0b9c3f7830105ce1fbc3f58781000a1da2142c79f0f461d7420587a884e71e9c080878684bb010401f878a842306a40d187ae81ff03fc08488cc8373127c12e414f89122af40dc84c4828b08440a781451075099e26281c7093e286c13380690681099e26285790985098e0d38476814b0f04052880e83b70e3c13184db03b5098e266838e820b0414084888882e705cc2e940af893a02ba12ec4890985095e560850484971734356424380ba13f2112c42b058d082625082250649055e0ab8209125105960ac88f702ca22c2052c3c1014a213a06dc0db05a108f626584d909ae) (ReplayFast.packedGroup 6 0x14dc2c6808d01160ccc19a848100ea01cc4a184970699040e0d681a7129a08544ae40f5808e2a8c08340d9805e00b444b812d102d032e18282f905fe25cc4b7896d016f0e0430840a981a628f407a4047808e28f4163404781a624040a188550196225c00f80a912e6011c04a80bd12e20c142a2809312e902a629d80a88163028c04a40a9822625dc0a385c9120101ae07e810311a6263444b40658482048451c405987de024a022c4bd07f900ee01d8b490746011400d83fc808b00ec1d1822480772d24306403986aa0e5a00ec85304da20ca00cc2bb007228b401c89d9003a011400c8b610076063c39d40198566007401c804500322b541f3846b031a0fe41e283b3099a02a2022c03913b2011400e82b5056608741538065023a02c40e685a50ae615d42af8529040a02dc00c85bb00b21c741e78b0107c201aa05bc0b707461c7a05bc09300b21c7a058c04500ca047415a801d0072276405886770b7e168c50a80b70c7608bc116805d0126016434140b18072007415a82b300320164058800907660ec41bd868080cb0acc15a801d0072276403286870032016433f4065803a00e44ec80650172024c1d1873680cb01140e682a7056a00e44ec821d00ca16ec39282050aba15c44ff811b0272263406c83e90e6d0196153801d008a00e410e805900ca00241d983b106f6173439081330542198a032c0b1007101661d183e907ed00e60328a1900720a9c15a804500b21a2c10e86ff039a16942b9855f040a1b720abc9eb02a901960ab818507be01940308b43168e124c225418580721cfa0abc059003a024c1fe8039008a0ad40c2874502ae1a2a0c2cb43164618d437e4157843a0a9c0e685a50ae6157c102871e80b300e400e82bb07ce2afc0c68059031e1cec11a823302ae045c1ea869082af0f9c2ef84ee813f0eb41d4837a80b300741f3818d09522cbc00440398072055c15a805909520074597801080b301642dd81848073055c04f898d0e2208c4587803880b326341a28058813f0ad404f85bb00b5027e04f8157008a0ad41f585bb032607b414f86a6832708c40f6829f0542190204fc2b502ae16ec0c9851d093e016c597809e83270ad40ab85bb1612027c0c2c3e700b5055e02282bb056a0a9c0c9818505420664388829f08fe16ec34281cd043a1aa40ab87230c36186404b82050a56171c24c8859109e214c4a184af0212065413241998462197a0c2c045003a0ad415985bb0a120a9c493885f161a07b40a1899d131a0a1c482851d142a034c0c285db163211ec176406b831a29d40354193832608c4022811d056a08741538b490b7606641508639039a27fc2b9855f040a195a0ccc90513ce07b20c9c045003a0ad4153819903261c4423f811d043a16ec33a83e3092e0f6c0cd83e900120ff419884af051a17020c9c045023a087415381928337063459c819a8333047410e8199032707344ff85730abe1604102871108fe126410184ad032610cc4a0872683331c4423f867507c613ac33640d781ae27f2058c0b107f9063e5878b2e807700ec1f3818c808b007415d82b5056601140c78199037e00640e183a300761b2a0e1c20107f906fe02289d9056600740c786d5037e00ec0c641bf87d21b320ccc045003a08bc116805d012602c42f8418f808a007415d82b5046208d4119805d012608042f8403993ce00e20c6c09307ed056648c8965028e054447f80f510a5055e0db815680b3279c09c403981ee00e409a404585661af200ec2b3132e1ae415d82b3003a011201dc3a3001100764cb862b132e276431682a1132e007402c85350bc2139453f86ab09fe18a453e803b03f90116023804503d90206270843f0b420e0427e4015802a1bdc4ec86f4802b17fc37c80810d6a00540ac82a10c9a063c0c686f2831f1be400a800914fe1bd20acc1590de9063624f869282b3005437c8a7f031a056424186ee831b1be436c80150b0e29fc370800913f60664379401581021ad437c8697031a1bcc27380150cdd063634b818d0c9a020435a81cb090e0a7c288418d8df2020435a8697053e14240c6818f0cde0ab43f6834b0ae60cc42c486d9065e06665b086ec831b1a5c37a86f901021ad414f85ff16c2110c36c86ed023a115c37083db075628b40df8709088e17f431983728103020437c41598bfe110c00486f282af06d439941338cba0024330412587420e941bd411181721c62008c09307de02e41ed806114ea004207ac2c1032e0b1a05cc0f5004e0e8c05c80090df102e607a802707de00645418714803303d401383a307de006452b80090e7100661ea80f5004e0ecc1d883ab07460fd41e680b90d820aac00c865a817302e42e68b2c8173089c5ad81cf08560744113824b16b613e413e80b903ea07e42308491038606340478134821b055c099810c81eb024c1d983b107ea0dec35784c68127009c00d81e10036009c24f8b49079a0d2c04984f10d6a044432640938036009c0928a7f00bf017c013801b07ba2d2437b405f804e006c02f83db16920f340ac81e3033227e452b85ad07f6024c35c89eb041208c41638aa501ea0a7c351419987b60f341f083f106960664278820984860abc33641e387aa0f6c3714159879a04940ac81e187e227c20accb490696056427881e10435066650f82b50456099a0accab10de1)) (q (ReplayFast.packedGroup 6 0x2d34028406b822e0142013c3d3163e13dc4ec83d3168a141c1ef858b0a32033c26783e50246018409f867d03ce009a030c92500d6069a013c061004d033e4e383cb0a35022e0458092818f07bc36b408d87ca0f5406880c707aa03441f2808d09dd031e309818c80130e7400440b78ad209d205ac1ef037a071436b40af8016149a03ec0cd00f901ce1d1818c806b00d4039407581aa01d2006c743001a1d2a035c42306da01aa054c98d027d012645f88031186232c20588b8806b049416d8035025e0fbc0244035824a0b6c119811702e200d40b08231046a0b2c1fc822b00320fb409482b8806b045c083812505b608cc0b88235063a039404f822b046204ec01a801f01de29ec05482c1032a0ae2054c2bb00f5009e01383fc812f00343854039807201ca01dc03b04fe09f404b81330f8e01ca04bc27f02660662046caf500b5022e28b80b907de27c438d407381260ff2038c3f5004d017e07c87c10859011e0c883ec808b006c163827d04fe04cc00d82c713e2131427d805907f900e613f827d0265006e00d80190bf5006e11a82330072006a00ec01d10b1006e02e801b008a141201cc233046a09ec01c805d00be047201cc27f046604ca019c0970d3d005e334868d054618f2009c1b504421882003c0131332001c452801706aa024c4cd40178026266401c88dd000e229406387d501c20c14180830905f6022c4ca898f133e264412d831100e225841378989002e07b2009c927015e00e446e8007114a03ec017803f03da05040a589051312065c02380330c2e249c01c88dd028224140098995029a267417c82ff132202dc4c74033834606a44b0821512a9004e57a8032800f004c1a880a90072237449380fd015e0f6c06f881b00e60dac1f9898f000e2652039c927007223741fe803315ea02d2019c03903d9004e01c88dd124e02d400989990072237449380fd007e0334096881b005a02b40a581ed13122bd40cb8995008e0c14046897b084a25540ef875a8027249c01c88dd016a00cc4c780a907e626541f7812d06fa02cc0398315022e0ed4272803911ba1f5406781f70b7225544c882f9002501ce05480cd00720f940c38b5f03d900ce493803911ba037405483f3132a0fbc17f8033124e02bc01c88dd01fa00fc3ea881b027602cc06684e5029607b44c48197008e02344bd825500e610944cf81df036216d206fc03911ba249c06ec12d016b050448240a980722374493814d133900e64938039133a2c340a380a9120900e601c89e700720b6c493890502862c5442f4039931a0e0c1c58991124e02bc452899905f6249c085803900b2266a057c0ad014e2d7440d4031804e0fda009c031124e02bc3ea803f016a045c0a08905019a058c077897b048a004a05ac8a5062a249c07e803f015e1f5405a81190f8e0ed44cf80eb09f219ac170815f0a86052c0a080df13122414122828f05c502d6452817b12f627dc55b869c815f02d41f9899481170bec18089910592263a038c2c90622096c3ec842702ea28240b240398b2a00e2032c8050ffe0524407405580ba009c08e400d81ea00340a2806500aa102403284f70e36282c0e68065879e01c202ac0550d8200340a2869b00ca07442c7406589ee1c6c2418065081e07442d3406586ba0d6c219824d0e32073c27b871b090614542e8859b00ca0e5457f83b902360f8451c86f90a0628f40c7407189ee1c6a02ac69b001a0edc37584f70e36120c5828216801b051434d840703b6015430586070caa1b04242817d053a072c05781c314562b940f481b1035e01c404580dd0a7209441b785670ac6047c299856f081e2ae416c800d04e205ba0e1c29d02fa12142ab85590afa15942eb840f04a20d6453c81bf83861c620d7c1cb053a05f424284c90a7206bc0f485570aaa15942b7824f04d62ae20d7c071011502be1848303086a1c640d7870f0e2a0f3c057871a80e30a740388321037d076e34d86eb0caa072438d83cf14f217440e8c59b039b173c36f41458dd6051423e869b039a169c2e88a910caa13dc287871a839b07340e7c31f0dbd07362cd86eb039a1b0454486de839b072438d859b042626ea0a2c0f50e2a073434d871b079e11a432a81cf0d820f3c20387bb028a05ec08d86df0646167c42641cf8d361c6c1e78483042d07365a187148387276438d41bf83960dbc14585730aea14cc29489c106b20ef20c1cb19030604e20d7c59106b504d64c68134835b236c09d41a7969a0ff200bc0bd002d03d6375801501ea1b920cdc6e70dd200ec3704199898a0ff411a823300b9065616380190581064e1f48a8281eb0fa452b409f81ea027a02cc0f500b1063607a818c822303d4088401b81ea006a0aec0f502b9049607a812480bf03d402f409381ea024a013c0f5004d004607a8010817303d405c418f81ea076a0c2c0f515ad05c607a85d4809f03d4027416781ea1a3a099c0f50bbd048607a85f2823b03d42f8405d81ea0172083c0f506f5040e07a89e880db01b407ac60d132e180a06cc21f008d032e4bf832b12f902ce09d8b29027d02c62358ad4811b042405981ae80ff24844818147130901d649583af121101ce1fe83f902ce1f1a035c36302bd011e48e804702e2041c06c88d3029a25dc57a8971019601fc058803f095601ac30b80f502d2040c40b85490a9a) (ReplayFast.packedGroup 6 0xb6286850b0f5a1f0c08480a7028605440d2879d0fe6034c095862700f21fc43b58041005a1e0c16d838b0c7e1f92005c027002e00743128013000e0aec110898d0052041400587ad0f861e0c05381a5008100a608989fd01ce00fa005c017037a0aec110801d131a00a4203822b03fe009c3128013005e223444a88ab028605440d28883115a17244f3838b00d2229c0bc82fb074e114c457800b0b6210ea017c01d131a004c08280270456088410782070066005c0de82bb00520ac40ff80010c4a00bc01d893f12c6050c0a881a5121a26c42e489e7071601a44d38179074e114c4d982fd015d00ee0038249005e26340828001012200ec02081a5146e05644b38413082a074a020c2490c9100ee0178105123200ec0d2841712662d6418081368067263405380ab127a01c42964027802e007431281bd0026001c15d884f0eee009c4298109034a263401488210492010c4388033014a010403b40438226035c07384e10d3100fe0128afa806700bc000809110f2105c434830106ae04da013c013002e08840da8853034a07bc3ff80a503ba213c0848007004e2084124841d016d009e4c6801d802e0aec013822103e200cc02b8149003a1ddc0cb8a24803b04f40da801c8067233400b802703de2014056879303e2077400980ff027a20cc037804d0111009e01385bb007e23340198805015a004c07f8043009b14dc2a74043807e20cc0198a41100900fe0138017036a004c01f81a50106004c01f81a5004e06cc4b387c3002e06f405d8237097212cc0c4403f80ae004c00b803f126a09b40a08083032e23fa01fc057007e009c019801301fe005c0de80430e9a18d411b804d0146030c0a4806503aa00b40b480ff0a9615342c28a0f0b6e105c4344043804e004c00b823504da06d404e8082804f00cc0098017057608a4115820b041a010c01380a501fe233440288d1005a069402d83f302d223b42a585af13de239a021c033041a0294000820b0452004c07f8017037a0aec0218833100a2344475802d034a01b40298537148101b617a8305060e0bfc03688ed0b6e239408b84170381010e106820b002e0aec013c02702920072019c03300ae005c00982bb00860e6403f81b5003a02642f280b48133029c0a4800101fe23440d288eb080e12a40b481810a9623942bf841711ea0c1c21c407f96ce00843324057802e0aec0134033817e08341658154804f18942524017804e0aec00b826104be08ec595898d0949005e0098007004e244c1238057003219140038057003203840138913000e07944078013048e015c00c82b10c8e213c0198016804f009c0038013048e01fc0d58651002501fe21b80a500ae01dc053804195ce01e40aa883b131a051c09c83f110ed009e00980070576009c4a58041016608ac106807f10a2052404d88cf00d2043c08988930132255c017824901a6279c0a8809112b2256c3a98179074e16f2059c5bb10a203e402b898d0132184c04940998132214204dc149119e172404cc14311f9009e02b820b0b66009401381d9032e214404c874d01e203e204cc20b0b66009c0ec819710a201fc0bb8025036e0674009800700361ee40a48151119e25644c685e30ea6224c0af843d049202cc1a88636804f082c013407f814e0264323885080af004c15d81dd00ae0a0c04d80c700fe0424065800701ee0924449898d01f3052446740f7814e042414181dd000e0a94298854e8197001c12381ab054a15ec2b5827480ff001c4288247054a15ec2a8807f02da05ac5958852818f001c4898247054a15ec2a8807f02da05ac59589188137088407c4099922602b4409407f848e06ac0bf40578442009e00c82b880270aec00988191242015c03f864710b2050c4818627057624840098819000e065c03c88590262029c096889b004e18dc126866512a101fe490898500fe054406340138576004c02bc8d712422b840a081971205004e15d8007124202b402b81690a9214dc08681e512a206f40ee85470a7e15340168019131a00a404c855b00262bec52c895f0042009404d8859019605444c240cb81ee1f3c3a9838712fa057c1318415130d026615c8239164e07fc42c809902860544481898501a617243a98b4d0195015e02b898d091d04362c98089120601bc063c19710b1010e0de80c68077248449f8091128d003e0218af5001d00e601d83ab0071041e09983fc8127024c29640c989c60e74525833d019103f65a4803187d20e7401840fb874607ea07cc5bb154607d2079c02b0e3103be00c807481831b1c0ad86c280eb129c511807501e628cc2084075944601d2058ca3f053628f2015c2b7032600aa03ac15300e90026360801500122d2435d400981621adc06084a908fe0fa4358803102b6002407a40b181621712075c185046219f200fc31d023201b200bc01f002d039600f873e81c3007c15f40df803e086206ec01f0e2d036e00f86dc81ab007c38940d1803e19c2067c01f0dfd030600f86be8167007c239407d824e2a8c09a810c80d704ec09f80db00f901864f583fc80a32bd41fe40279302260c1aa889a803f0f7400f83fd07ba2d2c4ec83df0166009c05f8b36804f0f7427b806b0cf9007e1ee8b23004e07245a2850716860f7c2c584cf00a2079c0d6813f003e0182028c3df16860f7409c813b0182))) (q (q (ReplayFast.packedGroup 5 0x46008801915e2001c00f81608033006c16140118022016403e4011803201ec14b8010803f28fc2e4804d0579006e14b81d7136a00da007c00114c6004c267827f024213f2006c08d07aa00340278021012a02f41fc400d80b6013c012840d14b9002e1f18a84800b00ac06e847f002a139c1b880fd094600143a0847f0db6056c24d867a800b03043674003805600ec02c8003027201d401f82db0006002c15a800502ae00a2002c075056a0114005803b00b200fc018800500c227ac1ec809d0142014c00d80630046017c2284005807e0b6c0aa80038076016401f8041006214241bb808f001a010c1fe8051005a1f5c00f800500660b6c09681ad010a068401a8065005e01a40078013009601ac0818351033e2c2c01e80031262019c07183090292238a001c0470aee000a023c10b02020122019c03b00b2003400280430062015c33e400580760034020837700b20ff400f803f005a00c42848005006602140dd812b099a139406680710e62002407a80450d32039414f81f2801b003401d8059027e003401d8059008214240c184e507e603bc020803f008e01cc165400d808204b40668b5f01de00ec1f98029018a00340094073808a2cd40094037806e0b02038c34314dd00de0588036804f143405c80c8800f009c003400b8016001a037c4a901f501b60458006807300e40034045808a001a023c047000d0156254805480d3053c0034005800a001a00dc01b000d019658d800680af123400340538316001a026c4a90e99010e384800680832d84003403f9692001a01dc9f1000d00d60b98006806712dc0034031893e001a017c489000d00b619b800680531314003402780160b0a00fc3c3010d006e00581b8801b071c00f4007800e1c5406a8027053e00340cd850900621a9c1ed828300360edc27280ed0305009e38a802b001100761d5818c8037009c37d801b001a0074394402780361cf200ec3e7067e2b5200cc98d0271003600a801d004e023400c8351001a1d3c0408710804f00640398754803b006454387548037023437d401380260b1a00cc0fb0e21005e35680010889002e000800b0bf608cc092801702660ff408881be80230e6409d400b8016006c0008075058200641f68b31002206fa00cc001058208c4115823507aa0274075852d066e00d200bc001058208c408a809280270004160400b800208cc00d800b00260a04160401387b608c411982350cfa03a4083400b80020b0404f815d08c5000621b8017003a1894009800700320aec0008027001600b401782b90052035c30981eb153900be00e898d031a007400b802f00b202a2017c1ef0125) (ReplayFast.packedGroup 2 0x23400a400d88fe0a7c1cd8700800f0f9c0064001801e00ac00380010222004c01c80f2800300ac000801b003a036432a401d8056059c38080f3002e007404b82230e1d00760b3802b004e0fb400e401b805619ca00cc06d0072004a008c2ab0011003e15880078586001c00880f3045a08bc02e800f00a9)) (q (ReplayFast.packedGroup 1 0x1c03a80cf0056037c15a80d101b6002c1f48014800300040048003000e001403780148013002434d80170e31002600480190e3100260048011001a) (ReplayFast.packedGroup 0 0x1037e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15412 : (runProg 6 (evenMask 217) (s15412,get4 s15412 0) p15412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h38 h59 h64 h78 h91 h94 h96 h102 h103 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u63 := (R u59 (R u57 (R u27 Z3012 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have good : Claims4 f s15412 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6740,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1135,(R u121 (R u117 Z2544 117) 121),(R (R (R Z4494 u38 38) u51 51) u102 102)⟩,⟨⟨(R u65 Z213 65),(R (R Z7052 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1444 u91 91),(R u53 Z2757 53),(R Z5281 u43 43)⟩,⟨⟨(R u4 Z555 4),(R (R Z7342 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1833 4),(R (R Z3101 u123 123) u128 128),(R (R (R Z5686 u38 38) u63 63) u102 102)⟩,⟨⟨Z895,(R (R Z7726 u64 64) u128 128),Z895,Z895⟩,Z2220,Z3633,(R (R Z6166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6900 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1210 96),Z2610,Z4686⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z7132 u94 94),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,Z1509,(R u117 Z2836 117),Z5374⟩,⟨⟨(R u78 Z631 78),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u53 Z1891 53),(R (R Z3259 u123 123) u128 128),(R Z5728 u103 103)⟩,⟨⟨(R u4 Z973 4),Z7801,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u112 Z2273 112),Z3739,(R Z6298 u80 80)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6935 u80 80),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u121 Z1280 121),Z2697,(R Z5079 u43 43)⟩,⟨⟨(R u68 Z373 68),(R Z7193 u80 80),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z2907 u128 128),(R (R (R Z5531 u38 38) u63 63) u102 102)⟩,⟨⟨(R u15 Z706 15),(R Z7483 u80 80),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u121 Z2117 121),Z3413,(R (R Z5829 u51 51) u60 60)⟩,⟨(R u68 Z1012 68),Z2334,Z3827,Z6442⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7006,(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1336 u94 94),(R u117 Z2739 117),(R Z5171 u63 63)⟩,⟨⟨(R Z462 u14 14),(R (R Z7264 u64 64) u128 128),(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1760 u102 102),(R u121 Z2974 121),(R (R (R Z5663 u38 38) u43 43) u102 102)⟩,⟨⟨(R u15 Z722 15),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,Z2164,Z3543,Z5982⟩,⟨Z1088,Z2401,(R Z4172 u51 51),Z6646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6783 u80 80) u94 94),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1158,Z2572,(R (R (R Z4510 u38 38) u63 63) u102 102)⟩,⟨⟨(R Z249 u14 14),(R Z7077 u80 80),(R Z249 u14 14),(R Z249 u14 14)⟩,(R Z1471 u61 61),(R u117 Z2780 117),(R (R Z5306 u51 51) u63 63)⟩,⟨⟨(R u4 Z563 4),(R (R Z7369 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1838 4),(R u121 (R u117 Z3142 117) 121),(R (R Z5696 u38 38) u102 102)⟩,⟨⟨Z911,(R (R (R Z7740 u64 64) u94 94) u128 128),Z911,Z911⟩,Z2230,Z3684,Z6178⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6908,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1216 96),Z2658,(R Z4696 u51 51)⟩,⟨⟨(R u4 Z340 4),(R (R Z7162 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u27 Z1564 27),Z2859,(R Z5394 u60 60)⟩,⟨⟨(R u78 Z635 78),(R Z7458 u80 80),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1982,Z3337,(R Z5757 u43 43)⟩,⟨⟨(R u4 Z982 4),(R (R Z7831 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u112 Z2279 112),Z3778,(R Z6342 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6942 u80 80),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1300,Z2710,(R Z5114 u63 63)⟩,⟨⟨(R u1 Z392 1),(R Z7199 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1689 65),(R u121 Z2931 121),(R Z5550 u63 63)⟩,⟨⟨(R u15 Z710 15),Z7499,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u121 Z2125 121),Z3470,(R (R Z5856 u51 51) u63 63)⟩,⟨(R u53 Z1027 53),Z2345,Z3854,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7015 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u27 Z1346 27),(R u117 Z2743 117),(R Z5207 u63 63)⟩,⟨⟨(R u78 Z479 78),Z7281,(R u78 Z479 78),(R u78 Z479 78)⟩,(R Z1764 u102 102),(R u121 Z2978 121),(R (R (R Z5669 u38 38) u60 60) u102 102)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z7651 u64 64) u94 94) u128 128),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,Z2176,Z3582,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1101,(R u112 Z2433 112),Z4275,Z6666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6798,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1165,Z2598,Z4567⟩,⟨⟨(R u78 Z262 78),Z7089,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1487,(R u117 Z2786 117),Z5334⟩,⟨⟨(R u68 Z580 68),(R (R Z7397 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1854 68),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z5702 u38 38) u60 60) u102 102)⟩,⟨⟨Z916,(R (R (R Z7753 u64 64) u94 94) u128 128),Z916,Z916⟩,(R Z2239 u123 123),Z3713,(R (R Z6230 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6915,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u96 Z1223 96),(R Z2665 u123 123),(R (R Z4708 u51 51) u63 63)⟩,⟨⟨(R u4 Z347 4),(R Z7173 u80 80),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u96 Z1581 96),Z2891,(R (R (R Z5521 u38 38) u102 102) u103 103)⟩,⟨⟨(R u78 Z687 78),(R Z7466 u80 80),(R u78 Z687 78),(R u78 Z687 78)⟩,Z2030,Z3352,(R (R Z5787 u60 60) u63 63)⟩,⟨⟨(R u4 Z989 4),(R (R Z7847 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u112 Z2285 112),Z3793,Z6358⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z6958 u64 64) u128 128),(R u4 Z147 4),(R u4 Z147 4)⟩,(R (R Z1313 u25 25) u58 58),Z2716,(R (R Z5132 u38 38) u102 102)⟩,⟨⟨(R u65 Z422 65),(R (R Z7226 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1700 65),(R u121 Z2939 121),(R Z5565 u63 63)⟩,⟨⟨(R u15 Z714 15),(R (R Z7521 u64 64) u128 128),(R u15 Z714 15),(R u15 Z714 15)⟩,Z2136,Z3491,(R (R (R Z5867 u51 51) u60 60) u63 63)⟩,⟨(R u117 Z1056 117),(R u112 Z2375 112),Z3873,(R Z6534 u94 94)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7030 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u59 (R u27 Z1359 27) 59),(R u117 Z2748 117),(R (R Z5256 u38 38) u102 102)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z7290,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,Z1815,(R u121 Z2982 121),(R (R (R (R Z5675 u38 38) u43 43) u51 51) u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R Z7677 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2183,Z3591,(R Z6042 u80 80)⟩,⟨Z1115,(R u112 Z2482 112),(R Z4296 u51 51),(R (R Z6688 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6838 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1178,Z2606,(R Z4637 u60 60)⟩,⟨⟨Z304,Z7122,Z304,Z304⟩,(R Z1498 u94 94),(R u53 Z2810 53),(R (R (R Z5360 u38 38) u60 60) u102 102)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1862 68),(R (R Z3207 u94 94) u128 128),(R (R (R (R Z5706 u38 38) u60 60) u63 63) u102 102)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,(R (R Z2266 u43 43) u60 60),Z3732,Z6258⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6929,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u121 Z1268 121),(R Z2689 u51 51),(R Z5064 u43 43)⟩,⟨⟨(R u68 Z361 68),(R Z7188 u80 80),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1605 u79 79) u91 91),Z2898,(R (R (R Z5527 u38 38) u51 51) u102 102)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R Z7473 u64 64) u80 80) u128 128),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,(R u112 Z2076 112),Z3375,(R (R Z5807 u43 43) u51 51)⟩,⟨(R u68 Z1004 68),(R (R Z2316 u41 41) u61 61),Z3806,(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z6991 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1328,(R u53 Z2735 53),(R Z5156 u63 63)⟩,⟨⟨(R u65 Z430 65),(R Z7251 u94 94),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1720,(R u121 Z2943 121),(R (R (R (R Z5654 u38 38) u43 43) u102 102) u103 103)⟩,⟨⟨(R u15 Z718 15),(R (R Z7565 u64 64) u128 128),(R u15 Z718 15),(R u15 Z718 15)⟩,Z2154,Z3531,Z5962⟩,⟨(R u117 Z1067 117),(R u78 Z2384 78),Z3878,Z6622⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7036 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u96 Z1432 96),(R u117 Z2752 117),Z5269⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z7304 u80 80),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u4 Z1825 4),Z3094,(R (R (R (R Z5679 u38 38) u43 43) u63 63) u102 102)⟩,⟨⟨Z859,(R Z7691 u94 94),Z859,Z859⟩,Z2187,Z3599,Z6102⟩,⟨(R Z1126 u94 94),(R (R u112 (R Z2504 u80 80) 112) u128 128),Z4400,(R Z6716 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6749 u80 80),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1151,(R u121 (R u117 Z2550 117) 121),(R (R (R Z4496 u38 38) u51 51) u102 102)⟩,⟨⟨(R u65 Z214 65),(R (R Z7067 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1447,(R u53 Z2758 53),(R Z5283 u43 43)⟩,⟨⟨(R u4 Z557 4),(R (R Z7352 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1834 4),(R Z3102 u123 123),(R (R (R Z5693 u38 38) u51 51) u102 102)⟩,⟨⟨Z899,(R (R Z7729 u64 64) u128 128),Z899,Z899⟩,Z2222,Z3637,(R (R Z6168 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6902 u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1211,Z2611,Z4688⟩,⟨⟨Z334,(R Z7133 u94 94),Z334,Z334⟩,Z1518,(R u117 Z2843 117),(R Z5377 u51 51)⟩,⟨⟨(R u78 Z632 78),(R (R Z7446 u80 80) u94 94),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u117 Z1914 117),(R (R Z3260 u123 123) u128 128),(R (R Z5729 u60 60) u103 103)⟩,⟨⟨(R u4 Z976 4),(R (R Z7822 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u112 Z2274 112),Z3741,(R (R Z6310 u80 80) u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6936 u80 80) u94 94),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1282 u91 91),Z2703,Z5082⟩,⟨⟨(R u68 Z379 68),(R Z7194 u80 80),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z2909 u128 128),(R (R Z5539 u60 60) u103 103)⟩,⟨⟨(R u15 Z707 15),(R Z7486 u80 80),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u121 Z2119 121),Z3417,(R Z5834 u63 63)⟩,⟨(R u68 Z1013 68),Z2336,Z3829,(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7008 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1337 u94 94),(R u117 Z2740 117),Z5181⟩,⟨⟨Z464,Z7270,Z464,Z464⟩,(R Z1761 u102 102),(R u121 Z2975 121),(R (R Z5664 u38 38) u102 102)⟩,⟨⟨(R u15 Z723 15),(R (R Z7626 u64 64) u128 128),(R u15 Z723 15),(R u15 Z723 15)⟩,Z2166,Z3563,Z5994⟩,⟨Z1090,(R u15 Z2416 15),(R Z4188 u63 63),(R (R Z6650 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6787 u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1160,Z2576,(R (R (R Z4511 u38 38) u63 63) u102 102)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z7079 u80 80),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,(R (R Z1472 u25 25) u61 61),(R u117 Z2781 117),(R Z5310 u60 60)⟩,⟨⟨(R u4 Z564 4),(R (R Z7387 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1848 68),(R u121 (R u117 Z3148 117) 121),(R (R (R Z5697 u38 38) u63 63) u102 102)⟩,⟨⟨Z913,(R Z7743 u94 94),Z913,Z913⟩,Z2233,Z3690,Z6182⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6910,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 Z1217 96),(R Z2660 u123 123),(R (R Z4700 u51 51) u60 60)⟩,⟨⟨(R u4 Z341 4),(R (R Z7166 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u27 (R u15 Z1565 15) 27),Z2878,Z5406⟩,⟨⟨(R Z651 u79 79),(R (R (R Z7460 u64 64) u80 80) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1984,Z3339,(R (R Z5760 u43 43) u63 63)⟩,⟨⟨(R u4 Z984 4),(R (R Z7832 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u112 Z2280 112),Z3780,(R (R (R Z6346 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6943 u80 80),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1302,Z2713,(R (R Z5128 u38 38) u102 102)⟩,⟨⟨(R u65 Z415 65),(R Z7200 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1692 65),(R u121 Z2932 121),(R Z5555 u43 43)⟩,⟨⟨(R u15 Z711 15),(R (R Z7500 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,(R u121 Z2126 121),Z3471,(R Z5859 u63 63)⟩,⟨(R u53 Z1032 53),Z2346,Z3861,(R (R Z6492 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7020,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u59 (R u27 Z1348 27) 59),(R u117 Z2744 117),(R Z5234 u63 63)⟩,⟨⟨Z482,(R (R Z7282 u64 64) u128 128),Z482,Z482⟩,(R (R Z1789 u43 43) u51 51),(R u121 Z2979 121),(R (R (R Z5671 u38 38) u63 63) u102 102)⟩,⟨⟨Z811,(R (R Z7659 u64 64) u128 128),Z811,Z811⟩,Z2177,Z3583,(R (R Z6028 u64 64) u128 128)⟩,⟨Z1103,Z2439,Z4290,(R (R Z6670 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6805 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1169,Z2599,(R Z4579 u60 60)⟩,⟨⟨(R u78 Z268 78),(R (R Z7094 u64 64) u128 128),(R u78 Z268 78),(R u78 Z268 78)⟩,(R Z1495 u94 94),(R u117 Z2788 117),(R Z5339 u63 63)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1857 68),(R (R Z3182 u61 61) u64 64),(R (R Z5703 u38 38) u102 102)⟩,⟨⟨Z917,(R Z7756 u94 94),Z917,Z917⟩,(R Z2240 u123 123),Z3726,(R (R Z6232 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z6916 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u96 Z1226 96),Z2666,(R (R Z4727 u60 60) u63 63)⟩,⟨⟨(R u4 Z351 4),Z7179,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u96 Z1583 96),Z2892,(R (R Z5522 u38 38) u102 102)⟩,⟨⟨(R u78 Z696 78),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u78 Z696 78),(R u78 Z696 78)⟩,(R (R Z2052 u38 38) u48 48),Z3353,(R Z5788 u63 63)⟩,⟨⟨(R u4 Z990 4),(R (R Z7848 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u112 Z2287 112),Z3795,(R Z6362 u94 94)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z6970 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1316,Z2717,(R (R (R Z5133 u38 38) u51 51) u102 102)⟩,⟨⟨(R u65 Z424 65),(R (R Z7237 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1703 65),(R u121 Z2940 121),(R Z5576 u63 63)⟩,⟨⟨(R u15 Z715 15),(R Z7525 u94 94),(R u15 Z715 15),(R u15 Z715 15)⟩,Z2147,Z3498,(R (R Z5868 u51 51) u63 63)⟩,⟨(R u117 Z1058 117),(R u112 Z2377 112),Z3875,(R (R (R Z6566 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z7031,(R u1 Z181 1),(R u1 Z181 1)⟩,Z1394,(R u117 Z2749 117),(R (R (R Z5257 u38 38) u63 63) u102 102)⟩,⟨⟨(R Z541 u79 79),(R (R Z7291 u64 64) u128 128),(R Z541 u79 79),(R Z541 u79 79)⟩,(R Z1816 u103 103),Z2998,(R (R (R Z5676 u38 38) u43 43) u102 102)⟩,⟨⟨(R u65 Z845 65),(R (R Z7681 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2184,Z3594,Z6054⟩,⟨Z1118,(R u112 Z2485 112),(R Z4303 u60 60),(R (R Z6708 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1181,Z2607,(R Z4639 u60 60)⟩,⟨⟨(R Z328 u79 79),(R (R Z7127 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1499,(R u53 Z2822 53),(R (R (R Z5362 u38 38) u63 63) u102 102)⟩,⟨⟨Z599,(R Z7428 u80 80),Z599,Z599⟩,(R u68 Z1863 68),(R (R Z3208 u94 94) u128 128),(R (R (R Z5707 u38 38) u63 63) u102 102)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,(R (R Z2268 u48 48) u60 60),Z3733,(R (R Z6290 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z6931 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u121 Z1270 121),(R (R Z2690 u51 51) u60 60),Z5071⟩,⟨⟨(R u68 Z366 68),(R Z7189 u80 80),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u96 Z1637 96),Z2901,(R (R Z5528 u38 38) u102 102)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z7476 u80 80),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,(R (R Z2079 u102 102) u103 103),Z3376,(R Z5812 u43 43)⟩,⟨(R u68 Z1006 68),(R (R Z2318 u41 41) u61 61),Z3809,Z6402⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6995 u94 94),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1330,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z5164 u43 43) u63 63)⟩,⟨⟨(R u65 Z431 65),(R Z7254 u94 94),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1734 u38 38),(R u121 Z2944 121),(R (R (R (R Z5660 u38 38) u60 60) u102 102) u103 103)⟩,⟨⟨(R u15 Z719 15),(R (R Z7566 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,(R (R Z2157 u41 41) u58 58),Z3534,Z5966⟩,⟨(R u117 Z1069 117),(R u112 (R u78 Z2387 78) 112),Z3879,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7038 u80 80),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u96 Z1433 96),Z2753,(R Z5274 u60 60)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1827 4),Z3098,(R (R Z5683 u38 38) u102 102)⟩,⟨⟨Z864,(R (R (R Z7696 u64 64) u94 94) u128 128),Z864,Z864⟩,Z2188,Z3601,Z6114⟩,⟨(R Z1127 u94 94),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z4404 u51 51),Z6719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6763 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1153,(R u121 (R u117 Z2551 117) 121),(R (R (R Z4504 u38 38) u60 60) u102 102)⟩,⟨⟨(R u65 Z218 65),(R Z7071 u80 80),(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R Z1469 u25 25) u61 61),(R u53 Z2760 53),(R Z5289 u60 60)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1836 4),(R (R Z3103 u123 123) u128 128),(R (R Z5694 u38 38) u102 102)⟩,⟨⟨Z901,(R (R Z7731 u64 64) u128 128),Z901,Z901⟩,Z2224,Z3641,Z6170⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2645,(R Z4690 u63 63)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1521 u14 14) u32 32),(R u117 Z2845 117),(R Z5381 u63 63)⟩,⟨⟨(R u78 Z633 78),(R (R Z7450 u80 80) u94 94),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u117 Z1917 117),(R Z3261 u128 128),(R Z5730 u103 103)⟩,⟨⟨(R u4 Z978 4),Z7825,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u112 Z2275 112),Z3763,(R Z6326 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6937 u80 80),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1288,Z2706,(R Z5087 u63 63)⟩,⟨⟨(R Z384 u80 80),(R Z7196 u80 80),(R Z384 u80 80),(R Z384 u80 80)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z2910 u128 128),Z5543⟩,⟨⟨(R u15 Z708 15),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u15 Z708 15),(R u15 Z708 15)⟩,(R u121 Z2121 121),Z3420,(R Z5835 u60 60)⟩,⟨(R u68 Z1015 68),Z2342,Z3830,(R Z6454 u94 94)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7009,(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1339 u94 94),(R u117 Z2741 117),(R (R Z5186 u51 51) u63 63)⟩,⟨⟨(R Z466 u14 14),(R (R Z7271 u64 64) u128 128),(R Z466 u14 14),(R Z466 u14 14)⟩,Z1762,(R u121 Z2976 121),(R (R (R Z5667 u38 38) u51 51) u102 102)⟩,⟨⟨(R u15 Z724 15),(R (R Z7631 u64 64) u128 128),(R u15 Z724 15),(R u15 Z724 15)⟩,Z2173,Z3566,Z6006⟩,⟨Z1093,(R u112 Z2428 112),(R Z4220 u43 43),(R (R Z6652 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6790 u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1163,(R (R Z2582 u49 49) u58 58),(R (R (R Z4512 u38 38) u63 63) u102 102)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z7081 u64 64) u80 80) u128 128),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,(R (R Z1473 u25 25) u61 61),(R u117 Z2783 117),(R Z5312 u63 63)⟩,⟨⟨(R u4 Z566 4),(R (R Z7391 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1851 68),(R u121 (R u117 Z3149 117) 121),(R (R (R (R Z5699 u38 38) u51 51) u60 60) u102 102)⟩,⟨⟨Z914,(R Z7744 u94 94),Z914,Z914⟩,(R Z2236 u123 123),Z3692,(R Z6194 u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6913,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u96 Z1219 96),(R Z2661 u123 123),(R Z4704 u51 51)⟩,⟨⟨(R u4 Z345 4),(R (R Z7171 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u15 Z1567 15),(R Z2881 u64 64),(R (R Z5411 u51 51) u63 63)⟩,⟨⟨(R u78 Z683 78),(R Z7461 u80 80),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1986,Z3341,(R Z5778 u63 63)⟩,⟨⟨(R u4 Z986 4),(R (R Z7841 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u112 Z2281 112),Z3782,(R (R (R Z6348 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z6944 u80 80),(R u4 Z145 4),(R u4 Z145 4)⟩,Z1305,Z2714,(R (R (R Z5129 u38 38) u43 43) u102 102)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1694 65),(R u121 Z2933 121),(R Z5557 u43 43)⟩,⟨⟨(R u15 Z712 15),(R (R Z7511 u64 64) u128 128),(R u15 Z712 15),(R u15 Z712 15)⟩,(R u121 Z2128 121),Z3472,(R Z5862 u63 63)⟩,⟨(R u53 Z1038 53),Z2348,Z3866,(R Z6494 u94 94)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7021 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u27 Z1349 27),(R u117 Z2745 117),(R (R Z5248 u38 38) u102 102)⟩,⟨⟨(R u78 Z485 78),(R (R Z7286 u64 64) u128 128),(R u78 Z485 78),(R u78 Z485 78)⟩,(R Z1813 u103 103),(R u121 Z2980 121),(R (R (R Z5672 u38 38) u43 43) u102 102)⟩,⟨⟨(R u1 Z814 1),(R (R Z7666 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2178,Z3585,Z6034⟩,⟨Z1105,(R (R Z2453 u79 79) u103 103),Z4291,(R (R Z6672 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1172,Z2601,(R Z4587 u63 63)⟩,⟨⟨(R Z277 u102 102),(R (R Z7106 u64 64) u128 128),(R Z277 u102 102),(R Z277 u102 102)⟩,(R Z1496 u94 94),(R Z2805 u102 102),(R (R Z5353 u38 38) u102 102)⟩,⟨⟨(R u68 Z586 68),(R Z7420 u80 80),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1859 68),(R (R Z3183 u58 58) u61 61),(R (R (R Z5704 u38 38) u63 63) u102 102)⟩,⟨⟨(R u27 Z922 27),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u27 Z922 27),(R u27 Z922 27)⟩,Z2242,Z3727,(R Z6234 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6917 u80 80),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 Z1228 96),Z2678,(R (R Z4728 u60 60) u63 63)⟩,⟨⟨(R u4 Z352 4),Z7185,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u96 Z1588 96),Z2895,(R (R (R Z5523 u38 38) u43 43) u102 102)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z7468 u80 80),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,(R (R Z2056 u38 38) u48 48),Z3355,(R (R Z5793 u43 43) u60 60)⟩,⟨(R u68 Z999 68),Z2292,Z3797,Z6394⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z6981 u64 64) u128 128),(R u68 Z159 68),(R u68 Z159 68)⟩,Z1317,Z2718,(R (R (R Z5137 u38 38) u63 63) u102 102)⟩,⟨⟨(R u65 Z427 65),Z7245,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1706,(R u121 Z2941 121),Z5582⟩,⟨⟨(R u15 Z716 15),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,Z2149,Z3527,(R (R Z5870 u60 60) u63 63)⟩,⟨(R u117 Z1059 117),(R u112 (R u78 Z2378 78) 112),Z3876,(R (R (R Z6568 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z7034,(R u1 Z182 1),(R u1 Z182 1)⟩,(R (R Z1420 u32 32) u60 60),(R u117 Z2750 117),(R (R Z5265 u60 60) u103 103)⟩,⟨⟨(R Z543 u91 91),(R (R Z7292 u64 64) u128 128),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1818,Z3092,(R (R (R (R Z5677 u38 38) u43 43) u60 60) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z7684 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2185,Z3595,(R (R Z6098 u64 64) u128 128)⟩,⟨(R Z1123 u94 94),(R u112 Z2491 112),(R Z4312 u63 63),(R (R Z6710 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6886 u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,Z2608,(R Z4674 u51 51)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z7129 u94 94),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,Z1505,(R u117 Z2833 117),(R Z5371 u103 103)⟩,⟨⟨(R u15 Z615 15),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u68 Z1864 68),Z3257,(R (R Z5708 u43 43) u103 103)⟩,⟨⟨(R Z968 u91 91),(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u112 Z2269 112),Z3735,(R (R Z6292 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6933 u80 80),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u121 Z1271 121),Z2693,(R Z5072 u63 63)⟩,⟨⟨(R u68 Z367 68),(R Z7191 u80 80),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2904,(R (R (R Z5529 u38 38) u60 60) u102 102)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z7478 u64 64) u80 80) u128 128),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R u121 Z2112 121),Z3380,(R (R Z5813 u43 43) u63 63)⟩,⟨(R u68 Z1008 68),(R (R Z2320 u41 41) u61 61),Z3823,(R Z6410 u94 94)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6998 u94 94),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1334,(R u117 Z2737 117),Z5168⟩,⟨⟨Z456,(R (R (R Z7256 u64 64) u94 94) u128 128),Z456,Z456⟩,Z1736,(R (R u121 Z2945 121) u123 123),(R (R (R Z5661 u38 38) u102 102) u103 103)⟩,⟨⟨(R u15 Z720 15),(R (R Z7577 u64 64) u128 128),(R u15 Z720 15),(R u15 Z720 15)⟩,(R (R Z2161 u41 41) u58 58),Z3538,(R Z5970 u80 80)⟩,⟨Z1076,(R u112 (R u78 Z2390 78) 112),Z3881,(R (R Z6628 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7042,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u96 Z1438 96),(R u53 Z2754 53),(R Z5276 u63 63)⟩,⟨⟨(R u4 Z551 4),(R (R Z7319 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1828 4),(R (R Z3099 u123 123) u128 128),(R (R (R Z5684 u38 38) u60 60) u102 102)⟩,⟨⟨Z882,(R (R Z7717 u64 64) u128 128),Z882,Z882⟩,Z2216,Z3613,Z6126⟩,⟨(R Z1128 u94 94),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z4420 u63 63),Z6725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6781 u80 80),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1157,Z2560,(R (R (R Z4509 u38 38) u63 63) u102 102)⟩,⟨⟨(R u65 Z219 65),(R Z7076 u80 80),(R u65 Z219 65),(R u65 Z219 65)⟩,(R (R Z1470 u25 25) u61 61),(R u53 Z2762 53),Z5290⟩,⟨⟨(R u4 Z561 4),Z7367,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1837 4),(R u121 (R u117 Z3136 117) 121),(R (R (R Z5695 u38 38) u60 60) u102 102)⟩,⟨⟨Z908,(R (R Z7732 u64 64) u128 128),Z908,Z908⟩,Z2228,Z3642,(R Z6174 u80 80)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6907 u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1213 96),Z2649,(R Z4692 u63 63)⟩,⟨⟨(R u4 Z339 4),(R (R Z7157 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1553,(R u117 Z2847 117),(R Z5386 u43 43)⟩,⟨⟨(R u78 Z634 78),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,(R (R Z1919 u102 102) u103 103),Z3321,(R (R (R Z5744 u51 51) u60 60) u103 103)⟩,⟨⟨(R u4 Z980 4),(R (R Z7826 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2278,Z3775,(R Z6330 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6940 u80 80),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1299,Z2709,Z5109⟩,⟨⟨(R u1 Z389 1),(R Z7198 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z2911 u128 128),(R Z5548 u60 60)⟩,⟨⟨(R u15 Z709 15),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u15 Z709 15),(R u15 Z709 15)⟩,(R u121 Z2123 121),Z3469,(R (R Z5854 u51 51) u60 60)⟩,⟨(R u68 Z1016 68),Z2344,Z3832,Z6486⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7014,(R u68 Z171 68),(R u68 Z171 68)⟩,(R Z1340 u94 94),(R u117 Z2742 117),(R Z5192 u63 63)⟩,⟨⟨(R u78 Z472 78),(R (R Z7277 u64 64) u128 128),(R u78 Z472 78),(R u78 Z472 78)⟩,(R Z1763 u102 102),(R u121 Z2977 121),(R (R Z5668 u38 38) u102 102)⟩,⟨⟨(R u15 Z725 15),(R (R Z7632 u64 64) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,Z2175,Z3568,Z6022⟩,⟨Z1098,(R u112 Z2430 112),(R (R Z4268 u38 38) u102 102),Z6654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1164,(R (R Z2585 u49 49) u58 58),(R (R Z4520 u43 43) u103 103)⟩,⟨⟨(R u78 Z256 78),Z7087,(R u78 Z256 78),(R u78 Z256 78)⟩,Z1485,(R u117 Z2784 117),(R Z5329 u103 103)⟩,⟨⟨(R u68 Z574 68),(R (R Z7396 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1853 68),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R (R Z5701 u38 38) u51 51) u63 63) u102 102)⟩,⟨⟨Z915,(R (R (R Z7747 u64 64) u94 94) u128 128),Z915,Z915⟩,(R Z2238 u123 123),Z3707,Z6214⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6914,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u96 Z1222 96),(R Z2663 u123 123),(R (R Z4706 u51 51) u63 63)⟩,⟨⟨(R u4 Z346 4),(R (R Z7172 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u27 (R u15 Z1570 15) 27),(R Z2883 u64 64),(R Z5417 u63 63)⟩,⟨⟨(R u78 Z685 78),(R Z7462 u80 80),(R u78 Z685 78),(R u78 Z685 78)⟩,Z2001,Z3351,(R (R Z5782 u51 51) u63 63)⟩,⟨⟨(R u4 Z987 4),(R (R Z7842 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2284,Z3783,Z6350⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u4 Z146 4),(R u4 Z146 4)⟩,(R (R Z1310 u25 25) u58 58),Z2715,(R (R Z5130 u38 38) u102 102)⟩,⟨⟨(R u65 Z421 65),(R (R Z7214 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1698 65),(R u121 Z2934 121),(R Z5563 u60 60)⟩,⟨⟨(R u15 Z713 15),Z7516,(R u15 Z713 15),(R u15 Z713 15)⟩,Z2131,Z3477,(R (R Z5865 u51 51) u63 63)⟩,⟨(R u117 Z1053 117),Z2354,Z3868,(R (R Z6532 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7026 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u27 Z1358 27),(R u117 Z2747 117),(R (R (R Z5249 u38 38) u43 43) u102 102)⟩,⟨⟨Z490,Z7287,Z490,Z490⟩,(R Z1814 u103 103),(R u121 Z2981 121),(R (R (R Z5674 u38 38) u43 43) u102 102)⟩,⟨⟨(R (R Z833 u25 25) u49 49),(R (R Z7672 u64 64) u128 128),(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z2182,Z3589,Z6038⟩,⟨Z1114,(R u112 Z2481 112),Z4292,(R (R Z6686 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6828 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1177,Z2602,(R (R Z4620 u43 43) u63 63)⟩,⟨⟨(R u15 Z301 15),(R (R Z7117 u64 64) u128 128),(R u15 Z301 15),(R u15 Z301 15)⟩,(R Z1497 u94 94),(R u53 Z2809 53),(R (R (R Z5354 u38 38) u43 43) u102 102)⟩,⟨⟨(R u68 Z587 68),(R Z7421 u80 80),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1860 68),(R (R Z3206 u94 94) u128 128),(R (R (R Z5705 u38 38) u60 60) u102 102)⟩,⟨⟨(R Z940 u51 51),(R Z7759 u94 94),(R Z940 u51 51),(R Z940 u51 51)⟩,(R (R Z2264 u43 43) u48 48),Z3729,Z6246⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6923,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1231,Z2679,(R Z4732 u63 63)⟩,⟨⟨(R u4 Z353 4),(R (R Z7187 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1594,Z2897,(R (R Z5524 u38 38) u102 102)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z7472 u80 80),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,(R u112 Z2073 112),Z3373,(R Z5794 u43 43)⟩,⟨(R u68 Z1002 68),Z2295,Z3801,(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6989,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1322,(R u53 Z2725 53),(R (R Z5139 u43 43) u103 103)⟩,⟨⟨(R u65 Z428 65),(R (R Z7247 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1712,(R u121 Z2942 121),(R Z5586 u63 63)⟩,⟨⟨(R u15 Z717 15),(R (R Z7560 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,Z2151,Z3530,Z5954⟩,⟨(R u117 Z1064 117),(R u78 Z2381 78),Z3877,Z6606⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7035 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u96 Z1431 96),(R u117 Z2751 117),(R Z5266 u103 103)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z7298 u80 80),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u4 Z1822 4),Z3093,(R (R (R Z5678 u38 38) u43 43) u102 102)⟩,⟨⟨(R u65 Z851 65),(R (R Z7686 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2186,Z3596,(R (R Z6100 u64 64) u128 128)⟩,⟨(R Z1124 u94 94),(R (R u112 (R Z2503 u80 80) 112) u128 128),Z4398,(R (R Z6712 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6895,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1186,Z2609,(R Z4683 u60 60)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z7131 u94 94),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,Z1507,(R u117 Z2834 117),(R (R Z5372 u63 63) u103 103)⟩,⟨⟨Z618,(R Z7441 u80 80),Z618,Z618⟩,(R u53 Z1885 53),(R (R Z3258 u123 123) u128 128),(R (R Z5723 u43 43) u103 103)⟩,⟨⟨Z970,(R (R (R Z7768 u64 64) u94 94) u128 128),Z970,Z970⟩,Z2271,Z3738,(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6934 u80 80),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u121 Z1279 121),Z2694,(R Z5077 u103 103)⟩,⟨⟨(R u68 Z372 68),(R (R Z7192 u80 80) u94 94),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z2906 u128 128),(R (R Z5530 u38 38) u102 102)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,(R u121 Z2115 121),Z3382,(R (R Z5814 u43 43) u60 60)⟩,⟨(R u68 Z1010 68),(R (R Z2321 u41 41) u61 61),Z3826,Z6422⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R Z1335 u94 94),(R u117 Z2738 117),(R Z5169 u60 60)⟩,⟨⟨(R Z461 u14 14),Z7262,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1746,(R u121 Z2973 121),(R (R (R (R Z5662 u38 38) u63 63) u102 102) u103 103)⟩,⟨⟨(R u15 Z721 15),(R (R Z7587 u64 64) u128 128),(R u15 Z721 15),(R u15 Z721 15)⟩,Z2163,Z3540,Z5974⟩,⟨Z1087,(R u78 Z2393 78),Z4168,Z6630⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7047,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u96 Z1439 96),(R u53 Z2755 53),(R Z5277 u43 43)⟩,⟨⟨(R u4 Z554 4),(R (R Z7331 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1831 4),(R (R Z3100 u123 123) u128 128),(R (R Z5685 u38 38) u102 102)⟩,⟨⟨Z885,(R (R Z7722 u64 64) u128 128),Z885,Z885⟩,Z2217,Z3620,(R Z6130 u94 94)⟩,⟨Z1129,(R u121 (R u117 Z2538 117) 121),(R (R (R Z4480 u38 38) u43 43) u102 102),(R (R Z6730 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15412 ok15412)
