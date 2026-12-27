import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s32325 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3514795) (lf 8560136028093227171896) (lf 286725)) (node (lf 7046897705) (lf 1144034160575987740) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1022438071088152588) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 846761401870942222) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 918828887084204039) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 9371783754641110941742) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 124808529657936) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 6789122476433113088020) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 1035940073541779532) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968597014) (lf 126456051843126) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12765696389844703002698) (lf 891816086956720188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1139548161054572732) (lf 8191183113528157863958) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6375612439) (lf 16912449543) (lf 6375612439) (lf 6375612439)) (node (lf 1532079) (lf 15301640270) (lf 1532079) (lf 1532079)) (node (lf 130307766132901) (lf 747682209934393356) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457327) (lf 8191102054232423186464) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3359083) (lf 8117504250012521594950) (lf 1204363)) (node (lf 11611234467) (lf 9297942734051098345516) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1022425976594284558) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 8117315068041846112270) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017453136398098436) (lf 981880385338818606) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030833321) (lf 8855419035764380090414) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8560081965106489327636) (lf 2023603) (lf 2023603))) (node (node (lf 5838659603) (lf 1105998) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1022439174357893188) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 8560289131788860375062) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 11543085084) (lf 12013838499) (lf 12013838499)) (node (lf 12685025441) (lf 9371972927815693402198) (lf 12685025441) (lf 12685025441)) (node (lf 135805324288199) (lf 8191075021639542636556) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227961) (lf 8117504229121800667168) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 9371783753541599313964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 1022425976996937748) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 846754801177296910) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174434898054) (lf 1144013269854748677) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824099) (lf 8855274923874838855732) (lf 12550824099) (lf 12550824099)) (node (lf 134155184144532) (lf 1044959919126413348) (lf 134155184144532) (lf 134155184144532)) (node (lf 2007221) (lf 8191345242015231868948) (lf 2007221) (lf 2007221))) (node (node (lf 3825410069) (lf 14630469637) (lf 3825410069) (lf 3825410069)) (node (lf 11585104750433446281258) (lf 13690847308) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6376054863) (lf 1044959923018727518) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 990883187822133286) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 1135006070465789980) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495683) (lf 126459138850916) (lf 13490495683) (lf 13490495683)) (node (lf 13282160193960214593576) (lf 8191201122429109239820) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342661) (lf 8560081975002093977638) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 131952938975276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 1022439171270885398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 6789077440436839301140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456911) (lf 1144014369970962486) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 131953475846196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951430) (lf 1022431476434206768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040507) (lf 8117288050842128351254) (lf 1040507) (lf 1040507))) (node (node (lf 119859250946194) (lf 15435874309) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570810925) (lf 9298239989218691383372) (lf 68723570810925) (lf 68723570810925)) (node (lf 14765654176) (lf 6789068428839538032652) (lf 14765654176) (lf 14765654176)) (node (lf 3244321) (lf 990895282450038844) (lf 3244321) (lf 3244321))) (node (node (lf 127005875364007) (lf 1144026463994478620) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1022395190134030348) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 7305577264003856629774) (lf 909355) (lf 909355)) (node (lf 3424599) (lf 846773492874969136) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 8560172059089269456956) (lf 286731)) (node (lf 15637749927) (lf 1080990361923141660) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 675618016075104270) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 84671925518350) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 1080958476085460999) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 963865983540903982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 124809334964316) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 8117288049742616723476) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 13691297868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639143) (lf 139650191573046) (lf 12416639143) (lf 12416639143)) (node (lf 122610245001371) (lf 103360737509436) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800687) (lf 8117414151631694954518) (lf 8523800687) (lf 8523800687))) (node (node (lf 157236471267350) (lf 17046683655) (lf 157236471267350) (lf 157236471267350)) (node (lf 2089135) (lf 1144040757645852750) (lf 2089135) (lf 2089135)) (node (lf 9003074085041039229124) (lf 936833394284298252) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244337) (lf 8117360113933724549152) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3506539) (lf 990906273405534288) (lf 1597587)) (node (lf 12550791339) (lf 8043591158634331406380) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688581) (lf 1022439170734014478) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676941) (lf 7674638246268285353998) (lf 15906676941) (lf 15906676941))) (node (node (lf 774698310208405636) (lf 11677319173) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686353) (lf 8486529190285791756334) (lf 16174686353) (lf 16174686353)) (node (lf 14832787653) (lf 1022439171941974048) (lf 14832787653) (lf 14832787653)) (node (lf 1859763) (lf 8117396136133673811988) (lf 1859763) (lf 1859763))) (node (node (lf 118209782161559) (lf 1026938369496236037) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405154423445192728) (lf 125356808634426) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810637) (lf 1022438074980466758) (lf 1810637) (lf 1810637)) (node (lf 3383707) (lf 846764701211131936) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1026916379263352860) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 138552827412566) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 8560036924712169029644) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 6936723459416915230756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 963864884029276204) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 124804905746454) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 8191246159524894654478) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 100064618463286) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 112162266251316) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 1022420480646676518) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 828747003898298390) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 8855401037858544992332) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587355) (lf 6124958620587021942796) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 936845489851727920) (lf 3326229) (lf 3326229))) (node (node (lf 8412526040113556504708) (lf 100060793061404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 139653278580836) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 8117504218126684389388) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260743) (lf 7674692302657953431590) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 117656804573212) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 9372080991117006307372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 137999447965728) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856689) (lf 8191029990041315360788) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 1026922976333217797) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 1044959919931719728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089211) (lf 8191093041535610290198) (lf 2089211) (lf 2089211))) (node (node (lf 51129505521685) (lf 1135033558995271782) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107381) (lf 9372081008709192351820) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 8117234002149041668108) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 990900780008177734) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707362447494) (lf 131948912164892) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575462789254) (lf 137999045197836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 109412288176133264657432618) (lf 8191020979543525720078) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 8191237171017337569328) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 8117504244514963456060) (lf 1138821)) (node (lf 12416589993) (lf 16107044892) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 6493974567954688507918) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 11543830572) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1144009971320078382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 127558583795816) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7674584206371291693076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 117656804573262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 112162668904506) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 999902478013808700) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114718431) (lf 7674737329858134196246) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214830105) (lf 819749693805658140) (lf 2214830105) (lf 2214830105)) (node (lf 1548473) (lf 16912449614) (lf 1548473) (lf 1548473)) (node (lf 9003074083391570215076) (lf 1044919785341386764) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 8117396142730743578656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3359091) (lf 999920069864292440) (lf 172037)) (node (lf 1417261) (lf 9371756731943835041836) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8560081961807954444302) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401540) (lf 1144009971790233646) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857203) (lf 9298239972726016966702) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 1022418281489170468) (lf 14832672917) (lf 14832672917)) (node (lf 8389566565) (lf 846758099712180244) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026202252887867526) (lf 1080981567373705302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9298239979323086733370) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1022438075651555408) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 87971265708064) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1135002771930857500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 126458467762266) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 8117360102938608271372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 6936804524210208047140) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3408255) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 846759199962005526) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 8191291195521168441358) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1144013269854961716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 124805710544934) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 936833394955386902) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 15301640197) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 119860458373196) (lf 1548349) (lf 1548349)) (node (lf 14967087313) (lf 639588118806249484) (lf 14967087313) (lf 14967087313)) (node (lf 3375389) (lf 846777895350665272) (lf 3375389) (lf 3375389))) (node (node (lf 56628003282983) (lf 1135007169977434140) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 138553901154406) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 8191345237617185357836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 6936804530807277813808) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384593) (lf 131948911755269) (lf 1384593) (lf 1384593)) (node (lf 61026184060943) (lf 9297969756748374245422) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 138000521707568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587504) (lf 828747003764080660) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7674638256168252850316) (lf 12483338298) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 8043699250522946633782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 189121973370904) (lf 1022425979412856888) (lf 189121973370904) (lf 189121973370904)) (node (lf 8389566557) (lf 6936768487716607623190) (lf 8389566557) (lf 8389566557))) (node (node (lf 33537050976269) (lf 1135039055815114757) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 1080981565829988430) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 5903633720499123699724) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 1044949473094860880) (lf 3309863) (lf 3309863))) (node (node (lf 3288670247) (lf 981902372551442460) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022413881831981068) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 6789077437138304417806) (lf 1941707) (lf 1941707)) (node (lf 3342681) (lf 8191291214212866113584) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 999902477678215228) (lf 1138823)) (node (lf 3154485291) (lf 1144052852273938460) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 846754801915494414) (lf 5302214667) (lf 5302214667)) (node (lf 8389501005) (lf 8117288046444081840142) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 819750798753185838) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914660876304) (lf 117659421818926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794259) (lf 1022418281220735008) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 6789194534027151147028) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 131950321729614) (lf 12147925139) (lf 12147925139)) (node (lf 12282290327) (lf 1135009369000886330) (lf 12282290327) (lf 12282290327)) (node (lf 51133398229021) (lf 1022425980218163268) (lf 51133398229021) (lf 51133398229021)) (node (lf 25770819696) (lf 8191291199919214952470) (lf 25770819696) (lf 25770819696))) (node (node (lf 1319057) (lf 963864884028997660) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 119861129461846) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798886) (lf 7305631306099873546252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 8117414157129253093408) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 59927477755949) (lf 7527109346167288709164) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947084) (lf 1022418280415428628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 8191183109130111352846) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 1080962874132037637) (lf 5301723147) (lf 5301723147)) (node (lf 12148170915) (lf 9372080992216517935150) (lf 12148170915) (lf 12148170915)) (node (lf 120960373522580) (lf 1022431475628900388) (lf 120960373522580) (lf 120960373522580)) (node (lf 2072821) (lf 8117459186528457113620) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 14362402902) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 124809468690520) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 828752501724872740) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1026919677798285340) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 9372026973210245202010) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498665) (lf 8117396131735627300876) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 8117414159328276348964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3539327) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 9371927868729675431980) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1022431474689376278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 8560280120191559106574) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436088337) (lf 12214902838) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 125356405981236) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 846773493613166640) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 6493974572352735019030) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 1144039658134208517) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064438813) (lf 9371972922318135263308) (lf 33539064438813) (lf 33539064438813)) (node (lf 14899970256) (lf 693635715870916620) (lf 14899970256) (lf 14899970256)) (node (lf 3473695) (lf 999900282681540664) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120682653817520134) (lf 1135009369000722460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 139654083887216) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 6493920524759159963662) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 8560118009296671146032) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646761) (lf 229383) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 7527109347266800336942) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 124807187480636) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085497268139327664) (lf 990876590349713428) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094675) (lf 112159246368844) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9298122883533751631926) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 1022439173552586808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 8560081966206000955414) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164998020239958036) (lf 1144046255204073477) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091053) (lf 1080983764853276750) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280612) (lf 675616915825278988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 1044956070164627548) (lf 3457325) (lf 3457325))) (node (node (lf 3825541157) (lf 1144031961552699420) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1022424876948422668) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 720660612304338958) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 8560289146082511536176) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 8117459206319666413624) (lf 548869)) (node (lf 11342766245) (lf 15301640220) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1022439170599796748) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 882790198889971726) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 918828891043889196) (lf 10403029131) (lf 10403029131)) (node (lf 11745452175) (lf 8043699246124900122670) (lf 11745452175) (lf 11745452175)) (node (lf 14027432137) (lf 138002669191248) (lf 14027432137) (lf 14027432137)) (node (lf 1007735) (lf 6936696429023057936404) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1080976069681348684) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 131953610063926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 1022425979681292348) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548160517701820) (lf 8560117995003019984918) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6375612431) (lf 16912539772) (lf 6375612431) (lf 6375612431)) (node (lf 2089147) (lf 1144039658134208590) (lf 2089147) (lf 2089147)) (node (lf 134705812644037) (lf 792718206208180236) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522863) (lf 6789194540624220913696) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3391851) (lf 990900775847395398) (lf 1335435)) (node (lf 12550774955) (lf 9371729710346070769708) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 1022431474152505358) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 8191102044336818536462) (lf 16175177933) (lf 16175177933))) (node (node (lf 95117487743115) (lf 1035923580867362862) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 119858445107246) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 6936804515414115024916) (lf 2056419) (lf 2056419))) (node (node (lf 5838921751) (lf 138547525812302) (lf 5838921751) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 119859250413626) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 1044959921273897028) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 747685509408800800) (lf 3482023) (lf 3482023))) (node (node (lf 11476983971) (lf 1135001672419213340) (lf 11476983971) (lf 11476983971)) (node (lf 12416589985) (lf 126458199326806) (lf 12416589985) (lf 12416589985)) (node (lf 135805324288167) (lf 8560009903114404757516) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 8191291205416773091360) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 8043699245025388494892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1022431474555158548) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 8117414147233648443406) (lf 8523735119) (lf 8523735119))) (node (node (lf 95667176464518) (lf 1144013269854748679) (lf 95667176464518) (lf 95667176464518)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1022413883576811558) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 720660612841209878) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 14630821978) (lf 5972893717) (lf 5972893717)) (node (lf 1414197357163462698) (lf 1135019264605536332) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 8523604055) (lf 5460875833932270125068) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 999890387076890662) (lf 3195157) (lf 3195157))) (node (node (lf 6641602578041397330052) (lf 1144013269854748700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931139) (lf 9371981942711529554020) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404901) (lf 8560136003903971360780) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 8117396146029278461990) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 98959536390149) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 9298239971626505338924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 1130525562327777302) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507192074417) (lf 6936651393026784149524) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940559) (lf 102259816349701) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 9298239976024551850036) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 124806381633584) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007707) (lf 8191075027137100775446) (lf 1007707) (lf 1007707))) (node (node (lf 119859250946186) (lf 15436128358) (lf 119859250946186) (lf 119859250946186)) (node (lf 68723570810909) (lf 9372026965513663807564) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 6936642381429482881036) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 999902481704796220) (lf 3277089) (lf 3277089))) (node (node (lf 6715398561535624495238) (lf 117653516173340) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 1022398488668962828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811083) (lf 7674512145478718750734) (lf 811083) (lf 811083)) (node (lf 3473751) (lf 8117414165925346115632) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 891816086218522684) (lf 286739)) (node (lf 11879653541) (lf 15435874332) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1022399588314824718) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 990876589947060238) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 11543085061) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 981880382318821422) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 138003474497628) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 8191075026037589147668) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 13691314252) (lf 1220629) (lf 1220629)) (node (lf 12416639127) (lf 9372080996614564446262) (lf 12416639127) (lf 12416639127)) (node (lf 9224371956933029675210) (lf 124807186939964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 8191201127926667378710) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 157236471267342) (lf 17046757502) (lf 157236471267342) (lf 157236471267342)) (node (lf 17114292399) (lf 16107044942) (lf 17114292399) (lf 17114292399)) (node (lf 9003074085041039229092) (lf 84671791300620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260721) (lf 8191147090228696973344) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3539307) (lf 999913472794493008) (lf 1597603)) (node (lf 11745452171) (lf 8855247897879028072492) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 1044959917650018318) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 792711605648752654) (lf 15906676909) (lf 15906676909))) (node (node (lf 918813498284261508) (lf 11678031918) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8855234388183685070992) (lf 126455514972206) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832787605) (lf 1044959918857977888) (lf 14832787605) (lf 14832787605)) (node (lf 1728691) (lf 8560117993903508357140) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 1035945571099918422) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405154423310975000) (lf 9371972912422530613306) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2072797) (lf 1022439174492110918) (lf 2072797) (lf 2072797)) (node (lf 3178761) (lf 882793498230161440) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275619) (lf 1035923578652311580) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 6789194529629104635916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 6789194542823244169252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 11543363628) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 1022405086409916438) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 8560181040999756775438) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 963870384875814966) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 9298077846437966217268) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 846761402407813142) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 1080989263820882020) (lf 10268893333) (lf 10268893333)) (node (lf 12550824091) (lf 117661435084876) (lf 12550824091) (lf 12550824091)) (node (lf 17114587351) (lf 6493893502061884063756) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 990888685380272176) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113757855876) (lf 963870381587218460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369576645) (lf 9372081021903331885156) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388457) (lf 8560226075896518934540) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375437) (lf 8117414160427787976742) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384581) (lf 125351036682245) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 6862999539014284247086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435743043599) (lf 124805576867876) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 720660612706992148) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 1080966172666970117) (lf 11879587985) (lf 11879587985)) (node (lf 134702322458773) (lf 9372080995515052818484) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 846777891659677752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 7305658333195195957270) (lf 2056411) (lf 2056411))) (node (node (lf 33537319477261) (lf 1144040758250029158) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 981902372551442510) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 8191020978444014092300) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 999907979262935110) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 639004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1022405085738827788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958125) (lf 693636815516778510) (lf 1958125) (lf 1958125)) (node (lf 3227993) (lf 891809489148756016) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 8191291220809935880252) (lf 1204357)) (node (lf 15637815465) (lf 1135039055815114780) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1022407284896333838) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 6789122473134578204686) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 1135001672419213319) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91882494582086001678942224) (lf 8043744282121173909550) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 1022407286104293408) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 8117306064141126238228) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931263069331460) (lf 119855827861582) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 9371864826031473524794) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 1022439173821022268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555360443678942) (lf 8117459187627968741398) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2214830097) (lf 837764092583575580) (lf 2214830097) (lf 2214830097)) (node (lf 1548465) (lf 17046683726) (lf 1548465) (lf 1548465)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 8191183119025716002848) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3391859) (lf 8560289170271767347292) (lf 303109)) (node (lf 33538393350181) (lf 6863008545114027376684) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140365) (lf 1022407285298987028) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 6936804512115580141582) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1144009971924451374) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 9372026949020989390894) (lf 3959873587) (lf 3959873587)) (node (lf 16443482261) (lf 846766896543399972) (lf 16443482261) (lf 16443482261)) (node (lf 8389566517) (lf 8117414150532183326740) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386017198214) (lf 14362001413) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938767) (lf 1022439175163199568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 990879889287249952) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552483) (lf 1144009971319816220) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 9298194960918998990938) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8560081960708442816524) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 7674674287159932289060) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3441023) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 9371909854331165917228) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1022420479572934678) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 990869989521817614) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 1080963975053443126) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 117659824472116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 1022438072832983078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 84672462389270) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 15301910628) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 9371927886321861476428) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967087265) (lf 8117206980551277395980) (lf 14967087265) (lf 14967087265)) (node (lf 3490077) (lf 936849887898239032) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 1144014369366392860) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 139653412798566) (lf 47834058006599) (lf 47834058006599)) (node (lf 1049465172316979368) (lf 5534689832924518449166) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408207) (lf 7674674293757002055728) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646737) (lf 131948911755271) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457958) (lf 9371756733043346669614) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 100949364644900102929432590) (lf 124806919045176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8892402629997261095088) (lf 846761402273595412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854838808) (lf 1022431476971077688) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566525) (lf 7674638250666331865110) (lf 8389566525) (lf 8389566525))) (node (node (lf 51129237020685) (lf 1135039056419192944) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 14362001486) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 120956614574168) (lf 3326247) (lf 3326247))) (node (node (lf 3825541159) (lf 1080981565829988380) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022418279878557708) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 6936651389728249266190) (lf 1941675) (lf 1941675)) (node (lf 3359067) (lf 999895880608448560) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 8191345264005464424508) (lf 1204359)) (node (lf 3959791659) (lf 6641611587432091074604) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 1022420479036063758) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 8191075022739054264334) (lf 8389500973) (lf 8389500973))) (node (node (lf 80999653353768227677749252) (lf 918829990555516974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 9371909855430677545006) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 846764697520144416) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 6936768486617095995412) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 131950455947342) (lf 12147957909) (lf 12147957909)) (node (lf 16577388711) (lf 8855401027962940342330) (lf 16577388711) (lf 16577388711)) (node (lf 68725718605853) (lf 1022431477776384068) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 990874387568328726) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 981879282806915100) (lf 1335331) (lf 1335331)) (node (lf 1450145) (lf 9298140915524447191126) (lf 1450145) (lf 1450145)) (node (lf 108203214782563297027211302) (lf 7674566187574735667212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 8191201133424225517600) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 7896044227642150830124) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 846758100450377748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 8560117990604973473806) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 12080021509) (lf 5301985295) (lf 5301985295)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 134155184259220) (lf 124805576327204) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549813) (lf 8117504222524730900500) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 1135024762902249558) (lf 3825410071) (lf 3825410071)) (node (lf 11585104750433446281258) (lf 963882476215320652) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6376087631) (lf 127558583386200) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 846766900234387492) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 1035926877187244060) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 138553095848026) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 8560117989505461846028) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178821) (lf 8191201135623248773156) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 3244417) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 125355869110316) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 124804636803094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161841) (lf 8560289127390813863950) (lf 7584161841) (lf 7584161841))) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 9371972909123995729972) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 1022420481317765168) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 6789122477532624715798) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073868939) (lf 1144039658604183652) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 8855473095452583051340) (lf 68723570860077) (lf 68723570860077)) (node (lf 122060556337312) (lf 5903624713299868942348) (lf 122060556337312) (lf 122060556337312)) (node (lf 3490079) (lf 882808891392950332) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952419553286) (lf 1144016568389681180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 9372081028500401651824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 6789068429939049660430) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 7231970450385677025328) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7379454317793767374980) (lf 1105948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702695) (lf 8855274920576303972398) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 124807724351556) (lf 62127843434569) (lf 62127843434569)) (node (lf 974965) (lf 999883789604470804) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 963882479503720524) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 119858981978166) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844770185298) (lf 1044959920468590648) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 114852565098911132447113276) (lf 6936804516513626652694) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020239958028) (lf 1144046255808168048) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 139100905971885) (lf 14630469710) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598382910851810972958756) (lf 8117243009348296425484) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522861) (lf 6493992592248802672672) (lf 3522861) (lf 3522861))) (node (node (lf 7046766629) (lf 1080983764853276700) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1022425976460066828) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 747682210068611086) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 7674692312553558081592) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 8117504242315940200504) (lf 155655)) (node (lf 11879653543) (lf 1135032458745249820) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1044959917515800588) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 891797398144729102) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 981879285827190828) (lf 11476770955) (lf 11476770955)) (node (lf 11745419407) (lf 112161863598126) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 15234973784) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 7305631310497920057364) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1080976068271767559) (lf 12013756563) (lf 12013756563)) (node (lf 12416639155) (lf 9298239977124063477814) (lf 12416639155) (lf 12416639155)) (node (lf 121510733439131) (lf 936852083230507068) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 7305757412386998288406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6375530511) (lf 17046683653) (lf 6375530511) (lf 6375530511)) (node (lf 1499311) (lf 15435874382) (lf 1499311) (lf 1499311)) (node (lf 134705812644005) (lf 828747003227209740) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178801) (lf 6936768493214165762080) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3441003) (lf 999907975236354118) (lf 1597579)) (node (lf 11611234443) (lf 6862999537914772619308) (lf 11611234443) (lf 11611234443)) (node (lf 981896882577490058) (lf 124804099932174) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177901) (lf 6936768483318561112078) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552835723) (lf 1080959577006932014) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833297) (lf 9298140893534214635566) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 124805307891744) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 7674674278363839266836) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 139647037456462) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 9298140900131284402234) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832853197) (lf 1022431477910601798) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 792721505682587680) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1144008871808172060) (lf 12013854883) (lf 12013854883)) (node (lf 103366442483872) (lf 131955757547606) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108608413863) (lf 6936714439023520940044) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 990879885126467616) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 112161729380396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 124804502585364) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 8191201123528620867598) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667109314694) (lf 837769595174993974) (lf 95667109314694) (lf 95667109314694)) (node (lf 6863008549520194945170) (lf 9297996781644673400884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587207) (lf 1022418281623388198) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 747682210605482006) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 14630838362) (lf 3825475609) (lf 3825475609)) (node (lf 12685107371) (lf 1144026463994495052) (lf 12685107371) (lf 12685107371)) (node (lf 8523604047) (lf 693632417335984140) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 828759098794639408) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 837769590141796380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404873) (lf 891789697939456012) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 8560118003799113007142) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 98959536390151) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 138550008840236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61028331806791) (lf 1044959918186889238) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507191877809) (lf 675621313871790100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 963872580610506757) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 9372026952319524274228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1022438073504071728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007675) (lf 6936714444521079078934) (lf 1007675) (lf 1007675))) (node (node (lf 18143888187405) (lf 15435874311) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 138552156323916) (lf 68723570745373) (lf 68723570745373)) (node (lf 843875) (lf 7305577262904345001996) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 1044938477978583100) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 119852807864348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1022399588180606988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 666610816082149390) (lf 811051) (lf 811051)) (node (lf 3490135) (lf 8191201142220318539824) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 8117459208518689669180) (lf 548899)) (node (lf 12416524453) (lf 1135033558256893980) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 124804905680910) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 999883789201817614) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 11543814188) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 11677581358) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 124809469182046) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 8560009907512451268628) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1144026464464650316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577405111) (lf 918836583800078394) (lf 16577405111) (lf 16577405111)) (node (lf 9224371956933029675162) (lf 990895278759051324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783983) (lf 8117450180428713984022) (lf 17114783983) (lf 17114783983))) (node (node (lf 157236471185422) (lf 1144052852743716988) (lf 157236471185422) (lf 157236471185422)) (node (lf 17114259631) (lf 1135039055815114830) (lf 17114259631) (lf 17114259631)) (node (lf 8707908163813707907236) (lf 990876589812842508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309873) (lf 8560081971703559094304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8560280156475442823248) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 98967589650476) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688525) (lf 124804905730068) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484301) (lf 8117360104038119899150) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 11678048302) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9371981913024715604014) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1022408385884373028) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056518695862450) (lf 7305757411287486660628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 819738705199775878) (lf 1080981565829988357) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 126456320278586) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1044959921408114758) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 891800697484918816) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1080959575597105180) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9372081014206750490710) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 6936768482219049484300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 6936768495413189017636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 1135001672419491884) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 1022408384944848918) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 936826793724870670) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 981884783385329718) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 12080234548) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 882790199426842646) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 1080989262411497479) (lf 10805780631) (lf 10805780631)) (node (lf 12550758555) (lf 9298122895628379537484) (lf 12550758555) (lf 12550758555)) (node (lf 140202699612375) (lf 6936615359831718608908) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 999895884635029552) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 981884780365135900) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 131956831289446) (lf 15369609413) (lf 15369609413)) (node (lf 1080992019110461640) (lf 990868890010189836) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440973) (lf 8191201136722760400934) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646725) (lf 125353386082332) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 810743595673223214) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 124805711085606) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789224625) (lf 747682210471264276) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 1080966174076698682) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 102266795671606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 189121973370952) (lf 1022420481854636088) (lf 189121973370952) (lf 189121973370952)) (node (lf 2056379) (lf 8117315072439892623382) (lf 2056379) (lf 2056379))) (node (node (lf 51129505521677) (lf 16107217008) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091067) (lf 1026938369496236110) (lf 16980091067) (lf 16980091067)) (node (lf 1892579) (lf 8559955859918876213260) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 990906277566316624) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 138546787237916) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022407284762116108) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 5903633721598635327502) (lf 1941731) (lf 1941731)) (node (lf 3277145) (lf 8117459201921619902512) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 8560226102284798001212) (lf 1335429)) (node (lf 15637881001) (lf 16912449564) (lf 15637881001) (lf 15637881001)) (node (lf 5302214723) (lf 1022408384407977998) (lf 5302214723) (lf 5302214723)) (node (lf 7315693645) (lf 6936696425724523053070) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 1144008872412823596) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 8412679163596036030510) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586579) (lf 1022408385615937568) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 6789149498030877360148) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 125351037091845) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388647) (lf 1080966172667134010) (lf 12282388647) (lf 12282388647)) (node (lf 1810525) (lf 1044938474623098940) (lf 1810525) (lf 1810525)) (node (lf 8523849841) (lf 8191246163922941165590) (lf 8523849841) (lf 8523849841))) (node (node (lf 1297054836503805968) (lf 918828887084204060) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1548449) (lf 1144052852273938510) (lf 1548449) (lf 1548449)) (node (lf 57731273252903) (lf 6789122472035066576908) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 8560118000500578123808) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 9297978762848117375020) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 1022408384810631188) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 7674674275065304383502) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 837768490630152197) (lf 3154255887) (lf 3154255887)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 16443285653) (lf 1022420480512458788) (lf 16443285653) (lf 16443285653)) (node (lf 7852564533) (lf 8191201126827155750932) (lf 7852564533) (lf 7852564533))) (node (node (lf 963870385950048390) (lf 14362386518) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416622745) (lf 138550948364346) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1044959922079203408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 999887088542007328) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063587) (lf 837768490630152220) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 131956025983066) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 6936804511016068513804) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309885) (lf 8117396144929766834212) (lf 3309885) (lf 3309885)))) (node (node (node (lf 598033) (lf 3473791) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 1022424877619511318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 999877188910776334) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 1080963975187660854) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447603) (lf 119858847760436) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976631447) (lf 1044959919260631078) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 990876590483931158) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416458905) (lf 15301640199) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 8855464088253328293964) (lf 33539064504349) (lf 33539064504349)) (node (lf 14966988961) (lf 8190993956846249820172) (lf 14966988961) (lf 14966988961)) (node (lf 3522845) (lf 101165405241400) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 1080966172666970140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 9372081023002843512934) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992019110232232) (lf 693635716005134350) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457359) (lf 8117396151526836600880) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 229381) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013457934) (lf 100067235512366) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 100949364644899552838074382) (lf 138001058578488) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919390896) (lf 936833394821169172) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 1144016568860000314) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 12214452278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 189121973256216) (lf 124806918504504) (lf 189121973256216) (lf 189121973256216)) (node (lf 8389501021) (lf 8117360108436166410262) (lf 8389501021) (lf 8389501021))) (node (node (lf 51131384569877) (lf 1135039055815114759) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685058221) (lf 1135024762163740750) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 6936651388628737638412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 122056126218328) (lf 3375405) (lf 3375405))) (node (node (lf 7046766631) (lf 14362001436) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 846753702403866636) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 8117243010447808053262) (lf 1958115) (lf 1958115)) (node (lf 3391835) (lf 8191345257408394657840) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 8560280145480326545468) (lf 1335431)) (node (lf 3959808043) (lf 7527055302971760164908) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 882783598934523918) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 7674584203072756809742) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 95666571952174) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 8412697177994545545262) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 1022420480244023328) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 7674638249566820237332) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 638981) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577388695) (lf 117660227125306) (lf 16577388695) (lf 16577388695)) (node (lf 68725718491165) (lf 124807723810884) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195139) (lf 8191345243114743496726) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 1035922479140667420) (lf 2617548835) (lf 2617548835)) (node (lf 12685090993) (lf 9371927891819419615318) (lf 12685090993) (lf 12685090993)) (node (lf 131407277777095) (lf 720652912099065868) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178809) (lf 8560136014899087638560) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 90671650296583557193433100) (lf 102266124582956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 1022420479438716948) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 7305757407988951777294) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723237347941498886) (lf 12080685108) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550856883) (lf 837768491972378676) (lf 12550856883) (lf 12550856883)) (node (lf 134154513055892) (lf 1022438072698765348) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007269) (lf 8560226080294565445652) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 1144031962157006934) (lf 5972893719) (lf 5972893719)) (node (lf 1414197357230645298) (lf 981896874993238092) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 8523604059) (lf 1022439175968505948) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 990882088310505508) (lf 3162383) (lf 3162383))) (node (node (lf 125905692598437) (lf 1080962874132037660) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 139652607492186) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 7674692288364302270476) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 3309953) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 9371972904725949218860) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1022438071759241238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 693636815919431700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 1135007170581987382) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 126455917625396) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068439) (lf 1130506872374657072) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050110474928310) (lf 6936696430122569564182) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 102264984453258) (lf 1080990363332509798) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860061) (lf 126457528238156) (lf 68723570860061) (lf 68723570860061)) (node (lf 14899970208) (lf 6051198665889813790732) (lf 14899970208) (lf 14899970208)) (node (lf 3522847) (lf 936852086921494588) (lf 3522847) (lf 3522847))) (node (node (lf 127005875314855) (lf 13690830876) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 139654889193596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 6936642382528994508814) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 7305757426680649449520) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138699) (lf 139646903238684) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 102266258800686) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 124807858569286) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 1044919785878257684) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 981896878013235276) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 9298140897932261146678) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696389844770185290) (lf 882808887701962812) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1139548161054703836) (lf 828744800714293270) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164998020038557708) (lf 16912449541) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1135011022429913260) (lf 1135026961187029070) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 8191029985643268849676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 6789140497428692369440) (lf 3408175) (lf 3408175))) (node (node (lf 3825606697) (lf 14630469660) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1022431474018287628) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 792718206342397966) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 8117414170323392626744) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155659) (lf 3424613) (lf 990893079266000952) (lf 155659)) (node (lf 12416524455) (lf 1144039658134208540) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1022398488803180558) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 936833394418515982) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 1026915279751708679) (lf 13624254603) (lf 13624254603)) (node (lf 16040452239) (lf 9371864819434403758126) (lf 16040452239) (lf 16040452239)) (node (lf 14027432081) (lf 16845586520) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 720657310145576980) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 13690830853) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1022431477239513148) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 846759199223808022) (lf 2089087) (lf 2089087))) (node (node (lf 1288081172622131214) (lf 17046741118) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 2089143) (lf 1135033558256894030) (lf 2089143) (lf 2089143)) (node (lf 128108474179749) (lf 846761401736724492) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 7674638256163890004000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3457387) (lf 8191345269503022563398) (lf 1335443)) (node (lf 11745452195) (lf 810742496161595436) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1022438071222370318) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 7305703364793423233038) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552868493) (lf 1080959577141149742) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 9371927869829187059758) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1022438072430329888) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 828743701202665492) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 981902375571374166) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 9371927876426256826426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 124807858028614) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 828750302701617184) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 95662746484764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 9298239994716249522262) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7674584201973245181964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326265) (lf 8191345248612301635616) (lf 3326265) (lf 3326265)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1044959918052671508) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 8117459183229922230286) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 918834388602028086) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 846767996055027750) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 792718206879268886) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1135026961925505114) (lf 5972959257) (lf 5972959257)) (node (lf 12685107355) (lf 8486466156383682871372) (lf 12685107355) (lf 12685107355)) (node (lf 14967070935) (lf 5903597691702104670220) (lf 14967070935) (lf 14967070935)) (node (lf 3293461) (lf 846773497304154160) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 918834384642424860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963909) (lf 138553766936676) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404841) (lf 8117459182130410602508) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227975) (lf 7305757421183091310630) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 102258473926661) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 124805308432416) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 8117243013746342936596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456909) (lf 963872583899070522) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 138550545711156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 1022439173015715888) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072827) (lf 8117306065240637866006) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477269) (lf 15436144742) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658617006051033448476) (lf 139651667968076) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 811075) (lf 666609716570521612) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 990899680496549956) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 126450682937372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 124804905664524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 8117234003248553295886) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 8560136023695180660784) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 8191246184813662093372) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1144040757645852700) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 137999045214222) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 6125039686479826386958) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 11543085063) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 1135002771931119662) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823225868432) (lf 138003608715358) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 679987) (lf 6493992585651732906004) (lf 679987) (lf 679987))) (node (node (lf 10182728842672787832836) (lf 1144026464598868044) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 8043699252721969889338) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1022438074309378108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783967) (lf 8191237156723686408214) (lf 17114783967) (lf 17114783967))) (node (node (lf 1318945) (lf 810742494416699420) (lf 1318945) (lf 1318945)) (node (lf 139650460467374) (lf 1144046255204073550) (lf 139650460467374) (lf 139650460467374)) (node (lf 9003056068993060733092) (lf 999883789067599884) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 828750298272432160) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3482023) (lf 8560289163674697580624) (lf 106501)) (node (lf 12550758539) (lf 9297969755648862617644) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 137999045263380) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 8191147080333092323342) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891447050372) (lf 1135002772669693998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 131953073193006) (lf 3691421747) (lf 3691421747)) (node (lf 16443482309) (lf 1022413883442593828) (lf 16443482309) (lf 16443482309)) (node (lf 2007157) (lf 7674692292762348781588) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 1080981567239487574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639145) (lf 131953878499386) (lf 12416639145) (lf 12416639145)) (node (lf 16980353229) (lf 124808529117264) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 936836693758705696) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 11677319196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 7674638245168773726220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 7674638258362913259556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 1144008871808450604) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1022418280549646358) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 8117504219226196017166) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 1026920779524898870) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 1135006070466002996) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1022431475763118118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 891797398681600022) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1080989263955099748) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 8486484170782192386124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943790294) (lf 7674485122781442850828) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326231) (lf 1044931880908816432) (lf 3326231) (lf 3326231))) (node (node (lf 30239724216359) (lf 12214255644) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9298240003512342544486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 1044912086343942156) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457357) (lf 8560280133385698639910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253521) (lf 126452897726492) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 124806382174256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587536) (lf 792718206745051156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 12482723845) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 9297996782744185028662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 1022424879901212728) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2072701) (lf 8191102048734865047574) (lf 2072701) (lf 2072701))) (node (node (lf 51131384602653) (lf 16107233392) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665325) (lf 1035945568885194830) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 693636815382560780) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 999913476821074000) (lf 3227943) (lf 3227943))) (node (node (lf 2751782949) (lf 139646433083420) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022408384273760268) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 6493929531958414721038) (lf 2056429) (lf 2056429)) (node (lf 3293529) (lf 8117504237917893689392) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 990895278289256508) (lf 1597573)) (node (lf 1400875) (lf 17046683676) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1022413881966198798) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7674566188674247294990) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957921293) (lf 819750798618968110) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795094032) (lf 8855401021365870575662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761491) (lf 1022413883174158368) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 8117315071340380995604) (lf 2007267) (lf 2007267))) (node (node (lf 10268876947) (lf 126452897726542) (lf 10268876947) (lf 10268876947)) (node (lf 12282388631) (lf 12482887738) (lf 12282388631) (lf 12282388631)) (node (lf 68725718605901) (lf 1044959920737026108) (lf 68725718605901) (lf 68725718605901)) (node (lf 25770836080) (lf 8117504223624242528278) (lf 25770836080) (lf 25770836080))) (node (node (lf 1319065) (lf 94563234840604) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 8855419057754612645974) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798918) (lf 6936696424625011425292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 7674692299359418548256) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 9371765739143089799212) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 1022413882368851988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 8117396132835138928654) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301739535) (lf 963869282075574277) (lf 5301739535) (lf 5301739535)) (node (lf 12550840499) (lf 139649654702126) (lf 12550840499) (lf 12550840499)) (node (lf 134155184259268) (lf 1022424878559035428) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549861) (lf 8560136008302017871892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 14362001415) (lf 1677910037) (lf 1677910037)) (node (lf 833265998702641304) (lf 139650460008506) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376087639) (lf 124809334456408) (lf 6376087639) (lf 6376087639)) (node (lf 3195149) (lf 1044923084815794208) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 963869282075574300) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 828739303156154380) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 7674692301558441803812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3506559) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 9298140892434703007788) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1022425977131155478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 8191345238716696985614) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 12214255621) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 9298140896832749518900) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1022418282294476848) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 999883789738688534) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 15301927012) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 125358016593996) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832771233) (lf 8559928838321111941132) (lf 14832771233) (lf 14832771233)) (node (lf 3408159) (lf 990893083426783288) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 12482723868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 138554572243056) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992018976014504) (lf 5903624714399380570126) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490127) (lf 8191183127821809025072) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646745) (lf 1089564) (lf 1646745) (lf 1646745)) (node (lf 11142328842320922066958) (lf 9297978763947629002798) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1712209) (lf 103364428587068) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 84672328171540) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 1144016568994218042) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 1022438074040942648) (lf 1794139) (lf 1794139)) (node (lf 8389369917) (lf 8191147084731138834454) (lf 8389369917) (lf 8389369917))) (node (node (lf 51131384569869) (lf 1135039056553410672) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091061) (lf 1144031961552699470) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 7305586270103599759372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 999920073890840668) (lf 3440941) (lf 3440941))) (node (node (lf 3288670245) (lf 1135024762163740700) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1022420478901846028) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 8191029986742780477454) (lf 2056431) (lf 2056431)) (node (lf 3440987) (lf 8560280138883256778800) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 8560289152679581302844) (lf 1597575)) (node (lf 11745468587) (lf 95669054717996) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1022424877082640398) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 7305658328797149446158) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 963865986829303854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 8486484154289517969454) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 1022424878290599968) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8117360107336654782484) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1089614) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9298122885732774887482) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 1022438074846249028) (lf 1810651) (lf 1810651)) (node (lf 3416479) (lf 8560280124589605617686) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1080958476085461020) (lf 11208532131) (lf 11208532131)) (node (lf 12685090977) (lf 125358687682646) (lf 12685090977) (lf 12685090977)) (node (lf 131407277777063) (lf 8117288045344570212364) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211577) (lf 8117459193125526880288) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 9297996777246626889772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 1022424877485293588) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 7674692289463813898254) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 12080701492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 8043618184630142189620) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269451923604) (lf 1022439172210409508) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 990873288056700948) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 1035947770123173978) (lf 2214797333) (lf 2214797333)) (node (lf 1414197357230645290) (lf 1080976068271784012) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 69825364418639) (lf 1044959922884509788) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 999889287565262884) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 12080021532) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940561512800755716) (lf 9372081016405773746266) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282128667113555558440) (lf 8117414146134136815628) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 6936768496512700645414) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 1105925) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 9371981911925203976236) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 1130524462816133142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 5903633724897170210836) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805715087) (lf 1135007170716205110) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 9371981916323250487348) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1022424879364341808) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 720658409657204758) (lf 1024123) (lf 1024123))) (node (node (lf 119857170497674) (lf 1080990363466727526) (lf 119857170497674) (lf 119857170497674)) (node (lf 33538661785629) (lf 131955086458956) (lf 33538661785629) (lf 33538661785629)) (node (lf 14899871904) (lf 6493920523659648335884) (lf 14899871904) (lf 14899871904)) (node (lf 3211553) (lf 103364428496956) (lf 3211553) (lf 3211553))) (node (node (lf 127005875298467) (lf 1135019264605519900) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 138001326563388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 7231790287708884205582) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 7674692308155511570480) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 11879702671) (lf 9297996778346138517550) (lf 11879702671) (lf 11879702671)) (node (lf 12396716465226540187664) (lf 114359544864848) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958547) (lf 6493974571253223391252) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 1026932871938015239) (lf 10403111059) (lf 10403111059)) (node (lf 11437512781245968695318) (lf 9371927874227233570870) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191374922) (lf 1022424880169648188) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1139548161054703804) (lf 8117396137233185439766) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214780943) (lf 16912523388) (lf 2214780943) (lf 2214780943)) (node (lf 1532087) (lf 1144034160575987790) (lf 1532087) (lf 1532087)) (node (lf 130307766132933) (lf 720660612170121228) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440943) (lf 8117315077937450762272) (lf 3440943) (lf 3440943))) (node (node (lf 7046832169) (lf 1135026961187029020) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 124803965714444) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 828747003361427470) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 8191201146618365050936) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p32325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416c4df5137843643f4893c38715754496837883ea1fb0acc879c6e50675438e8848606909b048c181472587b2165a2cdc59b10991c7e31086fe8b371c7c4df87f521c61b842cd8ad506da2b9c28d91248b37166c56680bb0a8e2b4c87e88570e4a1d6c893837f21e62aea87ec6450dc2166c8939136a1c71914370859b224e43f456a90e30eb61c9442b91378e161b1c2a38ad2a1c744dc5699127159a43d487151378a8e166a87ed0fd0dc244dc892d127229613f287ed14d224a2b9c28b8ac90c4643f2892d14d0c5a44928a6c5150dda44743818ae6a26f1fd438fc71f10a244da8a5c41715994526205807aa22f074c13b503b883a12642928510a0731bb481c834f20760b041619116a28f1cc402e50398dda1814116822f207145163b087a1906e1e82892cac90e4314644df459b87020e0c2cd87209aab1fbc3d2c7ff0f491c86892912706fe44dc55d88570e4a1d6c39091449027124c2674721823e048c89d8ad28b372ba45378645224a355456a86e3224e1b0c385885310ae1c8439288130eb6451c56986db0dae2aec56e856503a6166c1e89145023e138a8a3d12715d229bc3228d5515aa1b8c361870b10ae1c943ad912506fe2aec09191458aba063c0c451438b4a174a394c7290ee944966aa8ad5224e44dc428871f0fea145437184fd082644928a0c64d0ce944fe41385e8a257192c3894d558dda35541a3912b15ce148c8a085f10e0544ae28f88bf1aaa056c1a3837f070244ac53789bf224e1bb489f8e5701762b328a0c5230e021a642854d558dda355421191429aab449c37688bf117a444c8a0834f228a10745668ac906d60e044df8a2d015e29bc0628099017635528a2c6ed2287147c2875137870644dc57451418dda18141169036a2271bb435582c10586444c289513f8a3a2b2420e906a90831c7c42042298452181a89ec3cd08ad44b689687e0a277125c27251398d361aac25d47f3909e1fca89bd12707020dfc5378abb226b191483d50678dda056c21190670dda08bc0ad834ea1ab017486a832aa26703fc09a51318d7212ea897c49b093a00b2893d12709d30e0c57444e389d21a7c271512d9072214a895c0bf00de01c407080df066e0e92894c5650b35449e2a28acca24b14a456451238da61c4a890c56d0ae20792410c729104217a2411c5e904e6208c421877ca23f1bec2f4883f109e208288ec51b137d446e39287faa233210c3fa51178846444a88ac09102b2444e210802ca223107c20d802ca0d341a43fa510f8052057a886c5b50b31442e8818852a21315bc2b8802ca20f211c3e7c82f0f9d4176296905ca20b184423c8411013210e2873d0e70875438e1bf8abaa16318c4858484d870229ba3d5c56b0c5642c23c1d0e310991c8e1b590b288d715943d587af0e3e1c8c3be8811104e09dc2cd846b0bd11c9e39387828eff1dfc881c8391025440610e8272a1ff08641468272a1fb1c545705043a08617a287dc5e90ff243e64178826a1ef0a8c13150f5817643ce091818ca1e308741598342a1df1c5457450ed8d72149c37e50eb8a561ae437e50e989f210e4873c7f3109e1f2a7fcc65f0cb23fe2872c7f321c7213c41f4781905e1e02870c6e1043a09dc38590df8f0220bc42a50dd83c619440f350db809a078c328908ea1b300dc07d811ca1af0ca402e90d58f461cc64168730a1a70eac1f242f78076080c0cf81c685db0bb434d82f6a1a30134102827b03c502a601b82550151433e3a1883d0ebd03f624f850c81f703f407d86aca19b04b436d812ea19700e415a82bf023940d636c9034a193101424750c78d421aac27050c58aaa19d2861c03902a601ea860c56d0b4e181a85fc19f038942f617882ed0d7e083c2e950bb8d820bc285cc04f07620f8a85bc04d043e08840f250b58ad615bc1e750b3840a080c13150b18dda088c30350a3843e428a857c0f9023942b60fe8322a15705740af834d2153142430350a781f2054c08e50a5843e18c420e8606a147194414450a1809e101c03d509f806e426284ec1070932057a84dc56d0dd21b44356509981f20b9408e5097a12202ac84ac63104c5424e1a3815ca12300dc0544765907a1d92847c203009a067c0f3508d84f6013410281e88f8720ec3e1508b890601ea844c343031a421e3d588430ead421636f908309fa0cf43f986810e5220fc37d50838dbe1ea43d887290e4a20fc3fd84fb09fa19fc2ed86faa10302ec0c5507f86821a3c27f507d8dce189c35b86fea0f71b84364870a9063103403d45d98bb21bec41f87290f5220c419d85e50d2117662ec85dd0d220cec83cc83510721eb283bc51f0ab941d6370905b20a21c2a839c7770f9a41342f3843aa0e31f442f48725105141be42787a8a0db1bac835c4990a1541a638f8850a0cf1aac2895037a06e144a826c61d209941262b186b50c2e4122832c2b705e916262b58588a0c71b6c356506183520a2c11f505f8dd61074288505d8c5a1c0a82dc6e106b2086c19f50598246062282bc1bb00f541560e090538ad60f342c8505190a2413e42187aaa09b0264121504b85620cea824c1ad0af9411e20585d4a08b17a442890439086208a820c6e3067d40fe427884ca07b1c9442b503b8a221aac1a750398a2240de25284a7005940d62b6865103c216c22e7c3b107d517362e680790b9d) (ReplayFast.packedGroup 6 0xcf6372833c8df71b7c37d44fd8dc613f2280c6e30a0113e637184f889f71b8c27d44ff8dc613fa2bcc5630af115ee2b1857a8afb158c2be43b1809e0ec28d7c049235d45fe2b6917ea327188c8c9471f8dce1c7a895c6e92255448e3749122a19b012c86650db8406436a86ec04d21b902a607380a8a1a7013c8695133809644ca82ec6e720b903f637580fca17f080c85f50a78072429a857c039215d427e0a9909e83c701340f141e5809a07920f3c04d03cd07ae02681ea87cf013c1f343eb809e0faa1f2c04f07c90f8e02783e287d3013c1f445cf809e173a389c6e90e2507a602681e8838b00ec0e2450f8dd6143a286c6eb0a19144e37585128a171bac28545118dd61442835c6eb20d51c063738700815f00dc05740ab806e02aa0d3c571034d0ed62b783b4823b00e408e40c5809203122d8c56d0b6104be025812e8263012c0984135809604d2099c04b0265030e02480c2817f012405f40c180920302056c037015902c601b80b0825b012c096458b8ad6162a2c7c56b0b1d16be2b685ae8b5b15b42d645ab8ada16aa0e1c03b0385072e01d81ca838f00ec0e341c9807607221e7c03d079d0d3e376834e8b1b15ac2c645918ad61642382c6e70e091c0e37387028dff1b9c37f46fd8dce1bf28d8c049236146ae36f91aaa0771bac81d519f8076467a8c4c625231144860269120a16b00f485a51bd86b6420c820471b8e36003a7b8c0db1e9f0fc48a64f499ee23d3c32c8f489ee3196c32f8f70a37702fc045808d0c0d46e6281816087670f9c2b783b30d5946de2ff822f045a1ab4250c4a1094600b28dac5ff0bfa024c88451b39f7e3f4417d8ef0a07b00a401084248faf18f42cc470b8dc2190c238870b207a1f5a8d8c0e3235d0ec61d883e4a35f023406051ad8092013414450df8c8a151405d907b21be09da11fc617035a08fa8d5c6e30dc22efa8d4c04f09c5469e2b885ff038e09928d2c4970979468e0b28d8ca3431264356519f80c600740e3519d8032006c0af519b8aca190436681d30b314666151826aa32f14543d4c039007a12e2394c7290f51465634d86ab0979462e3bf82729f630a8c11182649f53462c7394ee59f623b9417d8fa88ef320bc3bc5193806e00f42428460a09708748255191851609ca8c7c6490ce14636249853509f51f5641787d4a3173ca4404c1651b0d0cee372821d06751e4e404882f0f25462601b803b053a087c1325187900e20e43bb51858bf619d283cc7810f5d1a4683c8690a30706b465a516583de3352050c05d22ca02828c0c037007619c42fd8264a2ff19242d6517d872e19c28bdc6e10e1545e6326829f0ce145de41788088e5f20dc397805ca29b11fc8a6805ca2eb053c03d427b84f607928b9c7e70e9720ec3a54833908620cc348517188ce132c488516f8fd21d0e41e8742a2db45740ca516b946245a61ab8a40a2cf0fe427a51658e6e1cb28b1c761032945863d08788a2bf214c3ccc8390f3120d641c88350d211fae41b87ea8e7b20ec39e515d8fd620dc3b0515b8ff61eba3ecc7d90e6f20f439b50ffa2b614d487f515b973614fc5be5159891a01ea8abc0ed00f5455633683a4a2a7413c3cb473189ea017439887eca29b4534397515187fa051c27a8481229f1fac8a6c8370fb5452e1ce8670a26f073418f41638dd61bb40b0c1630042058287fc53916e943e615482a700f543be10d835b067d130619f90eb0a0112e625c8699098143b637182b3068613ec875c7b30f721ff2426c6cf1099209e37590ec8fc31b9c875472189a6166e41c87e086830d0456184e98b3613a21a0c34115ce18bc516821b0c4e2b642b1862d1592188457086e50c1217bc2f5872121f22ba438986d10daa2b7455d8635056643bc56a84130bd2209c41787af068543e61a08ae70c5a2b2487c841321de2b5287cc34115ce188457086370c5e28b410d862715b2158c3168ac90dca18242f48827105e1ebc3fc90ef15aa43e41ac89bea1f326fc83fc6e50a3241fa877c34115ce1c842f885ef20d7148c835472186822b9c3178a2d0436189c56c85630c5a2b243108ae10dca1824298872115aa43bc57486370a8e2b4c56686c70822411438550efa1f21c861a08ae70c5a2b2439090eea1fb1ee43d950ef86822b9c3168ac9082614c43178a2d0436189c56c85630c422b84372860921de2ba431b90fca1df0d04573862d1592104c298862f145a086c3138ad90ac6188457086e50c1243bc87ec5e9104e20bc3fc84fca1df18ec87f43418dca0d0451686250c622b8456490ef0a621c5457490fd0a922b5456684130c7211e427e87f9105e1f5423880bb21ff0e2453750fd8a2e43e62a48ad4a1df0d04516862515c243bc1a08a2d0c562b642b1862515c217bc2f5871322461b0c36886d515a62b7455d863505660e24537812303a60c0c88688158f361fee417881486831b941ad9137109e20fc87c8ae922962b8410d860921fa14c42a4854b15aa2b345698493082e18e428087f90ff620bc40088270f6217a43468340a1fb086c2f785eb0e260e1c1c486d1157629bc56e90fd03a619043d7878121fd452e30485f10bde188c30f8ac915b21ac437d85150a2e2b5424c85490a1543e610d835b0dca182438a8ae10c46187c5648ad90ac62b343218411067e17a487c87aea26f0d6c3d4913715d2)) (q (ReplayFast.packedGroup 6 0x49f65818a9707062f6c5db85150a522d8420984fd2236215c83d864507022ac293cc1d3109949ae05d841104ee494e39385e8a4a31e24927c7a106552a5e5da8b03152e14545089269165d46de8db834e952f2c0c54b85150a522d7c209927909f92a5e54b8bd895831acc30d926a952f2c0c54b838307122b0428a925124a6420c19e8b2e952f13e454b4b49810200b254bc6df0a2a2c0c1c1838924fa14a4927816116921ff487e8a9702463b5c099813500de065c0a580211e6a39ec055927f82ca363a93ec6e922461b4c2fa85290d82125c35684e109ca0aec096806f032e43242af527b843a498293cd11b10ae41ec3228381155d13e627c8bb4a4331acc90c50f590a22e9e88c84fc967f0d7458ad083237d13e65c58515082e13f458184f916292c862948b3f09f92c6e1e88474962b446c42b8a7b17b12a8624b84e694f7190c83d44f98a2a2c0c2a58a7b176e2e9c5c681230d9e124c20b84f90fee1e642cd84d307a20f645e786d10c9e16c41c181cd16620acc1814a7b960629ec5cb8b7902460e0c59082b313f60d7419e87b10eb6063405d8389154129ee53d8b0295830acc5604a97963643c454b4a7b8a2a0e0c2948b490ffa1d7487e8389249e498c58a8b1b21ea29ea93bc61921c949d609183d909a549ce0a5812ca4e30adc1a7526f8ffa446c87e88570686178483d526d8382162a40ac6cd03a6466c40a82fca4d70d8437d50998c8e42625a4c4fd09f6104c2498b48967f105c2098b3ea4d30acc933c35d24ad415635e9054a4cb0a2c930526385660d7419e52618176191c13a525f85662132560c2af158149763028266a4b7105c05d864708e14966159833ca4af420c19e525583161d743fe4ae3a4a62b8c1aa8b30a4a70d8c1ae8ac0a4a31b8c4de8a13135a27541ab908321e1493e4f989ad13aa43b6249821d21d9298e10381e8945728ac1b1835f14c528ae57183651455438e0ad8159069a438a926c073079d492e25d84b924931af41e75247892e12ea1e1c3c3096d45868b08298a48b0adc1785243868e058212dc25b0c0d49060a6812ca47f07043158590a47b086c19f523b856e1ab291cc08b018948de117912ea46b02148485233836e098a8e0c41d238148c628c84fca45f2124916c75302f541ae83585f1104d44b6368864f0e25133e89684ce8f731ee43ed522b893212da914c1a10385489e1d583e2a44b125c25b5223879e12da910c1a5243f08240f1521d81fe433290dd213105548661b186faa42f0eec3db805ca42b189c35b86fca427446c42b917aa423022405f520f81ee04b2906c411223d482e07f9209829e04b2903d13f00520f92902c2150ba1480e10a85d4a403105c24987f5102147fe29584baa3fb166c3fb51fb8f1a1cb28fcc153023947de87284fca3eb1ecc8df51f385620cf28f8cf2d09963cc28f7c089018947b607d811ca3d71cb43c68296a3d314a42b050e5a1ca1bea8f3c4990a4a47961e684b6a3c704943a5871ca3c31af42c451df8a520f3424b86bd096d44f6314913ca3bb022406051db81fe05728ecc52520d9475e3299122a3ab0ac41a151d38c521af41e68588a39f08748e751d18c4e1f828e7c35d0df6449419f51cd8d721c028e5c0e30185472631686fea38f446427d51c5a09e20da297c62d0a5e1bf28e1c4930a2e104c27c51c18a42142a8dec51f0a15447e36f821d06ba447a8ddc1fd21ad469e10985d0a347105c27c519987ca00a4096518d81fe04b28a8c72d0f1a0a6289fc4e309c2128c09650ef8a8e127c28550e98c261bea870c21d0685436610985d4a13b038406150998432201a84bc3ab07cd11ae323846a9ee3011c7b84f4f808e3d3a050c02f0141130637284c0a1271b8c87450898dca42222ecc6df0bb141fe10d91bca09701248dd50378ad6469a7d8c41320fd21760a890d8909f1bac81b4843806e425a41ec0d922a11c9636587249077191487047d78aca1f5a41cc169234520260b38808906f1b94825482f8c4a4662416c6251f6109ee026827a90571b848c648298dca43ba391c2230e45207e0a990989037020c849480f8106427219fc6e5067d15de2b18576821b00c408645978aca165a0d8c033036106be01981ae877700d41dd43bd806a0ef204fc02f013d026e017809a813b00bc04e412580860492088c031022102f602080bc83af01140eb41d9808a07620eac04503a9044e0188112877f00d41df41db808a076a087c031021d0f7602383dc87b7011c1ed43df808e0f7a2ccc5650b31201642188049003213c40747bf905a1efa3b3c82d0ecd1f76416881a8f1720b43c547c9905a1f723e3c82d0f911dbe41b876e8f7320dc3e347958f721e523bdc7b90ef51d763dc875c8eab1ee43aa47e590021f923e8c8010fa11d6e400875a8ea720043a94807905e44fa3c8c8390f211f0641c88068f6f1edc3e0481d8f6e207a3f8c7b70fe11f7e3db87de8fff1ffc40e47b58ffe1ed23c6c7ff0f191dc63ff87708ed31ffc3b448258ffe2172007c83d001d1ef641e87bc8e3720ec38d476b90761daa2f4c82b0bd11cd641485e88e6720942f4405d8e6a0172396c73300b91cae396805c8e3b1cac02e400f8e3a003a3d9c7b30f7221648bd510d8c6a159488651bf8a7a0cf434786e1067e179c34485e122f621443fac8430fea14021a1c6e50685) (ReplayFast.packedGroup 6 0x1d1408753d781ba4eea9e9c5ff0d5215ac2b8869704ce098c9b893d2a58715ac2b892c2a7ab036c0668c22a7a70bc40e352eb8ad615b45d292eb173d4f469e88c3d059230ca9e8c2cb059a32d29e7ccc9059630d29e6c44d015532b60fd81f519594f2e01a8033196d4f261ff83fb1a354f1e63c816718594f1606880d917f94b5e3a192d6a78700c401a8c3ea7734ee45fb816518794ee60b393b8a783006402f80aaa77f0b949d453bd808a010460a53bb810202fa9dcc16b17c50a4e32e8292a76f4edc67481f119a94ede0ff81f519854ed632a9204a767201c3d790f2a76304e409f8c5b275631129d7c5570df905e619e81790ea61ec28b9d17309dd4eb6857806126e14eae0a580f702394ea62b5857126f11e3e837878ea74f33cc677843117e54e9601080aaa74731cc63582cd18594e862ba8c9ea73f035c8a8539d808e010c62b539b8d3a1a9c2b6856f07ca139a9ccd0f3272f179c27f53958ad615c410781c6854b0a9433a50b5a6be42d29c9c06700e203a40779036852709bc1495391888e4e3e20483cea71b0a8410a8670a6e300e49b8538b9982311c1668cfaa71315ac2b69387940628442da8a0aa70b112c25b538390a2413c19e53819a7e32ac0b493731922311c03090aea6ff47ec148537d9a6a197c674537b83ca0c7a9bcc20d038d4dde6958d39099631829bac29d0ce13dc62338f70a6e7324469f816902da311c602937181f24dbe0419108a6db01dc03a85d0a6d71ff487e833ca4db1afc9365143880e450a9b4c3291aaa13ca9b3c7c70fd94d963158588a28708248a144df8f7e1fb226bc4d709be1ab29b1c20703cd4d860cf81c2a6bf1ae4297535d81ce42429adc15102394d662d8921f0b554d5e2c8820f0b114d5606f9210a6a719ac3328606a6a31074290850ea2271aac889534f8c0a08b4117884ea69b124c280534b82463c729a4c12d09c54d1e2b686d725014d1625e845109754a0624b9280a4ef470c28b92768cf343e433bc6790bd619da392c5650e494d0e0a6812ea6831964237533f829e04ca889c5130846444a99ec49f09c1458e3979162a67718ac1335339876e15da829c6bd20a54cde1ba82ee81fb151c07e53358a8e4702999c0d30522026c998c7370f0d4cbe31087e0a65b170c324866ea657192c891532990421dd2993c54b22594c962a48712a647083c0e5532186ee1c0298fc40b079d4c7615a86aca637086c8795319833e078a91bc6ab261648dc1a750558c62415298bc6a105dd4c562a384e0a4eb166c93a53138b0e12f2988c1c10c56098a987c26b04ce06dc112802ca4db18ac93650cd8206040435650cb82960474360812d219a432c356530d82ba0e0405f446181ea044222cc4610be2116222ac455088a181a985c2c1045a0d3a984c10d06464c1e3d28746a60b1dac0ea826d017d4c0e01780d50e394c062bf8449079d4bfe2ce83e4a5fb0344017804301ea1cac3a192f8a5f7199c3308606a5f30594087516d80b6015c029916d09dd4b86205862325c14bde30f85d2a5eb1afc2c852f387520eea978c04700863c52149c72d0f1a0a4a977c40707d1476620e91d8a5db1a4c34f84baa50718c494152eb8b6a2e8a974c3f50e5d078636c865103c216b2973c5f10c0a098a972c62f0e0b1aec382444f8882113c30352e3828603d42658124a5c315fc1e752df820a1ab296ec0f5021d4b6e0d081c685d7083c01380fb05d616162c281c6a5b3161c2eb52d7821a001c04d52d58b42174a189c313060e1ab2969c4db07c54b3616692cca5a3020c05552cf87ca170c24752cd80b2016c0d881130ed21d1a05ec07f01794b2e04080dd01814b26354869d063d4b1e04292c581d202aa961c20b038d452601e9148a5831b0489784bca57f03340658f86a57b03640678e10a57707c40ed52b987fa34d295bcd2719a2165469d52b5861604ca959c72d0ffe1702958c6a10d56139284bc403212d4abe0ce81aea55b09440e252ab988e0b3c66052a9843a4204843833ea1bf074c86f52a787a2134a831c6ed057a418a952c36d171a088c34d834e8473147c11c52a381ca02c2950c14d02654a7e06f80c2a53b020c0af4a978112057a11cc52b04722a5a94dc64522f54a6635d8371056e1bfc2f9834e952f2edc1bf8a96a52f104c21d5295a28e4a4e3f684f28fb3035424087d9013d4a4607f812ea51f0864930528d82460bfa945c21d20814a2631786fea5031b0435642398a5608e25c6c62f16630de437f4ab1835a1ad42bc423984722ac2590c5e706852ac628a8b2092eb0cb44b8c2b52175177e344917a89f30d5c41b423989ee177c27c928925022cc44ba8971171a08e41c28ab0a5031ff487e9281165e46fc5ec5281870a4a041ad836513a94a06940835d165d4a063fe875d0ff21f543c089d510e221cc4f4928113594a2627b837f0bbd13e694482f909ee14ac27c42398ffa43f4870868d043a41043ae87f90faa1e0437184172502498411c9098a5130e1c58152878bba1bea942c21f04cd4a0e10f8606a503087420b86470176496c840847524c2063413b80d907e207c414c813923f549f620b864708e9177e28a8b03152e2edc93e8b3105664a045ed926f09fa179c2ef834320a241ea937c2b324dd4a0654b927d16062edc59886e30a2a0e2455890f10f62446c27e84171719))) (q (q (ReplayFast.packedGroup 6 0xf92088c04303b63bc204bce9b004250b477880971f0a05940b48f471b5a3f8c7f080b502220ff41fc8fdf1fb6111c9624111826e010c018805b228e1d8c24e40b5818e0364968844d1fbd025e74d82eb285a3bc405a8fad012e50547f080ed1fbe031c09b80430062016c07983fd228e1d1408882cd04d70e647e840979d3602d4175942d1de2168c6d681731fc604dc0218fad0062016c079802702aa3f847e882cd02221d143a387670f4a025c0d792af001a3efc1358fdd28920be4193426b87e6457204bc05b012e451c1fe85571fbd098613085f304d5168e09b8fad00b603cc010801b004e4b94072909102aa210c1188fe11fa2087c16681110e821d143a58767255e3efc0f190b705f216949718fdc85d750bc7f0840b1fb6101c7ee83a9081a3f7c1f680730042132c17587c32856119ca1a40b5816a50ba250c1431fc1076e0138029008e01140ed8fdd1f7e04ac20385a507cd0c46a128dac83b7011c0228fdd28923efa05accdb19ba168c7ee92d51fb602d41fc8fe0816b337466d85a31fba4b547ed84071d363f8405a857303b615cc203813700520c441df87bd0fd20f8c26184f28623101c0108029084e02ac6d68431259e3f7a0edc137008600c402d80f30036031c02e93d90f6e0efc0ed83111f09076e03792e501da36b42188fde816b168c7ee84071d3604dc021811f0062016c01381c7058e0aec23087410e8a1dac8a380c7260642f417885930b4a1a647df91b30212076c05a84a0a607009c0e384070052336c66e85d30b420b5c25183e2a583008400d8013004e4b0296ac4070042006c00980270b0e44bc0e382bb0d824b5435645a39d3604dc021803100b603cc010801b0026009c01485a31fc20f6c7ed840b0b0e501c89781c7058e1b0408884bb268a1d142238dad228e1eee06a8fde87b7132c09b80430062016c01080270752457423082c7038e15cc1de87bb0f7a1f0c1ed872aa2bb132c021805b00421d043a287c3228e0f6e1ed80c7016e50d22d1c3f31fc1167e36c85d285d704dc021805b004210342058fdf1fb64c0c9ff8dac80b7016c7e882011fce07e47d681f31f7e07b40138cdb19ba167c17585a30636079a2cfc05b0b3e16a615d90ba8b3f006c0098027004244bc02d8fd104023f9c0fc8fad03da514215fc59f03ca19342ea405ba2ba3f9c0fd8fad004e07b402d81c3038e18ac15f81f51f7e078c10f826723a6008419b806f0155016e0f682bf004e45747f381f51f7e079c0fd8fad0036004c010912f00ae03cc66d8cdd058e046416b8e9b0b5204447ee87490fe23f84a168ef100b6015ca2a515d8036004c0138021225e0afc0f68cdb19ba512c74d915d1fba101ca248fbf03de3eb4a2886c105ae168498985d2a8a3071c2c29312a8970464a25515da85a3bc4a2882c71fc2132c0f682bf285a3bc402d805700a64572082c6ad020a3d1a8aecfe1066e05548ae8f84a8ab132c27754538b0e174aa28d42d1de23f84265805b00ae1f1c230544f82ca51360ca92d70ebd512e0a9833689bf137c27754498b4a079a8aed15d0939511e20283e2a84f078c7df44a1a3ba389224ec19506230594a138dac857f337466d849d1f5a07bc7df8311057e00840138013003600a40fd8fe7288e1694a2184a10d5a1af48a154479fba0be4a168ef100b6015c0798fe1099645cc09254458fe213ba24ec2f9285a3bc402b80f30052127436c83110db63efc0fa8fe71fc2510c7ee84cb024a1d343a187bd288a0b1c17281111d35511602d81ed004e071c2b985871fb60ea41de5443880e0f9a24ec2bf03da009c66d8cdd093a0b5c35694418d7a071aa1fc1c326ca071aa1ec451015550ee07280aaa873130c099543781ca4242a1ac0c11c4950ce2138431015636b2a18c17f285f3bc4a16c0ff1e8d50ae1f883daa8531264288431d862e0c74356542782fe50969658e24a847020406e80aaa843112c055541f81ee04ba182c30d060a1ab2a0ed2d101f2020c8ec815ea837083c850541989321432a0bc08310854ba602392e8a82b004c00d807a85cf004400c807a85af0b9c16b86aca5af1cdc96b43ad875a0f3aa09c0470752485aa08c2d7038d503e10a85d2a81b0b8c8534085810a021c303540b806206543af87610e861cbc002810ea81313d46aacd550655501e2c383cea6c3080c9b053d980624f62a02c03102860ff49ec42a58c4a0a92a01c52b2399500606e9090a5cb00dc072807a85030dec972427984f20a0430353ff87da01cc3dd92f3084e02aa2eec05100a60ca46aa9166848b08d404f423d847a177412243b1880e16941d852d988164b628aed15d09dd4ff602293fb8e5a4fe63d28322a2df01141fa85950e5a1dc40ec47c7a2de13ba081c4d5020604ba001c7c7228e000c1ed52278806489a418c0ef10614fde13e81e5004602fa9fac03507f2451a404c8091ab12cc6317869716614fce63c816b17cd4fc6131826901ce02aa9f7c5ff0ad615c49f180ab00e2039c0e38262a7db132c63248058af2201440850b3a16609ea9f5c08922114dbe9e0936ea7c717fc9f153e98096013496453e7a7a232c467682cf18714f960658c22a7c709a49618266a7c31a9c34b83b709794f7e26392eaa79316d45ae5165a792348c1fb8d34995b32b48b28cc0a7bb0b3c95753db828e04fc62253d9a28e) (ReplayFast.packedGroup 6 0x7e49fc410f8286043aa09c3ef282545be0fa916ea7a717b49e94003808e000a984c1412611480629d92008767013c1d950938826424a957c401255d1eee2a187baa7df17b49f752fd82724bf2865c0f72195499e28d9266a3eb14f48fa50378bda40da9ffc2b326354fde32793fea477100491d41138282044a7eec04b1fb93bc61968ef0848b034c12242bf84120afa39fc4210e7d4f760f793dca763051c9d8536f806e4dba9c6c0e127ed4c06312938ca5f304fc97c42398a6208e2937c53d24dd4b8e10792e2a5ab101c96a52c5841e4b1297fc40d2601161620392fe8943083c2c2441f883e1282960c119258150461069410a83f052ca0f52d9841e4b62a03c40b280d50061049448a72717b49c953e38bda4f8a392c63f0e494cb630f932ca5a7101496940bd819202f2956c20b25594afe06792bea57b036c95e52b5829e4ad253dc54514f5479e35e91e68faf1b143eb427b840a09ea878c6e521e1207e01c881ea6330204a00523f84064c6235fc6bf247d436e0cf90daa80b100c86950bf807642fa9ffc6d126b140ae0bf81811c710aee15d902aa7eb0a74942525b8a76496a9ecc53909f9484e90984fca79b1b642d853678176191c2a2917b10aa1e043ea82770bce11d299bc20b038513c6206866d0426175a276c4ed00b213c2989c0e901614c0e35e858e8b830fe432c85c122ce1f743f643e9880a0fa2979d0f90ba94b8e2059452895b12b425a86aca5bf4d9c27752dd808604f439752d58b4a0f92967c0e323b94b162c381c6a55f0804941c1490e5d48ee0a484f4a2e7039c2c1515d81c248428abc6550531044e1668112a1bb03a422692d0a17b17ac2fd82629063084c418408f8122023c30350b78d7a09aa82cc0ef042619b4155505381d25082815c2b90059409601581c4909f213c0ac802c9fc318642098517086d3f760a6915689bf0acc181915321e50eee26f83ba9fb71bb491d45978bce17843ea87fb08de19642cb427984f23efe070904a9f0b104421b4ef1856a4cda72ac56f0ada1a9c34e84e119bb10141f247c78f8e2ddc29d8b9c8f8f150429b8b7e8f7f12e425b86c1215d09d631d82748d071a1434185e88f7741643ae885920f5110622084568f4b05343d2812f094e142a3a3c74703151ede06f91dc8f4b05343a7c103252214423a4c49f0a9a142a3a3c75b10ad1cfe0128029094a057428845a386aa0cf22d0c0e50b07020c84844a1814a1276112809288b33954815846720491106318909108b10f6e09b92dc877f053c185812c84d7187c2c541278d2612f2006d42f001a3f8202dc10725bd003602d84c3001a01e401484cb0b05044603f812680b704447c2805b04d50c460648dac80b73f8409e811f001a016c0798321062204948d98f470406082407c8fad1fce3a6c20082cd28110c463a787f11fc204f427841558c52414a093c0c9013904460068071004250c4a1a4105833a075205ac44f0155025e01a83f7228d003600680f91e8d0036a16800d1fce3f8420080971d36016c07980291de2010c05a93d90222130c2658fdd07c610140828fde82231004087c7c7021d02d67788043001a3f9c7f08401012e3a6c018805b01e6009c0888fdd099602d47c281551fb6049c06380e501be03b4974871d1b5a38947ef873f0f861d2c23380bd07be0494136859505f2509a0aacfe1099600347f38401012e3a6c1d483db1f5a15d426f83bc824f3a6c01081271fbe50846d681730aae3f8a093c00d1fce3f8404b8e9b0802016c09340b59fce3f8420080b482233bc4010811100e610142018fdf1fb650cc0828fe11d36010c0068fe70802025c018805b004e451c39587450f7a11841df82c70ae615d40e38fac824f010c0189295020b035408241119de2010c0068fe71fc2100404b8e9b024e130c05a8f8502aa3f948b98110816b00c402d816502d23d1c6d68fe3016a4a520aac12709863bc40aa85531fc50556021800d1fce3f8420080971d3600c402d80f30042006c0138cdb19ba05cc6d692cb25ca03947129091015613cc3f387ed0e96451c09280cf05f205547ef90dd03c61104941412780520f8a088cfe1012e03cc00d8013099206040c281251f0a3d1c71280df24220a140aa807a821303a49e64105819e0c4204bc4a11d35003674d84a11fc2041408880971d36016c0798013021e1d043a2876b0f7e049c24e842702123f6c1fc93f525e60efc1dd8fdd0ae6003420390a12286174c7df859303ae076413681551f0a032c9dd8e2482ab05340aa91b2893b3a6c04b8111020a049c9d24447881a18ac33385d6824f016c07980c701d250147ef410981e6043c3a487f10222016c00d844b1fbe50141fe80c701b213bc8a48f850986053477884cb244e3f72082ce9b012e04446d681051fc2050c09380f300b600a424e8109088e4f641f9858387c63f72093c05b01e60fb420687bb27b10426261809701e63a6c0828fe10286043c3a0874b0d361a64349849d282a049c7788109024a139c17c802723ba512471291b3286205547c2449d81e6050c08787450222016c01480c7280a4fd47ef8fdb0b06175c24483ce820b3a6c2508dad020a031c223c0c91c4a00840604105812e03cc74d811100b6008400d8013004e00a466d8cdd27b20fb47f083f31fba44bc0ed810485d7038c06041db8b42)) (q (ReplayFast.packedGroup 6 0xa8c1ba86bf03824c4485e882f044a414ca2f555d8b861632aadc72920991c161bb8704aab301bc24750c78dd21b4c86386ac86770acc19d55258c4a50c410f9189053a46b433886752a4a4b9aaabc54b26554dd61d583ce9643413c88c8b20a66318943269374a14b4cc414846518dd615b432890a4a9971924a6555558d7a12eaaa6c6c1096e12ec1e3954caaa7059c7334b2196421402a5ac619296955463728645043a201aa68d53b0a725342aa7c2150ced553608d807a86870acc10d8342aa970cd48ac55458c4a5512aa4d04f21e155161518261217a5512aa3c21f04c5551613192c728bd094e2428252aa87139436b9404aa83125c27184e50d261b5ca9fd405097954f6118837ca8fb1464a3e553b8c8614e48bd55398c8614fc8bd5537a8be19c42e39158aa531914a945535843e0a22a99c5f10bf219c2916d22d0f6154c61aa8a70aa5f508c144552d8dae19442d6552b80e201bc19b42538c464502123c24704a6181aa94c643151d549e10f94970c4a19348a0917904c646b4a92c20f22b1434686883a4aa47121433b45af8c9216baa90c7fb2335547e2e286d70c920f842d5528f851a4a3a99dc2232675547636b84e48263052c098551b817649f2a8cc21d2249445e3c09116aa2f41bc41b550daa1a1bf2a50c2b3068547f615986e3230e52848fe55158c4a19c2892d0f3224a1beaa7bc64929ed4e5e2b29396aa270844861551180de0aaaa87c03d006e117aa86c6990a154ffe1ac93fea603083485e930085fb074c3d6879905f9542e013815caa13433409a5467a8ce1f8aa83d0f122b6466a86fc21921bd541696592cf08b953de30f94f6a72f074c93551fda72e0d0a409c1230a6e204c8fe84faa9231b9410d94878822521a348c20903d1178e2f385e30d220d0a8c3c2b32935182e1ac821b0c22524211fc60b051a2ac48c3823eaa07020ca1d550185620b4a3c9c1ad15621e4c16953838c8615149c1917a8f1f0ac410d81ad21e61e3c1695141853e4502a7fc08f02b953f642b929a8e0718bc38147018d761c02a7dd06f1005518637290e129361eb4a308500a9f311dc92d54f78b8619c2a59c417296553d631582f6a9e717ec13354f18c3e1622a77c3c50769514625294510a1553b63128266a9d7420c94554e98c16201a9c6c2052719539e06f80c0a9cb081415554e38d2e15ac85f82eea9c30bdc14454dfa5960a221bdc6bb0c5e0dec37f54dd815e518c0438510a9b74c4ca3c8674a9b31b4c35646218c421bf216dc2db0d591d263a485f92999535e01d803905e9208e2b2864103a6208a81ac3d1206920ce372904f1065535636c917ea9a71bac32690a4a9a341a48d142298c9a08a204fc07f0192027aa18c64d2861194e37486532149533e34b86fea99b153489143498692181a419d4b91065532e2e18672a99305c46bf5499a932117aa63c64f0b55531601e803b0b21530e36984e0a983061476454bf890a188c2909061883a11722c5d0610b1552f62fe86aca977100494a5491a92243caa5cc5e50d1a43ca946c2af0d9e4a32a5bc3f9252952d62088806a41b1864323920ca967191c40354b1809a013c2d854af8aca4262a56c07903c952ae30c841308711f960cf81e48e6b1b2c2b284170a660f643f28734a95301bc9d24f8588f23e12a53c42308420aec01681b705dd52962b2863f100d528e24f86aca7331fcc8379398a9431eb427f94618bc620d23bfc5ad28c216c22ccc2730efe1662a4fc64f0da216b2a4ed07924c1526e37287f70ffa20d487e85e5068548069008724a93317c43028268a92f00ec01b8260a92b15249a85493804a00a40ae54918d1a201aa47c6d722fd523605d853b1c71522e7c48e2d02fe3bd2120c0990c3a0902a44c41108753e667598dbf02ca3e62a43c61d100d521670a8edd030a3e6a815c0ff077d3e4e0b881731f313c0670c8ee1030a3e9a709ce131e16060c6f94e13830205fc7224df19be23e4c76d81851c2537c68158f01030637c2a41ce5f1d1606146eb548184460adc1b7834ea69f105c2805113830637ba229d34f22260d3a221c44308a6181aa3fc16702d635b2a3ec41309fd51ee04280aaa7e34fc40418268a8f3039c05854778bd617e422b54759e9639bc0b48f24a8e7390c7cc817f1e11443e012910ea8e343ec27f546f81d2160aa36c09101061172a35cb930a662eaaa34d3570baa1622894c63f07b2480489447e58fca134aa33c7fb22513ec620985e9100e43f43fc8fb0a8cb446c27e5463810602baa30c4070bad517e151945d8c4a19d2a2dc7810f354c5e3499316a46708849195459829e04baa2bd1ef018a5156045834ea56b4ad4099814b05e1475e2a591d6a8a7184c3588578a8a3108c01644a5894a1084285544b883a42c2845c4872115494e20b925324c1512631294358446098aa12d42d2615462e0e9918b28494ece37293b2a867086411f5431843e189430341e1a06a0784a17c40707c51d1e322854501761d1c8bd5335893e4cd2a16c023004e057a8fbc4130a2e47da994c28d04324ca4120542781320d7c6d248058c1616d44029424a2b3122c8ac54258b6a466a2d1c2b10b454c6e1588353263549ae323926aa5e7084c9795421842a5142a05c13f281550260a49408a6d305249b451b78dda46da871c6ed21c50eee1fc83baa7f3) (q (ReplayFast.packedGroup 6 0x2f641c38b0326962e942a591232b4244b4319821d017643c45e691170f5d518e3c08276a697173c5da853b082e41ac5978bd9070e2c0c24985010ffa43f487895a0a0d70e0c5ec42738c8209ca6dfd5d32236146c20995d8978b0ddca014aafa6be2d7c10d8359056243cc3d787790a56413490a896f835a2f124b6c36d280520d630d83650df5173e28f8a11106a2f5c2e78bd920d62e2c3218547174a1b1c298941110a2413c5578b2f06e641ac41a8bd70b9e2f642988547174a1b1c5c5864314225044428904f155e2cbc1b88ae112de25b4530835f06da57c481c4aafa0ea168caf548358b9e2f6483585310a8e2e943638b8b0c8636fc59787d310a2413c508835d067a57b4a5c868f0d0220d45574dbf8932173c5ec906b1716151c5088dbf2696214442094630a12056caf98b5f0c625414ac2815b1716190c5d2837f160657bc0b787baab0b2e941bf8381160644ccac28aaeabe72e945c5851d06fe0e045819133155e0314ac25463a902564457095c916bd36fe508896f12da29841b295f30d621acc5e28ae123ce2d7c28e8dbf06d240e26dfca6114222d7c04c946306d236faaf9c5cf17b2298430d906b1716151c5d28a1106ca504442888410df614745af903b2be3056caf7cb8b174a0d1c1bf8381160644cc55780c5024602ec6f9534b94f6438e1bf8b02a0d750648358bd70b9e2f64af8896f142247645af851d269643bc2f885f9084657bcaf9836b21c6406c1b18ae0abe7057407f80f92a814d2e2e78bd920d62f5caf88a1123b22d7c28e8ba50d8e2e2c321934b165e0d743e99383a70621443409286a69705641bf934aabdf2d7c50895ef14c14d2e5d28b03026a4d2aaf8c545171557aeaf58a60abdf02640578dd0abdb0874870833f05620d741ac95eca7ff0acc19e93ff06ba0d54af6ca6117ae57ae1408ae08b9f57ac5c585f90a924c943a4912d0d3e1b545d28bcd0b9e143458183d9226615040918f14abd715248de55e9a2324f62af3c5e122f5579641f87f328f94d3e249934eabc710141f345138932144aaf0c2b10d664492aefc6c70a8645eaa5ec6eb297a144aaeec6c522f50bf636682fca9d314ec27e50798ac653a2820c21d24c241e482055db87c616c2aecc61b06b6086c27f867f0d1e44922ecc68b0cfa1a1434685d8abaf087419f55d58ada15ac2e955d386b6186c10d87b11092146c37d868121e5574628b86fa84e70cec0e9907904e5573e10a8336ab9b1b0491f81e3040e0bbaae5c20f03890af615e86c1065a0da4177522fa45e2b029ecc41727b1572628e86192431528e041802ca1c70dbc87153418dd6528a821c37923991ece34786870f6643823e9c54522f51cce31f83d90aca1ccc82191030fa64d0439245d78d8200ec01c82f28b5b16c42eb85aca1c71b0415b94d721c54256111836f2129571e37294b2ab8b1a3c27d54998c625262adfd5bf0a0152ce29d841729661ebc3fc95c0ab87105c84087572232413cae0c5010d1e4382871d0e3290156fe3fe875d031956f61ad89a4ab7719249ac548f8ac6523a9fac62527e956e610c8359067d56de31184852b6b10742908456a2031e0488055b383c60ccc8685595839a5652ad8c381135d29de83d929b14ed523e30b9098a6cf0e5c33b45ab8c92523c2d581cd26cd4c5634c8693262954de07c815ca28b05140ca91450645525e3248625292e54da51ac359146956be145927aab5b411494d536787a24d9aad5d133024637ca7e5cfe31c8609bc7e555a98a26154c28855a78d922beaa59c21d2965552e31282a306ea552aa4dd49b0a01569628d835d2109568e31290bd0ce9177e37086430822201c3d788550bbe43caa33d46709a520d61c08b2f0dc245ec429883505660e1458155a187122abaacfc5b50e4956760919088a41b1474906559b81de123aaccc53723854a1e8278841250e0cfa2ebc407041e175a3bfd23f03761dfa871c34d21c64fc40db9114ab2f19a4303559585164402ac9c64b264908a63118228ab23148482f558f82764fea90dc5352435563631c863b1521562e2da8bc6ab1337dc8e5909d1e32197c77b5587907e40fc94d51db8112476aac2c123017637d2ac1c08902b9560636d84e6aaff0a8ca76557d882e43d4a9d51bd893246f2abdc7d508e955e612793608e0709548b9437386e61c0aabbc51f2832156c839c151215d36566ca81731d01294e04c861d20e51c06529933514b10dc61b88700a52f1fe43e79296845f02bca31822f069d55d6010806f023955ce2498533234555c61fc83fd1fc14a5e28c9296aa5f54bc133556f87f215daa7bc53324ed162e30f94f70b86162aab2c6232ac954e625c849b079d4c06209880685430a8498054e38d52538a114c6ed04513e4e0b28f92a997187ca6554118d8e54e2558c617156106860d09410a7fb00cc9fe55638666558aaa3c29b2a8d479624b91e485fb0acc17e833aaa1b1524291956d0dfa543434985f9264955b62a485eb0be255ae992869f0a1555a62a59122aa970e9433a83332a95559e2fc850aa98f1b44a635565890a19d2a4ac41d292a148432584850c4651b422e867528be4d722f2c7f70ffa20d487e85e521e5558e10782ecaab315248e054c580ee5562990c64b28bd1c1610583a48c5b18b438246bb8d764c82313c6272989558604c8a4eaabf) (ReplayFast.packedGroup 6 0x48f49648670857b1c0404b90e3064a17d435485ed0d2e297415e82f307260e1482b8675247a1034a0f84c32baa07b42fa85ed064a19d430d823105f215ac5958b2716b22e8411a80d31706324a5d0c56b192e03445c1d14517922cdc55b816d0d62473a5accbed17d62ffc0a293f90fde13b2593ccd7164e32c2595c5f50d4e17b434b94db089a4e12593c23517e52c4e0fc81fd195d29763808231148f025c1bf837c8e03025c871930f0d2e2c4c59383250d5215ac34b8b2b14ba28c44d286130d620af41798a4107260e1482b8a23247a507c8e784c30a3614743808a4696570c9434b8ef105460dfc563856b15b61ac430989c306a20c943538697070a415c539923d043a4eac19f91cf0f5e14548bb9339097d2c9e5758ef114d12c4e87183250bea17fc2f682c706fe2c4c53482a304ca0e14a2f8ab9272612149eb8b9525a202ec6064b13864a17d49b4945f16260e1454089b3064a168c87e8485109657245434b138bfe17b487183250546099404a8037261e15ac23b8b591656276c3098b830a2a113490c8b13108e1f3ca55851f164d2e0e4ed82c70d4e1a5c9c0923d275612ea5acc5ff0bda438c19282a304ca00dc16393e9261e15ac2b685710ade13e410e87af21fa45dc3fd884b27d62f0c50395c916b211340529381005a2e0c91e812b0e4a2e829f5c6b3058e025c1a8930f064a17d435385ed0d2e184c2bb95e1076e1454338923d275612fa9b4c2c706fa025a461c40d0ce1025e87193e9261e0c9435386a90ad61a5c177837f074a4b2415382a3053e0aa404b8a5d14d228c45118a410c264f9c10e83570296578468b8515229212da04bc325074a0a7c964837f21c64fa417c809727ce00e4a0f814b098643e41f688c306c20d4c59c48c3996a33b468581f926d1025e34b90e30d520bbc987832505f215ac5758adb11862b1c539861b0d620d6c68b8cb5193a33b433681f9028a341c19180d90f46451404b95b929f615da871c3250ad615c4871820b054607129e5c41729d1438e19285f50bda415c10790e2a7430dd41d2534b88960f3a987c56b17924d2c9878bdd064a1aa42b585710d2e0a9c15181c514ce0dfc1c98b3705de0d6c8c18ae8a61f16cc19290578bea17b433840a3a21217b42b7930f0146415a9a5c5b3064a45f62fa85ed22f94c5629483cea59315b42b8827b2591495e9d08c92864b17b43f0832517b948b62f694ce8f4f2f2c0d68a688f4b17fc2f6839704c50c9619282af0ad615b42e6922d1a750c962b5856d24e60c943d2832f065a0cc42e68a17007a15ac2b787a700e606641e7852927011e9e2fe86a70f4e311c25890a723f234fc28894150a3a146c1e38b528f4f1a9c34b810b0f4e14a425d47a799224b44602817102ca345c1cf8caa8f4b1e9419292730d4e15ac2b685710ade1a5c2e6925709761e9c29490ef038d495e9d592c9070a448403a90af19211e9e9c58ae88f4b0c9435386a90ad615c42b786970f4e1e9417982f109760dd429481c521df01e41e747a78ada15ac2e69273055e15c434b92c9070a09ec0f28ab719d2080c1468ef114cd1e962b6856b0b9a49cc19284b11a7e4fa401e85fd142e4dcc28d8cab177a43bc3d24325a4ae0cb4163927305f2445c6918cfb07f2052419287a70fe213d25c4c6350c722e2292bd273262a495a91ed2c9070a48f298ac69d0d4e1aa42b5869727520bdc18f93ab097949ce91682aea4af4f2c17c856b0ada495c2e68cfb198207e44c48d230bbb05241fc85dd21ad495e353856b0ada1a5c2e68ae9142e0d8c25e8d17281a324291ec209224148b62b6922d246316d45e9522d8ad62f22127c56b0ae2093c8ffc20b03891cd62498734a3cb1a9c8d0c6970975448e07f93eaa22f15ac2b685cc9f730b2c1668fb8979b15ac5e6423f843208fa871c6750a4b1034aea44898a4a40ec20e862308ae117c2448582a1a7125c35c91fea0d717cc2fd86709bbf1c541574bcd892e1af48314bb5abd221420efc02b03be0f925d2c16102ba126401194509717193c36894b096bf124ca684b2f8076506a570c20703c5246e6f090d31bbd246648d891900590eb624c8b150a3e46f457084bb09721af41d64b158a3e5062570d335275642bcabb84e300de43221d6c0fd266a127c1d68077080642bc98a84ba955f442437586c12341298694d905121c1284605580b10c4a02124b7c0f724e51c2630285f32a1d17861b6905c86e30d6404c922d06e1173e426945b04ed0dce159959c86e30d6491e42af9422173c5da82af165e0dc45708bcd0a7a2f145eb835d0a362c52157c2af21c50dc61578b0306e62f5c1b8837f165d0dce50887e10c5e2984557896d165d0dc61588bcd0b9e2ed429e835724ae46fc3d890fd0dea446c1b885e10bce47d4343850086e321645e685cf176a0dc4a9d8b8a86e32f342e78bb50e121a0c20b8b8a855f173c5da8bcd0a7a2e2c53d841710a24464157934d17490abe508837115c20abc8358b2f222e2f5c295837314c21ae424b84bb02162f345c58a7b10a2446442987910b9e2ed420b853d06be4f6428085190cfe2d7c16991e512dd0dc688b8bd70a5641ac1b88b2ea22f2f345c58a7b10a244642e78bb527b2173c5da851b142141ae5e68b8b14f6214482791190b9e2ed49ec851527fe28425ecc41324612f365c5906b165e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac366838106ea2ce450c8a690566086c87987af0ff62f2c98c8bdb057a2f9c1ca82e921c52f6e4d98a4114e615b45ea86cd06a230f4575838116720acc1ba8a69043643cc3d787fb19da2f2e2b58bcb0ada2f5404b85f50bfe17b414481cd174219c48868bda99db290461e8aeb136629cc1ba85ff0bea46b43d286a90ad615c434b8cc305e6071403891dc99934b2c1324c3d858e17fc2fa8a73235a1e9404b856d0ae230f49d58bc30512079c5d08075215e2ab46484bc399860a145e14cc3807215c42b7808901f200b261ec2c714e61e942b58571198630f403a806f038e47749d14cc38f4a025c2fa85ff0ada0a248478ba1155a4e2a61ec5ff0bea29cc8d68a4113661e9404b8c3d0ada04b4661803b211e44240448bc299874e8c1a39582987b4b2c163856b0ae2004c01080c100e2071c81b93a3068e0df2556c5ed0b6645e49394a7399862ada520c9b306ee17b434b86fd13660db44d98a73072615c4598856b0392025c2fa85ff071e2ab45d08289263229045334c1b82ca2fb25d0c56d0ae208240f34aad8ad617b48bc8b371792299c93990f694e726cc5988cc3012e17d42ff856d0ae21a5c5398393155a4c6414481e700e248f2556cb31146215c42b581c91483452c15e49b399862ab44d98a4095bf0e045394a418f4a025c354869715be314c520896f05e129065208a731742336c61e80cd01a6306c9658bf6987b1e946768a4114e62b7c6298ba119b607f42b58adb187a1e2414b86550b6a445c68b4c3d8f4a33b45398ba119b607f404b896f187a05049274ba18ad62b6c14f911727022b9256fca410f4a33b404b86a90ada1a5c17d8cc9211e0bbc5744a418f4a025c2b68571058e290466481e7211e01d49f390af18f129063d28ced058e025c2b5857105f6314c520812d00ea052c0e393d094830b1c3d28ced0ad615b42b8856f01ee4f449ca81c71a2e01e42ca83e51a0526ce5208cc3245a26cc1c08a8193b62bac563835d1385276e4ed836306aa2ce24edca1906ae276a4d9cab914e60d8c4d94a4199861e94354869705de2b7c34b85ed15022e84520835d06b21bfc5344a419482288c1b28bc51571290634b85ed0702290437f832497432e844ed917d870226ca632cc4d18ca165462b4ba1950256f434b85ed0dfe2862540c0970ada1a5c3d286a905de423c17885d70bea17fc2f685710ade2cc40dd8ba104ce4f4c1a78a810512020408c802c978731b462482fb18e52a0655c8a8106ba26ca5d0c29b156d2b7e04b856d211e17d42ff856b0ae2018c02488b3038a0a6c1444aad8ada48b45ea8cc3155a1e9404b86a90d2e2e84676917d15be0bc4a71896f27252b7e2b68a5f0ad62f0c2b881c923062b7a8bec56d012e17d42ff85ed0536098c133908f29bd2e862b6838117422cb2661c56d0ae2025c13681eb0f4a17fc35485ed22fa4e449d68cc3279e33241d2834f27d6099c3d28cc50d5217fc1a793a50d2e262c574937124894fae2d08bef046e299a9e7c34718d94eb69c8917d0ad615b42b881d317864eb41a3836906d62b7c0e48a5f035a31aa9d6c56d012e09b447087a50bfe1aa42f686970dfe0e941a78bd526aa283c9d68cdb04de306a9d6c7a50d5215b434b836306ca2b7c52f82ef03764f4a9c8d17d04da025c2b693910ada15c404b81eb0bfe1aa41c9839b19920d3c64a915d182a05fc50b8c4d02ce25bc61a53a5858e4eb49e7539398a60bec664517d812e09b41c74ba186ba283a3d2c39117421a5c8be9273012e4aac66a85ed0ada1bfc3d2939197a62c240e98ab68f4b2e8468b809725560e0419287a50a52299c2fa85ff0bda0a6ca9747a59742345c3538697097634fc9df86f70f4a29a29c2c165180945f65d0917ca70316d468b530fa61e328295cd2b908020ffc69752b9a57234ea9b4c3f507e634ea9b1c56b0ade4e4299ccd350b2a333a987cc950b2a32aa1fdc3fb08023472955c56d0ae24d8a470c8e112d6074c4595257a4ae32aa91ec52f016147fe8fc8529274945ae2f687e0974315b42b585cd042a2e828b4c35d14810c961928b3906ca276a192c35b06b2286204bc097265e0c928a5c52302c145163bd8242a1ef2ac4a7d931a85cf0b9c84850e398ce05946165057842a1492637c2132ba930362b5857123fd1e9e65c8bed086232da04bc0970f4e08541928ba18bea17b429283970ce91e9e04b930f064a1e9c637832d181a2e8468b4c6f812e4c3c1928c6f065a303468b837f20ad31be04b83250bfe17b419682a3181a4ea413147a7812e0c943d38c0d8bea17b48a547a7812e4c3c19285ff0d5215ac68b8c0d2752330463793ad069e438c82b87a715d5415e82b916aa1c717fc2f690f6a0af0d841ad8ac698df4c3c04b93a91982345c2ff85ed180a09a411d8a6914620dfc8b44c0d865a025a5d0d3a925562baa5c1c02123f12c9e2b5856d042a2c9a5acd345079d2cae5fb8cff0862341a593c40b0ba529765f58c97046a324a523cc49181a05fc63347018412079215ecc6b18de08d45f34097812e0e6c04b90e3064a17d435386a90bda1a5c1ca86750ce20bbc91e93ab0aae12ea04bc0970e0208c41638a46812f0c9404b839320ae0af487186a90d2e2bac179832514ba025c1c9814b01ee04bc2fa86a70ad617b42b786972aca19d472a840d0aa2488a52ec5f50bda) (ReplayFast.packedGroup 6 0x42c0fe81f919be2f6c65b40018226346c1d98cef0282000462a80f5000e2fe4005810d0e8a00143b380db0152337c66592c91481002e1d98cef0ad615c416382cd059632dc67f82590391001e0008c5501ea010c0898d1b076633bc0a0810b006215ac2b880d5000a043416382cd196e2f6c9ca81c919be348c8b282310cba4542002c0f50086346c1d98cef028200c42b6856f0e821d143a5914707da45941f88d1907ce130c09282f905f62e8466540018226346c1d98cef0282042c018804b17960bc43d1874507f6001460f80410e561d940038cb7059a043463d80f3001606bc1498bf9046a337c0008326852715c42b780372945001e0898d1b07f600c45e583b319de05040028c1f00821cac39b82f10e8a012c08585f50bfe15ac2f685710ade00ec5ed8cdf05260b1c08680f3000e00b463d808317f2026c11895cb217e348c3398ccb0512197413789ac85270ecc0858bdb19be01046778141006215ac2b882f7272a07246658d2304620a4a002c04b000a32dc01d912318f5001617887450d46337c0898d1b07f62f2c02583b319de050401882cd021a31ec002800b22461cac01b876517f208d40d746a398f616de13f915c87f7036c06c90f719bd0bc60898d1b0ece0bc406d80cf0152337c60f8ccb0657081413e912085e300c40898d1b17960ecc6778141228e01146658005076633bc2b582f105ee32dc166886485e3042c354856d0d2e0b1c179930905f2423a089cc7b076633bc0858113058e0b3465b8bdb272a1a8a089c3b302161aa434b832b17f20bc465b82f3022633fc9f1823b131d044e1d9810b0d521a5c17882f30656044c64f83a1196e2fe42ff85ed19be099411a898e85e3044c64f832b17f21d7c1d98cef07f60504018856b0ada15c4178939503920bdc691823119964b5c022872b137616dc4dc42f187661aa4085869705e2044c1ca8c9e8ebf034c1cd8cde8657042c35386970655044e08980cb259e307a3a6cd21030231521fdc56b0ada07b410081fd1a46337c336840d0ba1044e1d98cef0282044c0ca432ba1ba12fa089c3b319de050408587610f42044c65b8bdb19be07f41fd82c706550fee1d98cef02162f6c66f81fd028200c42b5856d0ae215bc9ca81c71a4601e4974878682271d7c3a1811287671d3482b83b30732327c1fd86a39a4617d42f6867127110ece1d9879d07f731ec3a6816502d22fe486e8d1e876731ec1d987430ad615c41fd8bf9006e020c9568703196e33fc16783a3193e04fc08680f301ea44240258c5487f70ecc39b903707f6307c03f809b046230343518cb687f740dc59c83b307f632dc1d18c9f027e4b5c351c23b0d4540de068879c99db09fc9084b39858e4ea465b82cf0d451d3663d839719be0f5c6658031008a0ecc3b280a903e20e6464f813f0e9a09bc60f826d23dd1d3668d865f0e9a47aa56dc17318f64b445fc46a3873a33fa1fdc04904220ecc2b5857100764ea40e292ad05c20b1c1188bf919fe05c496b813718f6448c62a40a99a3615ac2b880db019e035466f8c1f17f202a49568b3919fe32dc11893dc87670ecc1ebc30925550ece66583b318aa04dc1eb8031008a1a8c395839707f6337a3c3c3e51a311a8e1f6869d0d521a8c2b686971a3a0fcc9cd8ada8e9b2f2c68d43b387660e5c66f43b387660fee06b8cec8767332c0f883b3008a1e1c01883fb206e1caa1fdc56b0ada0fb41fd874d1a4540de09f8ced8732327a1d9c14f0766332c022803104da0e5c66f81f104de307c0968021017e031c06f80e3193e346c09f872b17970ff468e474da76a0a5a1d9c30b07650f5e2b5857100a607bc0f88cb719be093c9568bcb17f10ece17c8ccb008a1db43a680310d3a1aa4351856d0d2e315409b80f5024a130c1cb8cdf03e240dc03980c719da0ecc3958c1f1a3209bc1eb92baa06f40dc1cc8c1f02fe327a676c69d0d521a8c2b6869700e6031c07183b319da1caa81bd1dd18f5332602281f50e552f2e67f81710ebe06543cec3a3193d000661f82f91482332c354856d0d2e0c840008bdb03a632dc17982cd137500060f980450ad615c4664903721c644348a58c9f17960c9c3ce87a30ed60754000819d228e32dc9568bf90192460e60f8049198631ea8a5d0e3221a40dc0f980450ad615c4194879d0f461dac0ea8001033a451c65b80d1255a2fe2886c14521ef0e6c64f50e399920be417d896f18a93326664903787da0fec6378d2299db346c1f88d1899930c845ed839b193e332461f8cb7059a05049e181f3008a4352664c0cb01a2307c5fc8c3d84fe020406380be97b71aa434b824f05e24b0a5e5c2c7258632dc1648bc3874233fa59cc08126b902a604080a895b70ecc68c4aad86322e82539c0cb01ae305a4d9cddf178d149610485248f4b16d415740978f4a025c58447a58f4a0e4c4d94a418ada15c410281e68f4b17fc2fa8a73235a26cc04b856d0ae21e941448381072a2ab40f38ba1185601ac65581831922350450b91b926e51e964d98a73187a2ce456d8381179617fc2fa8a73235a29044d987a5012e1aa434b837d05e625bc5e14bcb936629cc61e8b3915b617fc2f68cc895b70d442b581a907020e545568bcb06ea2b1c56d945329f649625e5c56b0ae20724ae582e919564c646239385142d2ce661e8a73148226cc1a8856d17aa)) (q (ReplayFast.packedGroup 6 0x15ac2b78ca108ce328c204936303a20f3c5f5842702221ce43f591e5194a0fcc5248c4b099604f42794a498ede2fac064802f008229244b78cab05f22ce45568c97192a09bc0f881d5167a067464c93bf19252d6e3a5869d0d4e15542704b398ad615b459c4b598ad615bc20583cf1693121488b4b3d87e64a0a59cc66d234d2b6e18792aa94930fd402086a70d2e4abc25d8c99277e324c0fd92dd189603dc1df49bb88164c521f3c9eb000f001c1f38c6689d715b4a0243e7800e0f9c5f3800109d612c461681710ecd13ae2b6940509d610242f685fd08ba1a5c37e86a70bfa144463e8c811912119c3a244eb8ada50143538041016600f434b84bb09d6018c0f691b501ee32145f38c7d18920fcc01780c910cb04f43c3c4cb252913ae3538697097617b42fe856b0ade0f3c22e80ed0ada501401e8fdd09d61e1a40dc2fb119513ae0208c8517ce31f46448c4907e600bc0648177027a132c63c82e305d231cc63581f925290f9e000856d280a001c1f380010aa61a9c2fe851109d632242f686970dfa2e4428d8b7a8f3b17d42b585ed0ada102c63790c50b991e1e3538697078e12ec0a8941502391d163a28b430a362cf23a2c5190a3a2df21f3c00103a21d1464683e7185a32240ba8767872a31e21f3c6a90d2e1a7435394bd0002074407285f50bda11441f384e101622cc4389866f012e377c87f474589621562275c1d1190215b4a02846718f90fee2fa856b0bda15b42e68c6f0ce907462b5856f08124d2a003c0010ada001c0e883fb0e8a020c82994050ece1a743a286a30d4e15b4000940509d61c0c2d08b310f0e15b400094050e991e1e2fe86a70a162dac5ba851b1a7a061462e47458d4e1a5c25d80010ada4d8ca0287450ecf00143afcd3308ce34aa3a2c0010ada5014353869d09c21d2c3a6800126c614548b587448e9b1d349bb47458bfe17b45ba874506ca0d44524839b04cd1d363a684c70992315a3a6cd27099a316a3a5c14d25211d162fa856b0bda15b45b68b6f16ea184c35886fb108e45dc2bb85b30e8316d433782ae87f70744003800118620fec2af47038ad615bc0418451249a50f2351c04b01fe0a4a1fdc56b0ade10249b183cf194e112c1fd41d1800e0004353869703a24d8c25d43fb82e62faa0e8c00703a21a9c34b8553097507466518ca50d46000434e86a70ada5014650846703a20a4c07f84e71896132c5b943e78d4e15ac2b7869708162d620e8c001000e30c42b5856f17d605cc6539315081606be6558ca30bea17b41f34007800200f42b585ed0ade03e42588007035e07441fd8ca719461a8c884937128da2fac1e78433080632842338b408d47328c652804b009e0c9c625917119410fee07c84b10bfa15ac2f6856f07f60f3c22e946d26e205741c08921017622b21fdc151215e12c434e86a90ada15c403280790816100c1e3937107f6151c94886a3070a0cb49bd46a38ada15c40f38703072a1a8c5fd8d2902ee340a381c5ed0bea19bc2b68d3717fe34bc95b8d3b086619645ad46a38bda17d433783950e821a8c602870317c91a8e0bb86a28e8334fc62e870389964baa351cd0f1a0e314c219846709962cea1fdc69d0d4e05841c1837f0a9e25bc27341d1835e03e425880410bfa1a9c2b5856d0ade34e469e850b1a660ff406794051a56119c0e883cf26de102c6018d41005e10cc0bb847d1a261f6ca0692af19f1074607c85ed28da057a0d7c4b1008215ac2b6856f08120f3c213844b280a06bc69c8d3d180632a4695802f00fe03240bb815107e6344c857940d05d233e465f814903f21cbc39c82450742339a0d7c0410ad615b42428555194a2fac6538ca1005e03240bb83f3193a503464c81490b9a13d465587ed0402451a003c0010962001c65381af0ad615bc20483cf0a6234dc2b694051caa34a423684c70d3a17d42f68697275e12143898b7516e21c5404b41af896215b4a0280050d4e14c434e856d280a138469b8d29098e2dca003c5310a2a00042b5856f000e10241e784850aba14c472a85fd0d4e1454285869d0bea17b434b93af0e26025c87f851b035e1c545bc41af8d3a17d42988713012e14fc38a8b96800f14c428a8558800b11a42368d248003043463d8005193e154c6908001187e17f407c80a9183e46f40b08007030a3152003c15106fe04b2002c56d0ade347400283ed07e61e1a002cc7b000e346c2a880051a41001e63d800708ee000461f80a9183e032c68e818f0abe07440d78c5487cf19bc1d941d1800230fc0548c1f008215b42b8804b02964a449b884c309b62fe42768d19005e1f9c23392950f861cf41ef80bd03da09b40e881e519950ece32c82ae864f1a74353804b009e139a178c049169109665968b1d07b22c5a0d7c001187e05fc8c1412581ee4422089c44d262504363538697096d02a60248cc2801715b42b795e2800f051c68e4005800230fc01c81810306315460f804b224500060028001000e327c0b38cff02d2347c63d80a917f20d1c40d91b901fe1d32003c00719be17d42f6800b01522fe40728005000217f435385ed1a3e05d456d8cff18f6115c1a385550a160582054c005000205940b88c9f072a33fa005c5571a3619d432f82ae800f0014000800717f205940b88bc3193d001e1cd80050002327c63d81670e0633fa002c3b319de) (ReplayFast.packedGroup 6 0x2fea39cc0091482000461884090ad615bc1e781d1007a26ac629872f8012290400280a3028e15ac2b78001186210241e784270d4e1a5c25d81d10ada00bc068896f2736425c5cb8b710e56028439b8231022230343c380a9183d00260008c31081215ac2b783cf03a200142b6857110c221e462980d1001209ec095cc3f19d10026000856d280a00140e88c310ad615bc0008409079e028c430803d0256314c0178c55028e2e5c5b88bf90e5e1ce4004412b90c21a9c34b8c310976012c00d806127d22dd49df8be48013218417c80050146051c2b5856f000230c420483cf084e074401e856d18a6002404e909700fa4e6c095910898ab1a9c34b84bb0ad615c40f68cad276e4efc0e392c9009603bcaa64009805e02740888009185630548b78c2093571a9c2b5857113552fe643082f9000a028c0a3856b0ade00046188409079e109c35386970976074401e85710092038c62980d117f226ae0f68cad2a9a071a43cc86105f2001405181470ad615bc0008c3108120f3c21386a70d2e12ec0e8856d01ae2c9c4d580e3280a2e5c43c8b7118a62fe6054802f0e5e1c7439c809d00fa00249828c6c90f321842b68001186226aca028b970d4e1a5c20484bb01522c9c00280d70146051c2b5856f079e109c0e88c5310f226b62b580a1046208d485f8c6a93571a9c34b80011862102425d8861164e001406b80a3028e15ac2b783cf084e07444d68bf918a626ac5ac4c53980a30fe242938897f315b40238041280a30825acc02f0ad61cbc0508739046208d408890bf18252c9e0ff81f703fa33049df8cfa935700042b689aa935b00140e88c310ad615bc0008409079e028c43089a9005e4ef414593b701ae051c21389ad185610048b149ad805e15b408887390e5e26aea028b96935317fc2fa828b051215ac2b68c0517c22fbc13789a9135616d424289ac90c300045ac8c30840f09bc4d740a38ad615bc0008c3108120f3c21386a70d2e12ec0e880050bea17fc5ff8c530e721cec3d0878d040e2ce46718bf9184a2c9c051804d235a21841378cd0964f05fc5934bf98d4e1a5c61f84ba964f25bc62d40a3986200042048b3919c6149466881f1000a07445ff80d10d4e1a5c25d803d0d3a1aa42b5857105f22c9c5b7831f17f24eac07b814b2b960f9c05142078d4e1a5c0008c31081212ec2b5856f079e109c0e88bff000a0344629873709d600bc69d8207172e4adc6688c551991314e0888c5298ab2ffc2ff85ed0ada4ec45b782e3277e09a46858cbb04762672103cc3103a22ffc2758d3b1a4e00142b5856f000210241e784270d4e1a5c25d820718a7309461fc0a91909081e068802f0ada15c40888739040e079c0bf831918b5081e0f6820716de4ba2275c4eb000130c6601800498532fb49df8bf2983f32442b68c8518d6312401981fb00864a5426184cb212e31f2092c04b02491e4e35a879298170ff423e914f09dd300e0c7856083a30004002818f03a215825fcccbb046a2fe41948cf497f315ac2b6915724092f9600280cb0ada0004204939b212e2e5c5bc939d03a22dac5fc8c0517fe2f945fd8bed099607ec94a4bf9800207445b58005019615ac2b78409079e109c01e856d0ae2044439c872f03da32b402681e700f603bc0bf8b130612313a5e5cbe1178702a45f34b758ada0004204939b212e2e5c9ce856b0ade0f3c21386a70d2e12ec0e88005007a15c49df8b6b0f0e012407180a9005a430c03e81ed04222dd45d0c0d701a22fc25bacb7916e92e5e9b48d27080234b25bcc1470272316a5bac72b0e6e02745f3478796d64e746158c2518262f846058c210802051c0fd80d10f0d2dc6023804519992dbe0a38b6d828a33d25b5c033005e2fb259ec0d927c906be01880331865001e69d93ed1a5900160028001000e06bc6084aad8cb60aba0d7c1af26c61a9c34b84bb0152319a4ddc21521850f9e1749394835f2cf40d7400780020f9c55680070bda17d400083b30cde1a742a98713012e45ac2fe86a70ad615bc8de8529079e100c270879c876715ac2b789ba800f0ecc59e800687674b2c1d94b49870205823b3c65926f90ece2f686970bea17f4353856b0ade11741e784bb081602a43378b490ece2ff41d98c048ecf05dc3b34b498bda17d43378d31076634fa556c0010d3a17d42fe856b0ade10241e790b50aaa12145a491bd15592cf620583fa87cf0f9c000475f88064c521f3c3e713d5118e157871517510f9e353856b0ada15bc34b940507ce10249b183cf216a12ec231875f015240ec34e85f50aaa1214556ce550e26292604b879d8ad615b44d98ddf21fe35043d28bd08ebf30946108c2b0aaa121472a93df1851118e5ac83e78ada50142fa85fd0bda45ac1f38073081619bc9c48c2b1a6a34b42318d410aa634fc96580c308ba30141c48433012e377c4ef43e78bfa15ac2f6856d0ade0f3c294855908ba1e742e69389259630aa003cc2b0bda17d433783b318450016000800707ce29240008aad0ada5014002875f0ad62cf43cec5ed0bea1e743374b5b83e208dc1379332967b17349c48d3508ce34b2556c001155a1a9c9b191a0955b00040e8856d280a02cc01e8aad009603dc5ad91b4955b00042b694050d4e1a74273856b0ade10241e785f50bda1a5c2aa874d275e121438980971bbe27da524c56d280a))) (q (q (ReplayFast.packedGroup 6 0x74600180c7019e036c6088ced192d04ae0018c6681e700dc2b8856f05e102a634e86a70256139a028c0f301aa000c00083b70d3a1a9c34b805109ce139405081d11945014607980d30192000c00083b70d4e1a5c0f38245015209ec028824f189509ee000856d194a309467185550aae0274195874d1a6e4adc21a8b46815300041db869d0bea17f42f6845f090a14b42ab85510a42325c389809d1491014606980c90006014402a80010152304464b8ca1013a0cac1d484cb261e4b7c1ee424f8aae12da122c0f30192035461180c723ba32020f3c56d0ade0faa0e8c553096d04ae202939a81e703cc088d3e10001043626583ba81e703cc5fe80cf179503ce0018beb0153155c004c001076e0432001c0d1000600240658be1278a09fc8e540038006002461e8b3c800715c4004856d04f6032c00180a118420004004809d185615c42b592ad182615d42b68c150b2a2f02051c6a7097d02862b6856f19b9000e0408009018e000a04ec40d167100265d092cb14e500161f89146800709fc05f4001800200241d980050ad615b42b8800303da028404e8d3b014607fc0fd81f519c63344956812b0222079204ec003013a02a41eb856b0ae24edc9568cac8153000c05481f50142027400280f307ae0272095d3b9049e306c61941118ad615c40e2824f27ea4e22079c0f3276e3134636817f0b6e3052079c05700a607b42b5857115b630d45f78cad275207141638231289d02a6050800300ae014c0f6809d000a15ac2b88c4701524ea40e282c705c208c468b816701e6513460240f38142311c0028009013a000c00080a927520b8468b81670ad615c42b78451255a0f3c9db8403255645b4187800681530f5c65640a39a7607ec65d40038002002425880030002002464280a30e062ffa051c003000a0004004936325724f6c6228d2f01b20274275811100621cac3a192fd25f2316c07983be80070274000800926c64ae427580050006109c05180a90222051c190812b0e6102a6004800126c64ae404e84eb0ade15ac00184270962028c1e7807700e6044400281470e0602ac0108c2d00624a5463e84c3099604bc62440a380024d8c0028b3d28464f12001c00100124d8c00280a9001200049b192b9013a028c2758003022200140a3832103a2079c095805d0fbe09142588c40848b4d8c2588c43185a1204233865d180e16dc61b41e780024d8c2588451188631042339423180d0746004800126c64ae404e84eb022200140a380310e6104ae0188033005e30a45f1411196e22b6c9ce4003800a051c000936300060444095847d0fb606be3f584f48257130c00093631a4a132c62c814f25223202088c00126c60014054c0c7167a4f14040943c8007051c27787e70f86000c06c80d7167a349467083df06564ce2001c4ef0fda302c0018d24814700042b69405000a051c000800926c6028c6028d3501b24ae46968047005e1cac3a1809d09624a5462384c3000e4be40a780f3025d028e6968047000a000400493631a6a03640a392b90962311c0188110813b00040049363257200142b5856f16de02a4051809d1a7634d460280d90962114462383cf0062100c696804702234a5400386a31921027600080090152028c0028b6f26c64ae42b5856f0962027467a8cf317e630e406c845100620f3c2018cf1008e4a542658c4f0d4631ca04ec00100124d8c258809d0152028c0028b6f257204ac004800126c6001408880d9167a14a4a118bfc813b17d42b585ed0ada06bc5ed8673013904ae000800926c617d42b585ed0ada25543a0896482230024000805d0fe248ec5ff8703190902a608881ff040207ec66b80a91961044667d81fd03f233a466080a989622f6a051c00501a2000400493632572028c05484b12816311a054c005000205942588c46814700145b7800100124d8c95c80a3015212c462240a9800a034401780010ad615bc3af84b10e62011c62040a3800a000400493630bea17b40b2866f2711028600084b100130024353869709760014050802f01a205b40b58d371912343c0a380a9281a309c67b8041014634fc20082010e61028e002800902da1a9c34b80011862102425d8c890152309c03f816b1a1e503467b80d10ad615bc1e78427167214941f38ce519a62c4c65e826f046a429412240a180121a9c34b80011862102425d856b0ade0f3c0e880050ada2ffc600814702de2f9c5fb80a9281a2f845f980410196028459c83e716d62c4c39883f3280a2fea050cbf317fe15ac2b68c05080208043988485013b25843d28950801330c4004856b0ada173400084090ad615bc24283ce801315ac2b78001186210241e784870012001405181470ad615bc0008c3108120f3c21386a70d2e12ec0e8856d0ae216e45d0809d03ce07b4629812b01424e6c84b8b97273a26b40548b5881431a5c004809d0ada15c40f380750d4e483c25d409d8b721a9c34b80011862102425d856b0ade0f3c0e8809d17e22f0c4d4409da76e00140e88ba10012028c0a3856b0ade00046188409079e109c3538697097600f42b68571005e25bc9cd9097172e2dc439580a10e6e08c404e811100fa1cbc884811901f2072415e472f8ad615c40318049038a1e1a2dcc009014607442b5856d14821ce4025804f064e21bc436886918ca001c26585b90e5e) (ReplayFast.packedGroup 6 0x4c24388bd00ce11244b140698d6610ba033c35709f209cc3d7865b2a41004e2438383070e004445e839f049e237444b88c50d6618341588357043a465c8924011890e0e8c1c388d3049e0e8c452848700ce16cc034895d03a61b341cf897302aa252c30986df002a00440098017123222f41c188ed043a11ac27c4069849e0054035949f070e078a033c3a3090e11244ae806b02aa01b42e8801707ca005400880131232093c4528067017e01a449783d90176392a217c3572a31055621783a3120600ec0aa442f923e10bc2154037806e00ec1c8839704c110be033806d0746109c2478011049e02fc45e8039007610bc05d8e1d1bc60b3c1668e3f072238d2217c0bb07460e7c23c89730c3222f435986df0c8e0044033824f017e00f42bf88ed05620d5c10e84f9224a1ebc2178c1d2969165614694328b231b3ca30458d892647f2034c06d002e11241f2806900260e1c2a593488893093c00a801700da0e1c22493f687470e8c2bfc383090f0ecc4c343a3876615fc24383870746256a243c57f0b1a0d442c8824f115623c44a9833b22b6121a2c8c3a3119d15fe2c6839f0b220e1c2bf45918b22165445e858d073e0ecc47a837d043a0e7c1d9898d0c260d4401b803b0c4a0a8c43e82652bc20e7c1d9898d0a2a1474384890c8b2b0ecc12788b1070e225a2c8c2f90b1a0e7c1d989870aff0df43258573049e005400b806b00da189415191810ba61b442bf458d806e00ec417839f0766093c0348013002a01ac4c388bd111a25fc1c3836103c60cdc46c83a312a606b40968ee48aff555c1f193588a4b05946c144eb8aea1702139c21d04e512fe127821d043621fa22fc6e31f611126896842d8a960f8a214c359035a556c98d43b3873e0ecc4bf43eb859e0b346da43d78d8241921d9c7151bbe0ecc21483a30d82254c22f83df07ae1ac41f589350892250a215c24f115510a61d9824f074610ac21488aa8857186431288bd097e147443b4429917a223432286e10432254c1b086190ac606b4216904908522b0442387790856201a214c429086a45142f4442d86c21864401880d0f8220843bd8845048610b4560442b8856090a1d9c3b3120614a43d443b38766242225fc03700760a8c417882d04ca0d4447882172bc1121e01d803d0c3e163424385b32336258a243c03b007a557222fc03700760abc4468375105d0f7e01c803d23490f5e01c803d0932147c25f43bb8932147c288439f807a00e429584b8849f0f5c1dd86e107be093c997839f28061f844a982af12860d44304862f0ac618dc446836d10ee23c410d8fb087bf1ea41ef851f1285112629a927687d70d9443b43df87ae25fc1dd8ddf2312223443b8dbf070223c21ebc3bb12124d7c294897f2326377a1dfc04323c50eee1c48986876714a48c943a3807600f435e861f0b210e7e24c8039007a1ae41cf43a1835a509a1cfc527097d0bc630c91f685c300e401e86c10bae0af635584be85274dac27d427d828a3a9a13dc6db0d820ad49a0424f8d6e189a0f4c2b5065a175a070c5430a8a244206ec04500824bc47778df701ba09ec15e8d7d05c207a43118629217e0a4c7748f2101c23bdc11a8889110e093c2ba8f1908923c3a070c0e129c907a606e92f104fa187c0f482f11e32011477782e101ba09f430f90bf1dd20af46be8431110223fc11a85751dee19a479042f1808a3bbc17080dd04fa187c85f8ee9057a35f497884050cd6199c9ba8ef71e423c3c11a8575110d09f60208df725e209f478c80e3219109f613e8f21049e0bc213ec27d05c20af46be827b01ba01046fb80451dde08242bf85811e1e3ba42188881046a3bdc07082aa85e30b8415e8d7d1112241404c887284fb0b8415e8d7d008a3bbc97890bf05263ba4790824f129a24142ba827d26ea3c3a170c2bd1afa03740228eef25e218c4312862b05263c84170840504fa3c64127890485c3037431586250c6201046fb92f126ea3c3c1708f1901c6123a170d2f1008a3bbc06e86250c560a4c7908631057a35f4127843112090af613d804127ae37da149c209080e16942e8427d880a100c78c84311e1d07a678781df88064dd206ec0411bee01147778285008237dc13e80e31e3203746be80e11dee01c40228eef25e2077c0f181e9247e068c2d385a51dd209947908673046a093c44441df808237dc13e807100e6011477792f118c60a4c0ef81e5218202340624293808248e46fb427da5e201046fb8c63008a3bbc13d827c849f093c32e8ef684fb02fc01280230116023486094ad07c909ee0208df7008a0a14777424f808237dc0228eef25e2318c630824f0caa011477780411bee09f410280e105564bc4318865921923c62127c27d271a169c7df424584de0a420f3c65d07fe47aa0e8c249246904ae34c86930a3e1524ab3932481471044385405180020edc35386970146093c02840f386ea0472028c1110146014409585ed0bfa00041db80c701e60084055852908ad03ce0a886a90ad615c434b80f3023a074495683a105dd04ae0518051025603cc1d181d1a7aa305c0678ce082574efc0518051018e17fc010839f0746210a051c12b00a2000c00083b70ad615b42b881d11946028c14980f3009a013c60880cd192e4ab404e9257261e2522051c001000601440e88ca321ba03e41db86970145)) (q (ReplayFast.packedGroup 6 0x42123cbc2b30f2e497a45bc1d30c8222da45cc0c50186008c03881e2916f087445ac2772a921df23cbcb210f2d22a60e283330e09222e6b9817f1a9521d675a82cd1f7521c61c08ab690d71b8ca38486786da4732410d0bf1042423a431c20f042a0bca422c3f9077920862e194f0816b1f9417782b903c5021604280b49017197c06d8480888b17c42fc8445010a50ea3f2c2b505dd079e0ff81e68fa3082c177475f87022cd219ec8570f620cf4347875e8f9b0e1455a47cb86fe2cd23cacb2915862ac451e47758c7a57723afc293067e1a24af3420384061f92056c085015907760ee85c729a91856444867486df0dbc30a47518c3e19d2340c6e326010ed643e83b48ca71acc329461583824154111862b27e252022bdc0e9091d14b6041815c8a4753142ad44cf8a86048c267862c824b04944b089510a5a24cc30a8985123a148c8ef89068a47148c4be86c50af61f2c81f87388c2b148c4be86df0aca0e1c8eb9557123a235c45482af0706074c30688ef296608744a0926b266a241a296c961024a254448e852d120e479c8e989410b664802296c63f0a4625f436f85650c3210442bd87cd0f961f3c8818821108e1c942d988752b9222ec936852d111515ee30c8680824b25842bd86150a4625f4092880b0fa22474340c8f50a3a21d2316c54320f516d61ae95d68af7241c4b0852312fa184c09287c1108a20343ca877b10062004358857b111616d445d862d1152194c477837f11ae466c2d988f10f49194e019803106ae5402316c0350002094c43a92190a3625046ef8653130916d64b0852312fa184c092880d0ef615ec44586310ae600d41ba862d0b6a22a414d8253043e17343d282af04ce40247f3865f089640522dac52312fa184c0928803207e41bc2da95d711dd18b64b0852312fa184c0928803207e16d4477835d10e916d61bf838311ae261453d891c8af7148c4be802f006614b4121836510e914b610d821911de0e044544523805e00cc01a91d112a2148c483852d0c5a417482188bb06a20db4445904911de185c406821b2289148e8e889510c2a16d44a085232086222c29186bb2a1a4cbca01896d06a20eb42bd45b5a3a2254430a86b9280625b45e28b8d06a221d44458033006a146452987c10ea215f434088b48af700c43af87750af6238c46089790b6a25623bac03111ca24a445b85b512591d7e018887110ce218c43585b58b6a0ac43af457b8c7a1b842b2803311c6086c82687770eea1f044108411122a1d4445c8033006a16d42bd48e3916a23a447587510b6a200c400872511c51d4601980350d6a15f2340c6810cfe00bc018817d27321d4247fc54923b123d60178035291123c61519522824b00cc01a86b10af90046008812491db004455748dd80222e9233cc0110cf12366008954a91a70044aa644538022114a467c01128a1231600894a6917b004484548b180224562455c0111fb90aee00882ba909f004442748a580224bca418c0111061225e0089236911b00448db4889802243e2443c01120712206008911490ff0044888487d802244ba43cc011214100b6008802c80f7004403d48778c8a1d9a439c997133a48044cd486f8246105c24980bb2b7d21b611b915090c308dc1198da6905b099c112822302b9204e0488424900f1ac487447e38dd253623edc6a70d3e1a9434c95088fa747d437b87668f671d2c3d4c49721951e4e1b1922e8f1f0a8ca4b47358c7e1cd2339c63b0ce500160238004848b03341224429843610a2034c2b100d10eb62a383ac8f0f05140ca47678d8e486a313c6cf0c4d1d7e30b879280d711e4035474388ee1d9a3a0c6450f651ce632187d28bab0d4c2ea4067856e019a082c1ef02091cbe31b958c8e571b0492247098d823f6a381c6c11de10bbe36082ee85eb1b0417a40dd80860372250c6c109411ade151836b28911a8e37192528c171b9430546738c224ca2334c1f727f9023e04790aa8cbb0a74a9346278926204a304c6352315175e36092b48bab1ad43c745d1806a504a2e0c60f1f0916e617495788b4f0e040ae425184a245ca002c0d9000915fe1b283611385149624984d324fa1f543f144bf84de3962243c64d22820a7c2f991ac88d707c48fd824488931a4c34c84e686273c542338f1885e71b041794103829e040c189812d02661374866442f87e20ff46e243df856a0f7a215c5c7231d0f7e36d9280876700dc50a8bbb074714645b24037806e147428b89fc85fb251443d851b13050b8601780d50e590ab682981090971093e37682b7268d07a603980710ba901b63628bb080d7104431c846e80cf1b041b782ee807b03340698d52807704f409d9006807300440259174806f277428d8b50802b171433740118022005415685d70d820e44a6b40178bd617ec1344015807600e400b8067002a1ac4309824f11560874892835b006e223201dc0670dee00440f488d90072005c19083b3049e261c455844905fa258a01cc57f11e1005e2bf88f1002200ec01c82ed06ea0d4403380150d62184c25f82e122490056008803b007a005497a8952802b00440f4848712a60044360824f002a005c01d803d00d601b42c7861f0baa4fdc1ef83e2873f3c942928e6e85c3145417041559ade05fc6a24067873e25fa009c3e32b7500461cf897f090e0e0c47880110856) (q (ReplayFast.packedGroup 6 0x7e47c14c139826316a4f8cc731207240c4f2853f13e131ce4fc8a010a6627ba637c7c718db31b429c853516e531b65bd853f173131ae9658f771e6a05b46c74c4781b2032c7284c31988e39e46188e6a988f31ac62381671e6531ae6358e8318623aca635cc471ec131960a281391dfd30ce7bb8f3502d239ea613d23f03d60ae41774c1d984e30746194c6384162302630d17317ed31767598ea905923a4a210c4212851316e6b2816d1d71308e61188391afe05cc7354c5982ee360a460c8c10395068e01181a3108505560b6815498af4f245ab4c0181f24a7246ecc0111b911b62368fa698ab147c0b04b298506412a4a9c953139129ce0b2815494a72ca45394997932e294a594cb2922263bda236cf9f08da3862615ce7518563cba612cf8d1df205fc7184be7984a2f9a629c631011d313e71d817f1e05312632c865f1fcd24b649683a4988f05d46188f28984b309474c82c91d1d20e641c8c2302da35624cbc0d7132d31160b981751b0d310e73e81711b212b6e318826693532b6c4d4499993323cba620c9df08f227b261ec0c511720094aed4c339b3605dc7cb4be1a8ea197c6194b3d982e3cca4b9cb3d0cb625ca557c65b17c12596557865b12c930e635992768b23124c2c84c37987230da5d2cba51e5530d64948c3d133230d2619cc331e5d30fe12a94789873197c61c4c3398663db261ec65f125130e632c8ff6986f3fbc32d902c986b197c7974c2398463cca619c1691ce91d0e9be87430cb63382618c16902de39ca60dc4a5221d08be15b822e982f305c60d8f60985305dc6bf4c1782de305a60ec16f02da36f25f7cbef185205b40b48d5e9673307459c4c2d9cfa05946c84c2b82ca36225f8cbf11bcd30a66d881651d3d230685d88c105d9309e7d0901102d6372215dc2bb217504c607b8130984b2f9c16782cb1f550bce15c82f2923f247c76a4c23907239e2404c8091f5253247354c1f9b0a059473845d19e4a3cac7938f2d03fa174260ed47f1b86059475b4c1b82da361a60bc16b1b19305650a89d706ae26fa609c16502d2371a5f7cf8917de39fa608cff11c5206147794c0b828a435212bc5ed0bfe09a2124c24904ae181a603c5ed0bfe099a600c01902b9110622080aa97f717c492e4bf98bd653ca5fbcbfb17ee2fe46ad81771d112fee5fd816b02ce05bc6b44bfb9f3205a40b68d6297f305d47c98d9e97ef365c7c98e8296733e7474681711b452c8632a938684b72c8459c424b8496096a5f9c63108b92fc60b281691aa52fbe0b98d92971318dc5c44be79f5a3f441668e9a8d6b1ad42bb951710050ed61da802c97cb5104a1f4be383063dba5e5cbe317963abc1668fb697c72f2c16582c91d212f8674e8fd3059a3eba5edd58b17a12f2e7d98ea5059e3fea5acc047008a010470f4a5d80f2072a18aca5d06292ce65ac8e5f02763a0252ec0d716710c5659c80db01a6366a162c031006600bc6ae41a5a93e426c0d283150589296e92b8a5d14b52f0e000826117e2336c67488f1195d0af634d82bc978307f40f88e94974b380c0bf8ecc9743060c6f543ff81b20ffc8b14b7580862dd256dc0d715b526a64d48ada964304fc5904b9783ee07f47be49a981b626a25bac047008a3baa5b5c04316d50816026820500f52dbe0208df485eb48fc17a95b296d701046f64979840225e213ec94904f90bd615c82f496b3050409f81371db5222e4458d92968f06ec19982ec967b36cc32c8dae96732ce406880d91b5d2ce66c980d51f0d294e5298e110192364a594c17f030238ba590c1450272398256dd2bf257a38a2557cea10cb23a72087c401021d13d620084f494e7384476c81851f15294e06880cb1a9529264c186551bbe262a4f3c2fb27f5278e7308e8102fe376a4e1c1fd028226aa4c3c13f130d26b66ea8e6b02fe39724d5d251052126a60668e16934f112ca03499b809e100c03d49999c0e05fc7684997819a034c6a34865808621924c6c18302fe39a24c3c143026e3b7a4bfc139028e39924bcc40121a925ce32f8dca92cb197c75e4963806a485a22dc5ed0bfa116a4b0c6c105be1ab24aec95d12c207fc0f88fc492c325747de81f51fb125760f9820103fa3f024adc4d50fb5133e36384ce90133ea40b5880892b31b5c27349559bf23b0c0c28f3492a7279c8cd89a68b9f074c2a083d90b9d25462e68407280a51a24a6c6c10ada1b6498e487f90fe42c227dc4930a6e13ea16dc6c105b5181630285fb0a9255aa2e7c0bb0c8e21342e7879b0bce55ea4a5c27f213925260a1814702923a024a1c587204a501a3d4c7a9283d114622892d0926b03fca2c492fa19a4d0a087c4cb01ea043a496c0752a2121ce4398998925337f4792817f1d8d1cce2d190512bbd165e2cb8732923f3ccc0bf8e0a904f3d6473d82cd1e7d149e29388270be250a248ac3fd09e9195e2c393228c171fe43fe87cf0ef243f421c82410cae182a486c04d041201ea19ec35528ca0cf2475c6c92425218643088ea921305c40b58e8a920f02ec38549058a7a15144f249038a6a14e44f148f59b823ad40b28f9a91e308ec2ba8a5a91df01cc03c82aa91d73edc11a8dbc91d3196c7f848d786b2235a472c3f32529238e76b817f1c19235e10d861d08bd0a0e14191b10c0d108e24291e888431084211802c91830ae40e248bb882e) (ReplayFast.packedGroup 6 0x1c44a9592350162115434b8ca723921e7a0d1c1a303c5367e6cf8f509b73146c7b04db79892405432d8fde9b6b292c5328a2d14aa299c52285391a5936c66ef82af24622f220f2c1a303c9202e3ef880a9b5f19dc33a84070c920f926d5c2232469369e1c988089b4b125c202840909c21a4c8d24da3879a1af425e4da198524d12518ca311e611dbe0f8826f048a075c3b78788985b30b479b4a5f8be6461251bca23146e074c52f4d5ba6be356a6b2c4971ac9139e7c7816d1b6d12de27381df096d367e6c281711ce13676761816b1add366e2d287009b2f3a8c6da81731ff9365676081711ba1364e0b681691a8502160748084911b139461486ab1119305e3648c16959f033406d8e3e958f054cae7498789c6139436b83e486931bb41a4477f8efe261a2f8c5fd0be12af655e8ac7159d28965128f2298531a4c34c84e4897f12fc7e74c178d8a2c0259ecb3d182e30a47944d9187fa0fc48114d1d9a3a05bc0b48e629a3b554c7844987930e347409e8e5e824f125c093913a946339dc0b28d8a944b39b40b28d80929335ac7ae413f827e25246c8479f8f3e28c45124ce9828e33a26c8cf8f1ae705040a28e86966307fca5d43eb808601046f9423587d608d479d41a183420d3a0d1c19f034518be598862e8387083c0e14d6b9e5e059c73a4d1f9a3e3d926b4c4972a7e530a6b2d3ab09c9358e1fe9294959f2af45674d61829211ae066846a9abf16cc3928adc8c5f088c3178bf917f6181a6aec49909752d4e80c84cb1e15074607381d108a92b160a891ec8c2f050c7314243835a185c1214a7f9b3a05cc7434a6b9d7e3e940b28dcc94b3086c8389104874329545d783a116a129365738365145928961ae8a24947f29fc1b1835d14d51e7e518879f158928c61af835506c628fa2bfcb5314b11336526857f06c628c2263c4c7099a3c1a6adc0af2aea02c26a9cdab1f0605b47ea4d479e4a3d2c0b68d829a8335047548f9102ca36e26a0cd9502d205b46b04d3fa71e15625a9c09916a51a062b286410d012bae3638aea9a7b5794ae44d298d662b4a2cbc3d90b2d2f6e10c84170dc62f6c343868b208a54ea5edc4170dc6468ca6887f90d0a4262435c67d10d52f5e242862308b92bae3648af6949b2bac1af8a6894532b3c1af8a4c91af0d941b18a2890472ba43598bdc8c23104c10c88228c17184410d8d290a32104c04c860a89ff104c46b835909fd10a652a8429175d2c3620b8413161913fe33e84fe945f2f6c5eb479f86aa0d6451745e58d3e12f2181c2b324b2454c181400f801e1e7a27fc68b0d0a1a342f284fe885701ec444842a9a430d7428e8d209a73403c80584c91e0934de574860d24312af61b1835d15792afe1ae8abe9a6741a43ba4d31882e43ecab94d2d8d660bc21e1c49b078534ae20087308bcb1b942f24d29892651f2692d10b0e4905f6085817c929b1bac24c894c983f307c7934d2398263e7a690c5d92419347e73e81671e6d329e9e38c9c9357193414e945c906f329c41b490983fa26aa43ac8751ffd23d647a89091b42059c6b54513a3b24b4405580870a2517c637585f10bf21074a3d4ae195c243425adc07f16b534763bf89871d0d346e151951491831b04671950888b700041db845a85af54e489841cb91820b5c0e54d19806200bc6b143eb9ac60fac6d24d13841e2302436c1fd10d90a563c682948b97172c2e4807a84f346c4335866504f1343e25c84092495341e205890c9a0710041fe902c99ff3f94722826f1f9933e602280411c450c5e0808317026902b633280ac99ef26346f44cf590fa0f0c0164cf3844655fa678c6b70546501c33b4cef8c9233b6971867691bb03e446e4cd199a2405a4bcc9791e3d24b685790a71259318e1238c6299d304f467443af897244c41d7938e963303a458c931299d3052476d4ce7828a04e477e4b19a46a113a056c66b054602b24eac69f096d270624c903b29b90d4e4ec89c106a6268a4cfc9d514260d6c4cf49cb8d8e1b244e54ae3943215fc4d24ac786aa2c624edc9db158e0d7457549bd95c626f4509835713a9339607492d099c71b0498e4ce1841601ea4bcc14912f1337e34f831e99b704ec76f4331839a497a197c331065e01ea512c365144926d61ad83611369334e2f9828894ff26c4a988a7e99a340342658f08999b507c5314ccb844200b2664c0f929fd02b607480ac972f0e7c5cb81fd183d330e4a591cb0ce92fc65f88e18997f3cd493f8e7a997b17d42f683fb0cdd32ee325945c996f077ca659404995f3b246ff817f1e4d291e00d80190092012c0af8a46995317c42fc8674887f10fc33a4ca7a0a24a6a650c0232a1532067808c811e3a05fc72b4ba18f860f724aacf2d1c0a05fc76748e392aa238c0c08ba0981f323c0c18c0e984f03fc94e4a639c26521239ac6e30e6920e65318c2684fb063c41c413f827e09f248ac1471229327e29d951a991b0224a9b424583e209125a3c6cb225125fe29d95c288c304dc230494386ea2d1a3bfc13f12fd18061078942888b1804222441b883653ba0e0c1c10efd11ae022846a8b571b5c2d54c898c9a5492351c6470d45079e06d81e6918b1b044624c818302060c6fa4c7d808e01047234c7b9a8e05cc6eb4c7387e2435a62dc7b7162923a67fc88e9205d25ce61b896502e625ca5cbcb971ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34b45b345d78fd6459a2bac0010dda1c248f6456f8ade104c3b384fd15f249bc58f45718a3e153c2af456f8ece2d322b6ccf7290515ae044930c8a67252c4cc4525847632fa231cf4908c6347c61f8c2c88c719647a48949187e30aa22dcf2903023b2a1fdcb6708f22e4a1f7cb3724b22c221f3cb1708f22c421dcc743142d0cae36389f4864f15145b94317a90208ba11dd4230476238a12bc9a913322e9461a83f71c4508ee09994a9026907ee1ac860a83df0c5c2eb4111829235ca054c36b19e500d601a85dc81430adc476409d8596270a04bc8a903910206299852480a31b2ca33401187e62192005c6c70fa500266308c30800f2e8438e4001801214ac005800100ca1a742fa85570aa61c4c65e8a49000d002e000851f148d001e1938e17009e012c2b5856d1262253c4af87a5000d000e596899d06b62832000c0110aae154400180ef0222002c24582a32a2622246068b6d02960002005c0110bda1a5c00586ff000602742fa869d0aa21c4c04b8e550a3e1e72005c3930005000604e8001006a15b402880a92592002c520832b0e9a32b45d194b7256d000e00885570222000c70983a50022155c08880030bda02841f785f50ce2384c2a88e550a3e490ca0f83e6800717d434e85510e26025c2ab8001006a0edc2ff856b0bda15b434b85cd0102000c0fd86ff04ce0e949df8bc314b607bc6ef8b270ade28bc69d8c0507f2051c11b889322c507ee29585f50d3a1544389856d0ad6173404b81fb0a4239543ce41fb8ada15ac2e685570aa202042fa869d0e260e445b68003012e000401a81fb05d22c4c6ef89b316ca28bc4c083b90fbd07ee2fa869d0e26025c9d58d6500161d3423140818bfe17b4089808104c64efc1d240818226042404090dd06ea4eac47141f59bbe2d92008c52b002107be2b5857513650046008839b16e100460f785fd022225bc00893ab16e2303470e40118abe07bc2fe86a7022225bc603801106fe46e20f7c6a708b617f400085f50bda07bc0888b7103ea30340fd83fb0cde4e2412b8d35180a330411d843113290fee5b88c0d0d520fea0fdcb71181a2de43548bff03f60fee1fd8077215e13ae1cb82ee83f700042fa85ed0cde23c412b816b17fa30145f681fb09d5095e22d8001076e15ac2b68b2b0aea345c62b8b5483eb2dc45bc80511956000401a85f50bfe17b42b6857104ae4efc8598c4d0f4e1d8c33781f527121f7e3988d3a8f4f31345bc80511956000401a8bff0ec607d439847638bea15ac2b6945f0b9915be2b6856b0b9a05ac5568c0483df2de402886a70bfa32ac00083b70bfe1aa42b5856d0ae238ec1a78c790ade1d8c9648a41189a1f7c2e68655133e572c0f78c4b274e07e43d3499f8ada15ac35385fd1c761f7c2e685f528bd1f7e2fa85ed0cde4e2464847639c7617fc354834f18f20e5c2b747439bbe28522b7c5f50bfe15ac2f6856d0cea099c2e6856e8d4f17f4088856b0ae21a9c9d5896f16e24ab470e46a7822217f42fa86a90ad617b42b8805116f22dc4956874325920bbc5208c4d0d4e19bc5f546a78ad615b41fd85cd00ee1a9c08e852900424fba3a1c39716e11a9e2fa85ed0a52536a0f7c6a703de06543b187c9090232e2353c001006a01748b187df0902328a2b7c743133d0f9e353869d09ca2de40288001006a15b42b783e728862c4c9ce874d252a321241ec43110792fae6558001006a15ac2b685cd195a0abc3988d2f0cb234ea2fec39316e100462fe85ff0022252c0494b718bea15ac2f6856d0cea17343a182ae8aeb000465a85751a2d07d65b8820103ea33125b8ccfb03e63352195cc2106562dc2478c257000215ac47840038006325c0698bea87df0fbc0004c4b800200d48b18c6683df324c0f78c949627335c58981f719612de65bc8c4a96db32645b68ca49843011c0208c20995700041fb83f91a5d327610782ee91e3324c64e8beb11e232aa5ffcbff194932660a481471931335e5898cd6999f197c14c4c4b994a04f46254c4d808a010c6264bff97fe05ac6854cb9999e07bc65c4e3ba7e6319a71ac0ff0a5938c636091a483a3039c0e88a109c5303a42268a109c4724a46578ba503fa051401a91ea89cf139c8034e1d865a1f92709c5f50bda384c3384e1780ca018caea4e13a0ae19d2701ca6701322d9a179d23f05e6078a3a8c64b1a4d198e331959688c3192c3a8443f8c4610fc303432388c24c1c1914461935a29cc2308ec29bdb187c31192e1271e19da664c2a90bf617cc44485cb0cde1024a784c4f8bf6180c2f98cc88ba3096c4cb85d0828b05146274323983e096c4d6832314e60bec7614deb90fa12ea6c9c6eb215105d661b817512c931ee25991ec8f572fe41308bfb0f56071a627c13b02923b7a514c04700863b3a048c0910a12057a513ca2906c60d9451347b9989e3e5223fc7b908fd2fc65f88d9318f5339e9af8ce69baf20242818bf69b9b3ca47658dcb82fe38026e3c0c52aea030a653cca71ee5349e33b92f70ce90fbe1f783f91a4d31166228e729b33188c8304d238cee19242e94c139a46304c74281731b3113ce09f8a3107fa13ca674c1fd03ee3ce2673c6b9242a488a66dcce919ce336c7c74dc581f214b26dfcf5f1e6205ac6c54da78736369a2f2c6930bc917464d68a730ba1329e6c5816d1e6111563748c31070e) (ReplayFast.packedGroup 6 0x1e9425e849b12b60f8c0ab8a290b62222445c82568f4b0004255941f0a661ab40598041114a2e944cc8257086251e46c3476780da01a42af85492aae0e0c0b08389264219543b3867728f20e4c3d247678b66058430c85310a2a1d9c35786c109661af437d837d1072252405d898e8ecf16cc0b085310a2a1d9c41c894b01760e1c348864b0dd21c3c29984bd0d56256c4c7837d07260b1c4318d2700e602c40618c1f144a07cc191498f9012508c7004533800212aca0f86ad114a0e9484e94790a662e944a7c4311a99229616e837c8ecf192c32a861f08c21724a6d88a50ece0df43d2cdbf0f4a3d724a5c949100e2a74554920115292526423883f0ff61fcc34b8a930e4a2a7a036c51f00d9093e53d8783158101b62af806d00d214542a78a150a6246ac127887190e2517c4d5864911db27744fe89eb13ae26bc50586190aca571a127c531049e219447689fd13d62684ad888f18c862f6a476c9e111da27ba127c2a3049e19da476c619134a22ec8be8a07134a2804209948f0ff213f245dc61f265a2f348a08a0f13a626bc454c56503a60864935489393ea2d7c4f5487193fa21ae4eb907f1341219630d861913290d864d08361137d1d8e4ee89fd238627d22b8c9b513260d5c4c74325900e1bec35989b880db15c4034851500d9093e15184970d6e0dac1d2824f06491afe15194810d6e0dac33b8325074901b600084970abe151c8d585310ec601b41a886bf0c4a517c1519545228217dc33b83a5049e0c941c7830506161284224802b1b5d1afe24b817d00022eec532835917224f2c1af86ed22362b9c1ef885714f62c1a0bec00106c60d741b28a55149628f452693cb07021c2488d8a1f0d8653f2036c53102fa1894a2f82a32282192433b85b300da1afa41ecb7d16862a3c20990f525351afe5dd8b910d7e2f42036c06d16a22d045ae86bf9a664f2a036c6190d7e1044415806d17622a8c94d856510aa55443fd8b2323360dfc57d46bf96f620e469686bf159905f60be823c8eab446c42b953a847b00045dd8a6516ca2e444c0897d082e4f2c04c861d0ff21ff488d91770f9e1de43aa90fd10ae10e40bd91bf14f6064459a8b070dda0f7c5e68ae7047a2f1a0bec5310002125c0be8b511682291484193cb237e446c588884910ae20d453d86af20c62bca0bec17d2282187c41c8643105629545d78563100e211ca488381164520e65bd8b810d620bc20bec6190f3a190c208817d1056295410c8839106a19ec33e95ac9073211c41f9099207e1a1494d482b85e219fc33d94d082fb2a8c50f817d27951e7630c8a4b16f62a34209864504321aa41784763892e157c2a3876306a208bc15195450cee0e9412789db064b0dfca128ac72841093e1728e30845f151c8d584cd045e2e545b48bbf14d2104430e866f064a1fe41c0824f157252bc5ea422f80021b041a8849706ca1e74527822f0702093c83182b7144620e451b94570176383c0b58d488ec7151c4158531177a2f745b3866f1a5a446c57488492abe1d8a11ec1ad1562523c0f3823c9057151c2988bbd14ce2f745b3866f02fb0bc404c87fd0d5e1d540be91a48fbf2adc59b8b931a422d9a04bc00106fe0da438482b726161b741a7932d012d1f4e5d68537177d1e9e66688f486b32cd41ac8a648f4b361c7ad883d1e511e761b291688ecf046c6d34763900e2f223a6c4fd1056104c5a64097812e13ac52f47438a3e153a0d0c6b705460dac11181a107491c4e08d81568dff133417846a98cfe21aa034c2af0a3e145403486a913fe0ee42af854b13da31044fb95730ff21f541c4925b13611aa628f89fd0772157c298854b13ba27ac4fa847923861fe43ea925b0d4f0e244d7469d85f2048c8998ee28d2f13ec9e584fd08262cea337c531279613f42098b4487f721442098ba680d3147c0348bbb0abe14c428f851507f6152c2ff8161067b000459a8bdd16ca2e449ec841308f249bc19e8c83160e0f7c57345ff97ba2d945c893d908f21fe43ea925b07022ad21fdc55f0a2a0fec2ff853107120e1c305cb3517522c1c8768ab48bff14541c183fb97ba18dc3b38ba880d301a41fd45fd8e2a2ef21fdc51f0a2a183438a8b51177a2dec31c841108f20fec0b08b2306ba3d7463f85fd14aa0dd456a86b3223e0e2455145fd882218e430686df14b10fee38a8383177901a638a80010abe14c428f851500d2125c2a583e702c217b459b83fb0db60d746418ce30bb90f9e1fd8b9327961fe43ea925b10e101a62af851f0a2a17fc305838302c2157c30685310bfa0e241f38a85162201a456443e78c1a104cad283e7163a2c5c5618d6b0d6653da2fec55f0a621b042fe84bd070e1f6a305c5310a2a182c2f68b6717562cdc1ae81fb0bba299c1ba89748c171454298898513122d9c5d58493238634f43fc87f715d21f3c3cc86c125820da41c0837f056e42ec25e889703de2adc5848321072e2a5c3bf81230c4e1b3c18089a92ae2073e0e787308bff157c298851f0a9e0e0c0b0941f0a2a17f630683870bfa2c445a0835d117517f620984fd0ffa43f42ff92630bfa2c722ffc4130c1a569457645fd8246498c1f38ed08b2f183436f85fd16962d745a084fb0d96105c2cb87f88bfb104c27e860d0dbe1fe488d88492b922b3456e8ad30beb1b2c2cb45ed961249a459b45dd95d2)) (q (ReplayFast.packedGroup 6 0x27644f684fb0ff21ff43e790fd0b82284c990838713460d0c4e8417da44e12bc254851f070e07ac4fa853113d627f43b18a0b139e124c3fb86cb24e904fe1c1809780d2025c2af851f0a2a14c41dc88711429025e0098069027e157c25784a90a3e14542988097142e0a5c00083b713da277c83189d114f621543e785c11426190c4ff853105e60e044d1817d135d0a5e28a851f142e0ee429882f3070221944d7864513fa26845ed89ea812f28541dc82f3012e27f44ee89f5137e0d8461c413f827e157a12bc6c9139d04fe000813f0a3e443ca1685310dda004c25784a900d214541bf838106960d344d786ad0d861d0c26e84d912b2204c1dc82f304ae19dc145933704d60a5c322917b10a2446442082db10ca0b5216dc9ff27b227b216ac36106490a5e8d58a1910ca0a5a12bc0010dda46ac2d992e1263e198c33a863305aa45ec42a88510ff644644a993d904ae27fa16aca1913c227bc4d2886511750a5e4f08a0113a626943088a0e827f147c887801300d212c4036836907ae501c1cb8677077101a6034813f03a3152c2af413f8abe01a41c382d5027e074403441e997a20f645d441d18a62147c28a838900e504fe034801305aa0e1c8dc9227095e12a425881eb03d24c840e8880906fa00046158a3107fa2024374870f1b4e0e4416d88c1062a2e5c09f82c514521cc20f5c6d10c9e426c2d894c7071248820f4d1b90a62147c1db851503d20a5c15741e980021ba425484af09621c3c1c488c10d5a0ae40f581e908c60aba0f4c2c70816411c0f4920303da250c06180b10646289216ac38300d10a5e2cb8b7b16a22b542e091072b91069e36b8b2c834b00041d28305071d05f630e8bda80d301a42af41038fba4a4a034c001002601a40be91b9096212a42578743020626aca2f82a30bee32dc1c7831d2b01040e08185ef0bee536c6d38674820700042618655034a0e3c136864d053e069c33b8025078218040578809185628c41cf831506fa0ff416a82970f121fac27784f302061dfa16ac1ed19d2349c16a9346834b00041ef837d101251e418283a482fb01a400985150a3e12a4257817d0e86069400090630a620e0418b82f5054633b435b4317aa3e4cb436b83cf03be00acadd42f5982e20f41178a57154a2bf486f8bb2845f54a441e822f14ed069629883b7177e2e540d2866f13561fe43fe8ab90faa1d7405d927d031a0f4408f82a30d6e256467641a596d2069430e8a6882fb004c034817d0e8508be83493ca82fb000425484af20c612c428f8515045e0e040be82f3a8be0a8c67786b682fb14c428a817d05ea0bcc1b4831710110bd62988515221e069c17a82f385e6569c12b42f385e636d430d88f10f3a2d0217ac36900da0f5c3009366845f0edc11786bf177a2d9c701866f0c324a5a117d10f034e33c4298822f17262ef45b38ab714ce104430c82f10c8e086435442f3954629bc6968a8484af295456a8aa32b0e2b020d3c29f1bda4502034c0690abe069c298851f02c2145412b82af067a2eea12bc5310a2a2f741578bbb0c6e1d3488d88572bbe2ea20d3c1a70abd08e687f87d2834f08e428f85150bfe2eea0d2cb69177e29a433784130132439a034c0690abd04be07f921d267a04ba034c0690026147c2588ddf055e46e428a846325b2069429885fd166e19bc1ae911b0bba574c3818a66834b14c42f685fc80d301a4009406d86d21caa034c51f0abe08e42fe82390962145438a866f0ff2446c3e7884916ce183490c83b7082610dc21d809515d20da41eb92d90cb22ce2009c06d00d2157c2a48013034a27fc4f685152aae27dcab987fd21fa0e1c99089d113460d0c1c189d8834b004c03680690abe15241c189fd0abe14c428a932110d503c60e980518d1e0142009c06900da004c2af85490a62555c28a838707120e0c03940b597362df45d98afd154a2c9415985ce80e7182c5dd4013816a000403680690abe1524298864b2aae1ba428a838726420e0c0b081a7071206945a086d105e6095c05d80f1142202bc03980250046004a078c2f50cee0e942e385c506fa4b0409a871300f630f407842f5a13a0e4c7004257943a2a0c83f8a78834b07440d38b41034a2a120d3c36506ba28e20d2c0bb02c20e1c12b8ca914be19dc9778691034e069406141a7834e0e4470041a781260e941be92c1026a0ed42e882b905d2069a12bc28b04ae2bc45a78273161d095e8208b1083a3000432586e903a228440d2c07300e21d4205ac06d00d2157c2a493210706058405a81a52aae157c2a4932102c20bcc28a825685e70e1c32586d107120e441cb86770b8a118417984bd08aa126c17a95da88c30e4436084b308ab115440442f389562b1c16c909a84af4c8412b82a986ca0d7451e4257aaae0e1c2af933f0a924c84298838902c220e49b385b3281e252c03980bb0162030c5d289990722253a0d2c64b0c3e11848f085c929b60aa41ce9513101102d603680690abe15241c1816126420e1caab80b506a20d941ae879f074a28ec51981ef28f2048c6ce40b580d201b4374864b0abe1524990838302c20bcc1c483870a62555c3b386d1265a20e412b8677293e0a9ca3c839310422b8405a8da7004e12ac0d242f380021b04259837d101207441d242578b8a171c12b80bb0a6612f44c7849b06fa0f8c17985b084af) (ReplayFast.packedGroup 6 0x28e28f80a2841b07f48b083288213150c19340a3802604fc00580a313fa14545de837f17322dec59186c706ba4e0c39c40ad841a0582051c9fd01464cfc242848d0aa20c5c056823b11c6093c5c180c0815b4374853839118de23d2051c0a3090a154408480ad02c22dec2a28b9915f6048c03440ad8aa212141068283015a0dac089824f283e0e048e588e2815b08343769425074a02b4151824f266e12cc13583a115a90a0e1b4889705a90836376910f012e204c1a6833681471214246855122aa490c106838f0212028c5bd864317322b543998b2281472bac33086670cda1214245848d0aa211dc36088d90226093c255811b05ba10ac48686dd03f6180c14480b316a22dec63780a2849f31bc65f41098f8e0422106c6610cce1bb41a284630bba40f409a88e283bb472c1438282835f57243c18a7a834f377c5de413f9bbe002c28f85fd177104265ce8aff024601a486e816122661a746be857f02d60dac7854097868e0e92034c525283e3b5a005c069142a14a404b84f700d2004c2a885150016285c1dc81090db644ec09488b103ba0e14476410989ee24144f582572af9002e08489f513d6275c321800a821313dc4f8816108ee27844fc86190926566479a8f7521261fe40a380d10f9e0654ab881af0ec1025e03480130aa214541dc848d0916025c24b837f05aa285c084836b0d6e0a8c05483a523fe083414b410993d6273c4df824f1341025e23b80970656224a04bc9e113de27e4acc87f90faa496cad840698a5217b403484f7012e004c2a8851502c204fc24b856f091a122c0d386db2276138409488b103ba0f941c28025239604242ff41a789ee05845b2853d0826323c79a84fd071e1ff488d864d21fa215c21b8775197e363c227816b227646fc0d3456f892e13dc0b0856f0db644ec2708405091e15ec07185ff8a7a07ac2278cbe8adf2d9429e841309fa2e4488d864310ae41ec16d8b02827f13dc87f874d2236215c3fe90fd172204fc32183850add17b604b8bdc800300046c945dd80024bea2ebc0010cc502160008084887f000421f45d1800231ea2cbc001189d0d2600083488a67000456244f3800247b20e5c00103950c76000831c84f3000413c44dd80022582056c00101590926000824889b3000458c44d78002338a256c00118c512a600094fe89370004629446380022ca2125c00104951186000887e850700041414455800224ba227c0010f511116000844488870004221443b80021eca114c0010451091e0008246887300043f1427b800209ea21bc00114210f9e0008c8887c3000486343df8002534a1e0c00128610e7e000944a86c30004256433d80021c2202dc00100b50c160008304866f00049a943258002135a191c00121990bd6000844e81f7000407d423d80022172047c001011d08be000860683f700043564069812e004c2a881fb00d2000400985150aa213dc37686e30a7a0c8c24b837f05aa08bc36b86491aca38a447a80a906a208f2117c53d09ee305c17a406986fe13dc28a8323092e14f411780690dae359427083e1091e566c2bd807100de0cdc1d29243197d08be000853d0dda13dc1c082b725021b0c117432386fe14f427b8aeb05eb0e04117406980d214f417a8b61160a104c47542f58a7a0b6c428911909fa104c0fa42db8c6e41ec58341fb812e004c23b8515172a4f2c3fc87d524b60e0455c40978a52025a0e8c1dd1161025e27b80130aa211dc28a809702c2074429e8f35167e2c445868b170c3213f43fc87cf087205ac41541d1800213dc0e88497012e058400985510a2a07ec36d8385239607ac67188230fbd0a5e01c954083f72cdc5848b9306ba498c29d908283a3004c2a884f7012e05843e38f751e6a051c23b85150d2e1fe488d87cf1092074432a8b670e2e3f842eb885a83a3074414b41eb981e31a20e8c2af166e2eac5b3835d03f63d8c1ba8a66812f004c28a809703a2125c23b853d0e2a0abc1bf82d505b62d045da81ea85b7186420984fd0ff2446c3e788490872572404a8099015228b216ac0010916123416a870883a3025c23b851503a20bd416d8b4527961fe43ea925b07022a1a16dc61908260b6c29d8ad12432211c3e78439012a02640548a4e85b7104c41184fd05e21fe41b187d505b50bd628a8297107e1fcc9e582f483a3000424b847707021c240e8848d09160b5616a831786660cd445841d183a20f9c5b141d183a214ec17ac3e7171d074620984fd0ff21f541f38b8f24b62aca04bc51503a214f434b911b10ae025a0f5cb4114f62bca04bc53d06fe0e0457580972a762bd20e8c4f70f8e11dc28a86970ff2446c3e7884903a20a5c4118b670c32104c21c86ff012a02a20e8c0010a2a13dc3e386970ff21f54376855108ee0dfc1b4838103a21c2436e82f503d61234245864905aa38a419990c311e90bd65bb925b15350b6e568925b15bd0b561b4806d074a4c5c08d8ce083d713ec88d8849052e07ac58442979a6e2d8cae48ae483d70da4157812309f61ff43ae8537092618345b38413212656fc04a8189016605ac3d341d18956225c86e88f4802714a4009417d84ae4a6a078c0f10b9d04fe29e952922f61a2459a90e11569025e3648a7b25362a32034c6370c7a2f3a009c09703a2004c04b8069027e147c1db85150abe05f44ef89ff13ee))) (q (q (ReplayFast.packedGroup 6 0x17fe29d8acc8bdb13a456182b30b53499c4df45998aa6028a27fc4e31852125caa19224896f1ae429791d10dce434c2cc844f0a561ae42a586210a62149c25b86c30dae25b42d48b892806410c5e286fd1ab617b41a085ff166e2d9c27f8a668bff45ec1ca839310aa21446a39177209e2ab42d187948bdb2c8c5de907514a916a629586b90c420aba2ccc96d21a6042c4eb852b0d72474437e8b8d0d76280c4d085d5068112de24b84b686930d24254432791c6113c19345919e6a3d8c0b3816b1cf6363c22792cb11c513fe28c84fe86c303fc92042df85be0d822c6c14d12de16a4096457f8d2627522bdc3fd02921cb22b8c6492ac915be4828a010a7627ba16ec2dd03f513f6206890c89e7125c68744f1814613cc434437b81f2022462d815e868b140c07c8a9686270c4c6fb433b8332065c03d42a5891a0a92134c91f068e51ca12cc53d0311020636680808027004c2b0424984321cd2040c64103a61662039c39b015a111c13480ad07260e0c1cd80a30ac20584039905d06f6410c9898b3c80e70e0c1348249070e14c41c4825901020a2c5dd8b91156a2854039897f02de4102139c79f06890966134808104e609641ae89fc84b309cc12c808107120a2c278877d209e0cec55144f1954649ec5bd42738102096415980ad07120e6c145827324b21ec488d8447044214c484186f109e241042c88b7289e32a349a78a9884e702b41cd8273088f152c1104273815a0e6c051808104b20e4c1c4838707060e6c84e83570dee1bcc216835d04e510b6367858c84e709cc1f4c161123d09ce0f789b684b30e1c1c48081073602b4110854b0a6209a41458a7515f62bdc57a821d09260962134c5490491096693084170fea1df2123c549044106e629d84172b8102061c3838315da02b41c98389070e0e0c1cd827303720204596912d213a0a8c1459557014615241238161123e1bdc58e82590246314212cca7d147a2c5c59182190c361a8a040c383071206e4124870f0b261b34aab959314fa2c7412c8b171646048c05d8080849302b41cd8220837302b41cd81b90443028c2ae41b9870606e41c3908d07360e2405684fd23960882123c96f0a96028c8998c3113ad08862a583e9165a29f412c8b1703a602ec70f41b987360e1c1c48393072e02b489681b9298e527c868822109fa10141234221805623bc21641b987360e24056856f04260e6c05681b9088e13f20dcc39b070e0e241c980ad09fa193c374840d09e2091c9fb81b90442021413442478c9e44b4374959b0a96028c85c92270492091ca4c456fa0b213f6051856085570e0c59a427387260e0ca018b34815b0e0c479839707260e241c3839b04e6236c5c5806505160aac1ab835b06ba26bc10e8967117e224405682af21b2182493689568557017c031856f09fa0aac457456f80be018c4b482ab8d721c7c94482aa89fb087415981d30c8213f43be904f21c109ce1c4828b0ade09cc456456f870e0a2c1c4889900960e6c1c9804914c615244649041119909ce10e8b8b04e60cec3d7878124c2245a292c55300d113f68c883a489e7012c8d44323864604d224ac21d2102421c8ea43bf86ba420c10d95d321e6446cae242778a76105c32380bb25160874820897f0f5e1ec426080d70f021f543ad849504ee327c92d818d03e20fc409c83be898f19248bf95950ce10ebe458861486f74d7c1bd86d1265e1b9c29586bb242a1ae4a0183950ac2531427983ae86f7282c1bd8387139d0dee35384fd098e0acc99782af13420de45c6837b20fa1abc4df8b211406466c40a880510220b248e244fd898e4cbc1c489af04360abc14682730c120d4483e8a02898f0e0c4eb412b8a922c54095851f086f23746ae4359854620bc85e843685530aa41ac44b38d2a1a9425d4463956a11366ef8ab687430d746dc4353844a332a1a2c57106a50c9e7358e7b03063752181c53b0a7a2e4a16aca5f05110a5e0d38ddf28d50a5630d8619148509d605d87810faa496c32f8274850f0234117426ba536086482240a38a56002c009806904d6028c2a8912b0daa44b4141c389050d028e141800b002615441c491cb225a14a40514287935e27ac05d8a0b139e275c45b89ae85073154135c3830015093e57a8b8503a62a3209fcd39098e2d4a034c51f00d102d6a95809680d301a4009855100160e24127955707060e1c242912d027e02d2127c5510712472c89686e907060584471844f0146113465f8bbb0a762e42051d4c50dd2238c1c3844f014604cc3498d6883a3125ca6140a3889e04cc0968da5240d01a6009855100160e248e581d12aae44ac1c18387090a1b0c0b0912d11c6047c03480a30a7614dc5b941d18a5215441c4912d298a472c1c3838302c20744369823ba27e44ec202919883a304cc471413f960e2ea40918537027e01a2051cb9915f62ec45518b230246074c1ae83028017028c005851f177504fe09190dd22661a746be816b24863c2a056c2a32741028e00580a30a3e27f2051c0a3002604fc00580ac835f127c24586db267a13941f2812903a102b62a885150a3e02b45de84c3090a19545a88b7b0c3215140d78b2306ba17642ef8f351eea3d8c10d821d032613b41c987ef052a3d320d7cb7b090a2d441bf828315f606bc56a40ad892e12140b080ad06fe0b5490590a72a81) (ReplayFast.packedGroup 6 0x194026848f0482246414e815d1ede197c7a6429d831e007c00e8019003600fc48c837f07020e0c464872f0f762492120c04f00360064024804b08b20c4c26581231c9202ec7b5815d06fe0e0444c42298132019401f805f009a123c027804b09c6006c00c804911f6244449884791ca202ec44f85a71edd0266027804b09c602641c1804f0096138c11480190036057458a404d809e012c27191d9009a08a611485370a82244a114c9110a76249a026c04b0092006400d91d902be238c02784e3009a3dd476b8f6b1e86383426589110176227c1cc838510363d6209fc03f149225ec01f8ddf149225da079c51f233903861ca8f628133038449285411279018e027804b1ee63da42658ed4807f012402780630132155443d8487072a09040258921115a02ec01f851b0dee16ac7208e3d099637ca01fc06301321554024804f10f60e6c1208921090e22b405d885f0aa60e541cc804d007e012c7e58df51c8e394c7108e4f1c6e38b41b182fb07e607cc06d958e8133006443d805f0132121405580630aae013c02584e3072a03cc1208939027e0d741b286f70bfe23dc05488948133013c02584e300c60e541208921127221ec02780490096150409f831306ba048c2f688f280c7006400d809902be41dc04c85030a0e151c031887b0036026400c815d01e60904024804b04d20d941b1834111220cf41bf80a90d6e1b742d793c080c724842a389390036026400c815d00be140c28485070a8e0a745eb8dab0dd656dc221864901e6018c19e837f0db9018e03186c710f6006c04c801902ba017c281850900920a745eb8dab0dd656dc2218649076e08a40308065023a22b44b380bb0e8e0f640b4891a853b21ec305824080c70264079806100be013c026801b003201240318065053a188c242892502ba467499a8521083a24f4830822905ce22cc1cf80bb0c9225ac1ec8e1f06fe238214ec099003600640ae837f00be03cc43d8099233a006c00c815d0482243c28e80ab0092012c14e8347112a0d94531850328e50266079898b09d2236c04c903b10f60904024804b0132147c48f860b8a3a242a04cc049009602643058529123d182e12086ef05f90266120887b0092012c04c891f0a3a146c47e409989d20124025801900be02ac14e889111c6154404c890a853b03cc14e80a9071d026636485310132121c456409990f609041b2929b043221543bc809889d30dfc47980490096238c298887b09d203cc120898b12ce1dd4428904f070a16d44564249809a0124025860b1d8a05fc6fd40f387120e1c00c887b003618442a4815f0a96192c5c582410dde018402f806300ca1854056956501561d441248551167a03cc611461597161844325806300ca15540568d268c230e0c308804900360064025815d11c51846aab912b0daa1a7c3258b8b0dd20904377805f0036006400f806300ca0e241c180ad072a057469395650aae143412483592a2a501c2bf460b809a3c8a304c64b045d16be00d80190b5e19248cf839f02be5202120d32f1305026643d805f003208c4848804d009202641208d4504de3602303c715127516a62d4893a853b087c14e864d235916a62d489228bff013c02585431e3a409c2659030852b181c493424997160a541248969124624ec2ff8b4684932e2c30589011696220c47c86091136186c124460b8c32145c30586110c2a227448886810ff2566230ac5650a2e1864371863f1a6222b49cb88ca8c231b8c024804b122e24ac46888a30246191c05d8c091a61182e456821911210a564a3893f110a244c47e8295119a228436f88a88b5f013c02685ae8c132d2c09188c68c0f24fc1ec89128b5f170c2d745ff8bfe22ba300c6f71be517fe4b481d311bd17b61bf88da85ab193416a45ab928a151c49c45a987b225a2274c04f009a19249e644c7809e01240258954885b4bb492384b909c21af40ef44139bbe2e421a0c41315ce0d043f0441388262b542748ac3085a15241c48387225a29bc55d8add043a19040e98acd017622d2216cae91bbe2b342098ad5085a4cd456484110c322ba4321854509d22b0c37283410b5245e4537821d098e2b742b290450ee9131e10e86430dae16ac26387270d0516a62098ad5085a4cd456486190a8e2b3457486eb117e16cc2d48add2a3e171c19d82208b531044321854509d22b0c2b2877510aa1feca4895510fae28b453781cd05460f0432689ab236254d2216cacd09d22b0c5748ad3282221543c087fb085a2b242d48253090a29bc10e92610516559433b86491abd16a66ef8ae8885b377c30c84e915865044428904f08262b54375842d0ac61594a5c8ad915ba0d6c32485c31a3628b2216c41109d22b0ca0888530f32215432194912aa228b453782a3078219344d5838523622aec1989534882710b45748ddf08262b241298a6f0c8a13a4561853d0e8217b434485a88bdb14f48bd91f510a21bdc8e3453585661b24530442d870e2aec2ff85ec88272b342168ad32aae2ba430c841309d22b0c29c95a5137d10b62168ae90a6a1b1c3008ac92386446c42b953b15991806300842d15d2377c129887714dd18062168ae90d8e14d46ef849309d22b0c28b86f70de21bd4564825314de2b3494d841710aa2144aa8868d106510b688e85ff09d22b0c893829389260acc21686f30525)) (q (ReplayFast.packedGroup 6 0xd849059133193633ac68484c303fa0ff407387ef0fda1da43ff8005228e0b340988d01008a32cc68a8cc7033e5002003cd09000e014e60c82eb011231da003c04d19b2102402980d901d201540a78ceb03fa326c07b80d700ae010410281350986001c68083ab25a60802003c5670aca0fcc00340e9806200bc61d8bf5029603a400d40d980ea015607b918d18ed014e07b836118ed013607b80d908120154675805319360534455804d03da082c68a8cb31a1204c440c8765059a25bc61d405381ee084c06c805519d6014c684405584220762029c0d9081203bc261805301ce100402a8d1481cf015c2774055864230ec07380d917be15a42b183f31a0201549668cb280ab0eac2c28587280e10f4256405381b2102407780e70986015c3f787e70fd61da43ff87c30ec204c468a805300aa0652029cc3b01ce063c06c85670aca0b7c1ee805301a234041668bf50756269c65940ef898603bc02b814b065e01346758d151a121004081813081b30e5c67581d719360b6426180d901cf0b8461d816502d22fd463b8d0d01ce1142170c0f712dd036664d8d051a120ff406c82df9a12326c02b84ef0fd61d843c342d981ee084e09a820581fe31da100c1831a21075e68480eb029a0e5c6758d0500ae15a42b283fd0402081400d8cc703da084c10580451a2a32cc0988033102e20743ff805d0ed60b8406781d717ea306413693ba84030ff40a680f70ace159420584031a2a340409888170f8650e41ee40f7861603da0ecc40901de00e207bc319198e342417c85690aca33ac0f981d90eda1ef407b820119f903de17c8ceb0632331c0f985690aca07643b68d090ee620740988d1501ee30ec4b88765059a32cc962802b280e009c011865718ee05740af839f25c6192496c42cd8ad2158c16681b081ef342467582f90ad2159418c8cc703e607643b9881d026234545ef80f702960b6467e811d08161f9416f820f0b0e167a16cc2f90ad2159418c8cc703b21db43de8d090403159c2b18844826315942b18201080216fa02cc5670ac60ef202bc30f00ae33ac0a0813b187625bc628405780ae30ec0a18d0880af0c3c02c8bdf0ace159402b87c50b56314409893ab09861b0416c83dd064a340202bc0570eca0b949d58c510b5704f468442e58ad2158c172430f80ae15a42b2856305f234240a1813d029230ec6288ceb061e331c0ec876d0eca4eac172c2c705ca06c465945a983fa4a521bcc38314f901462e781230a820f64028437793d6104431c836d06f20ddc90a89d713420d0450186e5043641e43d7931a805b46f40168b1487b705cc1ed45a7882e14ecae3868b0cfa1a14346949a8b33125c27f93ab085915462ab80a28a5f121469195648a4b14dc9a641d583aa1dc417044c7898e0c8a274c57f063d131e4b792ec896f365480d448fa83e04d409987db097612e4014807724910bd612682f4890f31ac619810b064d11d618487e488e7346c206945e88c31b6c26b445981461582210c0bb0c82150c1ec872508e611d42d984770bce499433b4015802a19242108071075d0056324848b00290a0e1c38282803300642cc422180320882009c01900250cee00c833a88a7006429242478032091a223c019088d0d4e00c8352862f006418b41af803206ba005c01900150ebe00c83ae814700640514069803201a2224c0191991110e00c8dea885700644464421803210aa1dac0190b950cbe00c95128627006467a42fd80320cba173c01908410aee00c82ba853b00641da429580321182124c0191375028600c80a0848300643c74229803219e209fc01911b102b600c88d281330064229407b8032233a032c0191189018e00c88bc80c30064458405f8032213a027c01925c9013600c88308097006444b40498032452201fc019110d00b600c8880803f006443e401d803200b200dc07b003308a400e8019233a141c281801f00ca339a00cc04f045200fc026887b00c2017c00d80190092012c2639299254a04748488062809f08a4026801b0032057404c804f0ac10266295822880c726b45188a7309963b0a01fc063027e0264024804d009600fc295891e807f007401f805f00360064032815d233a140c2a38347048224ec056905d091d090600e919d007e151c49880630e2a24f204cc0990453018c09f40f398460d1c5fb40998a2a0264056801d096e24e2056c04d003a00fc43d805f003600640ae919d0a8e244449880ad015623ec23c8347183902b600d80190bc2057204cc03f00be019404c404f803a018c01f805f009e012c032848f0a5e1a64224905f0a9d018e026803f00be019403180ad0a56018a056c56101334d7c2474063971600742a4854b009a006443d801b02be131c14a80490096018c2a8891f0a3616a2031c0190036057c024804b171600fc0568389070e30d4453895f11aa074c124404d803a154c01f801f00ca013403185490a8e126449e893119ce181a031c01d003600640af80630a9e12dc09f4063809a00742a58911124e0e0c00e854b031e239c4bf8389113d0136031801d009a154c1ca91cd05f9018e00e801f00ca154c031404d803a154c00f8065009a018e2a4849919ce04fa026c01b0032057c031401d807e017c024804b00ca0134247801d11c603cc2ad401d8452026402f839b003e007400c801b007e) (q (ReplayFast.packedGroup 6 0x32e04b803e80673c2468e816b103e35ec773946f006607dc78b865f273e0ff478d406f9dea0d3404180f91bea032c08c8231033633949688f1700de42bc16380a1262206c412e8ee7006607dc32f939f1ee20fdc0cf41b1846203e462f93f1011e207c77f81a321b606c20d1c2f9063642b477687a30f1609120cdc2311dea0d3404180f90196317c318849b04c6207c77f819b03aa02840d18eed0636436a0d1c2310345075640f8eff23ce0bdc0d8ceed034709bc484419b903e3bfc62f82c7215e01d478d91e7038e0bdc0cd8eed0ede09142c987890fd648ec78f891526da177478b419d81f23714416409d84de3bb202ccef51bea033408c80311e1208c407283992a063bfc0a082cb03fa016404e937f27f611ac13682f903463bb204ecf1b07fa0fe478b844b1e190166318810b1e123bd48218943013a016477682090e46548c78f865b137902767848ef51bea0334118809c817b02f41ca8f08817b0d440ea8d7b07363bd407c8399033a3bfc0d880bc83ab0e6c83985a1014a540a05ec39b1dea08dc05e41b1872a3c2408c8eff005e37d406480591dda06c478b81fd046e075466741b1a0e60b1c0a880ed09fa25e478d40bd87363bd40fe9073058e37d406682910f0a1cf405e81d51e2e155478e8f1b0a8206c405c41d58f1a00bc08c857b1e35067e0cf8f0c836305241cc8efe833f077c789419d81be15aa06bc39501ad05fe0fa8b6682cb4b1485e411980862dba056c9fd015a12241e391e7207652fc8b9858300e214ba056d35f13fa23fc1dc40a58d820f0c31886c12466029411283530232110a052c6312466098c13381bb014a029c00f80ac82ab124c3cb414f832e06641cd83b50ced04ce65d854e8163410c8e6836d084e04c409984270d7605840c786e70d721bf431085eb0162158413e93ab02960bac01094c50239052e0c78155123d04d610d931b0e52090a099d1cd06da04cc28c84270d7648541a0813108522c8a098c6bb242a04c42934133826a04ca09ccf4b0cbe3db209ac395239904ce4338f330d76485421381610263524c09886b9245504c61e786b900ee42bc6ae40b189b202c40728560825b1b04182897081a7034c066831081a738940698d4c81d33f247ef826f1c7d039e07380e8821b00642784105899a2b8a081c1630951038e35e80e281b301e406c41018a360efa07bc6ed0c5d03d63258d1a81df034c43640eb8c46115a074c9c513a20d6c4c840e781ce0d7451a40e794660d9457740e3876a0f2ca7840d98d7a0f2ca1f930281af31147b040c793b6377c1a08355166903060b883b8811b0a5c11c40638a520f3489e862926ae018a045c12d0266128c0808438808b152c0224011a5963634645809f089e3b54008808b1e8203047a580d303e20e641ca8f571ec204ec17d8237011a0a443c487a1065103061cd801081170e6c6c68f73005e322c2278ed501be05447a580d301163db4021813d0182243468384071ece3da421883a9021903067b68f4b1ef2079c046c26d253d022e021855509fa3ddc7b98f79027a13245984011813e322c2278ed51b1a3ccc59e8011058e0ba41718f3d1eae022c14288b905f2472c7b681f901a204e4021802f27f60ff47b9408b813e2cf400882e31eae0ba479e82c71916113c7b98ed51e820bec0fc8d8d1e66034409c8043005e031c7b680e3239609b4082876b0e3a0fb406091cb004a023404580e6818f06740fc83fd03aa19a4136909d1e9500466c68f3301a22cf404f802f018e0094010808d011647e408e8f5700ee3dcc06b80d91916113c76a81390086371c0738f6d1ac6004426183e31ed1039e0218c8b00223da4a2383e5098654b42ce9295045e0fe497f8f6681b3027c1428dc681af07cc0fc81fd1e823cf42dc8f4a818f0bac2b040b99aaa13b204fce791b1a0256085809502e23d841ca8c2280bb130c17c812325423b5202cc26d04de4d546fa405781ca507202ad0b7271d014e2c095ca809f0ccc38282ee808b1b4c89d4007892e10b2002c007000a314402a8c9b0aaa34440c28052800f3424682800719fa001462880451936016402b80f5024230ec63b84b1009e343202bc0451936016468283fd000a314402185690ace035c63b80571832033c07387e70fda1c6c3e480b900fe11f45fa84272a05015e0228c9b0f6e31da027c15107fa015c83982c7009e13ba02cc00719fa00c4019802f187632cc5fa84b101ca31dc83980f92a06020c40784b5015a06d4189404f87fa001c67e800518a2010c02b87e70fd21fb43e187370f920164680840300ba013c4cd8bf5018e03ac06f8433228e336460c8481051e027a02ec7ef0ed21fc40028c510086015c2b4856303da01740d880db1966082c66c40459a0a0ff406c8c3b0062011406b80572889036668283fd000a31440bf818118ee306468883450b6e343466c92cb17ea00bc219880b0089035e0038cfd000a314426184cb244e340202cc5670aca132c1ee40078ace158c00388451a1101560028c5102fe014a026d2d50056366a022c00518a2010c02b817f18ee30642db8cd901ae01740fe81f103fe07dc6758cc71a2a32cc0cf8309050a487a003cd090f7a1fa402b9166800b342407b800519fa015c1fc80590f7a1fa427784c30425001663b80f712de30ec018804d19b2001c68280db00ae) (ReplayFast.packedGroup 6 0xbbc2aa81b50059002e005815100c1002e01e86c10e3e0e0c37683170442002c03083a5007e0454332866b011d02f619a8333003500f60af83830a9e0dfc0f783810d821c7c15b848b090a0c5c1108551239631bc39582ef0736015c19d80dd254607b4107906b069e0ecc05e8ff51ba240c4819813d007a00bc695415f833e0adc0af834f06fe46340d1804f0aaa155c27f41a3833e01820afc19f056e1b04111822d0346057c22481c509d5068e15b85fb0be6067c46181af01da0e640d1801a835f0adc0cf804f00c1068e2fd85f305de083c338419f866a046c0364183a56610041fa8fea8303085464e415f84221f420adc51f0dd6151c07e84a509fe001c21d896f035e156a0a3d54f0a5d04b61fe92950a82453208bd561168903de55c80bb172903666a58e2d02e6376206ad00502e63a92068ce0b030a3b5204ec09d1fc5032e25b8eb502e63702060c5eb19a50286712865f1c7d02766d681731d35026e7dc8fb5059e3ff2046cfcb00be059c70c8f7f04de3e2202fce9f1d2e09bc6f340578096039411186ed00ae52041a7869b0d4214cc02f80ab004a023403c809d037a026a04ec07904460d3ca1a862b01370f3c8ca408d8096039402f80ab004a088c02b834f0d420dfc161924108565204376869b0a6602641c1930b011a50d4a24862b232a4c7c9c78c6f0139023607280ab004a071c04680d906750236a03919480bf088c02b834f0d425204376869b0a661aac9a2804a80af012c0728223282e015c0dd90730366083ca81837f06c20e0c4b69523013602342f8805f23810236041815f011a041c6d0409b81060ab404e40578096039411194170732540c02b806d0136009c0838da3038d027647482ae8137012c07280830a26057a03fc0710f55012e1c1822329da2b6c07b8bfb2676098404d804b0d420d3c03f82c70e5606ec050837f070225bc8f7817f08c60e9419d83ed237a443c04e8557011202ec0608479055d03066088e4d03fa5022050c09b0446012c350834f0d860e0ca7680f717f60e041d2818f26aa46f423180890e8e52340d38bbe813b34fc2bf407f8446012c350834f013601fc111804b0d420d3c56d8bfb267609848de9425221e071c87785e481132e4402dcddf1725012e02d809d0136088c99d826100fe4c2c1a7804b038e1a6c03a857480ff41cc1d2405b8142027404d8383044653b407b8bfb17f24cec13086ed046252040dd81b7067a017c1bf8381018207042e686c100b6057c04483a5092e12ac1dc808d024a0cec80f83ed00fe40ca050c22329da2fe499d8261014216b4060c37f070248fa050c383044653b407b933b0195017e833805f0a0a129204ec37f04c24cec5fc822329da026c39582f70b5a02742e6838301ee02840608a2f270e0e046cf836126aa377c57483631ffe3bec0c28e32818336ec80080c11d5502861c080f7044653b41c183b9055e026c395826126762fe411194ed05ee16b41c180f70142032e6d88a2e8143026c395826126762fe411194ed05ee16b404e85cd070603dc1a084630142370c75b8c4902e640542a8901c81430b2c62189651d4235b49aa855102ee12fa04ec3a501370e64110407f82ee36ec6e78db31b5235846ab406fa90626346e981810ad90196374860880130a9c1cd806f00ca158403082a30cd61214989866500fe0e6c0048c23073a058c0ab80ff01220d2203fc2a7073601bc032856100c2199424282a3262619ac08b8393167a058c047406f80ca0e6c2ae406783d61642032c39b0145016606a8c728067051c019803f06963c2402c819f1af60944773839703063bfa02ccdf500660344151829b070626bc82180bb13da27a438a89ee806700cc02c809a8067016477a80cb006501661bf80671cce019477a803f069a37d4784806f1dc201646bd826126762fe40b894e1013901be7338df51e1234741a082cf1dce0e0404e406780ca00fc05e90a7012d019677a8df5007e056c0ac80a100ce02f40328ee1061a31940d14067807e056c0ac80a10d3e3bd46fa8c5f0e5604b41eb8381073248fc7708eed1a3a081a032c03f017a3b846fa838100ce019403f909480cf3c2477a8d7b04c205ac5ad923f1dd901961c1803f017a3b84140806518ca427ca2481910771019601f8df51dea02f47708065213e4b9c037906c80cb00fc0ad815901420b1c066834d00ca019c12e81b120d9068e1868eff04620b1c0d180a0833f05c40b58e67017a3b820a3c03f02b60e0406240d1873600fc0ac8f0906960d342db8073072e0dfc1c0811919023bfc048814701a23b9c0c1c2ef05920d02068c39b1dc2319477f91731af600bc91f8eed03e6034435d83b907363b8462f85d7066e3c7c1ff8f1681a345cc6bd839b1dc203440178c5f125a3c6c2eb83371a061cc20a3ceff033e3c22065cf09046608dc7738d7b263237d41c0837f013b26bc91f809c813700fc77a8f09006608dc6bd85a11dc208cc7738d1d00ff207c04b4033807e056c19c8ef51bea3c2403f8ee10066051c78d40339e1237d477a8339007e056c03f8ee10232032c19080331dc237d40c1837f07020e0c4c889af134a09bc13886c90602457c83d407f819a02f4a1b8e671af605c403f8b5b01363bb439d87b506ce0b1c16793611dcd032e01f8f091dfe032c05e819f9cce1cac0cdc2cb0681))))) (q (q (q (ReplayFast.packedGroup 6 0x155409c4095816219541dc80a117ba183402e8341243220fc3f9805b822a016a031c36b03cd017605080b10caa003c0c783b917ba18340808063161201745de8121166e0d74159926302f21ec487e911b0ea6212c0bd86fb012a19fc294947d02fd048602e806316120404007839b016219541dc8bdd056e0da41c09481284a2adc1cc819f2b9a16341b2828d236501760318b090202028400781211756147c02e4063816219545ee837f166e018c1c2844c80c702c432a800f07722f741ae81010d8202840cb860d0dbe18ec2da821d21fa473c2ec85e90d62103c5e483bb00c62ef422f817e820302840588655001e063c1dc8bdd02022adc9aa8089017604d40908bab0e9615040d2812316120dfc59b81ab86ba4aa20d2cdf7003237d209ac0bb01622f745de811506064952080c0b10caa2f7402d838102c204845d585410201048613d80fc820302c4007865507722f741c08b3706ba028408085510aaa0e5480d41018162003c32a83b917ba0e0459b835d073604041ca90130cbe3f92080c0b10caa0ee45ee8381166e0d740078161292602841cd80190a8e30dc5d5874b285e04041ba8cd0820302c4007838102c2151c59b818f03ee067a050c0b10caa003c0c783b917ba145428d86f70a3a17f40bf81eb09324cd48ec841d0f6e0224298855502020d0436084bb01f2028422683810a5a2fcc090819e81430e6c0c792a901762cdc1b480a082430e040fb8b36820319540588bdd0772146c2fe81eb001e065c24c85150a3a05fc8ec87bf076e155429893351756479c5e480890f6e107437886f703320e6c0c7860d058e0e64839803310062034400877b2b3e2f4c080819f0b06165422e8973089a341c06041018ca22adc24a80bb03e22cda019c57d0aee06a432c8aae801f02c432a83b917ba18344c28989044214c40f78bab00660d044118363034a17f404481010c7206440c981e10a3a05b40b481eb02fe479c5e4856303ea2cdc1588135033e07fc3c8910305a60b44acf81f903562f4c3288ab7043a02ec1b9908927660ca409084150832003a0ffc7ad0b4507d6058865502fe479c5e483410702158c058865501122f7436f8989156e47bc05d81f1033e1654339823f0eee10542de85bb0f82258c82441f197560dac1bf95ab16110786058822117ba183432a83b90066208c1a0836300321bec0f8883f20de211c058865504422f7430683b903de2eac019882306820d8c0d285fd0112006429886df166e1cfc1f782b10b6a43cc22685e703c217d45e941f1816219540448381156e02ec0d88e0b068e390a0d8d1ef0021069628d90e509f504060808b37016219541dc803303de088400c854f016219540448bdd06820d8c1c08ab7017606940f581b0834b47bc1a38e14820300cc1a081ef175602c432a83b9044214c45ee8089092a11340fa85a2806707bc05886550772088400c853117ba04042fe808900662cdc1ae81a506ea067c0f892a9089a07de5d580b117ba20a40fac7b10eb607d40c441f18caa02c45ee83b9044200640f781010bfa02240198b37034a0dd40cf8bab10521ebc3c0928f089a07c40fac123070a2c220f8c0b117ba19541dc8221003207bc08085fd011200cc39f8b37034a0dd40cf81f110521ebc3c0928f089a1eb43cc819304360d7437586c1058e2eac4c28989070a2c2426386cf0566137c17f81f318160fb423d83d307c63c44789946f02da35da0f8c3b903d6004448f941f1382308a0f5c51d207605fa0d2cb3701622f741ae8bab035a069459e81cf9d963ca49658dca834b02c45ee8b3706ba1bac3608507034a0e1458481231dba3c240b68d1d1b8a35d20d2cb3701622f7455b81a5043a16d4145949c80672eac0588bdd06fe0da41c08b09035a00fc55b91ef024602ec3008032820307bc5d580b10caa0ee411080190a622f744c2898909ee124c28d84fb0fee166c080837f056e0da41c081eb161206b4a1295cd156e1b3c09184d31dc23bb41f981910326073a080c4f70162006432a83b90a6204045ee41ef816219541dc8221003214c45ee860d0a8e2ef4044851b022a1fe488d87d5109248641a081ef02032cdc0b0810107420dd40cf41ef8a8e2ef41c08ab729f211620f5cbab01622f745de851b0c4e0dfc58441e784420e6c02b41d984f60eb20ebc0bb2b11075629b81b38d9e1b7c14986f1036507160e287af0ff206e20e2c21d04e90706114820905a906fe23f942a81fb03f428f81bd8a8e129424f951d09c633742ac40fd8caa147c2a3933501fa0d84291918c835f151c99a86eb0a3e06bc27f41b7881a03b400d41b5886e2c520d9c2b30926178c2928493230d06c60088e18835f113c003848e835b507c4ba81ee8347068c847832d05fa172417b41a38b8a170c05e82f6833f299c38a8a6482bf311c7d180cf1c3504c636082dc8217490490483a481634d7c35c8b8d12da2f14a01852b23a20d041a8819f026202c40af816116222d5c2ea81ad026a042c0b98f3d14ba0b5a0cfd403265e0abc295837713b9057e82180b11489045628d93ca81c706fc071801a81bb0adc0058a5f069e19dc654836f0c4a5174ad18bf92466192497180830ba64b04203829c8103002c22c404f80f201c4431803d8036092464e402d84320202005c2b700160c5c85d400b807a0adc0058333009e) (ReplayFast.packedGroup 6 0x104c3a28571170d06360588bdc82ff105c12c87570eba446442c85010d0e54ea0bdc0b10a8e027c22981798026040625c844b0201027e058854708a6027c61180f302c1055653f816902da359a04fc0b102aa114c261809f0a3605e473b81731b1505e627687ef104a003c38c41558a8e04d60b0837f06c1049e05883b302432f5c1574101897213cc012910f20a6308a07ece43030a3c22078c0430276279a076d2c70109039e287850b094e040a061d52b01da455204ac227045d02262a88674806b003c157402d875206fa015c0bb13d5003633b84070b4a082496a8d2700560afa001c52b0aa200340018012801b003400c851f005a27c41bf81611e9900b600685510032147c4f8855f25423bdc4e7812313e900362a8852b0772297c33b80190a52125c2af8199032e0e640a7802d006a4ac427181df165e049c1ca954505de42bc08e834f04e6003201ac96f248200a4013931f097a4b042508341072a2f9a016c52b0772154400c855f029e0e640cb8199092e19dc28f852905f21b6c27081df228621e40f6802d070a030a016c56f1fe63f5c7f48cf90069000e04480450aa6147c2958557225a0e0c1c48387072a05844fa89af1e8e025499086770006039c2d9802d10e5025600789d713f6284c0ea8b028113154c2958399001e0e0c1c383952542042c2c6932b137a0032035c383025500ce87890eb2699003e019808900d614dc07881b3012a003c1bc80f100d6003c01980890a6e06cc437810081e3003c1c3806b012a00cc306800f14ea2bd42d3838315d901ae00780f100d60e1c57a406b81e203f404a8089001e2a34035810187062c5a035c63500d503f65bd800f0a9244b45c240f1812a0224261800f0a8203c407e82f9024604042a48247225a4a840eb8aaa8203003c07880fd0112150404a8aa301760e0c591821d06e503f6080854901f904061c3912d160103c60448541012a003c261859307b203c40808549070e088453a839b253e02ec7178e490cb64bbc72d410181e2003c07ec38715f503c604483d90b26150431c80950986003c17c812301fa03c455140fd8a92091c1cd92a11dee3c5432d92ef1e4102561c4800e8113003c1c48033001e022454c8383264e0e1c07e8a8d14fa29d455182b30a76499c1414089801e0e0c0078089070e2bd431d8b73264e2c5c5c2824f0566541c04a90e08113022408080bb001e0e1c07e807302c2152c99386d3088e065c94f823b1bfa197c7034101801e00cc3068b1d0b4e02860958b9881130e0c0074033801e02c415580b1001e02240588033175204045e880a1001e0e1c583806b856601aa019c0b102022f4405080330d82003c32a8b91038a2eec2a694cd093e09ec1f085eb160e50144a895070b1228ba080c00f016244b41c48387156a2c1c0808ba90a9a2e440e28bba82030acc89685310c9e1b44367812302022eec870815509261eb40e6859b254e16c2080c5492259028600780b10c760222019c00f016200cc1c38b06806702c4007803301130e2455a403385f202c41a0800f056200cc5d486cf024601ac5e8912d0da2193c2988089039a16c41e885491776438424987210f59022609186cf043a0d0419c84df06aa3052035d2792a0e074c035879a806702c45c881c5035e2eea007c00f0e2a02c45c88089016200cc007871501422ea499a8bbb06fe2cd40e287cc8143003c05885450e2a1b1c0508bbb082e1d549a640a1801e02c4044871501421f2c00786c7016219541dc8545011200cc38a863706721ce483a873310aa067c1a087810c620dd41c28975156a56bc0ce40a1a07600ca044c00f016219541dc86370e2a2c1c0508ba90c5a214488c8543011204049a78bba82031954058800f0c6e1c5401983b901422c1c5d4862d10ae1d6c0918543031a1eec0c781910326214c2cd808908b2154423b80bb156a214482786c90202048426981e90ca2067c82d875e8243003c31b862d10a61e6442a87d522ee048c2a186c9006602c438a897d130219fc34784c5109a0bfc23781f323ce176c3988bc70b7655ba080cb07175218b4429859b0246150c36484cf09a212440f495910ca244cca378f1b02da35e2050c00f0162195438a8b070d9200cc31b9335177614f48bd885510a21f548278089020211dc92d80a08203003c31b80b10e2a00cc32a9335177614f458386c922f62144044904f08b2063c3a380a1956a02841a085a30ebd0286007871501621d7c00786370d9202c438a8033266a2eec29e917b10a2413c1598343237e29840cf8351156a0a6c29480a4812b1ebc035c65b2201017613d81ae806702c432a817f0c1e003c38a83b900662ea40448479082201ac59a85430d8e1c54058805c80d7003c2a186c70e2a18dc37080b120ea1ce4385819f10aa214c05980bb0bea1e6455a8bd1070a0a6c5838331214501761c08907156900ce058800f0e2a19540bf83b900662eec02dc1d9035d00ce00787150162195429e8bd90ff2446c3ea885705b61dd45e8808908f202c492d806b206a2ad2007c0b117ba183432a83b9014201741a09219107e1fcc007805b1779003e02e800f016219541dc80a117ba18341a09219012a41cc42387cf22ee0e64411839b0a3e022425c83b70b8205fc8f391d9179215540194095814202c4007839b17ba02542fe8b150a3e)) (q (ReplayFast.packedGroup 6 0x28c0e08bab07060e2458e81a903620d7472141c196e6190c4fa810906ea06fc08083a5065a2bdc83d8851209e498c58e80131bbd02961ba81010a2a14740528b4a837f0a8c01a41b393d228244f98051135d06a654c80bb16e5069e0fd93652452163a028c1d30c8201420d2c011030e308a0cfc5370a8227920cecc8f0b21063620381da830f113c48f40c788b63d8a058c0b1018d05fe058845282f702c41544179816209ca034c0b100d10416058810482cf02c4540414d81620ee20a1c0b1147d04e60588abc826f02c4513413581620eca08fc0b1145504660588a70822b02c450a410181622ea207bc0b113fd03ce05889a281bb02c44e840d98162283206ac0b113bd033e0588a12813f02c4592409b81622c1a046c0b11729022e058837c810302c456b407d81622b2a02cc0b1144101160588a04803b0b0c00e4027804e3c1c09b8eb0804f04f430b4017816201140a6854b225a0744a0295692aae1b4c1cd8383072a0e641c3810b0b1a022c4b7823b0052009c01086bd09720f942e6852900f20164a1d8be5002e09ca02ccdb7055d011e04d8c5c807731a40b68be8806f02cc4aa401386d20202006c0370026151c006807d027100360588037016600d4006804708a6151c28d803b123e0584921826901020d8c1a0403b8162003401b80350012004c023854b08a6151c2aa8197072a19dc01d80bb022a446c42b805906fe2adc53d8a7480b305841d08a7c80770e5401d816107422c5a01dc399072a146c05980090caa50941bf921f00b20d9401d8f4b1ee63b547ab8f41019a04f417d820c80770d2c01d40599f962a3201dc36506c60d04525804f01b900de05880350012004c006804708a6151c29884c3006e04e428d81b1023238b40d28e0b02c2490c721836300b215541cc8e531c9e00ec71b83fd01b607f448e929480b306c4046808114d900de05880350012004c00680470a96114c2a385310986027c01b8555253e0e541cc80cf0dee01641f58df31c4a38fc7208e330c922b3c1fe813d03fa049494a40cf8a62046471681a51ca6393c71b803b07fa036c0fe8941252900de0588547006a004c551804708a600dc0d8808c806f00d40068547084600da046c009123e0584a169243012e0dfc0408ae1214e023204fc0090a3604540d887fd1c161d740b092430316390c0c78167012e02048538de6805b472c94f85608027004c006854b0a8e069c00780b1005a114c006809f0026152c6ef839507020e84599402d8a8e2d22009c547169202c4229809f0a8e152c006864d0026033c2aa84c3032e0e6c0cc814f0cee0b548a18d070059033e3db8010813f02c400680470a96114c2a380cf034e146c04f40cf8162011c22985470c9a0e040b080c9001a152c2a380138a360162006c0b1008e114c2a380350026094c00680cf070202c40b08b65177614640bd891e819f02c400684530ac10326008891e801b02c401a801304a6114c2a38555032e0664064800d177503261c08012801b02c42618161001a0e8c008400d8162002433b82d51a0e00341d1802c813f15840bd838107d1004e0588547177602c401a8009008e152c229853100262e5407b8ab9013e2f645b484850c46108cab295231952115c0c786490b6650140c58bd515421d6436d87fb23362c2a04fc7f90ffa1f543ae925b031611dc601401381622e440589529008e14c420b80130d0e1b0c2808ab50ff202ec55087d51635004e05884170a622ad40588747120e063c23b8012808f130c023844f275625bc00782af02c6321c163832d001231d4638814903fa02e202cc1a70012559401b40478162152c2298547013e04e402380b301e615840a6839b0972003c0cc8059034e19dc68382d500fb02ec5514059816202cc5db80bb0cee2a94024840b0381011e05884530a8e011c2aa8101184e4b3c5f840478162032426d84d508a6151c2b0839b019e035403e8c270f6e0d8406c8de31a86378417c8399005e011c6ed814903fa016203ec0b1073639d46ea8c2f1cde0ff496594e70cbe3564010807d02ee10cc9208e730fb211841bf953c81ab02c42a384c308a6136c067839b0062050c0078399033204d406a92cb235e049a06ace051bfa37fc703804707e6036c2d440cf819e05cc06a8d51184e382206ad2cb0f6e362a067ce770f6e3792064c0b109b6114c2a380c91ed2408c75c8c2701fe00c40a18c1324822a5c1cc855505f231f4723900320420e6c0678d9123763fb2064c0b108a6151c023811f02f203cc2b08f6d20523aec613836107e600c40a1839b1b920be47f78399019246ec06a40f38162151c229855501e604060808c2281e702c42aa84530a8e058461380f282f302c422981790aaa05ec7058c2717e105ee967801082f315847b687b71c9d047e04f813908ee119c23280b1013e151c5dd80b108a615841cd818f013e047c2a585470a62061c3ac87570eba45dc4208859177a377c33b814f0b662ebc30986b10af24864403907b03520d041a88e1d15f504e62a38b7a805b3dcc7058f691eda04e47b383f3019e119c016409f8162027c229854702f202c4229809f2596136c0bd8c7d0a8e309c261855507320e6c7b98e0b1cf23db47ab8f4b0292033c01881fd1ac505ee0588547023e152c298851b02f6063c1cd81890eba21640c6817f0eea) (ReplayFast.packedGroup 6 0x4ae24682ae8253122c157411f8cea0aba04ac677055d007e25c84b30c9a492c1e7861f003e08ac143401f8932007c2128094803b0b0400e411b8a8a241a086c15514d504261b4800a8203192cab240f78012548a058c0b10299037e29c88f0811f00241d2404f809e06da039c6c7014100d6245845880130e6c1cb8393001200d4153845900c2154408d80de80db25c4036838e801301cc1cb839b01ee00240a682a70202058c22c80a300c219ac332855d02ae03fc047410182c603e422c80a30cd61994047855c8013003c00440f780e60e6c08093ab021203dc0a682a708b20184086838f02520112086c101275603dc039814d0736116424280a305460d041c98397261600fc99b8135008d03de1c9839b01ed042614f80348203003c03983930736040414f829b04fe053408f8dcc8203003c080800980120aba080c0730736053408084c3021a11640de8485239604d448f410180e60e4c1cd80450dda00fc080854f11c50406039814d073609e422c40f7814630c2037cdf1059601ba01fc03f00320262079c2b705dd037e89c90ba81bb297c324843e81b30e54063c011089e031c2ab83991ea23d1c7af80dd1eb90046008855d0aa2157c008d2cb06f6037c00885570736360c6c583991b1203746c24011a596036406f815106f60e6c008855918b20e646c281fd1b16363c264813d01720b1c08e802105d5037e0a880df023a0084a7340df86a20dec06f80f307020adca2a80be81e70dec0bb80112596155c1cd835102f62fe4077d45f0069036622792cb01b20e6c1bd8d6f02ee00447638ed30aae3b4406e83991d9103761fe81fd29ce00849ad82c72811036622792cb01b235c40b780a31af50366227816b02ee028c770405f9f96017c1658e371f8609bc7ea40d5862a4b3c4cb4043808600bc09d80ee81a342fc23a40cfa66a056a059c6c10a3e1584915814f07361cfc98f8676815b12142b040a586ea1894009800b0152520402b867505e6540c00c947680a701a42ae40518cee014c33a4045800a27d2019c0d11eed00160028033142d0016019814d13ae00141518051008a02941a889eb0d8e150c1a08837135e26ac23b864d0c861ce442a885310a21f543cc904f067e179c23880b32a6a073492f89ce814b0014312805100660e3c8bc89ab014a19740cb9154808b0014028803306ea01141c740518d8e001401984c313ae053408a89eb0a7e1ce442a88510f021f543fd904f070a26bc27c842101760d04505883b06ea0ad419681ad0db244da022c64d0cba065c09f40058066285c363803313ae0534022848513d6190c08a8865134227741ad80cf0822275c4d0821b0dca1de4a4394a50ac600145058a0301161b042c540458066053436389d70dca01444f58643015a03cc06a821b0c3a104439c8855290e52942b180d9265a0112056c6430d8e1b9443289a113ba086c05680cf90aa1ce2056c411290e52942b18a0b265a280a028c253135e27aca0888512232413c0dc80ac8067003c4eb8101019e0e1c06e8389135e014407b85370066105c4f54051935e037432589eb00a20364368932482031a9c080812b00e6192cab2838713ae04244e689c70c32169c4e44109833e0584039864b2aca0e1c4eb8123043a130ca5083730f5a1ec405987990eb6497c0c4826f031e000c247892882030e1c4eb826d09862c0c0808b030a9244b40d9410183aa27ea078c1f301e1029631282a3043e1934998954727ea0a940d194de814327d4052810107062dcc29d80a0820302940848baa814b00d4080814706c60d941a080a514a1051e32a81010316063c0c881930012028c0d58b1d03822e643758b73037e2eac0a385d902d219341298b4b0c32177c10b821b14a20f0431289ab0aba142404281a482d32dcc0808a99035206c42da85351c8638b487e83911096216471b8739041a19ec41a41478202063c0518b730e7e2c740048193126e24cc28e86f502d22d2c31184852aca094ca918d992b6e40ec1e68daf0c922a640d485b3259637141db840b194238d45cf81471bc22e8c4f18dd90e021ad45e083d5181506fe080818b031e028c0e08b990c9606fca4a85492ada330c0d48b4b0a3a395a0e0c1ab163a040428d908329d646fc54c81bf175506ae080818b031e028c00480131a5215740d58b9905e22d2cab2864b0a9d06ae5b9818f00260d0400485491756190c0e08b4b090a559412995b705e6192454c8a511746437c0d541c18202572441f903f20f606ae1bf8af6831707040e2818b003206ac5d581c116e6094c5a581d11732040428e8619053e19342ec83710bbe294410b862500024314799418b83562eac0e08b7304a62d2c0e88b990dd6040428e8619053e19341c08b1d0bb20dc40c585df14a202cc10b83c10c4a11cc998828907620224104833b08d9062e080851d06e2062c5288757014a34a494341d18202147484191bf038b0e0458e41c183562eac54c8b73255207020d5c1bf153204041c18b1d03562dca0dfc10107160e3458e8af70566499c05040a5814a065c0c7837502022dcc0df8bab0212071454c865d1bbd07164fa81010356070658e837f15d61d1a0dfcb7306ea02940d689f502020e0c1c3838907324a7c58e8af7153206a41ae821d24c6191c6f98e330f5e0beca3140a5837e27d405283750202))) (q (q (ReplayFast.packedGroup 6 0x1edc1f5802700ee365c04e81fd005e1554034c069019500be0698d19013a00bc32f8eaf202205cc6de407782c21684a81800f034501a607e803b030a398c0b98d74807737740b98d4c806b3154003402f84da02540f991eb07da243200fc74b01fe127c03d40018002001c0b08005006a007c6eb90a7011d000600780090116051c00f8231000e524c650816102c6001400093ab01fe476c0818353132e05540ab8265005e0e3c17c803b0a062fbc6a0811100d100ee0458147000e000407f810302aa055c004816302c23284a49801f06a609941c78499063a12840458147000e000407f8103029a524c0b18009012a33740aa815702c2328400f835304ca0e3c18e807b095e04bc03a8be4805f24d490593790db6127c18386bd03f500061c88035000e058c04581610a12064c281802f003e002401d8997028e08c4a49800500ee000412581f70b2e0b1412d8d4117e207f40209151021a0fcc1068c1305f20f8c3a4838e80ef140c0048997028e08c42fd8711029a09941c7820305f215840ad8cdb12ba0a643c487eb041a1ee427a84e680d308346a0402f800e058c0458009007600bc529403b828e07740f491ee805f00240458147003e001ca498ca102c2058c00285030a1203545f78d53032642bc07c8597191a051403b807502060994445814d0406071c01783e516b215cc8f386bd2456501c4ae81831849007e22c8007010637141564007800e007c01ac0530009007e01a8007000a007c045824d04be00ec03486eb040d01a60038035003e022c126825f000a00ec03480850bf200e2034c0352596007c0458255000a003407a800502fe007c045803504aa001c5f093ab186900ee3748711010a116201ac005000e00d401bc0a3184500d600393ab00d2001401d814b019237e47618d7f005e2cf40048929072232bc0fe813b132e2dac4718ca7001a00d404f91f111ca00da04fd227288e2e941d3843507f2258a01dc005000e01a459e93ab019200ec04f4069800e01a4002409f811600d48e591b1001e064a01cc3bb040d00d60038458805307a41c7401f800a007c0038068803f001c01a8005167a30c49d581ce800f0e6c01a83950052001c1cc801f008206147a88f471d9607f406693ab1ce6155c01881411eba11a432f914d07fa3d7a00fc035072a380400f8029813e00d4070401f803e001c1cd80290bde17dc04440298736007c003809f000a0e6401a92cb072a036468c8f5f1b3e3d1c0a481fd0682155c0ef8095029e3d740ed80db025a344c11a888e803f001c01a855707360e5401c4007813e001c0078559027a04a494f94e7004a00849ad801e800f027c06b8559034a0404007813d0252001c925802926850406080809f0066003c0ce8558834b027c2ac8101275600cc007819d827a04d206bc69f0d4a1a642998101013e001401a8559033a12e406b844b026906761ca8f6082a7003c09e4101a832027e1ca809e81eb075c1dd8132813f00140bf8555006a027c2a4839b00720404061409f873600d4002817f0aaa0e6400781d7013e0484a1480c3826a3d8204fc17f013e50dc011802105ce081a01ccf470cbe3d7201ac00506a205e40078035073200e404fc1470012065c0b7855502fe00340d281c10bf2055485e81330e9e14441c782030d56337a01cc005006a0e64007800902f20d4409c8197034a07040a1929f017600e43759351040a06ac34c86ab0d3e127c1018455063e06f41c74039813e14ec7064035801e00140bc8351027200e40b38545033a00141a88179001e00e41038147003230c40478153035200d41dd85f903dd00e60e28155070e03d41c491cb011e07dc0618215158e00e4618801911c5081e006854e840b081cad4409f813e2afc040409f86c60d5404f41ff8be256a203ecb1106ba0d5403e4005840a27f44eb8341022a0d5c3598209001e0ac4002820b135e43843d690fd0f22212c42c865303fe084429e913504ee27aa108c9e103a227bc0c7897e84170d0408a86b313ae0d5c8f990fd109607fc00781b113b9082600781b30089081e286844517f5081600780cf0089080628e91d9168903b66188c2305ea097c07641ff8c32574200fc01f055d00d601a82ae819f033c15740b381660aba056c0ad055d029605282ae81bb0374157405180a20aba075c0eb055d004e00982ae8187030c157408981120aba084c109055d002e00582ae80cb019415740e381c60aba080c101055d04ce09982ae829f053c15741f9a97e0aba02ac055055d02c632a80b083ef11cc15740f581ea0aba07bc0f7055d005600a82ae83eb0d6415741f385aa0aba0f8c317055d07be1d782ae83d70bcc15741a183420aba0f4c9ab055d079e2ee82ae83c3366415741df94be0aba0edd4ed055d07661da82ae83af32a415740a981520aba0ead57f055d074ea2e82ae83a3108c15741cdaa660aba0e2d321055d016e32a805a8383090415741bfaaca0aba0ded593055d06e61f382ae836f532c15741b3aaae0aba0d8c253055d06aeaa282ae83530a8415741a58cba0aba0d1c3df055d067e32a946883270f04157406180c20aba0c5d45f055d062619b82ae82ef44ac157416fa18a0aba0b5c5c7055d05a62e282ae82b7198415741578c9a0aba0aac64b055d053632482ae828f1894157413f8c460aba09ec485055d) (ReplayFast.packedGroup 6 0xc3508221072a0e641cd8197262e00bc2a8804f001e04f403081cd0376004495181271ead0046017822107320e5400186a1001e04f42a8803f2176113c00881350065004600186a104420e541cc90bb005e154401e81fd007e07742f9834f00223ddc7b186f70061004601f844f058e088400b80111ebe3b2c0a484c90171005e02280170add00f601f844f04420e541cd8f4d1e963d1c76386f7030a37f4018c011022900be01f80030d4208841ca83992176113c163839b0332065c2ac802f0706005c3868045001e06fc0e980c7012a4a8c01e83ed0062011c021817b1e8d011ea608dfe808707f4a048f5f1da6010c6c540319e9a3b5c7ac8f630086363a017c03f00061a841108395073242ec2279317058e0e6c0cc8197001e077c04a81d7005e0604597803d03aa064c0e084e307da31bc0f28f4d1dae3dbc7a18f5901b60494078402f807e000c3508221072a0e6485d844f262e0e6c0cc819703be02541a78b2f09c60114637817b1ec5000e110839507320e6c0cc8197007e011c2a880030d82003c0bb81df012a07640eb802f089e03ec25584e50a5212c419e84d703f6137402281f5071e0ae406392a302ae0a240499401053900be85d82ed2ac601b435581b90395000e0238221072a0e640cb803f0ba2000c73b8f5503363d7a001c22107320e6c000802f07020dfc1c18047007e065c2e88551072a000c7ae8f631e8e3d44739804b01b6197c0a481fd00622624096400384420e641cd8001005e0e041bf8383008e00fc0cb85d10aa20e54082805300963d340018f451cde14f446b82cb0101014e73a819b1ea5012e98580db07fa197c0ef8095069e487c0e182c324824ac46368e7b1dae3d0c7ac8827006203c2023c55902a604d47bb800f02ee0c0c5de854516f500fe2f785f70dd60024007811f027a022409a8c8a80470dfc000401d803a14c4031401d8012010400e802300ae012c9658067001e00fa011c38300820074111817f001a008c007814703aa153c284803f0aaa540c0f58456807f010411181d506fe016404b952b03a24b42012d0a720e6025a011c3830082008601f8206803b0e0401080c500a6008400480410446009400e8021001201040118159008e025c02b80e50aa615540488441001e07aa023c37f00b254ac1cc805f0155008e00e802100120dfc02c8023008e0e6402fc15308b1011e1c0837f008250940f1801d1802309c00489af00b20d04023805700de33fa023c041284a0164004822306fe008400e80230c62098c0e38019008e120c1e4947701dd011e19d8096804702aca8180b4803b0084004838100820dfc02c8223069e4c2c00e802300a6017c03880ab2a56011a038c2c30d561a8434d804100b2088c3768631052a029c13192db08360f140d3859d165e101c0cf819700c60064056405f8082009603880ab1086083c00780f680470164965807f017d0086004804100b2088c0128023004201f41a7805f2596012c56d87ab2676006403c8075079e047415e405f8082088c03e834f0d560084004837f00b2107c0428047073248248fc88e30032003caaa81a0808f0104111834f007e0e041bf80590dda011c00c802e808f1a8434d8135008e08f40c340478682017c91f8046810b2fec24e407d8106014a03bc1b71405017e1a0805f135d016600780090149014e00780a880830dd41b58000806b0dd404781f108b1002e1a3800a805f0dac02b808e803f007c54680010706007c0178009000e002401a808f1fca3ffc7228eb503fa050402080b7006240648f583ed08020d0419d901f041e21d2017c02f0a8a150c29e8a8b035e2a22017ca910a8214ec54d81af154d007e00083830012001c00f802f006a023c02b8053017614ec5de9067286e00ec28f8e4280a7063c0468ad1149e014c1b0805916fe08043c991d9022d016627b913b18dd014e04c830316fd00d61ca8052805f00041c18009000e1bb401a8347072a0dac01780bb1c1900d667f8e45247e02ec43a8ad0803f00041c18009000e007c0298395006a33fc91f8875068100d600080350132013624c851f23b2306c6878558806b14f45bd402f864e32fc243811302be0254706802f1f1609bc7c0921f0d22008c06e80ae805f00c40c88be31e9a3d6413781fd1e863d3c0268f6a803f151405d8e45068e3832003c00106a2023c02b8105003e04dc00285450176001c1a0401f868226bc4f585450176001e71c82cb1bd10016002836306be0162002ca1b06ca0462000c00f006a01dc0008199032e0e541cd8007005e4d540029073292632840b0801f006a00040cc83950736001c65081610b42540c2f881bf027a03dc0b280ea803f01f404a8555003e01a203ec1f903b24c7c25c407b9fbe03a45e58861143501de00083950736001c017935520e605840028179028601dc29085512a0601f45fc818b027202ec23c8de302e2353a03bc179000e058403b956d0162051a03bc001000e05841ca8179073601dc5fd8bf904ce039c30280b102dd01de0178005028600040c7800702c2540c2969335020e04e4aac816700e701cc3a3402f800a00040039073073232840b08163006a1edc1cd8395032e06641c28361005e05e410f81b900ee540c29685f1282e18c4083850b0aaa56d4962817480ef4a1413094f5018100be0cc81970736)) (q (ReplayFast.packedGroup 5 0x50b41b093550b42003c005806d0392053c003855100d1002e00480250016038cae58094800b003c009801d003616841c0935506fe0d841ca8399031e00241c1802101e641cc2aa800d058a065c0cc8019012a0044977869116ea12e402481ed000a0274069807b004e00ac8f58d91085e0fc40b98eac805702747e5803b1ee209bc7e34005802604140028073026d008600e83950012065c0cc80190aaa053c04a9323041e572c02486c12456509200dc39507060084009c1150066006c022801300561c1c1a3854f0005004e007801b006600ac481804507020dfc4d789cb2536214c3cc802d0026023c1a0832101424a344e7402d8066006c022837f13960e044d7818f0e8e27aa015c02f0a6200ac00d800f13d600f407b85b3005a028201ec9eb001200bc298801b008a277420895b10066190c00d832b0c361b7c007929b043209ac08d8855294a158c23b8077141500b60078009003600cc19581b1037e26bc0a6929b1a4a282a015c9a100360074022401b807a275c00d84f700661c1c2b781610006006401f89af005a1d0401589eb043a105c2d386f9098100ae0158e0a807f00cc00781b1070a095c4f589dd0e72145c1fd403d93d656c400d84170066190c007801d1342186c29e84f700121b7c06f8135037e477c0a68a031416158c362826a8037006c4fe4033801e005450b4017801e04a409e812b002a00c400b80330516155423b8531012e0e0417e89af13d6191c05d803d08e210444ee403d8faa21540be8a168067002401e8031259e155400c948b006640ac047403d801e00f42028031002e0074a3792cf0aaa04ac01f800901aa27ac04b838105fa26bc90580bb0efe222c6f78e111bb2065486783da807f00c401f8016807b00f40188017001e00fe0048109004900f601e910f001e006400a813d09e6153a01ec031002e0d340198163259e15542848159001e06240f389eb06fe0e044d780bb1c4e38ac6ec810b184a043c6f740178002005c0b04033a4860d1c2a38044806300640189243068e141c00086c1097600c41a394930002490c284850702c60064019813105d2003c09e81e700aa15fa019c34d0b2d00c62aa801900622fdc0a98ce48063003c2aa812b0252023c05e90a6805f003c11080030a3e00bc0268559021241ca017c0010d82147c0da401b80b6033a00bc05d008900561c38383036601ac0aa86e902c2011400180190e1e00542aa8009038a0e540df817b0185005600086c10646058402280c9033a1582008c16b02d2006a001cb150006088400883950d4200041a785fb0be60dfc1c1839b032e003c0ef813d002a02242cc86dc8023) (q (ReplayFast.packedGroup 4 0xa005c00f001217ec30185f3001a022400581de801b00340bf8002801b003c00a800d00060e6c008400d801a005c0078003002a27041034017801e007401a8000801b0034001800f002a07e4103400d800e25bc004800d0006003c00a80c9002315540eb8038801b0024001800f001a15540eb83bb02690036001800712de0044003800d02462bcc28e809a801b003405040119d8605b46b7400b984603b426c400780460dfc005800712ea387419682b50332004400c8555001a06b41c28017129a080c18f869f0036003c0f080b2803737140ff401780460dfc0b0800b00220cb4003800d035a155400c8199073625d40a882b5002e0604024800f029e04cc06884e8802f3d2404a4011800600bc0b0400b800e0cb40474007872a08841ca837f070e003400c8041070a158400b91cb001e153c09e81290e7e4c4c1f18c23283e052c05091f11d8500161ca8399001603cc002800720e6000a003c199001e0e541cc800b01e60014004838106fe0e0c003809500360d849aa8013003e065c0178011221e1b740c684e2803700140014007800a000c0078013003a16841c0935506fe0d841ca8399001603cc00280090706155c01781291836001c00f80cb0d3e261c637400b800a00741ca839900120e041bf8383032e066401780130006) (ReplayFast.packedGroup 3 0x13000e0014003800302c200bc0018009008216840004009800600240418001800614248dc8001001e155409080b28013000ca49800102ba03e41cc82ba800f000c110803108b1000e0058009001e00d40018009001652040078015000e1554014400b80120074000400980160e54004400b88b2002c007813d2625002e00680368013003400888090006002c00b9271001e001c004839921760bb415c8019071e055c2aa80508033003c00a40118016005c938800f00224a8ca1b813f010e0194007800703620e3a008c003001a004200bc00d0002000c0028011803230c2005c00b001e00242fd85f302de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32325 : (runProg 6 (evenMask 217) (s32325,get4 s32325 0) p32325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h60 h64 h78 h79 h95 h96 h103 h106 h108 h112 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32325 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7695,(R u1 Z6 1)⟩,⟨(R u4 Z990 4),(R Z4882 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6014,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z6922 u13 13),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4143,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z5234,Z1165,Z1165⟩,⟨(R Z2056 u48 48),(R Z6270 u13 13),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2918 57),Z7071,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4496,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u31 31),(R (R Z5500 u60 60) u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2321 u13 13),Z6541,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3207 u128 128),Z7245,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4723 u60 60) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R (R Z5740 u60 60) u103 103) u124 124),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2599,(R Z6766 u13 13),Z2599,Z2599⟩,⟨Z3540,Z7420,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7819,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z5071,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z6967,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z254,Z4224,Z254,Z254⟩,⟨Z1221,Z5288,Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z7116,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z506 15),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1394,Z5562,Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6618,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7290,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),Z5806,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2647,Z6790,Z2647,Z2647⟩,⟨Z3583,Z7475,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z5114,Z1100,Z1100⟩,⟨Z1954,Z6142,Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6996 u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4309,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1279 121),Z5336,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6394,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7167,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4637 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u13 13),(R (R (R Z5660 u60 60) u103 103) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u15 Z2419 15),Z6702,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3412,(R Z7328 u13 13),Z3412,Z3412⟩⟩,⟨⟨Z908,(R Z4797 u78 78),Z908,Z908⟩,⟨(R u106 Z1740 106),(R (R Z5854 u60 60) u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2692 u60 60),Z6845,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,(R (R Z5187 u60 60) u124 124),Z1123,Z1123⟩,⟨Z1976,Z6222,Z1976,Z1976⟩,⟨Z2891,Z7042,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z366 68),Z4368,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z5412 u60 60) u124 124),Z1325,Z1325⟩,⟨(R Z2236 u108 108),Z6470,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7198,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4697 u60 60) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1518,Z5703,Z1518,Z1518⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6737,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,⟨Z3471,(R Z7358 u13 13),Z3471,Z3471⟩⟩,⟨⟨Z961,(R Z4848 u78 78),Z961,Z961⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z6894,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3719,(R Z7647 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7746,(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z4894 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z6033,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R (R Z6927 u13 13) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z4175,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R Z5259 u103 103),Z1178,Z1178⟩,⟨Z2072,(R Z6278 u13 13),Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z7078,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R (R Z4502 u60 60) u124 124),Z436,Z436⟩,⟨(R u95 Z1372 95),(R (R Z5507 u60 60) u124 124),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2336,(R Z6549 u108 108),Z2336,Z2336⟩,⟨(R u64 Z3216 64),Z7253,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u31 31),(R (R Z4727 u60 60) u124 124),(R (R u15 (R Z728 u13 13) 15) u31 31),(R (R u15 (R Z728 u13 13) 15) u31 31)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5746 u103 103),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2607,(R Z6773 u13 13),Z2607,Z2607⟩,⟨Z3547,Z7430,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R Z7833 u108 108),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z5080,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1929,Z6090,Z1929,Z1929⟩,⟨(R u117 Z2785 117),Z6976,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4241 u60 60) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1228 96),Z5298,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2167 106),Z6338,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2943 121),Z7124,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z529,Z4597,Z529,Z529⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5574 u60 60) u124 124),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6638,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3341,(R Z7297 u13 13),Z3341,Z3341⟩⟩,⟨⟨Z864,(R Z4778 u78 78),Z864,Z864⟩,⟨(R u1 Z1663 1),(R (R Z5814 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6816,Z2659,Z2659⟩,⟨Z3589,Z7491,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z5139 u103 103),Z1105,Z1105⟩,⟨Z1962,(R Z6170 u13 13),Z1962,Z1962⟩,⟨(R u117 Z2833 117),Z7019,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4328 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,(R (R Z5360 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2196,Z6410,Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R Z7177 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,Z5676,Z1481,Z1481⟩,⟨(R u112 Z2430 112),Z6718,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3420,(R Z7337 u13 13),Z3420,Z3420⟩⟩,⟨⟨Z915,(R (R Z4802 u78 78) u103 103),Z915,Z915⟩,⟨Z1750,(R (R Z5861 u60 60) u124 124),Z1750,Z1750⟩,⟨Z2704,Z6870,Z2704,Z2704⟩,⟨Z3647,Z7591,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4016 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,Z5192,Z1127,Z1127⟩,⟨Z1986,(R Z6236 u13 13),Z1986,Z1986⟩,⟨Z2898,Z7050,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),Z4397,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,(R (R Z5416 u60 60) u124 124),Z1331,Z1331⟩,⟨(R Z2240 u108 108),Z6486,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7212,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z665,Z4704,Z665,Z665⟩,⟨(R u96 Z1527 96),Z5707,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6744,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R Z7379 u13 13),Z3495,Z3495⟩⟩,⟨⟨Z968,(R (R Z4855 u78 78) u103 103),Z968,Z968⟩,⟨(R Z1816 u103 103),(R Z5968 u13 13),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2736 53),Z6898,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,Z7664,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7755,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4898 u60 60) u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z6934,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4180 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),(R Z5267 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R Z6286 u13 13),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7089,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4520 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1376,(R (R Z5529 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2346,Z6557,Z2346,Z2346⟩,⟨(R u95 Z3257 95),Z7272,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4753 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R (R Z5750 u60 60) u103 103) u124 124),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2611,(R Z6777 u13 13),Z2611,Z2611⟩,⟨Z3566,Z7440,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R Z7843 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z6980,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4250,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),Z5308,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),Z6358,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2951 57),(R Z7132 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z543,Z4608,Z543,Z543⟩,⟨(R u96 Z1426 96),Z5582,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2401,Z6658,Z2401,Z2401⟩,⟨Z3355,(R (R Z7302 u13 13) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z888,(R Z4782 u78 78),Z888,Z888⟩,⟨(R u65 Z1698 65),(R (R Z5829 u60 60) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6825,Z2665,Z2665⟩,⟨Z3595,Z7512,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3882,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R Z5162 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1968,Z6193,Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z7024,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4352,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R Z5372 u103 103),Z1311,Z1311⟩,⟨Z2214,(R Z6430 u108 108),Z2214,Z2214⟩,⟨(R u121 Z3036 121),(R Z7182 u13 13),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4681 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,(R (R Z5684 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u112 Z2482 112),(R Z6726 u108 108),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,(R Z7343 u13 13),Z3451,Z3451⟩⟩,⟨⟨Z924,(R Z4811 u78 78),Z924,Z924⟩,⟨Z1765,(R (R Z5866 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2715,Z6878,Z2715,Z2715⟩,⟨Z3677,Z7633,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4033 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1139,Z5206,Z1139,Z1139⟩,⟨Z2001,(R Z6248 u13 13),Z2001,Z2001⟩,⟨(R Z2907 u128 128),(R Z7057 u13 13),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4410 u60 60) u124 124),Z384,Z384⟩,⟨Z1337,Z5446,Z1337,Z1337⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),Z6506,(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,⟨(R u64 Z3170 64),Z7228,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z669,Z4713,Z669,Z669⟩,⟨Z1533,(R Z5721 u103 103),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7386 u13 13),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z976 4),(R Z4868 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z5982,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z6906,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3732,Z7675,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R Z7760 u108 108),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R Z4903 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1887 53),Z6061,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2761 53),Z6942,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z248,Z4196,Z248,Z248⟩,⟨(R Z1208 u32 32),(R (R Z5282 u60 60) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6306,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2933 121),Z7107,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4538 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u95 Z1384 95),(R Z5540 u103 103),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2357,Z6602,Z2357,Z2357⟩,⟨(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64),Z7280,(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z4759 u78 78),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5793 u60 60) u124 124),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2635,Z6786,Z2635,Z2635⟩,⟨Z3575,Z7449,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1091,Z5103,Z1091,Z1091⟩,⟨Z1948,Z6126,Z1948,Z1948⟩,⟨(R u53 Z2809 53),Z6989,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z296 15),Z4297,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u121 Z1270 121),Z5312,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6378,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7154,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4612 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨Z2415,(R Z6678 u108 108),Z2415,Z2415⟩,⟨Z3375,(R Z7309 u13 13),Z3375,Z3375⟩⟩,⟨⟨Z897,(R Z4793 u78 78),Z897,Z897⟩,⟨Z1724,Z5834,Z1724,Z1724⟩,⟨Z2670,Z6835,Z2670,Z2670⟩,⟨Z3620,Z7527,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z5171,Z1119,Z1119⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u64 Z2876 64),Z7032,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4358 u60 60) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R (R Z5405 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2232,Z6453,Z2232,Z2232⟩,⟨(R u121 Z3040 121),Z7190,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z644,Z4689,Z644,Z644⟩,⟨Z1508,Z5697,Z1508,Z1508⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),(R Z6732 u13 13),(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨Z3464,(R Z7350 u13 13),Z3464,Z3464⟩⟩,⟨⟨Z941,(R Z4824 u78 78),Z941,Z941⟩,⟨Z1782,(R (R Z5870 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6889,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,Z7641,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,Z5223,Z1158,Z1158⟩,⟨Z2033,(R Z6254 u13 13),Z2033,Z2033⟩,⟨(R Z2911 u128 128),(R Z7064 u13 13),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4472 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2316,Z6522,Z2316,Z2316⟩,⟨Z3178,Z7236,Z3178,Z3178⟩⟩,⟨⟨(R Z675 u13 13),Z4717,(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R u96 Z1541 96),(R Z5728 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2582,(R Z6759 u108 108),Z2582,Z2582⟩,⟨Z3531,(R Z7393 u13 13),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z984 4),(R Z4875 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z5998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R Z6917 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,Z7685,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7714,(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6018,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z6924 u13 13),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4144,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u95 Z1169 95),Z5250,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u112 Z2067 112),(R Z6272 u13 13),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2919 57),Z7072,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4498,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1367 u31 31),(R (R Z5503 u60 60) u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2325,Z6542,Z2325,Z2325⟩,⟨(R Z3208 u128 128),Z7246,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4724 u60 60) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5742 u103 103),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2600,(R Z6767 u13 13),Z2600,Z2600⟩,⟨Z3543,Z7423,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7823 u108 108),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z5072,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z6078,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),Z6968,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z257,Z4236,Z257,Z257⟩,⟨(R u96 Z1223 96),(R (R Z5289 u60 60) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z7118,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4548 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),(R (R Z5563 u60 60) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2377 112),Z6622,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z7294 u13 13),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z849 65),(R Z4766 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1649 96),(R (R Z5808 u60 60) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,Z6791,Z2648,Z2648⟩,⟨Z3585,Z7476,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z5130,Z1101,Z1101⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z6997,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4311,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1280 121),(R (R Z5337 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨Z2999,(R Z7173 u13 13),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4638 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z5661 u103 103),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u15 Z2420 15),Z6713,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3413,(R Z7329 u13 13),Z3413,Z3413⟩⟩,⟨⟨Z911,(R Z4798 u78 78),Z911,Z911⟩,⟨(R u106 Z1743 106),Z5856,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2693,Z6846,Z2693,Z2693⟩,⟨Z3642,Z7584,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3985 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,Z5188,Z1124,Z1124⟩,⟨Z1982,Z6224,Z1982,Z1982⟩,⟨Z2892,Z7043,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z367 68),(R Z4377 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,Z5413,Z1326,Z1326⟩,⟨(R Z2237 u108 108),(R Z6474 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7199,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4698 u60 60) u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1519,Z5704,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6738,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,(R Z7359 u13 13),Z3472,Z3472⟩⟩,⟨⟨Z964,(R (R Z4850 u78 78) u103 103),Z964,Z964⟩,⟨(R Z1813 u103 103),Z5958,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2731 53),Z6895,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3721,Z7648,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z7749 u108 108),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6034,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z6928 u13 13),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4177 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z5260 u103 103),Z1182,Z1182⟩,⟨(R u112 Z2073 112),(R Z6280 u13 13),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2926 57),Z7079,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,(R (R Z4504 u60 60) u124 124),Z440,Z440⟩,⟨(R u95 Z1373 95),Z5508,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2342,(R Z6550 u108 108),Z2342,Z2342⟩,⟨(R Z3237 u31 31),Z7254,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u31 31),(R (R Z4728 u60 60) u124 124),(R (R u15 (R Z729 u13 13) 15) u31 31),(R (R u15 (R Z729 u13 13) 15) u31 31)⟩,⟨(R u95 Z1594 95),(R (R (R Z5747 u60 60) u103 103) u124 124),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2608,(R (R Z6774 u13 13) u108 108),Z2608,Z2608⟩,⟨Z3548,Z7431,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R Z7834 u108 108),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z5084,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z6094,Z1931,Z1931⟩,⟨(R u117 Z2786 117),(R Z6977 u108 108),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4242 u60 60) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1231,(R (R Z5304 u60 60) u124 124),Z1231,Z1231⟩,⟨(R u106 Z2169 106),Z6342,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2944 121),Z7126,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z535,Z4604,Z535,Z535⟩,⟨(R (R Z1420 u32 32) u60 60),Z5576,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6642,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3351,(R Z7299 u13 13),Z3351,Z3351⟩⟩,⟨⟨Z873,(R Z4779 u78 78),Z873,Z873⟩,⟨(R u65 Z1689 65),(R (R Z5815 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6818,Z2660,Z2660⟩,⟨Z3591,Z7501,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R (R Z5145 u60 60) u103 103) u124 124),Z1107,Z1107⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨(R u117 Z2834 117),Z7020,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4336,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,Z5361,Z1300,Z1300⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z7178 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4678,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u95 Z1485 95),(R (R Z5677 u60 60) u124 124),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u112 Z2433 112),Z6719,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3422,(R Z7339 u13 13),Z3422,Z3422⟩⟩,⟨⟨Z916,(R Z4804 u78 78),Z916,Z916⟩,⟨(R u106 Z1752 106),Z5862,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2705,Z6872,Z2705,Z2705⟩,⟨Z3671,Z7593,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4025 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,Z5194,Z1128,Z1128⟩,⟨Z1990,(R Z6238 u13 13),Z1990,Z1990⟩,⟨Z2901,(R Z7053 u13 13),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z377 68),Z4405,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1334,Z5417,Z1334,Z1334⟩,⟨Z2241,Z6493,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7220,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z666,Z4708,Z666,Z666⟩,⟨(R u96 Z1528 96),(R Z5717 u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6745,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7380 u13 13),Z3498,Z3498⟩⟩,⟨⟨Z969,(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),Z969,Z969⟩,⟨(R Z1817 u103 103),Z5970,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2737 117),(R Z6901 u13 13),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3727,(R Z7668 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7756,(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4899 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6935,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z4183,Z225,Z225⟩,⟨Z1205,Z5277,Z1205,Z1205⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7091,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4524 u103 103),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1377,Z5531,Z1377,Z1377⟩,⟨Z2347,Z6558,Z2347,Z2347⟩,⟨(R Z3258 u128 128),Z7274,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4754 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R (R Z5751 u60 60) u103 103) u124 124),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2613,Z6781,Z2613,Z2613⟩,⟨Z3568,Z7441,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,Z7849,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z5088,Z1087,Z1087⟩,⟨Z1939,Z6114,Z1939,Z1939⟩,⟨Z2806,Z6982,Z2806,Z2806⟩⟩,⟨⟨Z281,Z4252,Z281,Z281⟩,⟨(R u57 Z1248 57),Z5309,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2181 106),Z6361,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2953 57),Z7133,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4609 u60 60) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1431 96),Z5583,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2412,Z6662,Z2412,Z2412⟩,⟨Z3357,(R Z7303 u13 13),Z3357,Z3357⟩⟩,⟨⟨Z891,(R Z4783 u78 78),Z891,Z891⟩,⟨(R u65 Z1700 65),Z5830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6827,Z2666,Z2666⟩,⟨Z3596,Z7516,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,Z5164,Z1115,Z1115⟩,⟨Z1969,Z6194,Z1969,Z1969⟩,⟨(R u117 Z2847 117),(R Z7027 u108 108),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4354,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R (R Z5387 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2215,Z6434,Z2215,Z2215⟩,⟨(R u121 Z3037 121),(R (R Z7183 u13 13) u108 108),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4682 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,Z5686,Z1505,Z1505⟩,⟨(R u112 Z2484 112),Z6727,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,(R Z7347 u13 13),Z3456,Z3456⟩⟩,⟨⟨Z935,(R Z4812 u78 78),Z935,Z935⟩,⟨Z1770,(R (R Z5867 u60 60) u124 124),Z1770,Z1770⟩,⟨(R Z2716 u124 124),Z6884,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3682,Z7637,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4035 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),Z5207,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2002,(R Z6250 u13 13),Z2002,Z2002⟩,⟨Z2908,(R Z7058 u13 13),Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R Z4412 u60 60) u124 124),Z387,Z387⟩,⟨Z1338,(R (R Z5451 u60 60) u124 124),Z1338,Z1338⟩,⟨(R (R Z2266 u42 42) u60 60),Z6510,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u64 Z3171 64),Z7232,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z670,Z4714,Z670,Z670⟩,⟨Z1535,(R (R (R Z5722 u60 60) u103 103) u124 124),Z1535,Z1535⟩,⟨Z2560,Z6752,Z2560,Z2560⟩,⟨Z3506,(R (R Z7388 u13 13) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z978 4),(R Z4872 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z5986,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z6907,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3733,(R Z7679 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,Z7763,(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z5057,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z6062,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6943,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z249,Z4208,Z249,Z249⟩,⟨(R u96 Z1210 96),Z5284,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6309,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4540 u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u95 Z1385 95),Z5555,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2358,Z6606,Z2358,Z2358⟩,⟨Z3317,(R Z7283 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z811,(R Z4760 u78 78),Z811,Z811⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5794,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2639,Z6787,Z2639,Z2639⟩,⟨Z3577,Z7450,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,Z5106,Z1093,Z1093⟩,⟨Z1949,Z6129,Z1949,Z1949⟩,⟨(R u53 Z2810 53),Z6990,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4301 u60 60) u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1271 121),(R (R Z5324 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6382 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u121 Z2979 121),Z7159,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4616,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u31 31),(R Z5654 u103 103),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u15 Z2416 15),(R Z6682 u108 108),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3378,(R Z7310 u13 13),Z3378,Z3378⟩⟩,⟨⟨Z901,(R Z4794 u78 78),Z901,Z901⟩,⟨(R Z1734 u42 42),(R (R Z5835 u60 60) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z6837,Z2678,Z2678⟩,⟨Z3632,Z7528,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3889,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R (R Z5180 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1973,(R Z6214 u108 108),Z1973,Z1973⟩,⟨(R u64 Z2877 64),Z7034,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4360 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1319,Z5407,Z1319,Z1319⟩,⟨Z2233,Z6454,Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z7191,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z645,Z4690,Z645,Z645⟩,⟨Z1509,Z5698,Z1509,Z1509⟩,⟨(R u112 (R Z2502 u108 108) 112),Z6733,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩,⟨Z3465,(R Z7354 u13 13),Z3465,Z3465⟩⟩,⟨⟨Z942,(R Z4825 u78 78),Z942,Z942⟩,⟨Z1787,Z5871,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6890,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,Z7644,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u95 Z1160 95),Z5231,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2036,(R Z6262 u13 13),Z2036,Z2036⟩,⟨(R u57 Z2914 57),(R Z7065 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4480,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,(R (R Z5485 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z2318 u13 13),Z6526,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3183,Z7238,Z3183,Z3183⟩⟩,⟨⟨(R Z676 u13 13),Z4720,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1544,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1544,Z1544⟩,⟨Z2583,Z6760,Z2583,Z2583⟩,⟨Z3534,Z7399,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z986 4),(R Z4879 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6002,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z6919 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,Z7691,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,Z7719,(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R Z4892 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6022,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6925 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4160,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u95 Z1172 95),(R (R Z5255 u60 60) u124 124),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u112 Z2070 112),(R (R Z6274 u13 13) u108 108),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2920 57),Z7075,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4499,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1368 95),Z5504,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2328,Z6545,Z2328,Z2328⟩,⟨Z3209,Z7250,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4725 u60 60) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R (R (R Z5744 u60 60) u103 103) u124 124),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2601,(R Z6768 u13 13),Z2601,Z2601⟩,⟨Z3545,Z7424,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R Z7824 u108 108),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z5074,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u103 103),(R Z6082 u108 108),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2783 117),Z6972,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z264,Z4238,Z264,Z264⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z6330 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7122,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,(R Z4552 u103 103),Z517,Z517⟩,⟨(R (R Z1417 u32 32) u60 60),Z5564,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R u106 Z2379 106),Z6630,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3337,(R Z7295 u13 13),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R Z4767 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5811 u60 60) u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2649,Z6796,Z2649,Z2649⟩,⟨Z3586,(R Z7479 u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R (R Z5135 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1959,(R Z6150 u108 108),Z1959,Z1959⟩,⟨(R u53 Z2821 53),Z6998,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4314,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1282,Z5338,Z1282,Z1282⟩,⟨Z2191,Z6406,Z2191,Z2191⟩,⟨(R u57 Z3010 57),(R Z7175 u13 13),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4640 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u95 Z1475 95),(R Z5662 u103 103),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u15 Z2421 15),(R Z6715 u13 13),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3417,(R Z7332 u13 13),Z3417,Z3417⟩⟩,⟨⟨Z913,(R Z4799 u78 78),Z913,Z913⟩,⟨Z1744,(R (R Z5857 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2698,(R Z6864 u108 108),Z2698,Z2698⟩,⟨Z3644,Z7586,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3987 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R (R Z5190 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1983,Z6226,Z1983,Z1983⟩,⟨Z2895,(R Z7048 u108 108),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),Z4385,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,Z5414,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6478,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7205,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z663,(R (R Z4699 u60 60) u124 124),Z663,Z663⟩,⟨Z1520,(R (R Z5705 u60 60) u124 124),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6741,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7360 u13 13),Z3489,Z3489⟩⟩,⟨⟨Z966,(R (R Z4851 u78 78) u103 103),Z966,Z966⟩,⟨(R Z1814 u103 103),Z5962,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2732 53),(R Z6896 u108 108),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3722,Z7649,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z7750,(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R Z4896 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z6038 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R Z6929 u13 13),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4178 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,(R (R (R Z5265 u60 60) u103 103) u124 124),Z1186,Z1186⟩,⟨(R u112 Z2076 112),(R Z6282 u13 13),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2927 57),Z7080,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z461,Z4510,Z461,Z461⟩,⟨(R u95 Z1374 95),(R Z5521 u103 103),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2344,Z6553,Z2344,Z2344⟩,⟨(R u95 Z3255 95),Z7268,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u31 31),Z4730,(R (R u15 (R Z731 u13 13) 15) u31 31),(R (R u15 (R Z731 u13 13) 15) u31 31)⟩,⟨(R u95 Z1597 95),(R Z5748 u103 103),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2609,(R Z6775 u13 13),Z2609,Z2609⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7838,(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z5085 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1933,(R Z6106 u13 13),Z1933,Z1933⟩,⟨(R u117 Z2787 117),Z6978,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,(R (R Z4244 u60 60) u124 124),Z277,Z277⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6350,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2945 121),Z7130,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4605,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1421 96),(R (R Z5578 u60 60) u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 Z2388 112),Z6646,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R Z7300 u13 13),Z3352,Z3352⟩⟩,⟨⟨Z882,(R Z4780 u78 78),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5816,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6819,Z2661,Z2661⟩,⟨Z3593,Z7502,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z5146 u103 103),Z1110,Z1110⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨(R u117 Z2836 117),(R Z7022 u108 108),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4340,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R (R (R Z5370 u60 60) u103 103) u124 124),Z1302,Z1302⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z7180 u13 13),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4679,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u95 Z1487 95),Z5678,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2439,Z6721,Z2439,Z2439⟩,⟨Z3424,(R Z7340 u13 13),Z3424,Z3424⟩⟩,⟨⟨Z917,(R Z4805 u78 78),Z917,Z917⟩,⟨(R u106 Z1755 106),(R (R Z5863 u60 60) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2713 u124 124),(R Z6874 u108 108),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3674,Z7594,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4028 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R Z5197 u103 103),Z1129,Z1129⟩,⟨Z1995,(R Z6242 u13 13),Z1995,Z1995⟩,⟨Z2904,(R Z7055 u13 13),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),Z4406,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1335,(R (R Z5428 u60 60) u124 124),Z1335,Z1335⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z6494,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7223,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z667,(R (R Z4710 u60 60) u124 124),Z667,Z667⟩,⟨(R u96 Z1530 96),(R Z5719 u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6746,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,(R Z7384 u13 13),Z3500,Z3500⟩⟩,⟨⟨Z970,(R (R Z4857 u78 78) u103 103),Z970,Z970⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6902,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3729,Z7669,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7757,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1883 53),Z6050,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2759 53),Z6936,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z4188,Z228,Z228⟩,⟨(R Z1206 u32 32),Z5279,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2102 57),Z6298,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),Z7096,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z469,(R Z4529 u103 103),Z469,Z469⟩,⟨(R u95 Z1378 95),(R Z5538 u103 103),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2348,Z6561,Z2348,Z2348⟩,⟨(R u64 Z3266 64),Z7275,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4756 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5752 u103 103),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2623,Z6782,Z2623,Z2623⟩,⟨Z3570,Z7442,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z5100,Z1088,Z1088⟩,⟨Z1942,Z6118,Z1942,Z1942⟩,⟨(R u53 Z2807 53),Z6986,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4257,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1265 121),(R (R Z5310 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2182 106),Z6362,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2955 57),Z7134,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4610 u60 60) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1432 96),(R (R Z5584 u60 60) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2413,Z6666,Z2413,Z2413⟩,⟨Z3359,(R Z7304 u13 13),Z3359,Z3359⟩⟩,⟨⟨Z892,(R Z4785 u78 78),Z892,Z892⟩,⟨Z1706,(R (R Z5832 u60 60) u124 124),Z1706,Z1706⟩,⟨Z2667,Z6829,Z2667,Z2667⟩,⟨Z3603,Z7518,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,(R (R Z5169 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1970,Z6202,Z1970,Z1970⟩,⟨Z2859,(R Z7028 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),Z4356,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1315,(R (R Z5394 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2228,Z6442,Z2228,Z2228⟩,⟨(R u121 Z3038 121),(R Z7184 u13 13),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4683 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,Z5694,Z1506,Z1506⟩,⟨(R u112 Z2489 112),Z6728,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3458,(R (R Z7348 u13 13) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z938,(R Z4822 u78 78),Z938,Z938⟩,⟨Z1771,Z5868,Z1771,Z1771⟩,⟨(R Z2717 u124 124),(R Z6885 u13 13),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3684,Z7639,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),(R (R Z5219 u60 60) u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2003,(R Z6252 u13 13),Z2003,Z2003⟩,⟨(R Z2909 u128 128),(R Z7062 u13 13),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4418,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R (R (R Z5461 u60 60) u103 103) u124 124),Z1339,Z1339⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z6514 u108 108),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨(R u64 Z3172 64),Z7234,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z671,Z4715,Z671,Z671⟩,⟨(R u96 Z1537 96),(R Z5723 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2576,Z6754,Z2576,Z2576⟩,⟨Z3527,(R (R Z7389 u13 13) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5989,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),Z6913,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3735,Z7682,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7764,(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z5061,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z6069,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6953,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z250,(R Z4212 u103 103),Z250,Z250⟩,⟨Z1212,Z5286,Z1212,Z1212⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6310,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),Z7112,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4541 u60 60) u103 103) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u95 Z1386 95),(R (R Z5556 u60 60) u124 124),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2368,(R Z6610 u108 108),Z2368,Z2368⟩,⟨Z3319,Z7287,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R Z4763 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1643 96),Z5795,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,(R Z6788 u108 108),Z2645,Z2645⟩,⟨Z3581,Z7451,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1097,(R (R Z5112 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1951,Z6130,Z1951,Z1951⟩,⟨(R u53 Z2817 53),Z6994,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z304,(R (R Z4302 u60 60) u124 124),Z304,Z304⟩,⟨(R u121 Z1274 121),(R Z5329 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6386,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7161,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4620,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1470 u13 13) u31 31),(R Z5655 u103 103),(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨(R u15 Z2417 15),Z6690,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3382,(R Z7316 u13 13),Z3382,Z3382⟩⟩,⟨⟨Z903,(R Z4795 u78 78),Z903,Z903⟩,⟨(R Z1736 u42 42),(R (R Z5836 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,Z6842,Z2679,Z2679⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3891,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,Z5182,Z1121,Z1121⟩,⟨Z1974,Z6218,Z1974,Z1974⟩,⟨Z2878,(R Z7037 u13 13),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),Z4362,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R (R Z5409 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2234,Z6456,Z2234,Z2234⟩,⟨(R Z3050 u124 124),Z7192,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4694,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1510,(R (R Z5699 u60 60) u124 124),Z1510,Z1510⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6734,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,⟨Z3467,(R Z7356 u13 13),Z3467,Z3467⟩⟩,⟨⟨Z952,(R (R (R Z4846 u60 60) u78 78) u124 124),Z952,Z952⟩,⟨Z1789,(R (R Z5872 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z6891,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,Z7645,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z175,(R Z4046 u78 78),Z175,Z175⟩,⟨Z1161,(R (R Z5232 u60 60) u124 124),Z1161,Z1161⟩,⟨(R Z2052 u48 48),(R Z6266 u13 13),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),(R Z7066 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4484,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u31 31),Z5486,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2319 u13 13),Z6537,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3205 u128 128),(R Z7243 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z677 u13 13),(R (R Z4721 u60 60) u124 124),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R Z1551 u78 78),(R Z5730 u103 103),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2585,Z6761,Z2585,Z2585⟩,⟨Z3538,Z7400,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z6006,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z6920 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,Z7693,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R Z7723 u108 108),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4893 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z6030,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z6926 u13 13),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4167,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u95 Z1175 95),Z5257,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u112 Z2071 112),(R (R Z6276 u13 13) u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2921 57),(R Z7077 u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4501 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R (R Z5506 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2334,Z6546,Z2334,Z2334⟩,⟨Z3211,(R Z7252 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),(R (R Z4726 u60 60) u124 124),(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z5745 u103 103),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2602,(R Z6769 u13 13),Z2602,Z2602⟩,⟨Z3546,Z7428,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7827,(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R Z5077 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6975,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z270,Z4240,Z270,Z270⟩,⟨(R u96 Z1226 96),Z5291,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),Z6334,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R Z7123 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z523,Z4592,Z523,Z523⟩,⟨(R Z1418 u60 60),Z5565,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u106 Z2380 106),(R Z6634 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3339,(R Z7296 u13 13),Z3339,Z3339⟩⟩,⟨⟨Z859,(R (R Z4773 u78 78) u103 103),Z859,Z859⟩,⟨Z1659,Z5812,Z1659,Z1659⟩,⟨Z2658,Z6800,Z2658,Z2658⟩,⟨Z3587,Z7483,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,Z5137,Z1103,Z1103⟩,⟨Z1961,Z6162,Z1961,Z1961⟩,⟨(R u53 Z2822 53),Z7018,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4324,Z334,Z334⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨Z2194,Z6409,Z2194,Z2194⟩,⟨(R u57 Z3011 57),(R Z7176 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4644,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 Z1476 95),Z5675,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u112 Z2428 112),Z6716,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3418,(R Z7333 u13 13),Z3418,Z3418⟩⟩,⟨⟨Z914,(R Z4801 u78 78),Z914,Z914⟩,⟨(R u106 Z1749 106),(R (R Z5860 u60 60) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2699,Z6865,Z2699,Z2699⟩,⟨Z3645,Z7590,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3993 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R (R Z5191 u60 60) u124 124),Z1126,Z1126⟩,⟨Z1984,(R Z6234 u13 13),Z1984,Z1984⟩,⟨Z2897,Z7049,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z372 68),Z4388,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,(R (R Z5415 u60 60) u124 124),Z1329,Z1329⟩,⟨(R Z2239 u108 108),Z6482,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7211,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z664,(R (R Z4700 u60 60) u124 124),Z664,Z664⟩,⟨(R Z1521 u32 32),(R (R Z5706 u60 60) u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6743 u108 108),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,(R Z7373 u13 13),Z3493,Z3493⟩⟩,⟨⟨Z967,(R (R Z4854 u78 78) u103 103),Z967,Z967⟩,⟨Z1815,(R Z5966 u13 13),Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z6897,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,Z7650,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,Z7751,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4897 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R Z6040 u13 13),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6933,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4179 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1195,(R Z5266 u103 103),Z1195,Z1195⟩,⟨(R Z2079 u103 103),(R Z6284 u13 13),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2928 57),Z7083,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4512,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1375,Z5524,Z1375,Z1375⟩,⟨Z2345,Z6554,Z2345,Z2345⟩,⟨(R u95 Z3256 95),Z7269,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z758,(R Z4752 u78 78),Z758,Z758⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z5749 u103 103),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2610,(R Z6776 u13 13),Z2610,Z2610⟩,⟨Z3563,(R Z7439 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,Z7840,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5086,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z6108 u13 13),Z1935,Z1935⟩,⟨(R u117 Z2788 117),Z6979,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4248,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5307 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2179 106),Z6354,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2946,Z7131,Z2946,Z2946⟩⟩,⟨⟨(R Z541 u79 79),Z4606,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1425 96),(R (R Z5581 u60 60) u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2391 106),(R Z6654 u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3353,(R Z7301 u13 13),Z3353,Z3353⟩⟩,⟨⟨Z885,(R (R (R Z4781 u60 60) u78 78) u124 124),Z885,Z885⟩,⟨(R u65 Z1694 65),(R (R Z5825 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6823,Z2662,Z2662⟩,⟨Z3594,Z7506,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z5147 u103 103),Z1113,Z1113⟩,⟨Z1966,Z6190,Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z7023,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4346,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R Z5371 u103 103),Z1305,Z1305⟩,⟨Z2212,Z6426,Z2212,Z2212⟩,⟨(R u57 Z3015 57),(R Z7181 u13 13),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4680,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,Z5682,Z1498,Z1498⟩,⟨(R (R Z2453 u79 79) u103 103),Z6725,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3430,(R Z7341 u13 13),Z3430,Z3430⟩⟩,⟨⟨Z922,(R (R (R Z4810 u60 60) u78 78) u124 124),Z922,Z922⟩,⟨Z1761,Z5864,Z1761,Z1761⟩,⟨(R Z2714 u124 124),(R Z6876 u108 108),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3675,Z7628,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4032 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5205 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1998,(R Z6246 u13 13),Z1998,Z1998⟩,⟨(R Z2906 u128 128),(R Z7056 u13 13),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4409 u60 60) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,Z5429,Z1336,Z1336⟩,⟨(R (R Z2264 u42 42) u48 48),Z6502,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3158,Z7224,Z3158,Z3158⟩⟩,⟨⟨Z668,(R (R Z4712 u60 60) u124 124),Z668,Z668⟩,⟨Z1531,(R Z5720 u103 103),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6748 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R Z7385 u13 13),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4858 u78 78) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5978,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6905,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3730,Z7674,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7759 u108 108),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z4902 u60 60) u78 78) u124 124),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6054,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6940,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z242,Z4194,Z242,Z242⟩,⟨(R Z1207 u32 32),Z5281,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6302,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2932 121),Z7103,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4536 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u95 Z1379 95),(R (R (R Z5539 u60 60) u103 103) u124 124),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2356,Z6562,Z2356,Z2356⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),Z7279,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R (R Z4757 u78 78) u103 103),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5792,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2634,Z6783,Z2634,Z2634⟩,⟨Z3574,Z7447,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,Z5101,Z1090,Z1090⟩,⟨Z1945,Z6122,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6988,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4277,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1268 121),(R (R Z5311 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6370,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u121 Z2977 121),Z7135,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4611 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1444 u124 124),(R (R Z5585 u60 60) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u15 Z2414 15),(R Z6674 u108 108),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3373,(R Z7305 u13 13),Z3373,Z3373⟩⟩,⟨⟨Z895,(R Z4790 u78 78),Z895,Z895⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨Z2669,(R Z6834 u108 108),Z2669,Z2669⟩,⟨Z3613,Z7525,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3885,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,Z5170,Z1118,Z1118⟩,⟨Z1971,Z6206,Z1971,Z1971⟩,⟨Z2869,Z7031,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4357 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,Z5395,Z1316,Z1316⟩,⟨Z2230,Z6450,Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R Z7185 u13 13),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4684 u60 60) u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1507,(R (R Z5695 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u112 Z2495 112),Z6729,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3462,(R Z7349 u13 13),Z3462,Z3462⟩⟩,⟨⟨Z940,(R (R (R Z4823 u60 60) u78 78) u124 124),Z940,Z940⟩,⟨Z1773,(R (R Z5869 u60 60) u124 124),Z1773,Z1773⟩,⟨(R Z2718 u124 124),Z6886,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3686,Z7640,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1155 u31 31),Z5220,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2030,(R Z6253 u13 13),Z2030,Z2030⟩,⟨(R Z2910 u128 128),(R (R Z7063 u13 13) u108 108),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4420,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R (R Z5478 u60 60) u124 124),Z1340,Z1340⟩,⟨Z2295,Z6518,Z2295,Z2295⟩,⟨(R u64 Z3174 64),Z7235,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z672,Z4716,Z672,Z672⟩,⟨(R u96 Z1539 96),(R Z5724 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2581,Z6757,Z2581,Z2581⟩,⟨Z3530,(R Z7392 u13 13),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z982 4),(R Z4874 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z5990,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z6914,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3737,Z7683,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,Z7766,(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z5070 u60 60) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),Z6070,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z6964,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z251,Z4220,Z251,Z251⟩,⟨(R u96 Z1217 96),Z5287,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2121 121),Z6318,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z7114,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R (R (R Z4542 u60 60) u103 103) u124 124),Z493,Z493⟩,⟨Z1391,Z5557,Z1391,Z1391⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6614,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3331,Z7288,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4764 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),(R (R Z5804 u60 60) u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2646,Z6789,Z2646,Z2646⟩,⟨Z3582,Z7470,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1098,Z5113,Z1098,Z1098⟩,⟨Z1952,Z6138,Z1952,Z1952⟩,⟨(R u53 Z2818 53),Z6995,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4304 u60 60) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1277 121),Z5332,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2187 106),Z6390,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2981 121),(R Z7163 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4632,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1471 u13 13) u31 31),(R Z5659 u103 103),(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨Z2418,Z6694,Z2418,Z2418⟩,⟨Z3385,(R Z7317 u13 13),Z3385,Z3385⟩⟩,⟨⟨Z905,(R (R (R Z4796 u60 60) u78 78) u124 124),Z905,Z905⟩,⟨(R Z1738 u42 42),Z5837,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2690 u60 60),Z6844,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3637,Z7568,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3962 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,Z5186,Z1122,Z1122⟩,⟨Z1975,Z6220,Z1975,Z1975⟩,⟨(R u64 Z2879 64),Z7038,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4364,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,Z5411,Z1322,Z1322⟩,⟨Z2235,Z6462,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7197 u108 108),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4696,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1517,(R (R Z5702 u60 60) u124 124),Z1517,Z1517⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6736,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,⟨Z3470,(R (R Z7357 u13 13) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z958,(R Z4847 u78 78),Z958,Z958⟩,⟨Z1790,Z5914,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z6893,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,Z7646,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u95 Z1163 95),Z5233,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R Z2055 u48 48),(R Z6269 u13 13),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2917 57),Z7070,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4491,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u31 31),Z5487,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2320 u13 13),Z6538,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3206 u128 128),Z7244,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4722 u60 60) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z5731 u103 103),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2598,(R Z6764 u13 13),Z2598,Z2598⟩,⟨Z3539,Z7419,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z989 4),(R Z4881 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z6010 u108 108),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z6921 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,Z7694,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32325 ok32325)
