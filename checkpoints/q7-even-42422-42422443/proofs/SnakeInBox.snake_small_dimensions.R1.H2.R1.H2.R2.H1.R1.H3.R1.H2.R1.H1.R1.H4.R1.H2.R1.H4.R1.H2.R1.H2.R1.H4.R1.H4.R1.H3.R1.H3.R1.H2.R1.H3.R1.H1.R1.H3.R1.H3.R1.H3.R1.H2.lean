import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 990896377800671264) (lf 90117)) (node (lf 127005875298467) (lf 981902375437156438) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 8043744286519220420662) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 124805710135328) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384601) (lf 3457387) (lf 7969849227131725791292) (lf 1384601)) (node (lf 34637904994343) (lf 9371729710346070769708) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 9150666036628746534988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 1022435875017654328) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 1035922481221517356) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 810743596075876398) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 981902373222563926) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161144) (lf 8117243009348296425484) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 14832607373) (lf 1144014369366392837) (lf 14832607373) (lf 14832607373)) (node (lf 16711622809) (lf 1008906384169156660) (lf 16711622809) (lf 16711622809)) (node (lf 12765561280206010400794) (lf 1022431474018287628) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260685) (lf 7231970434992514236436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3260743) (lf 1044931881579446308) (lf 1138823)) (node (lf 12416524455) (lf 1035947770123173978) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 1144037462869262390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621220008) (lf 124809065988128) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1155085) (lf 3252619) (lf 1044956072446230588) (lf 1155085)) (node (lf 8781442908838841073806) (lf 819749696892747820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139655) (lf 1144031961552699470) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145169) (lf 999902478013808700) (lf 16175145169) (lf 16175145169))) (node (node (lf 84023517546404981246148614) (lf 963865986829303854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 1008918478394589230) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 9372026971011221946454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089211) (lf 8117414146134136815628) (lf 2089211) (lf 2089211))) (node (node (lf 104463940632718) (lf 1117004866700378188) (lf 104463940632718) (lf 104463940632718)) (node (lf 499765) (lf 1116991671688085556) (lf 499765) (lf 499765)) (node (lf 15101305051) (lf 81370504495124) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 127553415413782) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3211609) (lf 8117423167627042734118) (lf 1351813)) (node (lf 11611234467) (lf 139653010145287) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 1080976068271784012) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1022438072698765348) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 8191345275000580702288) (lf 9961593105863866925062)) (node (lf 11879702701) (lf 981879282807242796) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418129) (lf 1117019159478976590) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 127558584139844) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 981883683873701940) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 1080959575597416494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9372063002007264231514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114718399) (lf 7305658328797149446158) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013838499) (lf 126452897726542) (lf 12013838499) (lf 12013838499)) (node (lf 1564847) (lf 1035951071677956148) (lf 1564847) (lf 1564847)) (node (lf 17114603743) (lf 138004279754772) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 8117450180428713984022) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3514795) (lf 8117540266714912718896) (lf 598033)) (node (lf 90673421238057828838834188) (lf 1117024657909678192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 981896875664425036) (lf 13758980291) (lf 13758980291)) (node (lf 893029) (lf 1022421580829409328) (lf 893029) (lf 893029))) (node (node (lf 11879456911) (lf 810742494416699399) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 9150566939844758159404) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 1144034160575987796) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 1022439175700070488) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269907) (lf 100061195714565) (lf 1269907) (lf 1269907)) (node (lf 94300641405253634983526424) (lf 1035951071275302958) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1008925627905540248) (lf 9372026979807314968678) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 936830091722489876) (lf 3293443) (lf 3293443))) (node (node (lf 810742502000967812) (lf 8926298196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1515697) (lf 9150503894947532996662) (lf 1515697) (lf 1515697)) (node (lf 827491) (lf 124804904779802) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 127554354970656) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3309887) (lf 127556502716448) (lf 286727)) (node (lf 8486322021408760414342) (lf 117656670470230) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342723) (lf 8855401025763917086774) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394310) (lf 124806918242336) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3375473) (lf 8117450201319434911804) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 7896017206044386557996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 119852807913550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194343) (lf 855787289937690684) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1080958477629521964) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 9150395804158429397038) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200348022960848916) (lf 9371927891819419615318) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130745) (lf 936825693675978764) (lf 16712130745) (lf 16712130745))) (node (node (lf 120958896783500) (lf 112159112151116) (lf 120958896783500) (lf 120958896783500)) (node (lf 4094058523) (lf 918833285265195060) (lf 4094058523) (lf 4094058523)) (node (lf 9224371956933029675210) (lf 1022398488803180558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3490125) (lf 7674701308757696561188) (lf 1597579)) (node (lf 15637749925) (lf 1117012562409111559) (lf 15637749925) (lf 15637749925)) (node (lf 963880284776317062) (lf 1144014369366769718) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 15571116064) (lf 892971) (lf 892971))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 8117540274411494113342) (lf 9887797121270128132100)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 61029271347279) (lf 1080983764853276750) (lf 61029271347279) (lf 61029271347279)) (node (lf 8892402629997261095088) (lf 1022425979815510078) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782161559) (lf 123156980359214) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930775) (lf 9150503890549486485550) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1080987070501879898) (lf 122610110881991) (lf 122610110881991)) (node (lf 25502122044) (lf 1044942875085275148) (lf 25502122044) (lf 25502122044))) (node (node (lf 122058542596238) (lf 1144026463994478599) (lf 122058542596238) (lf 122058542596238)) (node (lf 1548469) (lf 1080962874132299828) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 1022413882368851988) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7674638250666331865110) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3359067) (lf 8117396151526836600880) (lf 188423)) (node (lf 783720904639398026) (lf 126450683117575) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399365) (lf 123158993207372) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 846767996055027750) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1080958476085788716) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 1144050653250650190) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 1022439174492110918) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 123157383012404) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 1008923975952810030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 139653010145380) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089209) (lf 8117360104038119899150) (lf 2089209) (lf 2089209))) (node (node (lf 1351717) (lf 136348502523982) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 1144013269855141940) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587351) (lf 1022418280549646358) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 8191345243114743496726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 8117414170323392626744) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1144046255204073479) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504331) (lf 9371927886321861476428) (lf 14698504331) (lf 14698504331)) (node (lf 892973) (lf 972874283179769904) (lf 892973) (lf 892973))) (node (node (lf 14027202705) (lf 94566926155820) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1080987067414872108) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 136354475212884) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 138004280344668) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 963870384875814966) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974313) (lf 1035923578652753966) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454455960) (lf 1022398488668962828) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795))) (node (node (lf 56628003282983) (lf 126450682986503) (lf 56628003282983) (lf 56628003282983)) (node (lf 5033730115) (lf 981884780365332534) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 1022418280818081818) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 936845484885409824) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 127557308121120) (lf 548875)) (node (lf 2751782949) (lf 1117010364392734806) (lf 2751782949) (lf 2751782949)) (node (lf 112163609419908) (lf 981884781036519478) (lf 112163609419908) (lf 112163609419908)) (node (lf 9076870067985174806694) (lf 124807320944672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3482023) (lf 1044943977818144828) (lf 9597722763)) (node (lf 97318524510351) (lf 8855247897879028072492) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 131948912214094) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 891816086956720188) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645284720644) (lf 1144008872278605868) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996881045) (lf 1008906383766503470) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 1117015867252473942) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114361) (lf 8191093036038052151308) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966546583) (lf 963882479503720524) (lf 14966546583) (lf 14966546583)) (node (lf 3422904347) (lf 1008918478797242420) (lf 3422904347) (lf 3422904347)) (node (lf 9224371956382669815962) (lf 1022413881966198798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 8191345242015231868948) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 8117360117232259432486) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 15033204743) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575395639430) (lf 9372026953419035902006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 1022418281489170468) (lf 811083) (lf 811083))) (node (node (lf 11611021453) (lf 3219847) (lf 1044949475913236548) (lf 11611021453)) (node (lf 62125695688721) (lf 9371864818334892130348) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232104501263) (lf 126458870415438) (lf 52232104501263) (lf 52232104501263)) (node (lf 811091) (lf 1022435875420307518) (lf 811091) (lf 811091))) (node (node (lf 14429905047) (lf 1116988374025961518) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 123156979892270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1080983764853358682) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 1044956069225005068) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 19327623192) (lf 117656804573262) (lf 19327623192) (lf 19327623192)) (node (lf 4228309039) (lf 8855401024664405458996) (lf 4228309039) (lf 4228309039)) (node (lf 69825364418639) (lf 1022421578950361108) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 7674674279463350894614) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3490139) (lf 7969849220534656024624) (lf 1237127)) (node (lf 33538124898341) (lf 139646903238756) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638077641) (lf 1117004865827668044) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1022425978204897318) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 100064484048903) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 1008923975818592300) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898653896) (lf 1080981565829988436) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 1035926877187244039) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813337) (lf 9371909855430677545006) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691900403601495359512) (lf 1117024664016584816) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040049) (lf 8117459183229922230286) (lf 2040049) (lf 2040049))) (node (node (lf 88255274378863047984037892) (lf 117656804573268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341489) (lf 9372062981116543303732) (lf 12819341489) (lf 12819341489)) (node (lf 15101321433) (lf 1022425977131155478) (lf 15101321433) (lf 15101321433)) (node (lf 3375405) (lf 7969840201240773361690) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3408231) (lf 7969876246530466807864) (lf 1646727)) (node (lf 6936768500368374268044) (lf 1144050653250650119) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1117015866581385292) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 127558583975984) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 981879285827190828) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 1080958476085919788) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 136347495727188) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 6493893502061884063756) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845205) (lf 123157517230134) (lf 12684845205) (lf 12684845205)) (node (lf 12416639129) (lf 9150666020136072118318) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 1022407284762116108) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 7969786154746709934100) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 131948912214023) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 1116992771199713334) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750594596) (lf 1022424877887946778) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3522871) (lf 936849882931986464) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 127558113525792) (lf 1138821)) (node (lf 3825541157) (lf 123159933132890) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 123157516943414) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465768) (lf 124807857881120) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10403045515) (lf 3391859) (lf 8117540273311982485564) (lf 10403045515)) (node (lf 105015240155279) (lf 819749695819005996) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 123159664312398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171696) (lf 972880880249536572) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 810731505810817156) (lf 918829990421299246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9371765740242601426990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470487) (lf 1144031961552814166) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712016057) (lf 7674638245168773726220) (lf 16712016057) (lf 16712016057))) (node (node (lf 12819030159) (lf 123158993141767) (lf 12819030159) (lf 12819030159)) (node (lf 1414163271698956314) (lf 9371864822732938641460) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 6241869901) (lf 1022425976594284558) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 828744798566613014) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3408215) (lf 1044936279760240678) (lf 303109)) (node (lf 385067) (lf 131956428824688) (lf 385067) (lf 385067)) (node (lf 5973286983) (lf 981896874993238092) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1022424878559035428) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3441021) (lf 1044949476047454278) (lf 1171471)) (node (lf 91882494582086001678942224) (lf 94564711514156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 126450683117646) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1022431477776384068) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 918833288956182580) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 963865983540953134) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 9150621008329054142554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884026638398) (lf 828740400520101902) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1335331) (lf 15033491534) (lf 1335331) (lf 1335331)) (node (lf 1432213954964668462) (lf 8855419039062914973748) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1576329145188270158) (lf 1022435872601735188) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293473) (lf 8117414151631694954518) (lf 3293473) (lf 3293473)))) (node (node (node (lf 139271) (lf 3244383) (lf 8117459201921619902512) (lf 139271)) (node (lf 33538393350157) (lf 1117019160351539302) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 8855401037858544992332) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 127558583894054) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 126452897726469) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898621072) (lf 119853479051348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121147495) (lf 127558584238160) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1144013269854748679) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 8855419035764380090414) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509721) (lf 1144040757645852772) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 675621310113693716) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 15033475156) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 8043699250522946633782) (lf 1564849) (lf 1564849)) (node (lf 15101305041) (lf 1022438071759241238) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 1044949473094664218) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3539303) (lf 8117540271112959230008) (lf 1646725)) (node (lf 8707709974640019669132) (lf 1008901985585709100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625501773) (lf 1117004865827799116) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 1022424879901212728) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 94564711235589) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782372) (lf 9150666019036560490540) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48933972369429) (lf 1117024657037197396) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607387) (lf 1080963975053443126) (lf 14832607387) (lf 14832607387)) (node (lf 12416622761) (lf 819754093462863924) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 846753702403866636) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217))) (node (node (lf 127005338443943) (lf 139646433132549) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 100062269702198) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 990876587061379098) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309881) (lf 990895278289027104) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 127556100014112) (lf 548869)) (node (lf 127005875364007) (lf 981902375571374166) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 1008923976489680950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 96763667415072) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646745) (lf 3506539) (lf 8117423179721670639676) (lf 1646745)) (node (lf 26941189316623) (lf 7527082324569524437036) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 9372026965513663807564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 990893079735795768) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 1035922479140667399) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 8043591159733843034158) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995510293) (lf 8486484176279750525014) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264353848) (lf 7305604284502109274124) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 103364428988556) (lf 1144014369836744758) (lf 103364428988556) (lf 103364428988556)) (node (lf 9150418326558640242840) (lf 819754094939258932) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765570287405265141786) (lf 1022435872064864268) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 7969840197942238478356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3293511) (lf 7674674287159932289060) (lf 1204359)) (node (lf 15637749927) (lf 1080983766262743130) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 1035927976699265078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909421) (lf 120952923586592) (lf 909421) (lf 909421))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 1044957171957874748) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 8855256905078282829868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784587) (lf 123159932780622) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175145137) (lf 127555966099516) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256777044238889312262) (lf 981880385204600878) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930803) (lf 918829988206706734) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110882003) (lf 9372062999808240975958) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 8191201122429109239820) (lf 2056411) (lf 2056411))) (node (node (lf 122056126677134) (lf 1117004866834595916) (lf 122056126677134) (lf 122056126677134)) (node (lf 499757) (lf 1144013269854961716) (lf 499757) (lf 499757)) (node (lf 14832853197) (lf 124804502126612) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7674584207470803320854) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3227993) (lf 8117504232420335550502) (lf 1613957)) (node (lf 11611234443) (lf 139653010219134) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1117004865827618892) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 127558583877668) (lf 1958115) (lf 1958115))) (node (node (lf 11745239183) (lf 3383707) (lf 1044956073788407888) (lf 11745239183)) (node (lf 132503030849709) (lf 123156845723692) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396576851988690042896) (lf 1144040757645852750) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 1022431477910601798) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 123157382332421) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 1116988373153251374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 126458870415460) (lf 1777753) (lf 1777753)) (node (lf 17114587327) (lf 8117315068041846112270) (lf 17114587327) (lf 17114587327))) (node (node (lf 11476983971) (lf 131950321729614) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 1080987067951743028) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 124804636344342) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260709) (lf 7674737329858134196246) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3375461) (lf 8191345257408394657840) (lf 335897)) (node (lf 97318390292645) (lf 1117024658043895920) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 8486484170782192386124) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 1022424879364341808) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 819749699107340332) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 9371927868729675431980) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 15033204820) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 127558584303704) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 100064484294710) (lf 1269899) (lf 1269899)) (node (lf 11511308765289750265880) (lf 1080987067549089838) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570648) (lf 9372063008604333998182) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326211) (lf 972858889278324756) (lf 3326211) (lf 3326211))) (node (node (lf 810742502202318980) (lf 6711574535) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 104466222612656) (lf 9371864823832450269238) (lf 104466222612656) (lf 104466222612656)) (node (lf 843875) (lf 1022407285701640218) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 891803990382395424) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 990900775847247904) (lf 548871)) (node (lf 8486322024707362447494) (lf 117656804687958) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 918844288368394372) (lf 9150548930943806783542) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 103360737280032) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3408241) (lf 8191237177614407335996) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 8043591158634331406380) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301381) (lf 15033073742) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 1022421581634715708) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836929063844724740) (lf 1116987274514333740) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 9371756733043346669614) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 123159664427094) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 990868890009731084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120958896734348) (lf 112159246368844) (lf 120958896734348) (lf 120958896734348)) (node (lf 4093992987) (lf 918833285667848244) (lf 4093992987) (lf 4093992987)) (node (lf 9224371956933029675162) (lf 78071969611790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3457359) (lf 8117423166527531106340) (lf 1335443)) (node (lf 12416589993) (lf 1117012563415990362) (lf 12416589993) (lf 12416589993)) (node (lf 1035937878814244998) (lf 9150620988537844842550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 16846225440) (lf 909411) (lf 909411))) (node (node (lf 9887797121270329483268) (lf 3473785) (lf 8191345265104976052286) (lf 9887797121270329483268)) (node (lf 26941189365801) (lf 1008918478260371500) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232238784527) (lf 1117012562409111630) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 936853182742134846) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 95666437914670) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 9371864819434403758126) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 1117015867520909402) (lf 135804653084887) (lf 135804653084887)) (node (lf 208914457788476) (lf 1044949472155140108) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 999903581216882830) (lf 8926167118) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1548461) (lf 1116991671688134708) (lf 1548461) (lf 1548461)) (node (lf 52232909938767) (lf 1022418280415428628) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 8117360108436166410262) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3391835) (lf 1044936280431329328) (lf 319495)) (node (lf 1417261) (lf 131950321729636) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 112156897607756) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1022420480646676518) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 1116987273641623596) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353741) (lf 981902372551442516) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 127558584156230) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 98962757812231) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 963865984480493614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1080990369439416422) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089201) (lf 1044931880103051278) (lf 2089201) (lf 2089201))) (node (node (lf 55528357437477) (lf 139646903238734) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325175) (lf 9371981916323250487348) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479638) (lf 846759199962005526) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227943) (lf 1044956069896093718) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3506533) (lf 8191201146618365050936) (lf 1187975)) (node (lf 103915728511117) (lf 1144046255808168048) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 123158993338444) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1022435874480783408) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256140) (lf 94563637493767) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 819754100241744018) (lf 1117015864433901612) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134467) (lf 139653010145364) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 127558584352862) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 981884783251111990) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 1116988373153382446) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 1022401787203895308) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8117306064141126238228) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 126452897726548) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 123157516763190) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 846761398985261082) (lf 1859779) (lf 1859779)) (node (lf 3473717) (lf 990888681219162144) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 990910671452045344) (lf 286739)) (node (lf 3288670247) (lf 1144031962022789206) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 107758783856672) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3506545) (lf 7969930291925018607676) (lf 10403029131)) (node (lf 105015240155303) (lf 9371756731943835041836) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 136347495596110) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788341934) (lf 1022425979681292348) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10268876947) (lf 810743599364210734) (lf 10268876947) (lf 10268876947)) (node (lf 134702322458773) (lf 819750796404375598) (lf 134702322458773) (lf 134702322458773)) (node (lf 65427317923927) (lf 1144037465016746070) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905641238745) (lf 7305658327697637818380) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819062927) (lf 981896874993221637) (lf 12819062927) (lf 12819062927)) (node (lf 1414164371881738282) (lf 8486421107193269551156) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810525) (lf 846754801915494414) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 1044956069761875988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1044931881713664038) (lf 1089541)) (node (lf 1400875) (lf 15033491556) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 846766896543399972) (lf 811051) (lf 811051))) (node (node (lf 13758505101) (lf 3375485) (lf 1044953873959813188) (lf 13758505101)) (node (lf 62125695672361) (lf 94563637772332) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364581849158054887438) (lf 131956428636238) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 1130524465500487742) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 1144009971790233646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 95664223141934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 1117012562409193562) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 6493920524759159963662) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 19327623184) (lf 119855693643854) (lf 19327623184) (lf 19327623184)) (node (lf 8523341879) (lf 9150548929844295155764) (lf 8523341879) (lf 8523341879)) (node (lf 1576312102422495310) (lf 1022424877485293588) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3211553) (lf 8117396137233185439766) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3539291) (lf 8117423173124600873008) (lf 1368199)) (node (lf 24741897609229) (lf 139647037456484) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 1144026463994544204) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1022431475763118118) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 112159246352389) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 963864884968865836) (lf 16174686353) (lf 16174686353)) (node (lf 1008921229187940496) (lf 1117010363385823316) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712114357) (lf 990906273875329104) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877013) (lf 1080962875541815348) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136309) (lf 1008926174976098350) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601361141784) (lf 1144046261780856944) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2040033) (lf 1044943974731137038) (lf 2040033) (lf 2040033))) (node (node (lf 88255274414891845003001860) (lf 119855693643860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564861) (lf 918834384776822838) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 1022431474689376278) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 8117414153830718210074) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3424615) (lf 8117450199120411656248) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1144050653854679160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458688525) (lf 1144037464345657420) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 846777891659677752) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 123156846125100) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 1116987273641754668) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 139646433263700) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114783959) (lf 6936615359831718608908) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832328853) (lf 100062269456389) (lf 14832328853) (lf 14832328853)) (node (lf 16711622839) (lf 9372026949020989390894) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 1022408384273760268) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 8117360107336654782484) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952352403462) (lf 131950455947348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 1144014369366589494) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 1022431474957811738) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211577) (lf 990893079265738784) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1044926384021225508) (lf 1204357)) (node (lf 3825606697) (lf 123159933149274) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 1035951071812173878) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110232232) (lf 114355853721632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 3424627) (lf 8191327249606954909756) (lf 11476787339)) (node (lf 131403384938639) (lf 7896026213243641315372) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 117654455763022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 1022435875286089788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 95666437734446) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 918829987132964910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9150621006130030886998) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 8117360102938608271372) (lf 16711884985) (lf 16711884985))) (node (node (lf 14966513807) (lf 123158993625164) (lf 14966513807) (lf 14966513807)) (node (lf 1414164371210584090) (lf 981883680853704756) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 6241820749) (lf 1022431474152505358) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 936831191234117654) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3424599) (lf 7010609516003201613862) (lf 565253)) (node (lf 352291) (lf 136354475319416) (lf 352291) (lf 352291)) (node (lf 5436416069) (lf 123158993158220) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1022425978070679588) (lf 1941731) (lf 1941731))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 8191345269503022563398) (lf 9961448974183116652550)) (node (lf 11216124826914795126800) (lf 1116987273641574444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434573) (lf 131948912345166) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 1022435875822960708) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 98964972617780) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 981880382318870574) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 9371981937213971415130) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884494345342271550) (lf 936826793187606542) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2617548835) (lf 8926298190) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 9150566944242804670516) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195735) (lf 1022438071625023508) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 8191201127926667378710) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204807) (lf 3277151) (lf 1044943977012838448) (lf 204807)) (node (lf 33538124849165) (lf 1144040757645852677) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 9150548943038434689100) (lf 6107537483) (lf 6107537483)) (node (lf 925805) (lf 1022418282294476848) (lf 925805) (lf 925805))) (node (node (lf 5436088337) (lf 783720902088310828) (lf 5436088337) (lf 5436088337)) (node (lf 434227) (lf 1008926174841880620) (lf 434227) (lf 434227)) (node (lf 8855446076609772716176) (lf 1035947767908483156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147479) (lf 138004280246352) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 918834388467810358) (lf 6107127827) (lf 6107127827)) (node (lf 66524279119897) (lf 9150566940944269787182) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 1117024657037197412) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139))) (node (node (lf 6641602578041397330052) (lf 15033073671) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685090993) (lf 1008918478931460150) (lf 12685090993) (lf 12685090993)) (node (lf 15101272273) (lf 1022439171270885398) (lf 15101272273) (lf 15101272273)) (node (lf 3522863) (lf 8117540254620284813338) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253521) (lf 3359083) (lf 1044953873154506808) (lf 1253521)) (node (lf 8707709976289488437388) (lf 783720899873718316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 1144026463994675276) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 1022431476971077688) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 94566926286892) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782356) (lf 9372026947921477763116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51132995625029) (lf 1144046255204073556) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 675616912067182604) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684796045) (lf 1080963975187660854) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 819754093865517108) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287955625001034) (lf 1022420478901846028) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178765) (lf 7969822183543728963604) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 139646903238740) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530505150531) (lf 1080963973643927606) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208364209366475784230) (lf 1022438072027676698) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3359035) (lf 999902477677985824) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 972885277557686304) (lf 90119)) (node (lf 6715398561535624495238) (lf 123159664697430) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 963870382527004726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 124806381305888) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1646761) (lf 3539307) (lf 8191210156016643063868) (lf 1646761)) (node (lf 34637904994319) (lf 810742496161595436) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 9372062994310682837068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 1022438074040942648) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 1080958477495304236) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1008905284254859310) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200349672429731908) (lf 8855419057754612645974) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716306915384) (lf 792710503452639244) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 120956615032972) (lf 1144014369366392839) (lf 120956615032972) (lf 120956615032972)) (node (lf 4228358195) (lf 9150404814656219037748) (lf 4228358195) (lf 4228358195)) (node (lf 122610379350171) (lf 1022438071088152588) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 8117414150532183326740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3342663) (lf 1044936279626022948) (lf 1335431)) (node (lf 11879653541) (lf 1080983766396960858) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 1080963973644058678) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 124809334456352) (lf 893027) (lf 893027))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 8117459209618201296958) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 9371765739143089799212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232238784583) (lf 119853479051342) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789224625) (lf 127558584074300) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282175639) (lf 981880385338818606) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 8486421103894734667822) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 123159932862554) (lf 119311441748167) (lf 119311441748167)) (node (lf 25502253148) (lf 7674701295563557027852) (lf 25502253148) (lf 25502253148))) (node (node (lf 122058542629014) (lf 1144026463994478597) (lf 122058542629014) (lf 122058542629014)) (node (lf 4094074925) (lf 981883680853753908) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1022407285298987028) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 6936723451720333836310) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3277145) (lf 8191345251910836518950) (lf 1105927)) (node (lf 11745452195) (lf 126450683117573) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 1144026463994495052) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1022413883576811558) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 3408255) (lf 8191345279398627213400) (lf 11745222795)) (node (lf 11879702697) (lf 94564711563308) (lf 11879702697) (lf 11879702697)) (node (lf 12396716465226540187664) (lf 1117024657037197390) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023635) (lf 1022435875957178438) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 123157382996020) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 1144009971320127534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 131956428636260) (lf 48934106603593) (lf 48934106603593)) (node (lf 9408965512754617893054) (lf 7010555459613533536270) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013854883) (lf 131950455947342) (lf 12013854883) (lf 12013854883)) (node (lf 2089151) (lf 1117015864970772532) (lf 2089151) (lf 2089151)) (node (lf 14967070935) (lf 1022408384944848918) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 8117459187627968741398) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3391845) (lf 1044957171152568368) (lf 598041)) (node (lf 103915728511141) (lf 1144046255204073477) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 8855419052257054507084) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 1022425978875985968) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 94566926106668) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 123156845854764) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 126458870415444) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 999920070199853148) (lf 7986798679) (lf 7986798679))) (node (node (lf 1794203) (lf 100061195714567) (lf 1794203) (lf 1794203)) (node (lf 11511308765289616048152) (lf 1117015864568119342) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 9372063014101892137072) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3416479) (lf 990873288056242196) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 126450682986501) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 100061195911222) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 1022408385213284378) (lf 811075) (lf 811075)) (node (lf 3309873) (lf 990883183660941344) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 127556636950560) (lf 155659)) (node (lf 8486322024707295297670) (lf 1035945570965700694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 109964384813188) (lf 9371909859828724056118) (lf 109964384813188) (lf 109964384813188)) (node (lf 8781695141208057757862) (lf 124807186710560) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3441009) (lf 8117459208518689669180) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 1008905284120641580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 6711574606) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 882808887701962812) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 1116987273641295879) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702591025317) (lf 819750795330633774) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721043) (lf 1035951073959657558) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905775325369) (lf 127552744325132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111055) (lf 112155823800327) (lf 10403111055) (lf 10403111055)) (node (lf 4228276267) (lf 7896125296833490157620) (lf 4228276267) (lf 4228276267)) (node (lf 9224371956933029609626) (lf 124804099473422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 8117423157731438084116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3211601) (lf 1044949473765752868) (lf 1597587)) (node (lf 15637815465) (lf 1144034161046044762) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 9371981917422762115126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1022408385884373028) (lf 909387) (lf 909387))) (node (node (lf 11610988683) (lf 3506553) (lf 1044956072580448318) (lf 11610988683)) (node (lf 62125695688749) (lf 918828888695078956) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232104534087) (lf 1144034160575987790) (lf 52232104534087) (lf 52232104534087)) (node (lf 974931) (lf 1022431477373730878) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 1035923578652311557) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 95663149400110) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1144037465285181530) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914457788476) (lf 1044953870201716748) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 158331889188880) (lf 9060384846) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685058221) (lf 1144013269855010868) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 846758100450377748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 1044931880639922198) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3440987) (lf 8191201142220318539824) (lf 581639)) (node (lf 26941055131685) (lf 136348368306276) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 1035940071327039564) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1022421580158320678) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 1144008871808499756) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 123159664312404) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 138004280164422) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 1035926877187244037) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 1117019166458445926) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089185) (lf 8117414147233648443406) (lf 2089185) (lf 2089185))) (node (node (lf 55528894341157) (lf 139647037456462) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 9150666023434607001652) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 1022420479572934678) (lf 15101321437) (lf 15101321437)) (node (lf 3260711) (lf 936833390257373210) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3539301) (lf 7674701319752812838968) (lf 1253511)) (node (lf 103915460010125) (lf 1144050653250650117) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140427) (lf 1035951073288568908) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175177933) (lf 1022438073504071728) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 963864887183458348) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1144037462198173740) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 126450683117652) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 138004280361054) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 981884783385329718) (lf 14698111115) (lf 14698111115)) (node (lf 136901614297269) (lf 1144009971320258606) (lf 136901614297269) (lf 136901614297269)) (node (lf 52233044189259) (lf 76972457984012) (lf 52233044189259) (lf 52233044189259)) (node (lf 3383707) (lf 7305703368091958116372) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 131948912214021) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 100062269653046) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022420479841370138) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 999895880608120864) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 127557845057568) (lf 548883)) (node (lf 3825541159) (lf 1144031961552699399) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 9150566945342316298294) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 124807723647008) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 3539313) (lf 8117504244514963456060) (lf 11476770955)) (node (lf 97318524477583) (lf 7527091331768779194412) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 139646433132622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 936852083230507068) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 819750798618968110) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 8855256906177794457646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 1080981565830103126) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641107641) (lf 7010555458514021908492) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14966546575) (lf 981896874993221639) (lf 14966546575) (lf 14966546575)) (node (lf 1414164371881738266) (lf 8855355988668131672116) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 51133398294605) (lf 1022420479036063758) (lf 51133398294605) (lf 51133398294605)) (node (lf 3195157) (lf 7674539171474529533974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3424597) (lf 6936804525309719674918) (lf 106501)) (node (lf 3154485291) (lf 126458870415365) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 112155823816780) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1022420480512458788) (lf 614443) (lf 614443))) (node (node (lf 13758734477) (lf 3391869) (lf 8191345268403510935620) (lf 13758734477)) (node (lf 62125695672337) (lf 981879282807193644) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465358) (lf 136354475212878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 679987) (lf 127558584090686) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 1144009971924451374) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 1116988373153202222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1144034160576069722) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563640382) (lf 7305586271203111387150) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 158331889188880) (lf 119855827861582) (lf 158331889188880) (lf 158331889188880)) (node (lf 8523341871) (lf 9371909858729212428340) (lf 8523341871) (lf 8523341871)) (node (lf 1576329145188302934) (lf 1022425976996937748) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3244321) (lf 1044936278686498838) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3277149) (lf 7674728336952530599984) (lf 1630343)) (node (lf 33538393350181) (lf 1080990361923141637) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 8043744298613848326220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 1022435873809694758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 117656804573189) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 8855401020266358947884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080978823225868432) (lf 1144031961552699476) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023543) (lf 1022438075651555408) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1116991672560844852) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136297) (lf 981880382990008366) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509769) (lf 1144050659827368056) (lf 123709622509769) (lf 123709622509769)) (node (lf 1974497) (lf 8117504219226196017166) (lf 1974497) (lf 1974497))) (node (node (lf 99517145063587) (lf 119855827861588) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819308721) (lf 918834385179476022) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961617) (lf 1130517865746268182) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 7969849208440028119066) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3457383) (lf 1044942878038065208) (lf 1253509)) (node (lf 8707655931444491223180) (lf 6715398563727063498796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140421) (lf 1035940071327170636) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 1022420481854636088) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 123156845395975) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 1144008871808630828) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076883) (lf 1117019159478976596) (lf 51133264076883) (lf 51133264076883)) (node (lf 17114783927) (lf 7674485122781442850828) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845197) (lf 100064484425782) (lf 12684845197) (lf 12684845197)) (node (lf 136901614297257) (lf 9372062977818008420398) (lf 136901614297257) (lf 136901614297257)) (node (lf 52232909905947) (lf 1022413881831981068) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 8191147083631627206676) (lf 3260681) (lf 3260681))) (node (node (lf 96218610196643) (lf 136348368306260) (lf 96218610196643) (lf 96218610196643)) (node (lf 14161633475) (lf 981884780365381686) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 972862188551864346) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 127555697311776) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7969786163542802956324) (lf 1335429)) (node (lf 11342766245) (lf 1035947767908483077) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 1080987068085960758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129196200) (lf 124808529051680) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624270987) (lf 3473779) (lf 1044953873422942268) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 8043600165833586163756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1080981565829988430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 990895278759051324) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632912558071889926) (lf 95666437783598) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857884217955877012) (lf 7896125293534955274286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9371981935014948159574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 8191147079233580695564) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966841495) (lf 1035940071326973957) (lf 14966841495) (lf 14966841495)) (node (lf 1548349) (lf 123157382545460) (lf 1548349) (lf 1548349)) (node (lf 1567303803656110156) (lf 127558583697422) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3326229) (lf 972859988789952534) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3490135) (lf 8117414160427787976742) (lf 1155205)) (node (lf 352267) (lf 136354475335800) (lf 352267) (lf 352267)) (node (lf 5973286981) (lf 112156897558604) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 1022431475628900388) (lf 2056429) (lf 2056429))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 1044956073117319238) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 1144008871808450604) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 136347495727182) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007267) (lf 1022438074846249028) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 98964972666932) (lf 5972893719) (lf 5972893719)) (node (lf 100617327796375) (lf 123156979941422) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 9150666044325327929434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783983) (lf 990869989521358862) (lf 17114783983) (lf 17114783983))) (node (node (lf 11208532131) (lf 126450682937349) (lf 11208532131) (lf 11208532131)) (node (lf 1564855) (lf 9371927873127721943092) (lf 1564855) (lf 1564855)) (node (lf 15101321435) (lf 1022439171136667668) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 7674701301061115166742) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3318163) (lf 8117504237917893689392) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1144040758115811430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 9371909871923351961676) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 846773493613166640) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 783720902222528556) (lf 5436219409) (lf 5436219409)) (node (lf 450611) (lf 981879283478380588) (lf 450611) (lf 450611)) (node (lf 1728595) (lf 1080983764853276756) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 990910671921840216) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107127819) (lf 100064484245558) (lf 6107127819) (lf 6107127819)) (node (lf 11511025036863824265240) (lf 9371927869829187059758) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043033) (lf 1144046255204073572) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227907) (lf 828743699054985236) (lf 3227907) (lf 3227907))) (node (node (lf 774711505958748292) (lf 15033491540) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1548473) (lf 918834386253217846) (lf 1548473) (lf 1548473)) (node (lf 1013431976714764496) (lf 127558583762966) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 8191345245313766752282) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3391851) (lf 8191345261806441168952) (lf 1384593)) (node (lf 1433647) (lf 8855220876281263800364) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 9150621000632472748108) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 1130517868027969592) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 94564711235591) (lf 12013707411) (lf 12013707411)) (node (lf 11363464594523139899412) (lf 9372062976718496792620) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 51133264076869) (lf 1144050653250650196) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 7305586270103599759372) (lf 2039929) (lf 2039929))) (node (node (lf 14832279693) (lf 1116992772072472630) (lf 14832279693) (lf 14832279693)) (node (lf 16711622837) (lf 7896026217641687826484) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287955625000986) (lf 1022421578413490188) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195149) (lf 8117396136133673811988) (lf 3195149) (lf 3195149))) (node (node (lf 100617059360931) (lf 139646433132551) (lf 100617059360931) (lf 100617059360931)) (node (lf 46734412161093) (lf 1116992771199762486) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 127558583795738) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391803) (lf 936853181466918944) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3162431) (lf 990899676335603744) (lf 155655)) (node (lf 8486285992611741450374) (lf 123159664713814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 8486466144289054965814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 101161713991712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7969876248729490063420) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 810742496564248620) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 117653516222542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 127558584041528) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 1080958476085460999) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8855247898978539700270) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200349672429731860) (lf 9150566962934502342742) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130777) (lf 828739301008474124) (lf 16712130777) (lf 16712130777))) (node (node (lf 120958896783508) (lf 1144014369970962486) (lf 120958896783508) (lf 120958896783508)) (node (lf 4228358171) (lf 9371765743541136310324) (lf 4228358171) (lf 4228358171)) (node (lf 122610245066907) (lf 127558583681036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8191201126827155750932) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3457357) (lf 7674692301558441803812) (lf 1335435)) (node (lf 12416524453) (lf 1117012563281772634) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1116992771199893558) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 124809468690464) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 1044949475510583358) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 918828887621337132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1035947767908483150) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174948529) (lf 1022424880303865918) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429659287) (lf 123156980342830) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930791) (lf 8855355985369596788782) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1035951074228093018) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502253116) (lf 8117423153333391573004) (lf 25502253116) (lf 25502253116))) (node (node (lf 122058542629006) (lf 1144026464464650316) (lf 122058542629006) (lf 122058542629006)) (node (lf 12685058221) (lf 123157382594612) (lf 12685058221) (lf 12685058221)) (node (lf 123160135155916) (lf 1022408384810631188) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293463) (lf 7674593214670058078230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3342681) (lf 7674674293757002055728) (lf 122887)) (node (lf 11745452171) (lf 126452763508836) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 963882476215369804) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1022418281623388198) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 3441023) (lf 1044957174105358428) (lf 783705509597364358)) (node (lf 11879702673) (lf 1035922479140995116) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 1144046255204073550) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 1022438074980466758) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 123157382332423) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 8043744282121173909550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 136354475212900) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114800369) (lf 7674638246268285353998) (lf 17114800369) (lf 17114800369))) (node (node (lf 8338730055520019054755) (lf 136348368306254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292335) (lf 1144037462735044660) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 1022413882503069718) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 8117504223624242528278) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3424613) (lf 7010609525898806263864) (lf 598057)) (node (lf 97318390243469) (lf 1144046255673950320) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 9150566957436944203852) (lf 14698504387) (lf 14698504387)) (node (lf 893005) (lf 1022431476434206768) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 94563637493765) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1035951071141085228) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 131956428636244) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 127558584336476) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 100064618512438) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 1144037462332391470) (lf 12416639157) (lf 12416639157)) (node (lf 9150593986187843141784) (lf 138001326563388) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3482023) (lf 127553281196052) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 126452763508820) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294659) (lf 963870381587415094) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1022413882771505178) (lf 811043) (lf 811043)) (node (lf 3375413) (lf 891809487940616224) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 990906273405468704) (lf 286731)) (node (lf 1384489) (lf 1080981567239487574) (lf 1384489) (lf 1384489)) (node (lf 112163408068740) (lf 1008926175512969270) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076843046387410583718) (lf 104460248924192) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3457393) (lf 8191246184813662093372) (lf 1812062219)) (node (lf 97318524510375) (lf 810742497637990444) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 126450682986574) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 1022424880169648188) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 1116987274648551468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 8043600166933097791534) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 1080987070233444438) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114393) (lf 7674584201973245181964) (lf 16712114393) (lf 16712114393))) (node (node (lf 12819062935) (lf 963882479369502796) (lf 12819062935) (lf 12819062935)) (node (lf 4228210715) (lf 8043699249423435006004) (lf 4228210715) (lf 4228210715)) (node (lf 9224362949183415074970) (lf 1022408384407977998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 1044943975133790228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3244369) (lf 8191345250811324891172) (lf 1597603)) (node (lf 15637881001) (lf 1144034161180262490) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575462789254) (lf 9150666024534118629430) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 1022413883442593828) (lf 909355) (lf 909355))) (node (node (lf 13758472331) (lf 3187075) (lf 1044943978355015748) (lf 13758472331)) (node (lf 62125695688745) (lf 9150503889449974857772) (lf 62125695688745) (lf 62125695688745)) (node (lf 43435743043599) (lf 15033204814) (lf 43435743043599) (lf 43435743043599)) (node (lf 974899) (lf 972881979761164350) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 1080959577006932014) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 981880382318821422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1035947767908565082) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 8191345237617185357836) (lf 2089087) (lf 2089087))) (node (node (lf 158331889188880) (lf 117656670355534) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564735) (lf 1008923976355463220) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1022420479438716948) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 6936804516513626652694) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171591) (lf 3473755) (lf 7674701315354766327856) (lf 1171591)) (node (lf 33538393350187) (lf 136348502524004) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564335817) (lf 1080976068271833164) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 94567060045829) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 8043744281021662281772) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 1035945568885194836) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 972891875365814352) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 1035926879268028468) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 9150548926545760272430) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 1144040764222718054) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712081633) (lf 8117423154432903200782) (lf 16712081633) (lf 16712081633))) (node (node (lf 88253503491431971867082756) (lf 117656670355540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341497) (lf 9372026952319524274228) (lf 12819341497) (lf 12819341497)) (node (lf 123710025179345) (lf 1022424877619511318) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 127553683849242) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3359079) (lf 8117423177522647384120) (lf 1384583)) (node (lf 130303739076749) (lf 1144050653720461432) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688581) (lf 1080987069562355788) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177901) (lf 1022439173015715888) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 981879285692973100) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 1035922479141126188) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 131948912345172) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 639588115048153100) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094669) (lf 123157517213750) (lf 10403094669) (lf 10403094669)) (node (lf 12416639145) (lf 9371981913024715604014) (lf 12416639145) (lf 12416639145)) (node (lf 52233044189211) (lf 124803965255692) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 131950321729620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 1080963973643878454) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594628) (lf 1022421579353014298) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473719) (lf 127555160375328) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 999920069864292384) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144031962157006934) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 9371927874227233570870) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117024664621465800) (lf 108858295500832) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624254603) (lf 3359091) (lf 1044949475376365628) (lf 13624254603)) (node (lf 131403519221927) (lf 819749695416352812) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 981902372551442510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171728) (lf 1022431477239513148) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147957909) (lf 819750798753185838) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 9150404811357684154414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1117010363385938006) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016089) (lf 7231916387398939181068) (lf 16712016089) (lf 16712016089))) (node (node (lf 14966841499) (lf 981896878013235276) (lf 14966841499) (lf 14966841499)) (node (lf 1414164371881672730) (lf 9150503893848021368884) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 6241869909) (lf 1022424877082640398) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 738672804677025814) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3490133) (lf 7674674288259443916838) (lf 172037)) (node (lf 368683) (lf 126458870685798) (lf 368683) (lf 368683)) (node (lf 5436416071) (lf 963882476215320652) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164704931299370) (lf 1022421580024102948) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 8117504250012521594950) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 123156845674540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 139653010145358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1666396739890462770) (lf 1022425980218163268) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1677910037) (lf 819754097153851444) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 1144009971320078382) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 8855473103149164445786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563509310) (lf 792711602964267022) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 158331889188880) (lf 15033475150) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672815) (lf 1008926175378751540) (lf 69823216672815) (lf 69823216672815)) (node (lf 1576329145188302926) (lf 1022431474555158548) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3277089) (lf 7010609507207108591638) (lf 3277089) (lf 3277089)))) (node (node (node (lf 57349) (lf 3162463) (lf 8117450194722365145136) (lf 57349)) (node (lf 26941055082509) (lf 1080990363466727526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1008923977966075980) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1022438072832983078) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 119855827861509) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653840) (lf 123159932780628) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523817079) (lf 1022439175163199568) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878684850667668) (lf 1144013270325116980) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 66524279136281) (lf 8486484154289517969454) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930391) (lf 1117019159478976612) (lf 136904298930391) (lf 136904298930391)) (node (lf 139654621692128) (lf 8191345238716696985614) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 99517413499043) (lf 15033073669) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564857) (lf 7896125297933001785398) (lf 1564857) (lf 1564857)) (node (lf 15101305049) (lf 1022435872735952918) (lf 15101305049) (lf 15101305049)) (node (lf 3408175) (lf 8117504225823265783834) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3506535) (lf 8117504242315940200504) (lf 1384581)) (node (lf 8707709976289488486540) (lf 7527055302971760164908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1080976068271964236) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1022421581366280248) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 123156846141484) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 9371981911925203976236) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 1144040757645852756) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328845) (lf 1035927978913873974) (lf 14832328845) (lf 14832328845)) (node (lf 136901614297241) (lf 7527091336166825705524) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 1022418279878557708) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1044931880505704468) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 136348502523988) (lf 100617059377319) (lf 100617059377319)) (node (lf 8338874188302428700867) (lf 123157516812342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 1022435873004388378) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277113) (lf 972880879511109664) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8191147092427720228900) (lf 1597573)) (node (lf 11879653543) (lf 1035947769988956250) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 1117015865104990262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579047833768) (lf 118753900298272) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 8191345264005464424508) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 1008906383632285740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 1117010363385823310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177905) (lf 1022438074309378108) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777027746147745798) (lf 963865986695086126) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 8043699246124900122670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9187586568371679461560) (lf 7674692288364302270476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966841487) (lf 1080976069681348684) (lf 14966841487) (lf 14966841487)) (node (lf 4094074925) (lf 1080962874132250676) (lf 4094074925) (lf 4094074925)) (node (lf 123709890977997) (lf 1022401787740766228) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162391) (lf 990874387567869974) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3178841) (lf 7674701309857208188966) (lf 1220741)) (node (lf 11745468587) (lf 139653010202750) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 1035940071326990412) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1130517866685792292) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 8117540284307098763344) (lf 9961593105863934074886)) (node (lf 11216124826914660876304) (lf 963864884029325356) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418185) (lf 139646433263694) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 1022439174357893188) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 981883683739484212) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 95664223191086) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 9372026973210245202010) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114718431) (lf 127552878542862) (lf 17114718431) (lf 17114718431))) (node (node (lf 11476967587) (lf 126452763508814) (lf 11476967587) (lf 11476967587)) (node (lf 17114325175) (lf 123157382725684) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 127558583746580) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 7305793441184017317910) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3342687) (lf 1044949474571059248) (lf 335889)) (node (lf 90673421238059478307651596) (lf 1144040758250029158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521091) (lf 1008926176989364300) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 1022420481317765168) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 810742499852582956) (lf 9731956877) (lf 9731956877)) (node (lf 3691405347) (lf 8855419034664868462636) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 1117012562409111636) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 1022438076188426328) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064574753816586) (lf 100064618463286) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511308765289750364184) (lf 123156980072494) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1117015867454570696) (lf 1144050653250650212) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260675) (lf 882786895388737556) (lf 3260675) (lf 3260675))) (node (node (lf 810740302977712260) (lf 6711574533) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1548465) (lf 8855355989767643299894) (lf 1548465) (lf 1548465)) (node (lf 1859683) (lf 138004279771158) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 936838887815544864) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646737) (lf 3441003) (lf 1044956072177795128) (lf 1646737)) (node (lf 26941189349415) (lf 9150368781461153497132) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 9371981929517390020684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 972878681226281016) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 1035922479140667397) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076821) (lf 1008926177660452950) (lf 51133264076821) (lf 51133264076821)) (node (lf 206716307161176) (lf 7674521151578461880332) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832607381) (lf 1116992772206690358) (lf 14832607381) (lf 14832607381)) (node (lf 136901614280873) (lf 8043600170231632674868) (lf 136901614280873) (lf 136901614280873)) (node (lf 12765570287955624935450) (lf 1022424876948422668) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244301) (lf 1044936278552281108) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427555) (lf 139647037456468) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042054213) (lf 1144014369366638646) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 124805575901216) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 972881979022753824) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p37330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cca8d0d1a10ff521062808840a46f079414f523585d61b4290ec6d3243948ce11c83b1072548be11b839f22b121a601f8041245d1fae17c886911221faa918c03d00820b0c11f8274a45f0df4916c3a90629440e88186b6a43b00fc02082e1243948ae0e68e34a453084472c5207a40e01a2913c069240e02aa912c373077a0d0a911c6890c1548868c488e4a43f2244434521d86e60c6a90dc7b70369486633e85f68ee722843b98068a42f20cc0d7880b0f75479e03491e7039d485633085e106360c640e4839d0be21c9c909c867115222e2908c14d010d0a4e1498206a41f14a429781a88f3f22bc3cf4899916e226435b47758eea01a2906c1af23df47bc3d14841a4120434420879591621e5288dc59918e51df63be911b057d482e1d08a92a41310f42a95207a3da1dc2902c7b5036d480e66b859b18bd48062cc8597189147fe077811ea3fb47f465b85ab1a2547f62d685af193147ee69691f9994616c467f51f7835a44e689c877ca3eb10d48a247ed91521fb244dc8a911361ada421c8a1108547ce3d88787915e1e1a8f8c1af108647be45087b4a3db22c43be48df87460e8446f51eb8efa22c43d051e98fca06dc42e87b8a3cf1efc3b847758eea04344438798a3cb154c8a0c069228221128f1c843114220ba3e0c8a10f8147865288a53010d477e071808685a7055404342d185a60b4404351dd846e0e8c1cb51db8d160a8a8ecd195219d475e1cb91cd0b05475627483f30851474e10b81cea36f1c8c2c6858b0c8e46da8e8d1b10b1e19548e7c4f109de090c1208030a39b20144068852a3970ecc8cb483b915220ea8e4c0e9010d471e4068804a38b0b0414f51c385820a8a8e0c7ef10eb224443a515987664562460c8c10ff646fe39a91bd8d5e0e4a8ddd0ff116546e634c82a9053d46de3628744a36b18f431c83cb0c3145862f19160a3671b7c33e8732a363192c365858ea35f106c2fb51ad889a021a3d5c8af0f5546ae3db91a9a28201a23fac8a10fe91fe642e87f8a34f181c30e47d1824a021a3b6c76d0fa122d633b87329103220431b47658eca22d28d2c4bb0d35468e33784cb093545b6333916ca3431db44598726a33f1d345e8457d909621242be519d8ce202d413b484990921db48cdc8b30e4945fe46188488afb15fc2be862d22fd46663418738a32f1b8c39b484b918223143b687651166212c8cb514380d2450c1b251978afe465631387248ac70d3415483e28abf157c04185628a7f1bec098834a8a7314fc3628538a3271a1437183b70e69464639287d7231f1b7c33e87348bff178c2ff518d8bd217b4103487b8eda21ec31b48518c6e22cc461887a8ed31da4428518b8cce16648c447678ece46262d7872511661db442488c121d1461e45b884aa30b11942308030a30712ec24244d789ae212a8c0c873118d45fe3568732a2fb17ac2f68030a2f713a42e28590a2f31b842d88732a2ef22ec413c891104d45d634c9173916a22dc4455171a19a22228b7c4e10b2a15ea8b6c8c10eda22cc2cc8724a2d719dc39a516989720ab434d47fd8df604c41a247d7a29e23023b3c597175512be2f187fd10021d943b387d710e2220414684af0bfd1f6e3678540895f12bc31b476b8ed61f6a439c8a910e5459e11c8288a2cb08d41568288a2c7231c399487d90fa18da8b0c41b0bfd453639d914d0511457e1678272a2bb0eac139515b816a09e28acc2dd0725455e11c82dd073545562eb8568a2a713a437d85c5026215028a8c849229f230c45947d991221f628a6c7d9112223228a5c2050d1e08228a4c0f90231451e02982050d1e443a8a2c36300d2450e3fb9141910e1dd289fc2e90da204141a2460387d610aa14bc0530c060a5c103431f808208740de81de862b0c54360831ea27b04fc078810b036244ee3ca913991621eca89bc4e90b1544d606981ac81fb03fc07e86d0a2670b841a250cb8df2432a898c5230a561b42897cfef04363fd2896c03f02a2021a88cc607088e4462895c1bd03b9448e02a9122a1bf0e8c86f512980a608fc1208206a24f087c10e8272a24b402421d9010a2470fc421450c9a19210bc890c4410886125288cc0532231447e10d835ca23b118c32a511b91621f7a88cc209005e10b288bc6a109b5445602a8447010d444e2f487210de21b42888c4510e321a8430f47bf91621efa887c21d00a606f4104510d8526014c10f820a903722bc40d510b898e021a884c451010d441e882872d11661db43fd8897072618cc35b51058c4a18a435b83932207226c45487fe82db01ec2b0416b82d605b4018510189d21c8c2c88467085543fe46187faa1fb0b74371839b21f7438c39a50f9824a06a226bc76511891346268807f09ad43de09881aaa1eb0e9c1f150db8bc2199486d50f3826214ea878c7a311421e2a877c3e303920aa412e50ed8e46118c2c750eb82620692874c68308ba1ccc356857aa1cf19a41d28726a1bf437c3b688b321b21ff43b288c521cb1ce43118726a1c72314870c8b70ff9437e3fd88c1072a1abc39b50dd85b60e4a86dc1cd0be543661cb86290e4d435e424884b0eda1d9445988c50e4a188c39950d58c6e231443ec8b710f9434e3338726a1a30b741cc50cf89c2165c2bd50cd91862302865c5e90d1e080c30850c987e210c230cc6f50e89185e30b80850c31) (ReplayFast.packedGroup 6 0x4536342914ca5e707242f852f1839a17c2977c63507354bb62f0889aa5d7138436b929aa5d30e8486e52e7869a0d12972c6d911354b8e1738206a5c308fc15152df81a602aa96ec6610cd22bc296dc4010be54b6639287d70e6d4b5e37b86d0a5ab18c42bd52c78cd24b1a969c09100614b4634892b6a59f19a439252cd8a8e147a965c5470a094b268c09242a3831b9c0f5924323820cba963c3a50e554b162f186e711354b0e05a8671047e0b0413b52c190c222ca95fc6b111014af606d91aba35606b295dc085010215a295cc3d90e894ade1e18744a56b1e543b752b380f615a2958c46325394abe11b82db07314ab626f8504a557118c2d1858e85df20d442f889b0a0e0bbc38152a98dae435a953c8c5254b1d9439252a38cc21c92950c1d704e54a7e270929aa3ff118c8ff529d8ce202d424d50d7a1ae15ec313862d0e4a1f5c399529b8b2e476486b857b118a18b43995299a43e17ba94bc7d70e4d4a563478608a52707040ed5291906e22f2947c3eb08514a3636d8547219e49e4426528b88a61822944c68d0de2184430482230c414a1e2cb866123114a161118204a507461c2bd528188062064034527f916249f637f927b9062228a93cc85f0dfd49de44c88c4a4eb1d94452527385460a941228208a4e3138c2a390cf0a3a20ec426526f8fca1dc2936c7710fca0af2880c663220149ae4088402a4d3454439552678cd21caa932c215113d47668c3876523b1498e3ad8788a4c30b1c1628086a4ab17bc282883710d548fe3338724a44f454439448498cce166442484e30b32486622d857aa3ff167c2c451d3845a186a8e8c4e1235f11742bd516f859a0b2c04351658ee21f9415f515b8b76455e2748588a20310042f750fd84720e6a87cc145228943a62a386fea193116c8b744af8d0e12ba461c035244d22de39191d091631b948d748af80aa4322454c0552201229e2d790e891430ecc87e489f8bc649521bbc6fb06ed227602491fe912f178c90c48918cde48fa149c0530525223e01c91d2910f19ec8b248858ce2456a43fc3b122ad21be1de90f88bfb178c2fe45fb8bc617ea2f7c5e10bdd042e01b810a8bef178c2fb41d1807207420e9c03903a5073e01c81ce880b00ec20244038076100a203c03b080d029e01a80a6815300d405440a3806a028a052c035014902ae01a80aa82430124090411f8092047a091c04902450476024811c821f00dc08740bb808e02ea05ec0470179030602380c0817f011c05f41ef809607ba0f8c04b03e107b602581ec83e7012c0f94111806e0442086c0370219107e026841e88430134210441d809a1072211c04d084517e62f185f890cb22dc4324861918621fa418c8c310dd1d7e443875e902b221c40a47cd910e1f323e1c8870f851e0644387808fc7221c3f1478d910e1e32410c8871061207e44388208ebb22843ae48139142204a3e5c8a10f951e8e45087a28f2f22843cb480d9142207a3f8c80d0fe11f5640687d4907b218441e483790c220da414c86110512206448888090cf2244447485f9152229a3f4c8a90fd120d6454883490bb22a4433480b9016217a40cc80b1031211e40588469067202c419482590162092404c85d10111f9642e87e48f9f21743e747c590ba1f123adc8b10eb5204645888108eb322bc3ac4857915e215a403c8af100d1f1e45787c68d6f227c35b4883913a1ada43fc8970d6d18de44286368ef3220c31b477790fe18da034c77900d11dc63bb80688edf1dc403447638ede01a200bc763002d1d7e3af80168ec31d8400b475d8eba005a3adc75b002d497e2008663090e028413c925d839217ca402c805101a233439d45f18bc217c22f9c5e10be5494e02a9252a47719b491d51d580aa475214bc21f052d451e10e9146a297014c8a55149807e4522301c0550c0545e63419178a2f71c8c8bd51378e4644da895c21d225544661119118a22308bc888420580a60812103c053040d08260298208841b014c106442d80aa10b2218c055086110ae02a842a88530154214442f80aa10ba3a2c7210e89186639086188417014c10541dd808207722c6c7230b19162e391858a8b231c8c2c845898e4616222c7c7230b1d071e2f681c687ef17ac1fb40c7809e031a308c5e90c2104ce0288132816f00f405b4119807e0462307c5e90c1d18362f4860c8c1717a430546098bd218220edc04103b5078e02081e283bf01040ef41e180820782205c0430815103e021840e881b010c206441180861042926c041249948c63379230a3631c8c8d8518d80a646323acc759002d027604e8654a4b710b42f583f30da113b627584ed0061496632692589083050c01d8840a4b3192c04f917ca4af062c0c38093016d495633e85f8a4a70fc42155251809e014c150514f8bd2080c8a7524f8cca073412e50f380aa14e21bbc5bf21e50dd61bb8375010d4936037802503bd492e0288053069549261be8314a487178c34086e72485491e11c87faa44b1bbc91247fb876a1fea922c34d05f1490e0f585f8a48300f4020839d11be48fe167827a8ff71a1446047e7828245123b6c76d0ff51cb633085e110c61f9c45985f305fa140c396523d8cc21c9a3e9c8910fa548ee01e80430996127a911c45d219d437611c90dca29f184c375922291831c9c8a788c09057224441552398b5a)) (q (ReplayFast.packedGroup 6 0xdb46f4549180a2014c99f548f80a20404a46c16322f936966d28e311cea0bdc6d54d9b819a366a9bec43326fa51f2a45c279267209daa44cda302863882a43c81b083d02ae23b80d7015552160bb8de0a9070bcc0a0810aa90304dca3fc0ef023951f6760843b1db148a69148e42a8f70bdc98254798d46185aa3bc147027e36e2a3ac64d28e61b2c36685e90bda1af4029912704120c7c8be83190676041aa39c041007a09e2a38c0d328df023405153398bda4ce2a36c1530ad13696a368daf05e23692a36c2f305ea38d29bec5d926f9479e0dd91e6a8d711dc4615465a8ca1dbaa34c0d301b63602a33c7730ede1dfc9b3c79526cd51963ca8110a8c7124c20754558d861b2c29b8da31c3a3864710944128aa389aa30c30b1bd1363e02580471b1d517e04880c6a8bb39c41098e58a8b7012c72c543d888a50f2a2cc155088a15a2a2bc0f110814f0e32c93c2a8ab12942888c86a8a71e1c05d545181a60234a19d1f7014537a62f694329b3f37a46f182f51b3d513e09c811ea89b01340248dd0a89703648b254498d861b2c2f485eb085614f2a23c6350b0151162f694438452077a92ac66308024952a20ce150a023882a1fc5eb081950f62f485eb0a5210b2a1dc48b0892102aa17c03f285d50e67218dbf05ea3a1aa1bc5e900e201bc30d537d81ce4df2a1ac0e709a550ce11381dea3f3231c8c74ee18e5e47f48fc4ec99c1237fc17a8da29bb73b2477085171bb550c610f8206a85f03ec049917ca85b17a404180810c3550ae33b86d70e69469e22391a6a28345042a754298ee21fe488f54278c7219041515425903e2112a11c1c505d550860a7852f0265507e0a7852f283b11142b251a78446469aa0dc8151089506629985350da1505e0da87b30f2a042aa0ac36328271fd49025411844208228a4c14b2291503e0de81daa50b18449428608a81b03940748498881319b42648409093106ae028804f0355502e231859f0b1950260ac84e30b054f4e20093d2a53713842d7929aa80f1b8c39a53aba756228aa02c4630b11500e01581de8f5f1e343d75401a52e1cca458c5e311614ffe8a88580a7fb1c948a891aea7f71c9493a86fea7f3170c3a2527f8cf2178c93f53f7a4ea1c0a9fac83111654fce45d88670d2d4fc62748536a7df1bdc29b52398dc248e29f6c2f10be14fae93c88c6a7d30e9c18b53e78b7644da9ddd3bb0be14f962dd91fea7c7035415b80a323da1f7a9f0d3bb0dfd4f7e39a862f072513e63f4885f11360bec27c8702a7bb1c0442f888ca7b71bdc30453d99102220a983d3070e694f5e90f884ea7ab4f4424353d38bde11fc9e8c82910d54f3e11481e2a79b0b6443053cb85c21b429e4c23707254f1e1548698a78b06f410253c38cee1b5c9d28734a7831b1c18b53b1a76223229dfc865111522b645688c6a77b17c438093bb90ca229294cd29911554ee690f92f2a76f433439a53b585ca045418c53b384f609dc0eb824300614ec64338698a75f1b1438f53ad823644ca9d5d0cd0e654ea61d08726a74f45c4399525d87f249729d2d1710d2d1fc692181eb10f21fc419a470b9586165c56d410382060414389870b0da14e8e06681aca74304cc08281030da11e464128790a73f09140ff939d8d1e0a7a24fc6390c8e126224bc49f0c7e125a90bc0db242e130a9cdc10b06ba4e663fc879aa72f036c902539581a600d409f81110f321e048d4800501494e4e0a6822106760e0a9c8c79f02391236246840aa71f1804215538d8c82194c24d538ba3e2153a9c4c30b02314e1e38e84530c394e1641287a8a7071a343a242b98ee21f9415c5381880620643c2537f81d2136a9bec49109b54dee07384d8a6f3047400981eca6ef05942c553758b464ac29b9c6390c8e126a9b8c8190f394dbe042807d09b145d632d9174a6db0b8499a47db8df604c43ed853ea6d71be434782030c150d2631f865304e50d061a486c706814cce11784530e3a18824e9c9ab0b5e274a292c0df26650fce1f9852508514da60e081de8f0717542b0406580ca018403381cf0f8a1e6c3c1936782160034051535f80ca0184007801326bd4d96297928ea6c71f143c153618efe028a9afc0a325f204329aec0f10219216e3c6885aa6b704b401853598f421e540865357801a02929aac0ef021a1e4c3cf889ca6a7074c9a8c1f10f8e1ef29a7c7c50f354d3619581bb03e14d0e0459342a69747b43c452fd82164bf408f534987d6102a9a3c6a109b14d0e05e93430f111eb607b815f023e1e8c3d6534587d610329a1d1ed01494d0604680a302be1eac3bd51bfa19a43fc8df533f8d9a1b0c1a3533d8d561acc99dc73521c60e4a99cc22503bd45d68ba8724a66f089c0ee53358dde0d0a8d6c04323594cce04880b6a663169494e532f99ca4cb62cb8d26915b217c380483d907a22b2995c5ad25514ca63118734a64f21844515325a42617ba991c0f702394c8606780cd1fd14c7e04780bca63b036c0688f36a63700dc01d80391ed14c66342823911814c5e21f8ed8a62b13fc08653138cd21c9a988d2750e514c3e276853aa61b1b7c8c79181112d4c2e367853aa613090432a530790be231a982c1bb039d4c0e13381dca60336fc17b8e42a5ff1f5c39452fd8f2a1e8297dc6850e754b6e33192daa5f31e043cc52f788b6121a97ac2030695) (q (ReplayFast.packedGroup 6 0x17c2addc4630b1956e62de95b78b4256d6ad9816b0b1616342788469006156ce27784670b1156c623180b50ce21272885c1d7038d1336266910aab5f196490f88672a3a11d434b55ad88ce11a40b58031022a061aad4d5a90d9e1622ad5c315069209c40b7858eab4f5684a1582af05622324ad387d90096011c14655a98b1a162435f84ef062e075c0b555a7a856232490f951d118e217cad086d72b4a1bfc0a494a10fee447aad2c8ad2855568e1178620ab4319dc32c93b12855567e347820323715676345823f058619bc14f959b863e09caaccc66107420b6c91e9569a52e22cc3179568ab2f08fc3378654ab2b432ca73936aa7cb13a49f255938cf61a1467d559187361ad42c053dda7ba1a62ac7c5bd2b1b05942c8558b8faa22fa94bd2970e6956269d491bb25d1561e66d845d191d4f2616d839f279156161a995838dba1c02953c65b254d55be32d956eaa8b04fcaa2541b887a506aac0c44f297d53ee09f94faa50310d494054d982765362054c211015153060a894c08007013400154758c7651d289dc13f22754e6e0a0939aa4e31b6c938525b80aa496a87dc6e321f5483607b920c90b7023c42d557f8dae5002abec139035d55ee0a293a2a70f08bc9c347f18dce1fc29a4c44926914cf6315933ca27b00dc89e54078cee501a20ec4390839551e0a09546a7d30d9c9f454b1828252c2a5ac0d1296952be06a94aea9770344a5d5363827a4d8aa3dc21128f555e609c9450a9470384a515577827e04329a1c0cb26854d162269344a3b3165c8ec55758db21c02aaec6f12ab9555e0a79556891b114424654c5844e5312a5ec5cf297953de11794f6aae7113420554f5844653d2982c211260910262308408a91718eca45538982a24e229c7c447271d4db61b6936c916319fc4585303844a4c0a990c0d126414c7606e931ca4cb1b7c93252dd8cb64b72961c3ab2585227e36f889e913b04dc44e48978dbe225a149c21f0525514e06782bd28a61f729e2c21d278955c62209344a8bf037ca2f553b889650fa9c1c6f12705494e2219252a28f06f48a346038882180a895c041225543ee1d990fb22b143562f190d5231d4a9e953940685cb0b94a9d556fa52e501a45bc159116d55b60f28342aad7471c45f8728aad343fc1c9556788c6168c2c6457f8b5e15faab2c66119c547368e68398aac71d2c67555618c4618a499d555f8df21842aaec5c92705556e229856885a708ac16941db844a076aaacc4510d4a08b431055578a6204caaaac43f01ba1d8aaa9c44f0ac95546221842ea84b144420e94250a9d107628884a50839553e042807f04ce4c0c01380b683771bdc307409d8376074204dc0e1018e026c04e554d8aae14e298ac0f102864c52aa5c03b10261dcc0058402aa9344e489a535fa3ee543a032d35f00c9551e17a8110aa8b140c89d55438c72192413947b98f8a1ee2aa0c6ed0a8154fe07180c6aa27039ca895109845a4422a9ec48f29c954ee1718030aa730faca1d553781c6134aa9ac66708b6166423f5533887613f423a941ba836100a956c59b255954c622c847eaa5f45cc34d53e985c24fa2a96c5eb0bd21b2c36185372a57110c21542a5819a481214ec2a50c920a72a94c5e30cea21eaa93c5c12a4b172464c5523919a1ce2a90c8bb2a3f487c2f9551d8cb217baa8dc4e90b861622a8cc367226549fe372854724fd545e32d93a8aa2b08e445051578b8a455aa3fc0ef28fd544e24780b6a9b30d84a6c811caa2311eca87c08b01960292a86c4a529b9542e0dd81ecaa1300ec21d91a88037008c00d8153089e021aa83d1f7014954162228086a96b023ca5a5503806a036ca63c139298d540602691aaa9fb00b4a7e54ff811a538213dc2f506c909c6138864104f553f62978428a9f7022c03091ed0f2a02941fe810ca9f31be430e541ba836153aa7bc1550e3a0e0aa7ac607041153ce30394f1888e10aaa77c495240553b6223842ca9d7110c21454e982aa1c742298564a9cf111c21454e587d6110420554e38896158242dc0d1095615bc05e885b0b6d538606b84770149537e04680a4a9bb10dc20e520d8272483408f54db845e021aa6cc7f90f4d51fe09b935928fd535e04594d5819602f2a69c795299d53462228428a99f1ecc0db54cd8a361072186c229222900860e082ea80330064010808685ff0c3417f86d0a99710dc25284c2a6cf47b49b354c982820bcc88f9399a7320442a63c04923550fb61f6840aa50301341f39280a22f11442ec9116a98b0bfc0ef54c3845e1872a60c11906020c3c36854bf891e104204bc13f26b9025604a80970ca952f6227814f0a5a1582a5dc4ab017952e6226840ca96f0a1c05d540f843a503aa5ac4a7017900a603e8085016e00a42054775806e1dd2a59c3ef081d480e9009202a6c7145c08f40a981524d8c98254b181e20bd408554af84ae029a9c5c4ff271552b602594ab8ee21fe41ae5355827203dc906811c82db01fc0b6481f826e4d52001c81f2352000c20e54a981b246aaa53c4d909a60a46336849c8137026c14880c6a27706bc89d810ca51f110494754a58e36157a884c0e92211528e14a8207004e031aa50c03b087a46a2a4fc08f0175527628b8ddca93721944385127a24e0a4c1a28208a93305141af5497813245f2a4ac4011d81522e326948aa927) (ReplayFast.packedGroup 6 0x44de2e29136a3bb46ec8ee5707948628fc01857058b362f6ab81c58902f21642b80c59b247e22ec45c88751076217cb7e834d2dff577caba8d0cadfb0d141a1811b03ca5a6cb6ecc992dba3432b7dc4e90b861642b7cc041007e0c72b7bc69127f31bcc9fc56f590ba4402a2cd4590a755bce2f08c6aade322f491f5609904e487c2f086632c12497a87bc3c721ed5bbe2008bbea75b4eb4a9356ed95b64a6c55b56eb8b5e4742b74c5ad253d5b9e3428734adcb2d24b71c3c72b8955ae342956aadc3547427e86fea76f4edc45956df878e44cab6ec6d90cfe17e2b6dc4d7235d5b663ff96d88d6f4cf435b889b238e5b6646393dea67b18cc99e527baaea49ec44f56d78b2e1c92b6ac1a9034a5b4e04c80c6a44f34b49138cb6aad71a0c59850ddaad64372b68cbb7178e16bc5ce40a78116032c05355978d16565ab67c44b0ad15b362b484eb8a7614e4275842aad97178c22e9632ad931b5c94d56c78b8e1862b62d17f2a4d489e9118597244d4eb626f86db2759549e2d48cff2446549a9d6c85f1076151c9d656bd875a5af2b61c5c72d830594ab353adabbe0d349d6851ead7f5adc64c56bd858608fc8ce56b382365aca30cc3cb0c315aee0508270ad731c94951866718d55ade1e585c90c315ad60f29660ad670d34899451d8a8e1472b58d5db25095abe1e587fcad5b21d4b3056ababfa12729e6c6dd27995aa6170811706d60c62b53c68d0c115a9636d932721d15a8e2258410a56f1bcc34885c9256d5a8633d869aad3f09c40be8314ad3b0f2c09885c9035159262659694ac17137cb0541ab8b4216f42c586c50d9e59fc1e381ab2c920d0a28ec41b0a395a6e26f92ccad3307f414f5697837a09d2b4ac4632661202e37f84fd0bdd005e4058016ad27178c33f845d11014b9666496831a45424e2f192e49fef141c7fb909301b6595ab48c59b0b2e31a2afcc49b2bf21272b47d0ff2d11441e32586d088ff0b7488343fd87fa11fab46c3c72b3d12fe2d283ad2b850b9617286d088ff12fc23f568b89be584ab44c6330d660e4a883c4df220d5a1e07e8118ad0b12e42ee45138a26226ab41c5ab244546e60ff91b8ad031bbc369836d0e3d59fe01e803f030957662cb95d8a75f1afc9d7567d8dd61822b26c4012c9959162ee81870a865912b3dc459110159e63438880871f45fc32d85972bfe11741c79528acef12942fb51078dd2441ab3ac7cd0f6d59ce37f84f72a3959c602980550c2159be0f687cd0f4959b633a86988f731ee40e9566b82b258baaffc4e12bfd599e36e9666acd3116c242566785b213e2b32c59715c1598e0de8206acc319d436c85f8a7e31bcc9f8565f87f2416ab2ec4c101a61a6c31684849d070b6474151f3a3e606bab2dc08d2a0f034ca83565981e2042ab2bc0f1282f04fca0b482f806e00ec2844813905e204c20256558cf21a62ad9c5d3098e56cc20656138bc6584a91ac02d005e48d2a98c4bb2a61594e374889aaca344ac9b6564f8cba4efc880564d8a124bdc08480a10305592e234846705ca00c40eb8316ac9307f4adc5647878e4bd2b22c1090a0d590e2809012ac83030c075563f8cca17bab1ec3ad2c7702d49c6919c8fa3069c0d280c30fa14f469e892f69d071fa442f84f905f61c0c27f8e82ac7305942de858aac6f44ac18a563589d21b42b19c67f10f54bde2ca92f6ac6315640ab562f8b7e43aa174c2e9006158b637c860ea597137c965562b8cf2586ab14c6350731589e200951cac4b1b6c3805623881a125ab10c20306850cbe9b5832f219543a636d90e8ac3f036c906561d8b7a502cad9816aac3712ec34b56198b7a0594a055617a39a580ab0ac5250309584e372889aac2307941a68342ac1f1694ae1510b85c6442ab06c68d0de2182ab05c5470a0d58261198880ac0f03ec08c56058896102ab01c5952bd558063b99396aa3f0fe4a8f5073815a06227bdc3ad022e57c27bccf7b1ef241caaffc45d0b01442e120910aabfb18fc3298278abf7010401e827087931a441e48618a59b1b6c96655f9898e1032afbc0b3092d57d6138816f06294476336911cabe7039405b466b8cd62202838c1d704f13dee83984ff0a0641c27bccf7909fa3deaaf8c5a5016a062a8d2c679234957be2b285dcabd71384af555eda43e209c92f53bd8cb24ef2af5c45b0b0157a632c93bf2a39578e2ca95e2a77f4efc34c55e78c72191c24a55e588961032af1c65909c2100422d85ef27ae1602af0c67b0d31495e0c580e524ad577e36d85470e0557760a98118abb701542138030a5171594a0e928aa0b712e424b4f4b9e9612c482d539d84064e7297ac6f925e9071e34781ff038e4f3c3055073a0f23df42809072abb313842c055d7a50a191c1fb44f380a2013c0d443f587ea13caaeacd41199216ac69155d38b563482ae8cd3b1a3a16ac66155cf8aca053c0aa8340ab9b1b6433a85f924f61c02ae5c4970936010c8c255c989c222629dcd0611ee6140482b5283a472138c2d6928311891fbe32c95a128560aa446493b904e50cbe11784470c410a2611c82dd03d60cbc14487d90fdd4f0635c93c0a543090495055c7a43e219c2f882550d31570617081d72b81571610186f906860d3438051b98d1e46e2ae1c0b50311570612281fd038d47569b590cb088e4754891858eab7f18bc39a55bd8cc2)))) (q (q (ReplayFast.packedGroup 6 0x2b445a4970187461fee11b86690ff55bf637e855f051e344c2a396dda13a5adc5e3509d87520d9c1f18757059e1a8c57683a32139549e92e839519fe549c5db96b787425b443945527851e34b437e83a906ce0f8c3ab82c92d6e0ed45a9525d872a0a3c2cb8d2d19fe1b5c92e8bb72a4e5b4669388b8a4bb0a3c2cb8d2d0dfa0ea41b383e30eae0b245a983b524b90e561de8394ad6f34b45a986d70d0a1cd446287652546349292ec3a905da0a3c19085932406165c6968b530dae1a1411c87351192231490f87650c321c2c33880b51a4a178433088812b4e115c694849d1947497444843958df60a3c65181312a3206940ac96b7072a1384b7e92a92dba5b42b7ed6dd178d46568c38765232a5762b6ec3a105b61ca4459917f21fe58a4aec43959a5a2edc36b83a105b61ca445c88b321fe0e541cc83b50c6608dc5a984f915b60d34b66c3ab2d7f0b041f156b78b2e34b45db86d707420b6ca9388b321fe5adc3178398aa4f0b6c1d092032752439ca9356b7a406433487f873507320ed411b96af96a64b0c3855227876a5b9a651c6fb051e16a409895192d5e328c27092a9178e0e849134ca3994634b45db92ff8d061b5c1d092ff0e655abe9018597194634b45db86830dae0e8416d94010cd2549eab0870b076a4b0c5a952e782364b9aa14c2db04720e62a06c21b28514eb616d8bc2851f0efc147527188924a3c9444d2790be43a2147c28f1a4e5c34938868d2d8d49c637a874b2d86171cb6381652e3a0f2432381a7034a1644b8c945f22921b3c45d88b9030621d442f83dd0686079487496dca36b32645688d0d0cf208dc36c95290d2e12842fb5129aaea158c34c4d27851e1bd417083a906ce349c1a150dd8b4656c2693c5c702ca4e0c41ec1a7281a0f8a30cc3a326250a3e1df828e85cf0e8486e428f851e0b9c41e874b0c324e0c1d58d270b2e16a4946865b0e4a22e4459917f2369349e37e855f1a5233fc5db865b09be151c36d83a105b64ea474c92c08c330b9c41e874b051e0eac69385972252196c39288bb117222cc433885f22fe5bfc1a683e3055246d430c86730d3146d62cb84e10b52549a894ccb31a1e352c22e85ab083649c2693cd2919fe349c5db865b09be1b6c2f1912385b64b049d4483d907a0a3a734c23f05824e7241ed6b70b9204c495b86390c920eacb4e96d528be038413b42e78dea39a43a582e7270616a4a8c811b107a165c9d6865b251920f667f84df0a8e1b6c28f883d21d10b9e1478e690e961bf42af86f505c2492c1d6912306ce54641a18617024a0f8c10f9129040e00bc00e81d7086245bc44284d105cd448e17086f5079216a4b8092c32e3939a637a81312a31115632c888085cf103c22a428f8e960a3c1df82e7236a448c9c185a9251a196c73484e10b2e1c9445c88b322fe549ea9392230af6151c36d8b9d0c620bba734c65b0dfa157c56d8b5319fe2edc9d483a3055a137c2a386db05b622e444d8e9907be39a2891c3bf0e961bd4b6691230cb60794b5f96af05b62edc5ce85ab175d5abeb5784e10b2e1c9445c88b3212645fcb7e56bfad9a196cb5f5123ad9a448c32d85970e4a22ec459887522fe5984b7ed6fd1a1946d614783bf05ce1bd434883c9236a59c4101959526d6432c00f84472e220d041b783e106e24454061829cae2304940cd926105394a366948cb31a1e117494651b5877e1d2c1e485a90dea5b3432d91b52d7f5afc1a696ff114a1d948ec93a9176d46d632d83c90b5207948da91230b2e47643928871116659848bf96fdad0632c2b66cbc305b6528ab5fc34306820b5c08d94a30cb65abc270859723b21c9441c88b921264b3468656af95b633fc69383a3262658deb4588b8a94734a42708ae91a960e8c989909311715166334958885cf1bd437e82e70a7e172409886cf0fb651641a042e7a56e1bd437e82e706760dc42e4955d2daa01fcb6642e7a56e5abc2e4955d02620b9cb6a807d040d503610f94a2a36b080c0f291230b2e46d43b488bd0e4a19a432d8ae8a36b0f242d486912d7d448e56d971f176e4fd4873428fae420d9c17083a90dea0efc1a195190e960f8c10f828f05aa03948918657236a06440c48593275b16a437a8725117222cc8bf93aca2470ea41b383bf05c21bd41a1951907c6087c3a5828f05aa039403f86fd2c6e4e0c9448191251e448c0c4940d0b4d58de1d48367077e0b8437a83432c6e54641f1821f0e960a3c16a80e501c203a403f8207005e1034b7e8619034e127c0b992032e3a5c8cb8856fd8b520644b7e81890b265c9696e8724851f0ea41b383bf05c21bd41a1963707c65c9c08a803f0e961c849688691040607f414785a92e4a195432b96fd0e4e1c94b94c3a30e155bf645d88b910ea20ecb7e57278d7a44ac18b572585c21bd492591852e025c72b91d2dd07461c2c56d8ae9156e2b9453c87250cf611742f0823910a15afe91196beae430b841b396aeae3f34a4b308d26ae175c2c5c8571d98ae31bc61d927f18d95c6e37d84e90262171429d57198b3648fa174c2e705d15c36b8693f8ae2f219c44157159176487c8808c18ae27059489b570d82ca5c32b88c6fd0abe426484485470802342ab7ac59b2de95c3e329846708d251cc01856f596be48fcb7a88b8ae1b191cb7d570b978612ec5ce57098de61b42b72d6e51a19) (q (ReplayFast.packedGroup 6 0x5c14961956b19461cd2944c0950e96307432d97450e4a22ec45c887510be4fc460d86d925114fc604a93f0ae8b0254b619704a103025416e86af0dfa420461087572e8a5d2eba387252e9322cc86687350d062faaba3c66118315d1604a82dd05b62e041d4897112de1abc39185932e0a5d1460d85e90d12447465187370e6a16a434295b5048a2c42651c8c9118a487c3b28619153e3064ad880b50cc2328aba2c3a9012a463c46488c5243e1d9430c8a9f016a224460c973b839256f2840c09505ba1abc3a58c1d0cb64204392951b917622e443a885f2512306c9f8d3830b86349c6015289812a19d487485f70dfe300c20985430b864fc2840c09505ba307416d8b8107521bf42c9970508c62faca8d855f1806151c93f908118360e8c54f95b1253a55c42249288ae671bf42af85e31d5e151c6865447a88e0e6a6a5c6fd2e66352c3ab82dd2e761b7427085972e861784312862b0e4a22cc86687351a915d0e994889b11724a8c6a4573b85ba1b74696973f15b60eaca8f8bb706a60e84b6c8e892ccd547e33783ab2a3e5cec39288bb1166487c41390cd0e6a18b43428b53258608fc62f925f1a495cee3308d24aa3f19bc16783ab0b26480cb5e919d016a55ac32988911a4a1cd424e81c90cc2547c4644d4bae661d2c16e973b0dba165c2708d4b0cb61c9445c88b31136424c8bf85e12a4a350a6a5c4e12e8622e4459909322fe54946a55743a5463512b9ec5471d5d5cee16e86dd1a52196cb9e8725117622e490f885f2e76226cb398d24ae7b5cecb9e8d2509ea5d0627d93e0ae7f08dc1d1861923760e4a9f0d3e12a395cf632d88831132487c452880b1a495cee2f08d24ae67025460797332e733084b9bc6d72e6b4a6c5f5573389c2165c04a874b183a196c39288b9116645fca928c1b2e66424aa92c4e1270616a469391af2a495cce04a8beb0d6645fc22e86792bfe0e4443d5731846e19ae22c866aae5f137c2a38eaf11355c8e871839aae43164cb8953299132226c46288b926515c7e42f968b0646577ab88c6d71169135e26b9238adfb19dc91c56a589be5a92b72c2db0dae4cee1da868504724ceab66c8210fed458e9ec889b0ada458ab5bc3bd0ff959e68748d0aaad32b949618b5ea3ab16bc61d509d8bc21b5c46488c7243e217c830d6731135404e2f1867d27b13f6e87f88629fab0b841b383429fa34fe4323951a9f17091c1534eddac2255d25a4c68708b221ea34ec3a315d912b622e9678872b0b2414e42efa3de048a147c1b70ebe1eda04ac3bd012909262d19404813719f42f18875071a22042568896812b1bf4b7e855f213a0e5404d809504922d2414782ef0b463f44b8c88b3219a45e41da8b3085df05942a384df0dae3b747ed90130d3a5c6445c883505de44f4283469daad61a7437c8f8a851f0e5484e96fd013602545a48249051e168c7ea8fffada25c627ead6b717210a3e1478395213a1b5c37e96fd0abe026c04a8b4909be09242a381651dba3f6c80991d50eae1a74164971920c222e406c883505de595c2834b4984921b5c5038a05175e0ed41d082db02ca2d2439488b91166217c8668fd50b46315c3338fff0b52069c0628c9908b24b9cb7285e322ae13e411b834d2d9a2b42973c6cf05d2119c2c84fff8dae1ccc7fbc68319313f5636b8c9923aa1a0c6868733212616a426e858a8493164c2cd824902ca1a7437c91d52ad63e2e7c58fd1876a2c827c5c6d72ace4aac2d486cf25ce458a34ec69d172230ec63682db22f21a7eb4588c68d3b559c95585a90d9e1b1497388c722f246cc6584249975e315c1da83a102ca559c5a485a92586326456886830cd255fa04ac09b0dfa5bf42af909d072a0a3c176971109be151c04a83a906ce05941f187570d4e0b2412483b52e4509263948fd125223fda04ac6fd051e0b841ca87230b260ea41b38165236206241f180e50eae1a7434f82cf0592025405b92ab223a1afc12481bf062d026e37e96fd0abe427436b83952e42026c82884df0a8e3abcb8f85a902ca3f547ff81a522923e2c89e82ef1172231c994d3290e4941465d7972f07420b6c33395692e31026eb9096fd213a1b5c1ca859b2e5e5cccb9a86fd051e5bf42af8395213a1b5cb90859b2e5e151c3ab8eb109be1c8c39b9731118e0594828883b0d3a1a7c04d92cd02360682b9ac6fd051e5bf42af8395213a1b5cb90859b2e5e151c3ab82c920a25cc4b99c5a90b620594ab38c3aae630e5484e86d72dfa5c842cd972f0a8e137c37e855f06421cdc463816510763f547ff92cd01b24d52b97cbaf18ae0e8416d81652556137435b5721851e5bf437e855f213a1b5c1d483672e22151c84087572e425c8c34287352e5b349c463572b8312517c0d35723874629e416783e2ae430b241f1571f8dae42a475792d90e6e168c33388c705de2e421adc54d06b61c0ab6ec16908d2164284ec28f2dfa344c2a386fd0abe4274b6e56fd872a58ce2e2816521d5455e2f19632a13b0a3c1ca85930b3631cc23191571a2642745e381652ace163c2d486cf0d8a4b9c45c90e715da549e1d595c2a5cf137c41d885f259a4b9caef52a9a5862d9a84ec28f22ae344c2a386fd0abe42728abc395051e166c63984630b26455a92ec67d0bfd0e561de925d072a549c27096fd1dc24aa2b88c3a906ce0f8c3ab82cf0592) (ReplayFast.packedGroup 6 0x37d4b1bce1f227a582aa92c6dd23965bd459054dd8dba231c46287652e32315c26f82dd29475bcc44d535babf6059427485c522f65b743298467069209dc0eb945f034601449ad51978b46570a693c6dd02ce0ebca8d8d2729ba5c6445990cd2396528c53c4d2782ce0ebca8d816508c6559c8bd85a9232e231c46287650c32349c568551ba9462bb2a6ecaab29470b74b9f53f1abb6184299ed735181d3a0e36e83531d05470e34891c2a65b196c39252d7893a112426c52d580da0462966c5c70e894b06115912ca54b01ec16a528d9a924a262f092c1254549c6b8c91512c05497e33b8683196547e6028804f0341472e1db96e6a3735c645c851b58142121284ec15b02ba06ca7fbc4e925ad3f461a983b305ba1b5cb6c933d2ccd3b3e1d982dd0b12163c2d481592e461cda686d09d2855306e11b90fa8d3f138426f8cfe884b049cb6a438f88b24f620fcc81b29b9059e04a816703f21a7c2128c0f0b2e1d2c60e865b0e4a22e4459917f2a4a306c1c78bea96c317942f38e1f03671d7c0d9442582ce3b3c1d8869f03f23fdc21292b7084a0ec416e8fd11172343441a883b10be5c7c26f854716c2577c99685070b520d341a9810925a22f0435c86c7223b0ea418c4fd1ae323f4432d94a3258631ba212c3b116a6165c2124ff7aaba4e0c2d4928d0cb63f4445c88b31a4e5b127e8c6190e4a480c2cb96ae9d9f1d2c34f4d4b917222cc44d917f25a92d8636e85472bbe0ca428f469f83f2025434f9739181d1a7e0fc86dd07660ec4696869f16cd06ce3db81b1836201740d9469f9a96138416e869e83f3025437e81f916c23b3c60186db0e96307432d8fd10c325c643928a9f17b6164c93893f09fa30254a8d4ecf96c207e47674d0d9172217c45d88751a1a343cb3083272dfd3b3e16e874b0b8e4e0c7e888b910761b7437e855f02ca5b0c94481a509a2199c08d8ff709be151cb8f8521259a226c65884a51d9d3fde45c885f1176219c43a88b31a1a343c8da8675075644a27e8d71925112d860fc809516c2300c61083b516223f4445990cd22f22faa7e8c6192e322a7c9618bda96c307e41d98d1307660ec45b38b611a971864b8c8aed258631ca5b0c4df07660b7436e869f91725c1c44d41f9812a07e4b7b93f91fa21d2c339868d0b26109460e8b111836196c392917511760a04b56442587622d8c5b0865b0e4a22ec45c887510be3fda0fcc6fd0eae025437e842512de25c461083b5162207e4b908c1b0cfa306c2f185c5059213a4391816504925d1c8bd8bdb0e4a2fac32588bb2e622a7c1d5869e884b0ecc1d88b672e421bf451f8a4303f2353c2f185c509d209246398cb72e3219fc45d921f104e5cc4b828aec83f31a2c16485c51a9610940b281a522f6069c09386530186021c0fc829ea153166c840d23f0fae45e27fbd575064e5982757c2452371352e37b85c509d2150429b8609024e556a651d2a51149090e33b92a682d3168cb8941678dfa352cb1b875719461b74840973f02ce44740b4855f23f2090c91f88b911664334b978d131fee1cd2121c6fd0abe02548e582430b46315c26f85471d5e4ca2121c6fd0abe025485482430a8e315a8fcc6fd0abe2b44b9e967882d31bf4b1b87572102328c0b386890bd25cfc36e809502d20eac33791f9247e22ec459921f104e4334b5287350c5a1a0cab5823f24be32bab52cca30dba58dc37e875721025cfc0b385e90d1205a404a91f90cce48fc45988bb104e487cb8296a52e0f17846a45705996e116433783ab047e497c6a456a5996e2d9cad8c239169147e68e597130b465ae445990cd0e6a1a0c61d51cb98e6168c8e5416995da05a491f88b3219a1cd43418ab682d313a40b4511d8dfa352cb1b87572102328c0b386890bd25cfc36e80950b26166cb90855f223a472c1218c5709be151c757889b118e473e8bc8c3aa39731cc121d2c30485447637e855f0dba1c8c5768ad11556137c2a3911d1d5e08cc44d87ff118e0e6c8e581590b52559a121c3ab0d1202d4ad892b1112255c435093c50c1905a63918aed15562adc955911d0d06056411988a082cf1b740b391cf2e6605a46a791f91a1905a60b391cf0486168c0b48667247e464445c968b1a25090e36e973f02ce473cb9996790dfa157c85482430a8e199c8c88d12acf32bb456891f989be4ca28e7c1670dba473c6a797130b4631b491f88b3219a1cd43418cb0a39f059cb8985a302d2199c91f91911176487c8808d488d3f1a2cacb823f0692443c14f416998e646443308c6a82cf5cfc2c9859b2e26059c1d582cf2bf6090c51b8c6d258646748e781688487090c6398c570d3e463a121c2cf07564b0c8ce81690486090426e84f109de424c8fc970682cf2bb4573816715a2463c26e9613118d05a612492ab233a16a40ac8233073620048e38875119a472c6a7924316cd059e3918aed11ee23cc5738aab0cfa463c95588c502b205a40b390e1114221fc8be823314f21a2c88e5637994642043a597052e3a1b74b8697332e8a168cb1b8c6d1a1a48fc26f92c0ac6f58dc32d87252d4a22ec45c8c57243e217cb139678ac6f31bc6879637247d5d1637e861721595636323958cae3b4fc4b82c5c7270549c6ad8927125614fc62c98fd10b364a26b61971c9947420404a86fd2e7e2a7c9448c210eae1b5cba583ab0b26))) (q (ReplayFast.packedGroup 6 0x1764a7285251c36384ca708d6c8b3b16741d98ba92856231cb7f86dd05ba1fbcad582430aea164c27381590ae2062444d80b50bc2312a273c3b32856231487088c710be232490f86dd05ba54541cd86331136139c27188552b4a4f0ca8e86ff06ae54ca42acc4b25862cfa3f7c59d17520ecc36e82dd2b565bb456288eb11ce59ea2cec59d17520ecc12185932dfe2a24a1588c90cee1fbc0ac8189016a2154ad7898d06a921561d9865b2856232443386771896586c64647ef8b3a2ea41d982430b2650ac46296ff1512438446388c90cee1b7416e839b046618cc44d88552b5e0d543f786711319215626e963919b116765d483b32dda5bfc54488eb158a0d56121942b118e217c464921f0cee1b74ad095a52786547437f95af01ba0d5c1aa94a110aa1672b7ac4dd2c7159ee1d9942b118e217c464921f0dba0b742f095a12b4a4f0ca8e86ff113603741ab8355087a138c8a052efa5de160aadfc1bd28855666333967a8aeb199c2ba558f8f6a06c28e5c75501292ea6b7f83b30dba0b74b768ba92b1e56fcb8a95651586338cacc8575059e17845d38c49233a5af41198b3d0d0a472ca8a88c9118e5cd444055bf8ad60ecc36e82dd2b7e5ce42f087551592313c33092c32dea32445a088c908ba5cbab9cc75519dd56feb9c86630aeb166496c923f0c5615d445990cd21fe56fab9cd18b1919563e5d483b30dba3b3e16e95aa97535bb4b7f8a8917523b3cb8a8cd713ba27645618c49059e19bc96184630b46467459e88b78c9222dca8a4ecfadfe2a243aa8cdd1592313c9619197171a2d025d4d6ff15125bb41d986dd05ba5ce42f0866317525c5466b8ac3059e19bcac788c9118e231490f889b0eca137491f85931d9e2cf411f92f304e5563e39a868319152ea633185e12dfe2a241d986dd05ba1d5466e8ac92b3216845d4973d1192231c44d84dd1d9e2d04b52958eae7b0ecc39a868319213b3e11c972f08ae3b3ab9cd6ff15125cde677875519c55cd62bc889aaddb0e8cb7657338c8e1272b97c68504722202b95c2f90ffd5c8e35885792de708dc32f8880adb75bcc2d796daae3f014402781a2ae3b198c2f857158662339ab83c23f04e55c163d3811eadff0e74b7648cd847e1a2c161829e8c5b471c46688030ed2138c2d6873b0c5a160ab7bc3c1053d043e95a810eadeb337464896f38d0616bc39d56ed8dba4562b33c6830b621ceaab0c3c10349456616e83b32ac21c9c8ac9666adb31bdc347860a84c7098c13486548edb1db412f56af8616062aadfd5bf073558de34c86972aaa1bfa5d8c0fb2bb92a2604a8a8917614ac62a380950b26175cb1b4bb197620ecca1588c50eca5c6416e973f21c234346308add2586583ca6e8b5497631d5416e83b32e7e2b7c36e8bb118ca5c6445990cd0e6a3f463418ca897634b0cb078b59171b0564a8a4a89812a1d5435b96d917620ecc1218593285623143b297191fa20b74b9f88c710be19dc36e809521d22a245c696af0ba64ac25d8c3b305ba1b747e88bb109be18ac2cd961917295b6604a86b7064216842de81650312061c08a811702665b160d181a50782517ab57c2dd2d5d5ae61f08272ad5f47fca0584dd02b2226c31988a0ad5b1f8415b55158d0a5452b52c63f0ca651cc32382c1069249440eb95ac8ac7196c39288b910be1c042b19174ad3f058c06281a6ac8b058409681a4a36b59140c484b923690b7e2f382df10c15a160578163031159e637f86970a865a12232c0af08ca126a894c6752251109603d8424a8b305940c3533d829604ca35bc5a12e2505a61ff91aa82cf16840b285bd2e55025604a833102ce59e4198809502d25cdc6074169812a0cc40b3816907862c4499e83af07560ea454f9459170105a6198809502ce4cf41ce83af18421b5c0b48c0309be1adc16d83a9170159e61e28c20a67b059c1e28331012a308436b9679267946563b2919507121ca2b3cc0950662308436b81672cf22f6cb8a9718acf330841d783c102ca55ac8cb8735153e59ce46287650c3105a604a833118421b5c0b383af02d22f6cba49718a0c3217c2f09060accf558494b55ab89c24eda8acc8b30c5e43fc8ac53db8472547a7fbc5e91fed4b5634793da8047008c96a41b38bca179c0d98e22aa4b1ec40d8551f872646ec395433182ce0f1419853b78b2e18aa994c1190102077a946c3552aa90cc637e87572a4a0cc436e8167075e0b741e093291a5a13842cb928ca65356ac901951f09c218ae99486250c564edc392551f96a6547c1738bb6ab570b3c1d580b5233a08ccad5868516a62d7c2708597251156ae39a88a1118a05643b281890b261c9495186252b923492a92c167075e546c19886dd05ba5cfcb7654dd82b221fa198c1670dfa0cc41e28756a3735a7cad550518cb61c9494488bb1172487c42f96729beb166c1214d278cee55ba198c16707a61b740b383af1bea0f141e081651a4e465c33782cf066241445b38bc718e6166c1735051a0a2137c16e86b7074246e458287d723950cc60b2919702ce0f041e286dd075e5c842e2917b0ca609dca2f81a302365ae445c88b30fda433416e833106a62f1c8e58b0485f31fa417c4fd187423f426fac6dd02ce0ebc37e82ed078a0f040b28d270cde0b3c8cb935b0abe5374a928c731a260b742cd971909be151c45c9743106a) (q (ReplayFast.packedGroup 6 0xea433b88a10d322234445885d0eca17bcade872707f213f41ff850303923dc41f08315022e3ddc24b85db2ab2133483d8f2d202a083c069825b028a230a7bbc0b50c322b827b8c973061e3ddc9998f70914319dc1d486d3055225cc1b3830f182a061caf8815915c208dc45047ad8cb6165c2cd874d0b2607ec36b8677266222ac45288a310ce1d9486686990d2e1c9c399942b055212e41d185a90bba150cab683850f5955b6630963d15b94cc60fd86770dae165c36090e90e021bfc1a684fd12e60aa4af48d010ffa49e60608c109c2f1a64af4888d09fa49e20fdc5971c2e5a442cb8d350cb6164c0fd88ab114a219c3b286990d2e1c9c15484b92b8e58f457141fb9a6a164c35c90e91a1207ec38086ff069a13f44b982a92bd107ee5178a2d0d2a1b6436e8d3b182e3f541b39519040207ec1018973025204bc15484cd230a57a499883f92bee0b52958d56d2cc1121e32d872527ea121a4b9c3a907c5121e36c86750bee598432d872522ea22ec45c921f10ce217c34b87010dfe037421b854d0182084c02582ed256256f44b9940c84a7094c24356a78dae5b82b3dc3f921b956ce2cf96952b664372b33c445085959761d582cf233956761d5959cac7349b410d8700a9b71144a6d561782ca43b2af5c5ab109156160928371068954d62de91feaa671b5c39954dd8b8a0922a62c73923b22312651c65b0b2e328c87451e78422479a9bcc7a30f964de2a56c08b017547be0d791ef29011c5638a85270da14a6694c9574821f050c078810ea7a3440420093d0a84b10e4a1242f9a58e0e940e682f9117151ce3b496f0a7c3138c2d591aea6b756f490992a2a40f481ca38532781de1dd2988c6cd2e4d4bc62d09638a5df1b84b334ff78e463fda734c3bb1cd1497636f925ca59b199497852b383825312958c039295946d616097068fd7199497881cd0fd54696b6a80e10351433e40092329dcb165c2cd8c649a97113c269484d89c2165c6a5872b0c4a189c44d884d219d0cce37896a6866318949d440c186621d341988ee501820ccc1aa86dd05ba1d542cd91b50a8e469464187ad18f546d6b0c8c5ca34b5864772c33106aa0ccc0608ee50a8e1b7416e87550b2e34fc3d68d349dcb165c6844e8381063b92707c3c525991fbe06c965c8c63171c2d340c1818213d63a6809486af1afc0d9c165255503068e5833101820d542d081b325de22e4b7a885f0dba0b7444d90e90b42388c1aa85a10ad606c42de84f483675864060c35506664a3436e82dd2512469469a82dd0dba0d5497788b9113618c441a882f11660b7c8bf92c51a9657640ae815b03661fbc1ab835525de22cc87f92330666030469043578a8e0d5c95840c186aa4bbc459917f0c6257640ad815d1176209c1998a1518ba383c1d4817f07562ed4060835683670d5497788b322fe0b7436e88b9113618c4aec815b02ba05646a585a90c4a20d441788bb104e3a0c0d991b51351469636e82dd06aa0ccc94692891a6a0b7436e835525124acc45c889b0c6220d441788b322fe1fb42d28e832bb2469474e52b38e4a196c6ae528d89c2137c68444af895e21fa928c3c52e19458e0b2917b08ce191c329863f0752171427496dd059e51cc9ad925125420f04b228030a0a301fc9594ee580f61352199c3310d6e0cca70fc6750d2d384e1d88b0a92b308dcb0b47adae82384a199c333066116d604787ac8a0f0f14aae44fb816a09c2199c74d06660cc21abc6dd06a60e84988870286671d541aa833306ae178469a44f58f623b9442b85b486af0d541998d3f0dba0b741ab850709ea13ec9f08d348a0f226443088a510c65b8469a435786aa0ccc69f86dd05ba414469a43338662138428583550dba0b748b185930b4a4bbc45d88b91166352c41388350fda217c44d92c522fe43fc16f882f0c621794aec815d02b61fbc9198e0f02fe0ea41d58e1f251a0ccc3ac80c10f261c0c1ab850686671b74025804912b20d4c19940c18bca1d7406087b5097606c4a9a85011b414a36ac28b989c3f56145e74e0f8bca17647058e9503621ec442b87590b7226a425d8a688fdf17941aa85930b4a4bbc45c87ed0dba0b741c387ef0eba1d643da81b11c1e175c2ec83d907ae387c70d8e031c0e1534946523385ba48ca8b1c59722c63a0e1ce84e106aa1b7416e8729117222cc41a889b22fe20bc31895d907ba05740ad83a91d0625640d952fda1fe0e62977c725247e196c64151a5870e05740ad87ef0365458e8b182dd0dba13842cb8e9d10c222cc394516385ba1b741aa84e10b2e46948b18d5d18f6196cb8c845b117622e44598d4b104e20d48bf85a911ce57aa8d2c59705ba1b741aa91631aba0e8c32d8af50e4a4b0c459960f16da43fca6e516389c24a2270bc67919590d5e1ab83530215384e2f093270dfd362e0b281a29a4f03bc97e4ba984720e4a544c65d234923ae0ac960e91cf05648da4855a1c2461c977466b8b96068a2cec6770d2d15c6341866a89cf03648f482be86ab0d542ce83312dda2b0a1aac3b317520b7436e942b118e1fb43f7859d0662139c1aa8ce289cf0b7436e83b31752090c32d8d270b3a0cc433b84e7071615c48b185e119c5139e16e86dd076615d45d482430b3a0cc427347ef8096012419a40c18bce17943ad875d103a1ecc3c4877f084606c40608e171b16) (ReplayFast.packedGroup 6 0x4adc68b43898da6000c1c486e30dce1ba46af8d570a0e345a1c4c6d3000608e41d88cf103d234cc2cb84e105ba56ac6af83c50e9632f46ad868708ba196c9ec93fd0bc616a49c18d5683d31b4c0018cf10d7e0e246af81e916d6464ca8a88c502b21d94955971918f107a600186d305ba0e246af86e319e20eccb9f8af3047e0b040f488b3219a1cd43418cbc8713000c36986b907120f345b543898da6000c35f86b9076208e41e285c70e9632f43a293831ab6191c6ab865b0b221b9c0f58159095d0d5e371915883d35c6463c83ad2339000e00181e917f22ae41aa8cf283d320ec00181e9167e1afc1ab8ab919e61b5c1da9319073a0e8c1c48ac50aea294c66c457582b215d4671960f18952ae60018ab886af000c1ab8cd90d7e294e9788ce2912b5b1c2e3958c86af000c1ab8c4b03d22cfc41d82390b32116c39288b3166645fc87f959086af000c0f48b3f10760d5c66c8a53073a0e8c5628b3306ce20ec00181e9167e1b0435c83bd06860f8c0f282a9059e33bc33d91670ed6225434c4b33800607a459f83b515df33cc55cc74d19c5294e11c8727117622cc87f83990d6612b464648a38b460ea405a937521ba11240c58313022e45bc138483b8006196cb9b45219172217c45d88750db21b0435c85f92c221c020f4c1e90d72000c2b183bb1faa0d9c67681e50a42196c3348cef158a0b2487a452186ce0eec2908727117621d467196612e7114861ce83a32d7e2b120f4c00303d22fe21e6c5c725a107a600186b906aa33cc34883cd0e8a17046714003812a07a436b85211166433491385211166433400181e910761b5c39a8683166520ee1d78521117220ec00181e90d821ae40608b1306ce54643fe811b16965a6c2d88b328a431afc97881e90dae228c1d685209147228c30c8adc8a4307a4b8c86d70a42165c94d87250cb630f42d280b52be232ec18995fd234514860f486b90182304465285211a0204c4514c3bd2a31228e2cb929b259e2ae2290d72d22f1000e001856303d21b5c35f92f124f24a6c290483982b249c22b1c3670776121a0f4c4f503d114860608bec83d328a41de81e88a3f0b2c266451da2a25c62243c6c10d72588213fd1dd0c3107e697a941f219507a600181e90d1232fc51481f90262346426f8d5d0cb61b4c35f875725e23ddc69a85ab27f907a651481f9026207a20fcc6b92a3107a668c8a290256049408d86db0a8e137c5298a5100061b4c35c83671faa0ea41f1820304022db40f48609082655c429088390eca5c6430c8c7b15ea19c405a9185059e45bc24c84c70ead07a61d486d30d7e1a8c3ab8d5d25e219ec3d68562800713d424381f90006356436b8685076a1cd446287652e32186463a8aef2b660252001d1cb09ea121c001832103d628a4ab696612302464a001c4f50da61d5c0fc84870d7207a413f8003145235747ea8f770a39000e1da80028a3b07949fa427f89ea121c34086d90d7222ac4518875219a09fc22fc3b50e6909fe5148d5d2d6a3f520f4c4f50da61d5c24386810db207e435f83af03d222944518765219a5c6439a8c7b23fe18642e9969515e907a61d784f50da61d5c36c81f9090e1afc35c80030dfe43a42a18d190b7614dc2d0858924a61772001c6810db20bb439a88c50eca5c640018c770c3256cc57840038d021b6439a88c910ce21d432d96612aea1bfc98686990d2e43a40f4854b0a9a09fc158911f21aa1fdc250800283f313d424380c103f234bc69a8c110db21a041da87351192231c433885f0752117c698865b077a44a222fc1f9090e34bc34086d909ea34d41da8735118a1d94b8c8c610c322b7405a83a90ce20304608827d0d720b3c28e83bd1fa907e624384f50a3e07e48e58b5483f31a0436c85e30b2e138432d93f52bd21c948ba8ca3009607a42a688bb117209fc43a8867095a220441a885f0bee1a5c22f882f03f258da5aacd5d076a2d5228fc59709c2356436b8685076a18ac28f873496d3504c1ae4b558db256ac8c7851f8a3e231228ed2a104e207641034487812a121c28e874d16d9147604a874d16aa147424380950d7235647ea81e50eaa35747bb93f496ab121c27a8a288a3b121c1dd83c31451121e28e8487075e2d548c788c50eca1864060971916d24b0c1dd8aa096d30eec7964b5581820eec6114b238b3e43b228fc5972329121e36b8095090e3dc4697929f0b5e32e2243c09520f60254591851f090e1d54ab6451f8dae1b0435c8fd506ce1ff40f293f50eaa345426f85470b6245e428f88c69647025435c80c117da3f540f293f50eaa32ea28ec09516d214745918b550b5e2cca591c6bf1646150c2a38b4b06ee5bb2591c6bf0a3a16a48ff8b232e3222e442f859b0cce46441d786d70d821c0c1a68b330b622d2c3fe96ed81822c4a28ec6d7253e46cc5aa88c7118a20ec3b2971916464f945a58b3309be1472b70c3bb06ce0b244b956b38db249f444f55f78a5a157aaf4c6d90cb64feaab6c0c118494fd632d966127ea1c92aacc3672d6d147e35c883b10be147cb598702a6671a0c2d78732a0f73ddc2cb8f710eaa34c280ac8c9118e487c42f96a69c2f196470b4f778f5a3dc635f92f09e5b03045ee48ad8dae22b4b884a29818230a2450c6790cf62cda3d6c65b0b2e166c3a686d30d2a164c3d68a291a6635045158c67144e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c7bb87330d06465494f83e90d7e54d45f483e903d21b5c7bb87330d0a1a0c94f800320f61afca9a8b2f0ac6329a7bbc1e90dae000c3308f76a3471d54682519586aa07a28b1c6c12dc545660b285930b1616f404a4fd1a5e202521f4c3e90eaa3f421a4c3b5069145461aa83a315313f4600186d31fa2480c95188b3219a2cb27e8c0030cc21b4c1f485e1165a23244628765247a4a8c1ce859319163f4422c972f28b22cf41879015859232ea7e8c39d0d7e0e8ca2c8aa7061e0c4c16791b8965b07a436b91b30e661a0c3428c8f165a0d542b18be48da702540f443e98e5e1b4c3ab8f711fa207a400186770cb25c4446488670d320aa44628765115a0d3436b82ed28024a8c1ce95c7202a0f8c1d783e89fa33f446278cdd231632427e8c1e900061b5c94f8ee5254622cc8668fd10e65405680a9710a0f7198436b91b31eef232446388c5243e217c3b2880b25453cb68d98d2f918e2da642f887303d21b0435c8edd113d1aee0a28b68869308e48a642c38802198c33786bd0d76565c161823f08ae0d2413b81c901424f5496d43e98dae1cdc464921f0cc24b641aa85e10fe65684ad293c32b5e54740a4821b01ba10fcaa583e92d5934561b382c112e5340615a82b3295533be3aa8cdc997b19dc3428b408fe71b5c9f5971087d35cbc1ae83e924d61fca65dc3c107c532363eb8738849305dc24a41e9991a07a436982490eaa3552129c3a322b109263698cbb196a1b4c65e8cbb0d0609241298c1f19de2d942b191b31a9933be65e82490d06220e1da873884a71b8c1d9873a84931b4c1298cbb0d7e16a42d782491a55094e00186610da632ec6748c7114a61b4c65d88831a561b4c65d81e904a619bc0018ce918e2166c1d48cb508b61a0cb759609109d220e0f482530cde0ea43698cbb19d231c42cd8cbd000617848b18cb51a221a0c22c86e109be4bbcb0483851105094e3698cbb19d231c4b8c8cbb0da62bac674800318e210042cd86610bc222ec90f92db04a632d258bc3b3162d094e413845904a615c265ec8c50eca000c36992a3197633a451e8a3b18f25c646958c71114618645754cbb8eaa07a265cc7390e6e18bc8de4ca5847212b2646c74b03d131e62cb8ce898ef488c2cb92688a13138420085950a112d562d791988f5b0d9c1dd83e28a3f1f0c3fb41e98da607a428f8cdf0d7e4bc467441e996aa147c3698cab16aa1eb428f81e90da61b042d88d0718f22d6c64683b718ed32365aa851f0da631e45ad80031a7a2ae463381e90f5a16c46838d2b0cc21b0498c839d07462b84aac960f171a305263cc51f0da62d540018d3d1572319c0f487ad0b62341c3608c7918ee0b74b9f92c315c131e61d98c77aab230525aacb550da63dc465a4b558f5a16a436986bf16aa162463b85a11aa131de35f80031572092436986bf18ed2d5636986bf08c62d5463bd2f118e12d5600186d30d7e2ae49788d508f5b31dc3d680030da62d54b8c923d147a28ec63883a311462baa5aac1e916aa19dc36988b3219a46cc39c87330dc61b8463c8d1b18161b4c2b183b5169d31e60f48b550cee22cc86687330dc631dc36987ad000631e46468ab91969323636986c12ab22f8263cc6bf29b931de3d6851f0da634aa3d6c1e916aa19dc28f86d31ee21eb46339719116643343998c770dc2341a3d6c51f0da63dc40f48b550cee000c2f08c791a0e1b8426f8733118e231444d876525460b7460a83bd0f5931e63698f710a3e000c0f48b550cee31e439c88c50eca4a8c2c9923d21c21b043d6839d2ab20f0460a8b5b074621fc57081592b8531e67b881e916aa19dc00183af18ee23143b287ad254531de28f81e90da61ccc3718c1518eb1b04aac4ab98cb2166c2008ab92e312d565aa86d30a3e3dc469e4b558da6354228fc1e90da6147c5aa85af19692d565aa86d30a3e33a25aac0030cc2165c5998b5496d71b84b7446af8d5e15dca23451f83d2000c3698b6b19f227dc4fa8c930cc219e422e91892316164c62883a9187a2b2c33895f1016a3dec18995fd0936147c1384c3d8bc20e8cb7988bb24792dae0f480030cc2165c8c48b5583d2000c36986c1198a19dc95188b3219a48e464f955917e22d2e1d98242967f19dc39c4b3389c2165c9fe4ab9a2ee54c2529c59b2202484c3954a4f8da60f1c1978486907717842cb84ad0aeb22ec9514389acee1a5a0f4c6d303d20e243a68ce90da61d346958d510e9a1b4c65a859700064a8c45d84e10cc2178436986b908ba19e49fe88810b524b4411c8b64895f1384b26438983d2000c33086d31a8233f42708597254622ec45c8827106a0e24642840124e24bdc2848159014204241d4818287131b4c0f48d411aca33f42cb8003254622ec459917f0bc2332422e86792bfe5bcc6aa8159097e2bf20f4c6d303d23dc46aa41e98d7e1ae41e285c72b1a1d12001c6d3000607a46af874d1a8d07a600186d303d2309c3608367071234cc25788b3219a5adc68b9179197912be3698003149a293c67897190c3231e44518af28713000c36981e9184e0d9c67886c1095e1b841c444afa53e16b41c4c3bd0ffa345a0f4c6d3000633c416e81e91a6613841c48b6b095e15d46af83b3276d15d600186d307122dac0f48d3319e2165c27086b925a21d2c2d48cbd1ab6196c9fe44af80061b4c37186e91abe) (ReplayFast.packedGroup 6 0x178464a95f108ba0c4c11c887b04e222249e34b2d858607ec56682c303f62cb459c8cfa965b000c0f482c303f62da41d18661247a22ec4338b2c96d30aa41568b4507520e8c91e88b910be2da43d68bfe96d31b74380834d19752cb634c86791929293e1d18acc84a32cb416181fb04a233aa4b2c257056d094600182c303f6198467d82510b264a8c405c8bb10ce58ac64a4251858607ec0f48cfb000619842f086bf192a116433c961b111a222c444885d10be1d9443e971d247e434c12881c90b320e745668ce12b622d14b5282c122b646e466a834d2c491b4e06083a31549153634492848a431984992830e87230e4424a44bf8cda132c231859f09290e460c0849883f707a40fd8094849b259488041fb8eaa0b0c0f481fb0ac607ec16181e900061afc4b986d3049a22943b28390849b1b4c00181e912e607ec16186bf049a22e41c8c54d061e32f2126c6d3000607a44b981fb0cc20b0c35f885d049a153418792a32a6a202c36e8c16849b000c330885d0be207a4369897303f60b0c2f086bf117622cc8bf824d20c2202c06086d3000625cc0fd86610586178435f8be32a6a305c5f9867908ba57fc1c88880849b22cc8bf88bb10ce1ab436e8be32a6a2fcc60b867908ba165c34c88810b0209340ac84bf154907ee001866116d20b0c0f48c751a4207ec45d88b9243e219c42f951d180213f46678b51078e293c68e86750a41333e330867b09461a6456c82a9077a0d9c87a4c01858634840f487050dfe0d3436c8d1d149e2d4433d869905520ab41de90f515b107ee00181e912e60b0c35f854d03d207ec04a4b698d7e000c0f482c316d243a445287650a9a30041878095197b54d4647c0c1182d30060f4809500061afc0f482c316d243a44528765180207ee35f9535058607a400192a3077a07ea600cc83061e0254a9a8d3e96d3000c880886b106e10040f4854725592ce63aa8cea965b1d545964b2f8ca61252596c2c303d22c3e04a8cea8ac70304618454d861e4a8c8ac8c68877f0efc9c144a38cf60ab48ba43e9a202526c44b438dae36454c22288a8858707a435f83e91fa20b0a191c35517d10c3e2cb92a285870fa418781e90dae000c2f082ed0d820d543308563165a55645978b0f058648f445d88b91166487c433885f219a02543aa8c130a9a19dc8308697071a0c8c25188808587000c1ce83a3153a4b0c5ec859b12e60b0c6094b2f8d82158caac8b2d03d2000c1aa83e905da1a1411c83b52b4e472c6094b2d800607a41f484e10b2e4a8c45d88b3219a22e442f8867243e1b5c944830f012a16bc2b1835505da1b04aac83230eaa2fba2b1c1e900060fa418786d70e5e0bb4596856309c216bc2cb91fd25464a2445d88b91166487c433885f219a0c8c3aa8c9c8ac707a41aa8b2d1802000c1f48c970d0602545978b47078e1cbc35c85630eaa3f546818d0503ca227c9fa887511564cc2597c35505da08e41da95a723452cb60f4800306aa0fa418782ed0b5a16c404a8b2d165e1a1411c83b52b4e1d546544b2d83d20d5418785ad0b622fa41f485470d720f1c2b18fd5194e0794b59454d83d2000c33083550dae48f494b88b90cfa19dc42f8d3722c6304a0fcc3c703f10c8e33086d70cee25cca8e86990d2e1bfca1595bd0e020ffc10b80dd0a9a0c8c26196cd06b925ceb138965a4265c624b0d0cd2325121e2c992a287d30fa4243830f0b5207a400186bf12ca258459e49659ee20fa24b0c6d712c90fa61f4832103d2000c243830f05da1b044b0868512e6335c11c83b52b4e33ba4b9c3e9061e1b042d695590d820c3c24383e912c21a1419081e900060bb46668239076a569c3aa8cd092c32cecaac85ad16710fa60f4830f12c20fa24b2c68508be19842f088c9118a1d9495185930b12115cb9744878d720c3c243896512e61b041dd86b906ce0d0c0f2832103d2000c330827d061e16a436b8755165a465466e867d16d2227c9fa888d10ea164c4559678965b1b04aac830f0b5e16b4643497399ae0d9c1dd85ad226604c46664965890e07a418783e986aa0fa2243c48712c307a47b8873186aa2fda243c487061e16a436086b906ce0eec2b18343249607f439889e72b6e3392398cd2f231d121e0f48355061e1cc42d486d700060bb435f8973117622e490f886710be121c5fb896512c247fc5ea875517f656bc33091752a3a1bfc3808697087a0524260940c890f0ebc4b988b9061e09f42b18b69090e16c46474973861e16a400186bf2546164c9bb43e997ea16bc5f2430f861e3ddc0f480030cc20fa46678755165a0ef47968972965b0d545868bfb258619dc8a8957e92e70c3c3aa8f7703d2000c33086d706ce25cc1548b2d197a2d049d88732965b1afc1f4830f2a6a3ddc00186610bc24b0c2b18b2d158e323cac388c5046e1a0c43e4ccf999e07a41aa830f1eee000c33086d70bc20bb434283b504721cccad388c9194a1d546484ccf83d20d5418786bf07d254d47bb800317ea0ea43aa8367077a33741f18f2d055246541da95a0861f07a400186d7199e1a0c39988c50eca4a8c2c986612afe0e741f483a323ba1c2c33880b50316062418783132bea2214afe8891059a4b5c9c651dd8d7e585a667cf771915121e360955906ce333c2438b38a37b098406a825ca32b2cec5fa856319b53dde0f4809503d2)) (q (ReplayFast.packedGroup 6 0x31c2172c0030e46192c23482e48b231c8c88385908f2f026c19a8d2b19d25c6445c887719d2026c19a8d2b0b8e137c1e293831a9a584c16e8c1f0dea1e5a449c6df0e752216100955e90ef4944688485189c2226a3bcc2ad151111562f084548d1702bc24e46498e4e22ec459968f194912ce2f0866110a248f219ac4b30c920eac04d83c5066912ce63c8aeb0d16354404d8669074608dc2598d4d16d254a4459872a896712cc3b485070ef11eb68d083988d171d2c04d4649874e12cc3b48cb50d1631c404d8d4718f219849f086491a211a2e345809a8c930f149618b6504721724379955d0e8a32d46a686492d96221443192f28ef334449f08cb48d17351c2cc866709661da42f08cb527c2344495b8b652b62466a244c0e7222d12062448627090114862f4861c896b199c2cc9668866b0cd465a409b813619846a3440992c222ca04dcd4719d235540948d510136102460f86e305ba0e741d08bc507462bac16784b52b5634ac290824d18e114863378a3d14765af4b2e84630b4622dc5b2440987462bac1d08bc5073a19bc16792a1000628f451d836727d25aa467493b51a8e07240ec85ff18e202d48c293b30812021c2679375093234ac1fc85208bff5c6490992da896b0ed41d98b650f5a307a04dc1291aa235542ff83af076a0ecc5b28c1f0ef2353439386df076a2d9434582c90766307c1d788bb116621d486690ff013608cc14f81e5196a49749999179082612d204dc3b516ca0ecc04d47799cd21be41018aeb1a8e3f5491e8bc50c1722ec90f92cc8bff35542ff8d55118208e411b8b6515d6182c45990cd0e6a463c43b41298d2a1d5a04dccb523661b7c60f9333013634ac1cc8159025118061d99406896722a460f860107462bac1ce84b31aa2196c40188bd1a06224c6958cbd18e24b0c4428b650466351c33d887f0bc24a8c2b98778997b22f465e48939a0622f4677860107462bac1d08bc50966354432d889325864dd427d8b6509720aa4b504d038966354432d886b039217c46a34cef98e232f6b8c8ce8915318041d08bc500060e8c57584b31aa2196c45e886b27d233a40e48d472e320c3c2f98c712cf634aa300c8bd0c1504a651e8a3b197a3444b8d91530b8a45ec22288a904065b643008653025132f68bc8cb490ef1b8c6a68e69183d1fb632d87268e7f1b8c9ef460ba47a351a259c8cb100622f43a58d5509662d948c983b52dce307c8c792e90daa1b846a68bc51a2217a400182e1100a33a4695830f1a8d12ce3a58d55119612cc60f86e307661cd42ffc683196912ce2598aeb0e96355446588771cd20eec6a688cd0cfa1b7c0f285ff082632d4999841b096b34ac8a98d10896722f430c43f18c22182c1f894e6866b2f143a58d512a2e22ec415865b074222cc33c833518e2134425d84591d2a21ecad8823316ca470c34880b9096a12cc2d4874527061bcc6a6841b1a210cd63a58d510cf22f1419a95171176219c32d83a10ce21fb465e861719de1cfc34b84a5214532f633c9517116643fc45c87e91176219c32d83a105b64e0c34686990d2e0aa425e84a7197a2d9411f8273039249141f14cbd876208e465e83991b26066c6e593551c151fb6338874b1aa22f1419a95171176219c43a87ed0d1a33be3a58d51178a0cd432d95171176351c2f08cbd16ca08fc160959b180132f61d88ca5183e5b1c69547ed9aa219e432d8d4d0d3217ec0f2828118022d9219acbc5066a2bac9e48519a38e22fc87343358e96354432d8bc507423a2465e82db2a2e562445c88b316ca1fb43488cef183e340c69593f91a221ba419a88610a32171c8424cef8e96354432d8bc52b122d946778d2b1a074adc9618cb51a2257ac6384cef8dea0f3265ecbc503ca32f4575874b1aa230045b2865b2b11333e16d92e907425caa600c23f180132f65e28cbd0e96354265ed3c9238e22fca8b4c758452077233fc67f22c130f627185ad0dc2435a2bfc45d0afd300634891c496d3117465a4b39812600c2596c66123212016391963482530eec14f83e124c204a41a046b58d6a1ab41da880521f9228e2e290ea907b000c020803f06351f0617095588f2f0d9c7ea8165075220f2128d1bb175107a67c18503210d016e3cb875d00b6042a001c00303d2094404a4777842e0adc3f087c10ee600240e745758096479a0fdc3ff0bdd000e0fd800304a2339a0fdc74b03f513ee1d684fa800715d4001825103f61ae43bb92a3116645fc4518b2d19ad228e96885c919164f8466647778eee09442ba8003114648f41d192c31585228e1288593165a335c3bb80031176219c64586610cf2117434c8697187a0aa44514b2d8aea07ec35c83cc8eef09442ba81fb0d721ddc1e692028eef094462480030cc24a8c45d88672c56322a2bac251000615d43bb8c8a914712e4b1e8ac290fb19c4b5547778cf219842f08cd7167a11745968ca5047230f443e8777189222ec561888b10ba4a8c05a86972a3a164cb2f45758006094433085750cf22ce445188bb10ce1a6434b8b3d055a12e49ba8ac291470944001923d074627744ec88a315852ce600182510aea3124596c66105862cf22bac25119150c4e440857485871784ad888892c5509463a681fb858607ec67581fb05862cb41288c5325862d1400189ff075a27ec4518ce11672564c67d80b50cc2) (q (ReplayFast.packedGroup 6 0x125468a92029a7b0d0c532c75518f10a4e36186cd0bd217b41a28293267d1526366883d0c9a18ec2f686bd07520c5c9da8c7522fa02b413b43438a9217a41a1837306ce185c69e8a6507ba0d0a69ec5e90c2e37a41a6865b0c9a18ec5e48bcb17a219d4aba83dd07c222ac75282732b8e2a4a1a1c32129220d0c4188d3d1aca3a1c6df8e0f2872390c10c939b01da03c48be81631bf9383e32685ed0bd64ce40ef81e11ce202141d58ea5233a5324179840b173252545e44d65808250e44ab4d4d85ea4e6a69ec5e90c2e1d4c1a18831288a15245e38da5073a0eac3f688bb243e2bb49668d4890631b3435e911c86875244361864d0d9a18ec2f485ed0d7a00fc4188d3d01f245248be83a9062e31d411480ad04ee0b0410383d9068520c64188d4d0ea635226a6c83119e615242f48d590cea00fca4885eb0d7a357c7438d4d1c520e740a283a307422bd45e493b522fa3594056840f18f6361c760859b08ee2be26b2c08908d602bca838d869ac300e410c91aa9aab446c696468b8c9618ec345483190621b0c3669149077a0d12418c03f2922152432d83210c961b3431d85e90bd61af417683a9276a0c5c8be81c91ac2185c3ab95bd1d0e218c42e8e291062223445c92a30b2634546aa9691015e57e26aaccfd19ee19d4b308699042a35526b0c6bd0d9a0ea418b81c9075215243a98d609a2b17b42f58d149ac3196c32685e91a9e33ac33a824d2b7a31cc42e888d11721a6430c82a9233a2bb25b7c67b0cea2dba6adc3a703b9355606c86ba9aa319d433c8cc29a9b17a437e86170d861b343f68ea511760f4c43a92b09a7b1b0c3668345267e0eec69e4d479b5214047314d3d84464632697c07f00fa186a695c5e90bd653c268fced91dd612ac6ce4d1582d646c2688ccd5192a16ac6704d0381f24962132c5ed04ca32f611281dc94d3126c20747eb9c2a35fc6f880d3027e481a2fdc00d2aed15266ae864d0c7617b42a485fb14d2340c1b783670fd6077c65e4d039d4a340c1d08bce9a0729ac533864d0c761af41d18afb04ee33e69da80ad22f929a667c83d914d133e62a48d5d0d9a17b435e82c50582077457d87eb062e2f3c677c39f245529a66ae85e90d861b342f68a6915f61faca1883428fd70d341b38bcf073e0b6c3f54a698bf6152436182cb231a3f545e78a6587423a922fdc5e90bf515262f485490bf7185c3a98d528a9335742a483671bd22f3c72181cd07562bea2a4c5490bf611142f48d610d9a5adc6908cc708363b2a2a4ca6514d21b0c36686bd0e3e121c7438e291dc60f7c0a28e7104365adc6908549295133a608094968bf729ac53386c30c86193436685fb19d246341dd8345029e021c93080c3054533a636186cd07a60d0a2fdc39d077a083c2a18d5d14ca29a42f48d6106421b0c366834303ca07dc10f8b730d023314330923d1176487c43a85fa851705148a280cd01b208e414545fb9d0e38a473885ef0bf6051406c91f4998b1b6493e85f8997b09cc57d4cb5a0a2320622784d898f32c3c04d4c7181a630be09f81ac983f113c8ef4bcd8cb646225e2c09501352dc604a89d896d349c44c44b6589c64caa57cc66727e648fa575d0c11eae129c85d4a63809e01446c54a6189d2501251ec06d00e215824b0c6832a6523ae03680710ac922f634686f12ce1184e309967c861b010418648b7888a53f4a10487780a201542a04855a4c602f2429c16522f5213e19581f08d730154a8246b5adf6191c9fc457fa1123e142809098890f026c45b809b10ee34f42bf8af9046e0e8c33486b51902331422e8683090e1c9c99988bb0d56220235ac8bd013515fe43b8d3d12c21ad4429885516e222f464086b9198a356c22e857f0bc21984b97884e917b21dc45e8d3c90ab21dc69e92c310a91ad635a8bcd075e0ecc1da8c2f1a2a2dc2429c8771a7a214c42ac8bd1901214e4b083ab11d6214a35ac3ab10ee34f41d08a3d0b32320496188552c1e2dc4662815904721a1422e85af0d6a475a51ec3a110ee34f439488b322fe43344538cc492c321dc69e859719f122f68c58cc490a725844298769238e22f41cb86290e55258643b8d3d0afe331245bc74d1ac922a62cc923e90ef16842de887688ff0ecc23f48958d8a1b3c1de958490ef1d346b2816527ce502c68f8cf9190242a466247978686063c1a34487890e231235cc159073a02d40c485a50135121e67c90e10f2e0e8c2438af9185e4b0c5b886b910fd1e5e3cb8af910ee1ae60ac86b890ef21543b290e121b11e5e3b292670d72165c0b28d3c8d731ae461784870eca1e5a42ac3b525862dc23cbd23d1ab5121e3b2886514c629841ce83a307422be45e683670ce202d400182e1276a0c5c6ad81c903ae19842f9918507f2121c24e46b98dc60b746ad85e11132572426e92ab1a7918b62d684e30c5a21541cd88c50c5e1cea33fc38d1fee45ec23492e68b87463c8c0889e896f110c21643358dca19fa04dc3351a5612dcb61809a896f026c19a8d2b18e2199c3cb8bc505b64ea445c84b70d8a13a46748d112d1635343468e0e896f026c19a8d2b112a170a05cc0b9096d170e63886670f2e2f149d488b321fe0e8404d83351a56307c9198b6502ca0f3435c86c718e2199c3cb8bc5275222e416d809b066a34ac8898d4d258a33a426f8d110b861bcc2c847978f2e) (ReplayFast.packedGroup 6 0x299405e911306861524903828d075e0f8a146c2cd017a0ebc1a885fd0bd617b42f483430622444c2a4820900ee190c326920705460314018827d03c20a2c53281610bd217b4104820f240e0a84a1c8e7102f60a322a4c351017a0ebc321864d0a920a7a1a8c5ed06220b340f0828b017a0d0c2f4820d0fe238b41d883511c251fc62f68311059a078414580bd14ca0c9c71887f116d915261ef8e4a859b02f414585490bd217b41a1820d14ca0ec449989350bf230c415482cf045a0b345b9942d235a2dbc88487d91ac930c605e8311051615241a18a650bd217b410685f9288a193431d915c8a9302f41d78311068615225dac311051602f453285e917962e8c7438ecb0652106c6ee812d176915262a4864d0c760b048ae4b6d86a22c2a2fec6430c9a013c02982a68a93190c32685e9221e4ce414f43118bfa299461887f116da0c442fe85e90bda0d0c10680bd0516152419383291b8a01443f88cf91c950c4636686bd062248523f8c28b076202f22a4cc31039202f414583b10a921fc465e45498bfa17a405e828b0bda0d0c1068a650bf217a41a185fd0bda08345328e4722c61522618ca650d9a1af461845fd817a0ebc53283430c86193436685e90d7a17f414f910f18630ea418b428d851a37f48ef8d868bfb02f41d78a6505820f7c2fe46818d3245cc3f645fd8c86193436686bd26220c5c65e829e8bf33a1c1938e58851b38c47218327054238b2145c34305160f7c2fc8c31059e2a9465e83a3051917e614583df068617a461685f916321a0461486610552299436686bd0d322234445885d0eca56f491e81c9062e45822fcc3430516299436686bd05822a9465e83df062e4584146c3431852299436686bd062e482a145c28b068617a46168981130a30a453285ed0bf230c43a88c330db23a1c7388cef03ca0834887827d051a0e7491e8e29117622e40a280d910ea217cb1c85fd08721bfa2fcc343051617a46168981130a30a453286c30d7a3a1c738821b19de17e436c8c331c521c7c06c90f92a762ffc1ff8ec099df0a2c73880bd075e0d0c321864d053e39641408b188bf30d0c2f48c2d0cea30a40f2910f0bf20a34438839d222d0a2e1458cee8fb317a43a987550c2d0a2e1a18c290cc2190c05e83af0c9a0a8414f8b19073a48f445d921f0fb2219cade85ef24460d0c2f48c2d0d020a844c08985017a299461886170d321a5c37e8217050210ec723828b1c011aee33a9174817b0d0c05e86bb0ea63082677ccef05191aee1a180bd0bd21aec30b92238eaa3082146c3431852299432686cd0c761af4146520ba4562e1a677c343130e29942a494448d7702f45328eb51d0e0f4c1ec8ea51ce238a410d80d907421aea146c273062e2a946778b86817b0a341ef80bca40f17a42f6821f0411479e41e8956817b02f41a183c123cd47fe01f85ed0bd6026407d8030a3eb196c3308d5ca3cf190c326829f05423ad28efc257011a4f8a05ec28d075602f28eec2dd1c6f08dca8f40bda3ba02f414683a916160d441e98e36a3bb0a342f691cb87520782745c199020d0d465b681cd15010a862f485ed04460822146c0bd05423a2c5328e75051a1b3435e91cb1b9a0d4441e831901f206648be8e0d1b2a02240a280cd23af47cc05d435186a20f045854d038d9a17b435e883d062e0c649818d02a397299473a83430bd217b41958e4b0412088c7524351868617a42f683511c960f04106435194ca39d41a8832b1b9a063c0cc8ded1c1a3654066915fa3e6527a146c05100a60a32150c2a1017a0d0c326863b0bd2444c8e582c104e6443c8af51cb87422c2a150c0bd14ca1b3435e8317054233e667c86bd14ca1b3418b8cbd068617a4887915f07462a028afc6430c9a5bda67cc6bd14ca1b3418b81c90c9a18ec3f8827714bf1b3441e86bd19f11fc62f482a905820b3c5b68b730cc22dbc3f842a1868617a488786430c9a17b4037804f126a077416082a08fe34efcade428d9b9a0cac72540bd94be08e416e85e90bda0d0c13e820d14ca1a040f587f1248639647238e4d10e221e41ec90e10ed63914700839b051a036407b957b011e1ec43c3879f017a513c20d8d2b1ca1297e2f485ed068609f41068d590cc256245e58a5f0bd20d0c8af80c11ac61d4c6a74a5f8bd2297c5328e591c9a0f642a44a6587ba19341eb864307c20d0c8ca829f14ca39647528e711d6a0a0458c8933070e0cb46fe948f1bb94716321864d07b60f3c14f51c3a62e3b8a8d1c5eb2875466e3309521254546562f485ed282146462f485eb0855360e6bf8d830a0235a28b1c98714be07ac49a4e6ba882368a6a3cd471cd5299638c8a64a2c30e845c3515f99ee07ac5ff4d659aca45d2532c5e914ca185a369cafd0da62b328adcbe318a6030464251598faa09827edd2cd1fb64f228a8c453228b08b42904cbd8bda32f2899ce3d1ae211dc71c511d9afe11ec75c511b9c0a095470651178eca48f2889c3a32415441e326863b22bd43d66bd8e8f08ee3a5a86cc66114a5434e9188910a10f0a0c70050858446081a7fbcdff1c120bc47064fd188a614827c2c21f231935de72d8e3104ae35da7c1c219043638ba7bbc3bd07c534f636186bd0d421c7a15fc21b01b20afa1a1c3430ea234f27b8c1f704613cb6247840a9c1f17a42f5852f08593596325863b0b26)))) (q (q (ReplayFast.packedGroup 6 0x1e7c8d4843328fa10dc75b842d0a160484190832b0542393a009c0f31d720af473c8141006e0144145879b0f3236a43f88d97008e1dbc8f687bf012638e417a94b1021637c40768013039e03d46bf950f04b644746b28e8e81eb17b42f5803d1671024e0798eb91b5200dc14582bd1cf205043f88d97008e1dbc8f6879b0f32014408486cd0bda17ac35e804101ea0bb418c810b01da03c40188df1012635fc888950e8fe31e6c3cc8051057a39e40a087f11c7201046748df101e2042c17680f48fe31e6c3cc87f11cc603cc75c8da90516014415e8e79028200dc17a94b1021637c4003801319d21dbc01e87bf1afe095c0e747f1857a39e40848bb51c7252c40c68df08f3703cc725879a8fbb087c14a918c8f3703cc75c828b057a39e40a080372352013475b879b088e3b023cdc03701e63ae414582bd1cf205048d4804d23223ada145c433087e10dc6188eba81e738540798df101e20af473c879b05da042436686bd0636050408587950f662ed4145479b81e637c407882bd1cf205043f8810b0f2a1ecc70a879b05170a2c731479b857a03cc6f880f11cf205043f8810b0f361fe42a583650fba3b0244cc08d01aa028a3f8c2bd1cf2177e17a80f51c7103ce70a82bd1cf2050408480f301b2034c0668e631afe365c5da803d02ea013c0ca8ce91b4a3afc6e78d911a4d03ce15e8e79028203cc0d6454b8bd2083c10d8ec11cc61a94228861a81e70af473c85df0fd638e407a82ed01e503d6a228ec081e70af473c81090bbe1fac71c8bb51cc6086c3da87f50f661e540a08037021604441b2835d000e03d407986dd0ee622642a588a50dfd1fae3da87f50f661efc3ca8141006e086417a954702160d941ae8007002603d407986dd0ee6073c0e988610cca218c0fd47e58bda31d41d39444857b17a487c82bc8fbf0f6c73142bd821200dc36586cd0bda17ac3ef87e51c9e012c72582bd1cc6084c70a813f0fe23a9c67c82831b2e013c69587eb007a024474580308fd734ac3f28e4f057a398c109804b0fbe00dc6bf85490fd534ae15e8e630fca393c01b804b1c96084c70a813f0fbe1fc47538cf90506064c6cb4cf9a22e1f7c93647f18426012c140911724d915262f6824b04ae4cdc71c42bd9c2a33e46cb87f11afe022c15e87e51c9e392c02587df23da00dc09f85491c7208448d547f187b617b49818e390fca393c15e87bf0f2a3a3c17b947b049634ac04987f09a57192c31d95f3092a05dc3f8cdf11c2a03c43f84cf9857a392c3ca804f1a5638e470a813f19f200f4048917d01da4574747916185ee042a8aec64b0c7609ac0c084950a4933e63f28e4f057a1efc7258d2b1c7235fc67c83db1d1d444688e8d6582f23af2695c04f04560af48f685ed008237a40ee930305da092c6bf936728de04dc6f88ce91b9d33e612d947a8fcb1f7c75c8221231a1f9406e80d11cc60a546cb47df88661f7a3f2c7e5232a0cec6e7813719f20c8401b91a90f4a52023f2c221231a09f46b287a70f4a1f943c691111cc60a546cb80bf094e3adc6958ec0a22308848c6827d232a17a42f682171c723b04a4981dd0c2e092c34a82ba857b1e8415e8d659aca4652725ceb91b53036c70a47df8bd21f7c75c4cef819652b215ec2bd1d4e33bc1ea8e6299df392c727821319de1c647604cef9c9e012c01b85e91b521dbc21994c31d811f7e21f947d1d761c74a6142bd9c9e33bc72787df07c2398c10991111d72037415e91178bd21a5476087190c2d44462f490f9a2223b02725c0d91c2933be1408cee9c27036c0d74da9827e3852677ce6319de3b026c8c50b0bd217ac28a851b1d76599c75b4d6586760c84a408dce99f3012c0248e4f0676373a677c5e90e3251e2618ce0f1d6d2ed636686bd04ca0c6499c47dd8dfa1e8e2f49478854f365c3d182a71c9d1e8e06985e90bda083420c827d0fba1e1ca5642a79b2e022c02382a70f46051406980350bd217ac10a877308662ed43d8878729aa52dc5b68ea71d7e10ac0ce8eb71b9e1054a274bb5828a44d25b7c22d0d46186a3f8c13f0215152665e824b014510662f485ed041208348879207041e09f42a442a79b2e032c04580a1008e17a42f68013054e29940c781971b9e3afc70a80ef027236cc5b6878b0f1247b43e584191c9e083413e87f096db022c2f485eb2976535475c84b12a563ada20cc035083239e40b894611d1e38e412d80a288331e8c36186cd0d9217a435e8215065607c43b981230866142c20c925b1d6d29960768df101e203dc6d98dcf007e25960289258926b085419581ec8fe3365c06594ad0f1e1f942f485ed0412443c903820f0a9338e44b28e62854f190c3268549054e481c15145499b2e3a9c1a880ed0bd217b41068e4f0a92373c07b832d1be2245c48a948c8a93365c753808b019615243c387b101da028402887f11be24964078803f1b651fc60288e150fe200fc6388db28fe303b4a4643518bd217b413e828706a115262f485ed017652dc13e8351841a393a1a1ce871c860bc47524311819a03646c842cd86e64652146cdc701f236a2145c0d9035902f61a882cd06220a2c05e83af14ca190c3269113051a0794193829f07be39d2146c2cd0622444c05e83af06a217f41a186430c9a17a42f685eb0a9208241509207010a01dc15180c5006210ac5da8311059a) (q (ReplayFast.packedGroup 6 0x44b242dced9094e3b2a419c1371a4d1f7e0b0948c8f5f1124a1f479b826e4c9a3c2c7cf0f1d1a962f486a523a517f619d91948a97004c71485498bd652e223ccedf0a2e3762236c2f708630e8c542438b84aa4c121bac5eb081d0af62f48602839f112479641219bb6048428885151ba10486762851b1bad024e028810101e9004e70a81cf1d7e024c6f882bd1b2e004c6d980cd02e205bc7478d7f0242022c5b6826da696028a0e7c0131b66024c6f8816f06e9024e13680930ba209b404985db039e3af415e8d971d7e15bc21886cb0c9605642c780131b6618ec2f48eb9092a12ac42d8c39194e19f40d3817b08f211b41d78e8f07164352218c1cf1d7a35fc15e815914ca365c04783751d7e15bc5b687af02bd0dd66bf82bd1b2e09b40e78ebd0126173ca1e8eb9223a3adc1a8c4a726850af6049826d057a174475f42bd857a3ae46d483511b9e364402780131b6647fc6f8920d1c290d4615e8eb9009e004c6d9826d039e3af401f80f9033645f475f8089012235fc88e80d7014a1e1441994cb1d6e111470742bd84da176c049426d9d7638540a3835106ea37c415e8dcf01ee09b408f837f8f3e549215ec0131b660dfc0498351007e014407c917d0122365c2e98e15019a0dd46f88ebb028e06bc3d88787263e0d4475f952d09620af21bfc3751c2a004c6d9803f1afe034c2188dcf01f225941a880131b660dd40e781890d9638546bf80d30862373c8a483091cf2152c3258df10b1e3af417680f91d76051c0d787b50fea00fc027917d03363afc0cc80c50f360dfc2b7952d1d4e0d841d88b4688630dd46f883511c2a3aec136920c86eb3aec70a8147002636cc25b817102de365c7478d7f019a0484045943286a33aec70a8147039e3af40098db31d72036c1a88df1096e05bc6cb8d7f223a4d7a1a8ce151d72036c04981cf0bba3aec0a385e90bd606bc3d887870b7e10c475b94b51b2e066c6e782a78a2e4832136c50b0a2e0af20e7c0931c2a073c0a385d71d75073e0098db31c2a05f46bf81731be205fc0e78e8e8127004c6d9803f01260a9c1ba841904da03e41a8817302fa066c92c4351802636cc13680f9054e0dd420c803f1d7a34542fe426d854e0dd420c86c30c961b2c31d8dcf0a7a09b41a88ebd24064484a2444198d861b2c02880550a790dd6760837500de01c42f487170c390dd615380930a5a373c1a8826d1d7a004c6d9850b0bfa03b470a837502725c121bac0131b660a9c049852d1b9e09b475e83511c2a054c2fe811508320dd4325863b0ff2480c3ef8495093a39e4227817b0ad23a3c37e85488bfb00fc8be868b240510661ba82a7012614b46e7835104da3af40098db302a600fc325863b0bda17ac20c8e8f24061254345849d089e00c407380b50ad203b408a808703c21bf42fe87dfa9ee3b021bac63b054e024c2968dcf04da0c8420c8e8f06a23af40098db302a600fc32585ed0bd6480c24a868b093a113c01880e7016a15a40768115010e078437e83750bfb083c71c8e7905e2536220cc0131b6605c40bd8e151be235fc069935484db004c6d9817304d90d460098db3007e17b42f58d1502d609b66f8826d1c290a9e04980131b6600fc32586cb0c9a0a9c02880f90322066c8be809f015e05f475e858f24050a9e6e78351054e37c21a8c093002636cc01f86c30d9a03ec25b8163032e45f46cb8ea700a6492c2fe8e4f06a20cb448b42a79a56024c0098db30c9618ec70a826d1d7a0a9c0bd8e8f08321f7ca7747e1809e4b4a3efd3550272004c6d985e92aa23adc0d7920d0f6a145c3fa8ebb14be1bf42a48e790e3a3b022a4c321027217a4195854b1c9e0d9488782f11c7110660668d97033e0e1c75342a79c2a09b40ac80931afe06240698d6526aa034c19085491cf20cac1538e4f0fc210622a4c5490fbd0a9e1908329054e067c7534d65aaf235fa136c13904d934ae0098db30ad605946f891b101ee05fc0be8e8f1c2a35fc0698121268133e6353937e98630a14a294b39889e51b252fc153089e159a49ac0f922f91f3609d832b126a0d8c3e687f68fe3066c29e479b8bd21bf476085df8d42185a049c64b0c76024c2ef849d1d7a1b2c2c492028bbf3afc0498ebd0bbe37c42b7864b0d9616240098db302f63a3c50d83a1070e0e8c5db8ea715b60f5c52f45df802636cc2ef816f1afd177e0098db3096e365c75f8e1516da1e1ca924093802636cc0498ebb02e605fc0be8df11d1e38546bf8147039d12de02791fe86ff142c28882bd9d6e0a2e2f485eb096d024e04980131b661b0c365844f02a6158443b8e15002636cc0be8d7f02a6113c2b0850b02e637c42b4803f0d9a1af4069920d1b9e03e48a4925902fe307c747837f1cf20c5c0a2822528a2096473140939c2a3ae40098db301b6024c6f8828b028a39e4a308e3902fe05f40d88e8f1afe1ecc12d91ed28dd0a2e0498df104db004c6d9817f02fa3a3c6bf81cfa8a20486125825b04b238e465e8e6281e7153c04a85508127004c0b98db28027004c15e8e790212086c10c8e63176a38e2009c0f3057a39e40a080131b9e03bc0908d7f039e042c7258092839f0af473c85ed05da0bd41798e391d1e09b40f041218026373c07780f31d720af473c814101ae024c08582ed0bbd024e07780491d720af473c8141006e17a42f587930f32) (ReplayFast.packedGroup 6 0x13f471086a50c76389432682731bfe446c2ed870a8fc33834326863b0d4a09cc6ff911b0f2b0e8454346a5a88a38a22fcc37f007a01742fc86a51c0a033c6c6804f0fbd1a9602e86a50f2a36322fcc37f00ba1b2c366810708da363406880cf0bf238723e1d3631c311e5606885491c391a961bf803d0d961b340278ca708db00f42f685eb0fc1099636186cb04ca14f21bfc37f08da035402e85f99c0a15261888e2888db0dfc06b805d1c390dfe02e8d6e84cb110ca244249888a10aa02ec0d304ca0174a3483111b0d046e22781530ac1017613280db0192004c1fc85ed007a4c0c08d846d22ba38f402780910fba3a5c72985f9049237cc02e85ef1b6e0bdc89e42498bda4c0c71e801307f2192c31d942f1b6e51ec1258249016d017606d811b1ba60dfc06d811b04ca11b4027803d012245f407687dd1ca6017408e832d0a9117e606d811b002617b413293031c7a11b43ee8e53009e00f4048917d01da0fe48ae805d0f7a1f0c3cc86a51ba64e442fc832b1d5a0f5473d46a59d2e00f42f791611b6d17e602e832d2721046e13280cd0622367408d804f007a02440b0917c86eb17a42f5952a8237099404880c9018e0a6413e811b009e00f48be80ed0fba0c442f6930300ba017c6ee8e591c863ad42f78dbf06ea042c3c987c72a160f842fc43759b7e17b49818e4305ee50e41ed8ea486231144352411b8122032406382650122013c01e917d0d961b3408d810705320dfc07682650fba013c02e80c9289e0474285828b06220cb41958ea91cee4d8c1158151183e3ac2188c0ed1c9a394419493631c8e3954115801a851b59bc08e426581b20dd418880db1cce099408d804f007a02448be80ed0d961b341468e6f032a067c6f381071cc205ec1c38e5e851b06c43d8879f289e142c28d828b1cc90996027803d012245f41468dc70126379c3ca8265012d1e566e380930d9a1af436186cb03361644027803d012245f4146810900260fe42818d471cda12442ea85a68bbf17a42ef45fba99e47b43ca85fb014929a6069809725f2537a4f4c4372c01180e078913a8a9710dc8d445499d5a0a64a2f42658f2a1ecc0d84111a9a60442009c0132a76004c2a48264857b17b4a2e93032451099615e860300c6017c10782650a9617b46df8a691bd20774176824b13d2361c9b394ce94d3018c02f854b24524654190833b23de377215ec60304ca004c15e91a30a965184ab8922902e6465419d8b6c8c07180c7714a65881617f4a264603802617a4301854b00260af48d18ed901b6051c8e18ecb009a27a46c38035235527a600982bd0bd6518a132c013057a17ac13289e928c6361a3bac0f10ee9099610785e90bda3a1c10d8215043239c472c8e4300a608243ee81df04ca2ed414981731a0527a62a58b9b00260af48d191c30a96034c01a80132ae2540476549e3809a36d23d7c5e90f5e14824efc2170436390ca308e86926b08bc8d647af9a7a186a2f7c0511269170621f84c323c6153a15ec0130bd652e415e44418422391215ec0130f5e0af21bac0d901a635d21a1c1470272375a15ec54b057a11b40098a6506ea470c6ce8ee31c86011c0a38039035e1ec43da87870ee62dbc13e943f017e110442d42bd8686004c021804f057a45f4048809908f30f740c4440b809a012c72842bd857a102c04d83430c8619340b083dd059a0f841eb8189053e517a232c4791d8d102e2ee840b081f170405e440b8816177415e87530b52004c021804f1a2a17a46ab8d3919ea19845998cc0881717742d482bd0026013c0218d1523662324462921f08161d4c69991d919e1102e33085ee857b0d0c00982bd009e010c68a834d14ca0dd432585eb081e4a7420585dd08ca277c2e080bd0cfa1b642d48d1513c641ec56e8669074650024f1c6d90b524a7c4f149df8bba16a41a689e90eaa277a4f4c5a9115a278e3a680bc93bf17a469b874d25d602f2232c54b0bd211944f489e5158e33b48e18ee31db2390c0a380db272e072c3b94465869a470c2a5846513c6277c7718ed9028e036c9cb88430ee6153c91485fd168d1196330929888171bf42f48bc52aca339494c8ce28687004c532837508ca0d0a1bac64b0bda17ac0ee929d081d0d0e6ce83750a9611b45cd91c30026192c31d85eb19d2102c74383431bc60bc46f6817b14d10d0e2a58b9b06ea102c0b883429737051c542c1451d01102e1ba854b08da470c00980430c96193431d85eb19d237f40b8816f04f22a1424d840b00e2110468a885b171210c45cd85991d3d33a6023854b002617a48af81af04fa1ec43db87870c062dbc8d480391c7a52d471d4b6f841e4634914446d81b6366a1bac5ed0c96004c1ba929d0d7a50fc04281dd0d9a0c6c31d95710936152c5b781751b4a33a46ce8ea51c86216c2364ce99b1236d46d78db7094e10c25b7c5ed03ba349a232c54b0026010c32585ed009e0af4a1f808516de0dd494e81dd08ca33a46934d2b813602545d34d27a3863b8c7738e871bfa3b2c76c8dbf1c8650e402680db006e13fc10c810e88cb013c00980430c760dd4232917d0d9a1b2c653c7df020d2dbe00982bd0a96192c31d85eb096e103c24d929d02f62a148a48b6d9bfa3b646ee961f168f3b8ca4e8eca950b1b342f686bd062e0774532c085287d297e2f48b6e92cb0bb48a44917845e))) (q (ReplayFast.packedGroup 6 0x7ee4ec80338ea6007e02c89b30066007c1aa8962803f00cc429805900ea01cc03b8079003e1f8445d88b3243e43348d989af13cd00ce02c89b300ee01d403980790066007c36b87e11166433439b83af1172217c45d921f10a641ec2f0823f049658fc38086ff069a13dc27e889b05ae571441e894e8067214c11f866900b226cc36b827d006626ec46883a3046e186445d88b9243e1f4c42f81fb137e15c44ad89cf12f219dcb5386ff0e0245d40a48d008ae317842b8895c939f010c4ae928712d612fc5b849bf83f6217c11b86d705b60734927835b20c246f4b1c49bb80b20d544d94291807a010c23185a30521214e42989b313c203044ba48539366016403b807500e601e400f87e1116643344b089ba8fc3186411fc9b300b201d4039807700f208fc47492310fc227bc1ce86770cb60d54abf801f12c508fe4d98059047e0e743f0835511be016c471423f80b226cc36b8355047e238c91887e112f20e9c3f68937117622e416d8975243e418211fc05913661b5c03a807300ee01e400f8853047e13ae33b865b280108fe01e8041137e08fc91882c109d6267a4dfc9b3120a1d545b8485380ee01d40398079003e01644d986672afe19dc3418852936700f402089f51366242c11f92310fc20b04243839d04ea196c33889a114a629324d9c05900ea01cc03b8079074626cc00f835712f926ce33489b312fa0e8c02c86e328021a0c4e349b38cd201641dd89b30e4e22ec459921f219a46cc52c82030df23f544aa92cd149926ce1ce83a500b625524d7c3bb04061be47348fd511d24b3449e49ab8a0242d24c7c45b0b324a0a4c4c3a92df1253e480894f12b307349ad4853938648c447247db8d065002396c259203d0fa632d872a80b301643a483e88e0b196c59944f5a00e590c7b243e993f60fa44ab84f514a21c145168a3f0b4259fc0e683a502b20b6c11b92fd0e591c1627a862f8cd20e942cb860b0e5513d6216891089d719c413a442d87561f821f4c86900b10e7e45990ff073205641cf42c9807e00f40c54059859201641cfc03f007a060a164c05907d20b244fd839f0eaa28fa1cfc39d07ba0e7c21688b322fe01dc03a807300f2007c3ab967f0b4a16844d390c9145910b687387ed21a6299a1cfc95705c2479a02cc3e914de0b240ac842d07760e7c3aa8a670cb61fb445d88b310ea219c87f84eb07ba0f7c27a839905ae016227ac03d008208cc31782372b3e244452e82752cc218e491b44eb873e016c3f08957255e2442216c3e9147d0e7e1ce805b0fc2255c1cf891087d30fa43a68a3a87d313d43a689d88793198433488fa8593260c4fd80c114dd09b63348e3680af022c065826d2959007e1f48057010e0f244e985a900ae021c00f83c709d604c42169153085623b4164885289d70f241f4805709d6021a30dc9b70b622812275c9ab0b62273a1e4c3e900ae021c2d483c913f50fa61e38057010e007c2d483c907d204c4275842d0e0a15a4476842b22a628fc30d8a188e0b16a400f83c7026226bc1a6842d0a860f242ab89890fb614fc21582d705c239a40d2816502b225644c78a2711de186493a8704931f16bc5b44959934e28b4488911312b126262d4842d0aae007c1e38131135e150c1e482030856454c0f2834d0b5206940ac87551366263c4c449b3934e294453395e3145926be37d834506821b3c101842b0a81187649d85af127d0b269b58653273a0b2431044eb8b52015c04383e909d610b42a186fb02620f1c00f83c90c3a4f942ab862126d610ac2a087db0d9e07943fe834d1312263c53389cb14de297433c8cc4931f16bc4df927b138d26265168a1f2d66289a30ec5a9085a04c41e3801f0ad223b4215861c91db4dac101871d0681187637d8131078e16a42a086cf06e61ff230dc5af136d13ae21686fb02620f1c00f84eb0ad2453c21585410d9e1c6c3fe44eb8b4a48ea216c6fb026214ec27584298d9e591a1f4c057010e010c2d483c907d21874214861b085a23b451684bf147d23b602185b1136612fc4db442980ae021c1f4861d0b520f24214861b934e16c44c4442980ae021c1f4861d003e16a41e49595085210b430d803f008623b44e58a5d145a106c51f8f8f215e167c28190bc91db16a42d896c1136518762d483c9131e16a421696c1140110b621685ad158d10b650985af135d0fa602b8087150e0fa44d78a09141a11642008663085a48c4476823722ae218c880442d935e11ac02184d50c36283c25d90b087d316a41e48057010e2a1c5cd801f085a11ac01e80430b62137c4dd840107d2135430d90b11e5242bc23d851124a90fa62d889bb080226fc4db804307d214443a785650c3a42ca5cdc03f007a284c5638a2d147e2db62d0816503092b1e2d589ca950f007caca48ad8df6000c17088048fc30b04afd42f785c20d9c41e405b80060b84b7c405985b6479a02bc04f00a216a41e381a88013015c0058009000e001402c82f700b64d82352d34f296117e633b86610dae22d4464957f115a487c9f645498cc64f4a1bfc37f00ba004c1fc864b0d9618ec2f685f902de05f40bd8e250b1e1a9498185491c3a125406884751b1a11b408a87e107c23fda3f0cb8f0b2e2e2a2a4c05d0a921a961bf85f902de01740bd86cb0c9605f42c78e250026381406780dd1b1a387423681150fc2) (q (ReplayFast.packedGroup 6 0x1ce09e811e8087200c8e38769117e1604313872a808309c413b81bf03bd00fe00e8051242100f606884a7017d00ce2cb92692bb1007e11b876d246500760218003003a0b5c4c4401d80860bdc019801f007e00744c18915007a238c251874b12f100f6148803c803b00741d18040803b0074060803d052223a200ec03f007a010c17b866d003a198400f893112fa08e41d8951f07460a44485403f8b2608fc02182f7006600fc020874d1305010600e923d116643fc02088b910be00f41a695828083010c17b866d003e24c4919897c807f19b4216403d808600fc020922c803b010c019801f00ea01cc01f803d003a010403b8079097e0f248f082f7074e11c41028975062a224415483b1069a0df4ad18a4b2c1a19ec1448a46879323ec1e483a3097e010c17b8975234248ca25fc01f006612fc499466d90d2010a31bc3a127b5010e021874d0e9210b225fc74d124d0a4601e804107560f8413841fb8ca61262021c0330522299c32d801f126619ec01e804303f622ec43389fb097e164c2cd8597134e28b486e849722d2244225fc0330522299c019801f126619ec8ba82a9055a11c448841fb80660a44533865b007e00f4996859303f61c9a1d2c3b12b110a263738288873f138c2c0429180660a443a58a5085231d2c25f83a5073e00cc11c83ab122227ec0198661107a269c1488a2d1076272a25fc033003e1d2c49943a580660e921cfc033073e0e963a58956873f1d2c01e8041112200cc48883a505b600cc00f8933046a27ec25f839f24cd12fe0198597147e12fc516442d96e228ea161c6590585016e23d905480b30b6c99d403380b200cc32d842d05ee237c019805b0cee0eac338865b007a010402182712bfa0aa424e84990b2612e4a97932c88e70e84923442d803e016421682f7122510b600f80332a2e22ec433805b085a236c338865b0cee00f4020804308e20aa434d84b909320eacafe4471875657ea216c059003e5c0430c88bb243e0bdc48992cd1255016602c970100b2007c129891480b3016c00f804300b2247448a88db05ba1b8c1d995ab21ba248a02cc0330cb601644b183b5248e56241ce893700065be4434897505ae34344be4059806619dc01e8041076e10b4ab782a9073a09c41aa8059121510b602d80330cb619dc01e804323260edc464824310ce164c82d869a80b7007c02d89190066007c48e892b1572246a02dc05b0066196c1da9589085a256c49c835510d22682216c42d08e2258c434835513e911c601986772e32166c45992a7219a50ac434897c885b00cc49b8df51279016e019865b007e00f402d82f7076a491cac4839d127a251425f8183107224fa02dc0330cb60ed498c9589073a016c49c4033806610b2237c3a50cce17840e6847321b611bc96388bb0fa611c4440446f88de11f48ac863688e70e94333886310da217443d87d51172098423992c6806719b401948df91be491a238c47104c100ce019801f123a5c0447448d18dae1c0a336c03d008218761d588908c271a24309442d806627ba16cc3a3118100ce01982d90ea210b222fc5af18ed10b622f82f7003e187421686d71262255433689a12e3222cc87f861a8cdb271c52692870522289a30ec8c521c21d94b8c861d05ee007c48c861b12711876462876505ee19b49208729178a164c91d442d88be187421683b511a110b600f80431232246c94d842d1245234600f88d08c3b007c30e88d1adce1cd4341891a8c3b0ebc1da9719116645fc00f861d12464a7c5b596030b52247c0ac90ea8c3b23442d08bc488bf007c48a897d0d0a1b5c22f897d0dae23143b2971912b6257494d829112d50b6616c88b321fe007c497803312f20bdc4a9861b876a4ba216cc03312f2186c90e89532e32439c525899f120a0c3c16c8a228c375c644cf84870dae186c48282d914464a6c4e1461b803e5c0449744bf807e00f42d0818a8067007c019892f007e00f48c988c50eca292c951923d0b2607ee1ce818a80b300fc020839d2492237a019c01f00661d441aa893080671d4402c81fb232623143b29719008600cc49c842d897e2f12019c25300650b6602190dc83f7464c46287652e321b8c1908075008601dc17690e70ea20e0c0fd89a121ba242a0fdc8c710be00fc02183530e06150c04a85a11ef1016602c81fb0ea20b641aa8a2685b31b8c00f929b12361b8c94f83b72b560b6430e41fb80b21b8c00f892f1446254c1db82d92b55016643480330cd20d542b88597144d00ce1aa803d0082121c48583a71121007e00f88690c3607ec02c8033085a23cc477929b11c923ce216803300b21b8c36f88e3120207ec479859700b239a41e4922091e7016436f86e30c3625ac50f8e6911dd00ce30d801f0cd224ec47981fb0b2e4b1c459917f03f6165c02c96eb006626da49dc61b03f6016449f8597231224ea28ec51d219123ce3a98a1891a30594b3f485389624d0a41ec4010b3613da30dc61b007e00f45b6461b885a007c4348059007e00f41e08165030659fc1ce859310a6069430d813107921cac45990ff11e62514917896e8c37016430d883c90a7059401f803d03060e742d485c5107b10b402c88f3140a26dc33487db8dc21f6a3f0c1310681094e37182528f3719dc34c457187660e8c8ee44f7a58e484c86d42c980921e6a11fc39d0591) (ReplayFast.packedGroup 6 0x29460288053068129360298223010d23be0a288ee947707040f0493f927e28ea525c5ad15a11cb65db85ad175d096e396825504b63c72396c72d1e21291e5b184bb1661291625d8ab6947f01fc04282d49477409c12b8f1e86b72fac1d98cb680f32eb403c8acc86b30d641ad42c5858a30841d88b66858b0ed41d98b1083c7503c0f182c5053d28d62ea8d4a945b47f48fd48fd805a00bc17548f9834655840634893810a02042b0473b8d061cec97788930dc6301a1adcaa507622a021acc3b5076629d202cc059145a2bd41ac86e3077a2a821accac500b20ebc5168af506b22a8416e95ab15ba0f0453d9193118a1d94b8c8aad2c322b921acc3bd00b10ade1d0835680b328d45798ac5147e2b9451d8059151e0b841b383a90eaa0c5c18c97252256042445c8fd5106a1becb058ad280b328b457a86d711f223f41d080590e5222ec45c886710be0d6c3aa8af125ba19dc38091750b3a1bfc1ac80dd056e10fc9374a3f947e2b742cb8ac4947f2b9451f9619155928fe2cd8ac4947728b457a8aa1146a0d545794a358ea62b92516c74d15c9289e10d91aa872f08e41da839685cb119c172450f8db621cc42f90930bee143c37f4a2386a61b743814a1f8cf621ea50ec3a31515286616d92ec9427095ca384a0f889a28361f7840c81ff163c07f8118941303c46a6420593ea0c5c1718204940b04f421c851701e5237e1d088de9403538423b938093f703dc0af49f585c20c5a146c037027e03643b1400f84264de43c580bb001a003c14649ef82a6538a4f3c0f70a2a047a05fc4ab017d279606591f319dd27861da92fa93b3089418b49d3888654da05cc4130171224e33e8892939f5394a5996a30a6d0efe1df85a90ad616bcae883bd19ee165c098845d0f822f2c0d282db0742056401995ff0c5247324e5c3a102b200ca1dfc3bf13961d3404a8ce493971d344e3c74901350efe2d483be9387116c454859927fd26f6084834d0631267e10e9662933b0f1c09890cb04061a3c97a842705d203147c5494d8c0a443a4a1c2ad2bc124b605a95fd253924ae195935492331c1c1db4493806a00e401d80371ed63bdc2498f6891ff0e844a1459f8b2e167c948932c91b3112426a482f9d061772414d1770e551a4e458918122f117ce07282d4876f03f4aee4335876e0cd22cfc4e1105d120e24188ff0746120c47f8669006a00e498988bb0fa608dc1304483946a00e401b8483129a0e8416d82fd0fd222e4a8b875514a9120e2cf89bd0076004c01a8039148a19848cd85f30b2621ac41492c3133a11642cc8483143a12ec39189192b2e29522cfca350b3e1d3452d459f8b3e267433389bd125a1a1c46c918b143a16f411c83b508e623044a6839d0b42059c0b2897d077a163412081d7221618fc88682728b3f236401d80131386295432d8a350e9a296c349859f125628722cfc6710e46118c2cf9309133d270e3aa8a34925726f48c4859713c917ce01c803b0be51f7e142892a803b00743ef45ef803a17ba4dfc01d183d26ee00e8d1485cb007417246b9803a1ae233fc01d0cfd26de00e96b0936700749f842e9803a0ba24d7c01d2b6d269e00e964a93430074aed499f803a58724c4c01d24ad1f4600e87d0899b00742664983803a56d24bec01d2b7125e600e95ac92eb0074ad442d3803a0b4a0b5c01d02d525be00e910892d70074a474963803a4c3a276c01d09d9257600e926092b7007492c4957803a45ba168c01d05a1255600e918492a700748be494f803a4452018c01d0061021e00e808680b7253c02d905d08ee415a02dc47d00b5253e78d8f1908ea3c5a4a2c4771e010cd60f58334927f096412a8f0e927b0ed458b493b8e425c2219ac33523024bba49ccc8d0fd9081e348868d040d24de00e844f239120ee330883a8e2b1bb438a47ef8cba1fba2a5c04d0a951fae10b87ea8ae319a42b8463785b618da499c0d32af91f3610a87cc8c5b1b843164575807215d2398c0950e611ebe22887ae87e3191c1f842c7858e59021c6c5c5071924c633193d0821704dc085492f81e2520a004c25b001124ae066949e87870f0c60048a18cee2282493c0032d51248e00193e8923f000c9da431780060c5a18ec00306390c660018318923b000ca21491b87760b140fb829c92330eacb5249158dbe404a122c02f2bad071e12281c692270eb48dc4911812a335a485c63f2e1d06ae0b281aa920b1b5cad2490180764a0247dc3eb29d523ce32e953091df086ca54410b81de042a474c8e311cb181c92d48e380060c7a2a5c0db0a950bde23b82f691bf1d9487082db275218a41c94409881248fa46dc2c1197522460a381450e05221602a805109d25502436c053009e01441dd834107c20a72434d0c927ae440218dc003063521768f880f29073096444c4803803a536a3f5c257295e003c0e847d588964d923b6c0cd0c051c360a080d30fd644d2344c14105ea0d72336c3e7086a101a313c22705fe510c31094c30d1222122c0c2270616500c9c444bf806a032c3b144a382a6112c2b2870d081a0fbca6044718dde1c7a216c34125c60d121e4c6d70dbe34e218ac44f19f102a612d80a885ef034ca6f4291887642ba144c2850506410211fcf491e860a047a741bf85824b8414e91472a8501e667980778cca4b3442e88b9275101d609e813b20f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a54939914b1b363c56017840c8f1b3c54a878f44814f1e843d291ed0f1a029c1568cee962341f479790ab1eae05140458b1090a73c6c8318f4910a64162727d07f1f9642b410d8e4e93f7023c4fd4d619fd6412478d90531f5635840698e4e9837165c5a94b0d961a306c5a24f1f843638526b0caad281e3582785cf3d26863c2a78ecaed055a2d9a525ca4b15d924f649e8f1d076230ca78ec93d16e9347636a86d70db21b6c94a8d1c9e33575478c85af0b5a327a78cccab0b62341a78bd16b22e21e6a680cd011edd3bd60a281391f653bce06680d31de5393e1948e149bb704fc7be4c018e1e1d5a237cf0f1c9e300477a8ddb0bc22204867846e9e233d3c9a18f268fcf3d9c3f38ff496db3d9c8088037225e2db46748fa11fea400c194900d086e1f9a34dd3a70d353c3e32c865f00b12da61a0802105d608c45b44f0d986a165c61c4ef99df242da77fceff202d2a1e2528a869e0b122c0c54f0188b600ca77fd00b09623cf277cc4b11ea93bde22784969deb08e46004ec3860a08a49b44d57802646ac6ab84351d853bc65a9859916413bbe1d5818a9d83140c82a4df59b5237d48d54ebf91de46ac10b90229d7b3c149a18f369d77421c6c64eb9816606226cdc6392e6533a66748d9a9cef0df418b46419eaa4174067864094bb266c2cc8a1a8f9b3fac7cf8f3d1fca3fcc14187cc8513517c0c2423f9802376c144823f1cee297275bc2571fbd19067e3907720863d54007c13b001d07ee32081fa9d5b54ec7404ea98b0a169a753ce8102fa2b72003c1ad0f6a1fd43db83651efe41d4a0b80072a113a3e09b92bd1b2f44bc6cb4e8b80923f12740c63b0c96125273cc63b0c96127273bc2872061041e36686cb020d39963a4874d0abd398607c933c980f1b6c36e86d9180d003e195800e96db01245b642c99ece4064164850320111d060428e608d231a443a096d480ff01fc03d85649cc700ec01a8f289cc302042b24e55889628326c4c14f162d081e0de82069acb36246b2904a9b6b004c6da8dab028a2402729c22d14a50a26144823e9ca305148a142798c76193413c4e4f995e12ec6354cf38c76193413b413799e604da02bcf0d00ae3cfa217c445085d35662f085e31ab1392e1a0940f1c95393632c93bb0dfd354633b8d509c9729447b88086896708dc1d184b286670ccc294938299f333e47d44e479f5e419c19690349be3306403b8a9e88df37c460c846f17b538ee09f81451efd38e67a59064841b0cf40e2820c9c6f0eac4ab83e284d7061413581869c3304c46db4775827e1dd270ac1452829383e026804b008e3d026ffc3ab1475373e1d583e29aff077c9b48d7e9a1b34346e74df5a17210d48584b6d809a2db2504cf611ffa3fc47ef8f9b1f9a086c5044137826e3d6409d8f5c9b8f0c84a118dc69be3291454a4de3809a01247e14ddb8d2a5c2a6ebc20f04162ab26c4cd651b11374e09c81451f69374634a85e90c2e38a2686c0d91a19373e68680dd01aa3c22148c4370521371e6e3906d1f7a0cac81f4dc79b8e3ec41938fa69b8f0ca41969036965f19045974107820e254a6dbc5eb246936ce06d80490272542490d42c9a24a44bc1644da981b606bc3da87b70ee6152c1484d578076036c6ab4d019a023ea2674c0d919d1366e5e58ce899e704fc67942ef82720bbc0d64d979ece3fd47d08fe11f9e400c504c32914112f2e06e8bca9b230eac2924d65842e086c6b290249b1335946b04a3b947607846bfc5ed0da1359618f8aac9ac308648104d57887646aa60fc03b23550bce1798c1e9a9b1efc0e94d3980a6087c0434d378a164a3a699c03728c9349e04594ba826f050409f81371f31345621d840694a7013c5294d0d9a1a034c06d8f189a1b3c1406b8fe89a07340c68680d701a23bba686cf0901963cea681c0d301b6033477a4d01a8fe33e68238329209d33ce0a281391eb533c602780df010d33b6968945e99d34c8498e8f468033112400c4cc5835e034c0668ef099833dd477c8f3310a63db2340c65b0d0100660738018994f18f4327849a991b4c9491e4c1f82824e641b24c018d2a291e5238b209797033c79d4b9b891e55ca509ceff1f46284c7ca4b719fb23cac509902c96db011c79a40198032544a5b4c025010d044609f8110962f04040994b11850a475a40ac7b318e10b267b382c91f41002e09f80970eea1e64005881508052bd63968bc695e71c5caad4af1809200dc3b1879f0ac2142c44e4567829e159a572c32319552b7631d864b09312b4e00183050da12b1e13395f2958b01340258fe2955b2ab4562821320712b168258aad842a086c8194a01a6e219b229ec1451ac109ee10c827a802b1bdc29e400f8506003a006c8410a02003400a8a00943f08e450f46878cd208d422e8687155a220445d92ce955b1ac49fe44db8892136a048c04f0a4a02444aa83f700610b6611b82d88e7f43fc86682dd07661cfa259c45d0cf212ca550c237074643ea547d2c923252a2e02789be950f10dca664a7b806e519a53ac451268d29be9598a0f0da1204e21d881309850fb60de829700a61134895826312aa0fb223dc0db08f624cc3d887b30f3e47b49ab944e840b4f14111820494cf02049524a5da05641bc17a8f8c9497292c56d4a5b8dc61b7c3708c0694b3172c0d24a5585ba2dda529c0e1010d) (ReplayFast.packedGroup 6 0x1d1431c86472d9e0e4209bc69500421d5c2e480210d2a1d5c37983d30e8a414434840eb8f621ecc3cf91ed26ae047a010c7490041029e07b944e8043001c1d583d3075205e40c0817f03261c3c38d86ed073a47e405385a309d220148bd85c50cfe5b7422b86530c8e119c0d29645006214bc01081c50c120a7c6a8846f01d5029e00383d302f2082c1d48193030234340bf870f0e36156c2c9850b0b4e029c31e864f1b8238ac24c8c2f0f62206c3cf889d1bbe066c297840d07ca3b6c776950d1d99029e23583ab1a1a1bb42ad86fd014e0694b228527026214bc21286d10042398c0fd849f1aca0bac0e2829f01d60a4409b8ff51ece2b143f3814123521fdc801827b064e406a09bce3b035a46ac3d9804d009600148f680a51e2503ae68680eb06b2214c71d81ad0f6647b45b8905e814f082c68686ed0ab61bf4285819b0a4614a489881371bfe124c05383211b6e10346b2820d0522365c74781ad009a012400287b31dfa3efc8f694e0841b34346e38cf901da0832053cd0d014e365a0c9c00702f2064a46dc4e921d9214e7848eb71fd120ce17483448fa31a5465a47a79376480a3c6c6771271128ea9d84a28cff171433f47778cc2323213dc14104f502fe06880be8e7b051c4f347318cbe250a386c3ab11b512fe02384be8d130864344464584224d322a5c0d917950276108809c862b176c18a4207843a081a257c663095d14ae01c8776821f00dc0874363878e1f42199c3ad12e90c0e33a8af885931bdc4db429b8006269a11fc6f71365029e66280a683eb1e7c44e41e398e6166c675400787ba001a048cc1b1679015e34a937a800f08fc0bd823f0d2a001c181805706c61d5c39e8cec80af08fc1818d91066608fc18180df009e15742ad80870e2e1c3c003805707a6069409885270a5e04b41e986ed28be0ea41d581e3012210946e08e2b027e0a6a048cb2f012207d414f429b841e10946e080370f1a3b6a0f1c645053628ec1184007847e015c34a850b073a1724291852b0a5214b43ab8c01026e156c2ae871707a64dec10580df28be33c410783a907561494725870d2bce2cbc0f1931b1b2e1a543ab8717000e14c486181ad1f260a443db8af10a963f12003c6950eae1bf416480db000e36a46f8835714810b266f182c901b237d2386c20f026e1c3432286511b8238ac14f8037043a1cc43c6c0db035e1edc2a58ecc8e63375473e8e3f05ea20ca386c3a91b6e5792298c0d901b64172212cdb7081908fe2128057226e480c11f815315e63b9c34a83d30a621c1e1d491488a63054c57981a50b921d5c60083a91dd2246224bc04d1d150c0e02b8302884b0ccc11f8497194e112c0a98569287e1c3c1d4891886c71d5c37985c907a61d12199c05703271a540c9830387a6082a164cf6f1d823402151c9dd0b2e286a11fc0570309083609b8a09035a1ec43d9879f23da513c50940eb81d63ff2105c1a10a5a069a0e0c09b0e6231e20c9c0e31901015e02b8099032a064c37992d1018e1d2482841938d2a1d5c02b81930e0e157438b855b0dfa06340b88195009e05d40b28e37075207041068d0d1caa082a106cd0d07521504ab8820b892e1e3416441c18d2a015c027936f137d015e0b8816500ad03ae7c48eab1e4a41b4386902880af0f4c02b852b0a6206a202bd20f00ae33a434a80eb0d82300438787fd0b924b449c187450c72191c21285692ab60214219844b1bae082c24a81751c1e480c73181c1203103ae075920f00ae1a540b0817507521d5c39085c925a25a749c184f303521d1400e81270a4e38649b9893b0ad2556cb028021041a10cc6eb8e630546480c11f42a39c1e33a480881c19c7646aa075c55d0e2e156c02b816102ea03ac1b18051032204c4293801d010e1e9c151872125a20ccc49d81c1041a0c0c11842a382620ea40e086450ca2480c15182c51d65070670c81c08f4f05d465386d103820ea447e43638aba1c5c2ad86fd241e142c0d4852307520eac1b186fd19d22db43c6d2031c9e35821b1c3a901d63ab424b8ca70da22da40298087041e33a45b6840d11fa0c8470a8cc0838301bc0b08163003a00c436881c5038208c202bc44f0d2a142c9b78c8126f6134465a806b01921c5c3838853297a17242948197026e2c4402b8fef08d61e9c0d687b323da1e341b182c48f4f366c1b1c321014f0bbc7d640578e1e14a409b81970b921c1c38b86fd0a160e7400e83a9075638e48978e2b22624a4c05388a10dfa11ac285870b161a0ab402b40a7a25e11ac13e8d9b00af0c8402b80a702463bec12b8f96814f1e9c3fc83631e0e029c79c4e398dfa3af44508e39073a2c3275ecd9b1c730c84662cf1f19830bbc7da4b118d2a32d438b84d119020324227937b0dfa11ac5888e4f2031214e34a844f26f61344660936f196a320406483d310a52c4678d8fab1e923dcca8791eb1139214e383871708d606a490781311b36214c77f8f0a90a7214c5888cc50e920b12662cf4f1e2212c48524cc18d2a32d4268844f26f64dbc66083d30e0e1c5c23581a9241e04c46cd8cc51e6e3fb47f384b11d79330634a8cb50e0e1c5c268846b089e4dec9b783d30352483c0988d9b198233163a4839d07562284586c70b055a306c5864cc18e2e142c660813f20ca33143d887b310ae47b43c682c50e5e38e42dc4d9b853a)) (q (ReplayFast.packedGroup 6 0x485c39d8d4882bf14940d083c1278a0f642688ce90c82057c1d18fd31ff23ee42a2906882bf2aac5228ae8802333e47e990991ff23ee40a381b101ee1ec43d9879f0f5620449b1811d13f6057c84682dd1e9a0044947819f0a4a4224841846b087a0ecc194840515da0be45e3421d83120ef410e8ccf08c61a42173c1650312061c056837105ce04540e0837d053628242c781d7099d0b9e0b2818706e2465c0c4830d0e46007c0e083811cc2517c0d083d71cc20b14a2f856b07b20b9a2a2c92b20790b9e03a84d119d20b9c84a8fd71eaa417480790bf1f8e19045b888ff008e16d49e285451d7d0b9eb8582e7148d0dc60b285a906e11a7616083bb199d0c3618681650d3a087423186988d3b1d440e04699831214940c383bd043a068423491492be60dbe1b383e2861b16a40b2875106e20702137c355181d078e1de836f07c5007e00f85ca838f0f0452c401f991a061c3ed8e61031202842d481c10ea209bc0e3811506fa045c50481c903c6118c8768eb9015e28ec26e86c509de4ebc1868031297206f4af384950c22195c00f83e30552126c6898d531842353c6ac86e51aa21a6416e97168937497c52d88c9118a219c3b2879b0c322ba200fc3af07821e34b39869d0e6e354c5b38c211e3a007a0f1c1e30a4a06841d7925f0e7223143b289430c32166c55541c784de061c73081c10ea20624384846321da02bc07f86bf0d8a13c4277808302a21c7c018849b038e0f8a384c1e30a4a269c0d0426f830e07043918189232e078c384837d1412099c13789788e1339844d381a128be0e0638683810e221c24b4349a7875e0f04ab589a70e72237c46249a797962e9a348c4692be5126e1d783c109361a423edc5cb077a32340c481870b520dc410e846308d21494af98b25034108761de8189030e163c36284f109de225407f836713ea3f541f1821d037a039401880af14e90dc61de8189030e02b44d38371199e0b04133945f12462a0a1b8c63f059e1d441b88bc518f22dc43ed49a78b1e13c427788950062358407f478d934e2bb234ec78d0be2218c86687370d391e361d18058893733e43c6849a9ac30d9c0eb89f4999f0f8c1b98756960b0ed466747e79aaa340477887e7076a0e843c64a8d87422f1a3edcccd2aca1f6c64547fb99f22f1c54687fb16090f961d083e49a032edc2cc8b9099f30e841d18a8c99db099c1f14cc586fa07020f4c1e909fa13fc7c04cc1978a0e8c5614ca7958608dc60d4c8d82ca172a60dd565174e2dc4600c2db0f592f2e2cd8b9096e30e845d34b6da2925b125b4c07b09b124464888cde965f00ac08c4b2587c62c461b39148961b3f748628fc9217603dc9b14a1394260f8a57cd54925bd284e0c580fb14252bc61da90fc958b112424e45638ac6121a541d1490341296e52d873294eb1494af981a108d2052c07f80872a9e2822534c52503410fc637583f094cf080c1a04a4180064f2a51dc189016643b436286bf0eae29d438f41c78d8a1b3c50791d321ba071c5334a33855a2d12509c18b271209c239bca5b0e6d07560ea831694130c5c9e086cf05ca163a4bcc189015a4a8448f8371006213bc2c74371a54225e21b7c37106de021a4f3c3a107462a0a4dfc6d727561c024dbc473164926ce3e8920289af19dc26b8582934f2ba45688ac300b22a7c59f84df0dc2178416e927692eb05942c7494395865594645868305b101d677a80751f3d133e27780308993133c2648086927734b42cb8cea92730d5c68945638ac633ea47ec355018233ea1a2c3d307ba0d1247bc35517b10afe15f80d923d1153637b854c914f0bd412b8a8290a7004c23e84751b011f9e694859918dd1f4600983f9016a39e23cbc131078e0d02379cbc52aca33ac9238b3c8c9f19a432746b588a6113c3544691978e2bb46108b670cd20e92327c2370f5918f622795368c73112c77b45c9802610d4765452988ee29a224fc13103ef07dc1a0449b95d25c045b143d18df65b7a1a8c9dd146610044cd42d188ee0d42136c5851109082e2d189ba800f0b44105855d0ab6001c2e283d12e4209b2168c49b041615742ad849f13ba0b4224fc49f0b92126c105839d0a52290c50d89b908be19a416788f68a53126c105855d0ab60b42291d1c72a45127e24d820b0aba156c1e8c3d109e60b4224dc00719ce082c2ae855b1a52165c136c3a9275a28e41ce83ab0e9225745748d5316c60ed4136446f8b2e11ba249c6df24ee46ca237c729116645fc86688a688c30b6c428420b8e920ea41d583dd0e2e1d441e9855d0ab6001c1ce8d5317862ba416d8669046e5c0412987ad16c630740ac81310416030c725442590a222e2206c01307f251f47148ed91b0e540c6ee43e98cb24f72175c2eb093509ae135961487cb196c92342eb88c2588a003c3df000d064e37d85410d9e1e5c0d140218cb654bc1f44007800e05e401081930d2a1af42f4863b000e54ec1f28e2900ba51f41ee801300761b0c32586cb0d9a0bac2968529289a374c1d48d6523550f9638b861685d71644148c3910b4d07168788cee80431a540e287570042114caad80810a0e187a13dc09b012a3122106c3e7086a10820e2c717004106b640d8420826f44ac1d6831e804300843e881370042001c34a87570b4e0f4c0bc86b4826f008434a875707a61bcc09b852d029e) (q (ReplayFast.packedGroup 6 0x84c716471186ce27d22b3c6430c76159a384c07100de148209dc7091c1204ec6e14709827205146e446e58432407234fc99f06811a760a2869c8acf14b42b3469d827605247ce45678d6a159a34cc4430d2d0e0e041808507050b0e04d80951892136c6458ce70586338a34bc49128691a463a183e28ccb10d421e8ec48caf1b5c98387028b6b1b3c27685b50a7d0c9e1938e471f6e0cac81d464195c20ab45ad46159d763812194c4b1263d0c9e7238329064e3e922dac1c32d2d162e3039084828305040a28dda82833fcc0a08f648aa71b5c3718552885b1bec216457f8a7201544b1455d9f2226ac86245538dbe30aa2a8c7f10a6d15160098dbb1bf6515c76f4523812a339a28cc09b012a275c4ed84d6895712ac77c44bd897a2eea255c4a509563d4228ac131077a06a2289c04d008e3d4a0e8c25703a1130e261843f0a25143637d850c8a2710ec859450f8aba156c043450d82624c2c3fe4359a14e24fc1ac44e786ea076a272cb4101822c5226dc09b012a2cf226bc43f2281133e21f8550808319c402042618a1a144a0e6c1cd0cca098212fc25f2dd50ae64f889ed057112f65d280c116fd12b61da8523175100861568020893728cc566449589c6135a249c4930b5e16b464e4493995216c468243658dc20d92234c15913850e2633c838886cb1b8c1b243f1991e35021cfccdf06aa2fd212fc7691196258211ac65f055a08d412f438181822fba1b8c5e309250d9636b8c0a86bf116c1cf4335999232540608bf284771b5cb7341ed8bc6196c36c87ed0d0222ec45c887510ce217cb3085f70d2e55d437f8213082e12f425081490ee222048a087cf047208ec06081ec864b316c1aa8bd6861b116432e918285f3137c50c42e7aaea0c9428742d58bca139444d41bf878206fa15fd23d0e4e19a402c42bb8cb619dc3f69401117622e443a885f112e144437f42a78dd20b7444d40cf93c2438c578400f819e003a133c9b9066a24a2104ca51106507a601b92b5125d076e00983f915b9071e0418b6882c31a9c26d415f8d7a1b0c38f40b781aa086c05b4113811e30c205bc2590efa20e2058c2e10631024612c80aa803f2b1c133802703b5004600f801100260fe400e8187031202c40488e810d160a2c4a985ef022a0dfc67c8e9b1c1a3a4c6e682a71bd902c6009803b0bd217b405889b3015a389476f8dfb12a617bc02e8147087a044c6ec885d26aa531c28b8321041e3b1c104894f0579024629285cb02bd007e4dd8011816e07a4516801f030e0454008858d1306024415d415f834e068c1de8e60816f007c00881870312058405b909f21363fec0a381e905da045c0d887b50fea0aec90180b302be1bf41be875120d652641b28321041e086c7308087209a071c51f415f82be1d5a15dc189030e0044ab396c50d3239820f4c011003e061c5b68188816f058400f8187002233e41768cc10dfa0df405b9017218a41f40a381b10f621ed43cf87f529320d9419082151cc241148639119161902de008801f0312058467c8cc106fa1d44b94858d0b16559c5048469275e02dc89583f11a5d058600f8189030e004405680b111f239841de81a7018e1c3434e833b1199024614d8d611989007e0b28a2d01220bb400f816502b200440b081e9213e3a8484d8ffb0eae1c2c0a386fd06fa08dc83581b10f6a1fd4421949906ca434416e80670ffe154c079869f2ca507a600f809105da05940088cc10dfa0df4b949017218a41f40d881470f6a1fd41b2821504324114895902e82c31d44660815f83821bcc1b390148123007c0b2815919f2024457a8a4b05b608dc28c83988123007c67c8011213e426c7fd81b10f6a210c67c8159194e13f427f908b1f0e45247dd8a05211e4d14851401f82ca28b40f4801f02ca4b0c008815f012202d40c581170ce205840ac82bb178a165c49d9515181e0ef46b09681142625bcae542bb84723334675956519ae338c37083b50bc25b9c464821d895a322a0f4c01f02ca00449018a2d02bf0bb480b90c5028e06c410e87b50dfa0df43fa870d20fa0d7c1b28321042a086482293c5205d007e0b0824b02ca0564008815f08d602d4961818b023204d400f8af505ce0b6c0f48ff915f23c820f4c0910472306c2cb8cff1a5a1b8499d401f803e3fec57c8f22803f007c546415f82ca004490182bf012a057c17390991ff2051c0d887b510860aec84694e503d242248a4843d1f72145407942bb8a2210e42a8415f978a480c15d875109a2057c86042bf82ca004416a8a2d0577427c84d8ffb1aaa34040a382bb0fce1c3485187190ead0aee0d887b70fc6092c34a82cf209a036415f84e70576085c58242d585aa0b9e1d08af485ab0b5480b90c5028e06c43da884305ce1d5c37e8553241210e485a94e521750b9e0d887b70fc61ed4421814704961a54167906301b20afc27382bb00ce154c5468685137d0b561d08d00843b026c63c8bc512222d9466641e983d215fa0afc3a12e15004600885ca80eb2bb41d98a9e803f0e845b88baf16d62eda008c01f0b5215ac1868165030e0624173821d1cc2004408a811703820df403a8a090392057c235846321da3ae4b428a3b09de4ebc0188229235a06e40de8087092a10cc30a865705aa32ec154849b26b6352216ac1c10dfa0b14a2f82d50f1a19043e6935b2ce6) (ReplayFast.packedGroup 6 0x2e42166ca3d06a2149407a82650599155e12a82591ae10d462f685eb0b4e05ac0c1415f803a061a08dd1491cc206649b640078ea6057c0068007023505d602e813b0aa1057e0af800d0aae113c3a98351000e28f42b0814f02ea1e9a08dc11b0aad05d600983f91cf205d434581068aaf057c1a88753001a004c1fc8e81000e28f43d3415f82be3b9c1a8c17f06a1001e2ab800686a30f7c0c085450bd217ac00683510baa001cb3387170b92113c05488311aca38a41328561029e51342a846a38d861b2c36485ed0d7a356c6bf44cf84ca46aa07ac6cd063603d21a8c3df129e057c2f485eb001a02a42eb80072cce20c46b28e2906a212260268eca86a30994178c01307f251f460f42cd8bd217acb33801300760a2e46591aa84cb04fc0a28daa82bf1c5c00640a98e36003600983f90bda17ac3a9800d02be1e34054828b01f612dc13282f10f5e0b34740835102de05ac4a98d03240602247128ed51b0a47dca7042f18d9a020411483172c0d0b36145817301510a2e054800d02be1d4c3668265063251146d2894900390996054800d0ea605e40af87ab00260fe47408351003902a60548753001a1f32054c0a9236200340af875300260fe42f688331d020a2c52f844708f209940c49203260638947428e4100ba14f2145c753002602a41fc8e8106a246c4006878d0dfa253c13292031dbe389476a8749036e00443da850b1086133a132c265075202a43a9801307f23a040c291b1119909963a980a900260fe474091b10dfa05ec4bc40a9801a1e340af801300761b3405482cd05e21ebc18884890102083c11182290a8a0c5c8a4811904ca1cec076828b0cca46a43d285511b861f0c7104551983e004a23cc8cb0fba102a178c6cd059a02a4006878d02be1d4c2f6817d05e231d418b8cf9125d0bc63a9800d01520b34178817d02be1a8ca1b878d291604544ad87dd08f2017c3be87dd04961b340db87b30e920f6416091ed266a0b140558d7c88f300340af82f114be111c351943701520b340be948b022a256c3ee840b049620cc3c6801308f238746b780d728d511e6006815f05e2297c22386a3286e02a4166817d291604544ad87dd0816004c3c6803b00ba355a1eac2150426396a178c00d059a253c41980a90f1a057c3a9801307f21934366863b0bda3a9c0be827718ea0c5c3b4893b11ea26644a38d7722660bc487a42cd82fe02a62c9800d02be02a4166848903050b36166800d02be1a8c15486cd063251146d287530bd22f0435d8bc2859b20cc006815f0d9a0c64a228da50ea6253c3b48947108902a600687530f9a00340af81810fca0f7c05440f59c3a3b24b8540a9801a1b3418d864d0c7609d43b4894f00260fe4325863b093220cc3a9884513b623d45188999107a251a006c00d02a2250c0548479001a05ec3a98719059a03d475242cd8c9a05eca30863b2d7102a600680a902fa518438c82cd06e60e2c1a183d4871703e41c543d584ca1cec145866507a90e2e36186cb00a239844ad83750aa10c266b8838b1ae503d61be8cf881530034a3081510ea6004c1fc85e90bda17ac07a817101f6581c176836d28220c24740816f06a226ec018920301123b547208d851d3e395c23b80a8861300340b980f5801a1d4c00983f90c9618ec07a849910a646c40c48309119b45241a192030026389476a8dfb1b0a11dcb2d4853801a518407a87190ea605fc714805d04f220cc1be82cd07c233e4a2d88ff122103d63a9801307f21c6407a8e810fb746c439bd2031dcd03d60be800d8e3238a41f087f1001a03d402e8719002600ec7388737059a25ac132873b0fb51f9e038806b09a51f6e14586652355151602e8e0501aa35ba1ead229002600ec71483cf80ba46aa07ac00d0fe21d4c37e83d501ea15140c280e72362017400983f924060a8c3458107029a17f440182bd06ea004c01d8a650cca3b8c27e91e481eb1d4c07a8183059a0dcc1e791c50e920b143ed43d58dfa23e400940f58ea61bf4326863b030223341be8de92d7233e2006c75300260fe4419800d1d020f5407a87e710a63124420c4fd0a0636e207ac01306a226ec37e80f501da480c4208ede92f3480c2a2400d8ea600341ea43db9d5205dc0ed400d86fa05e40bb800d291633e2148c01307f2192c31d829087ab1d4c37e897906fa0f6c1b983d50e921f6c46682c5058233e2055c01328de02ac6f949799066253c38c82cd28ba516c42249638bda4cda4a7c05d1c3a0374702494386fa581a49fc013132227442008a0a8ccb1994009493b802600ec3b791ab23da38746f094ff1add24be00983f91c1a43d46bd965b1bd924ae2df8e609223004c01d81b723561ecc38f91ed1aea399c17b8de691ff38340a38e9a801b20cc37e80131d363a5c6bd800d1b5d21064208dba91f338846d194571bc123360098e9b1b5e515c6f648458fe21bf4009803b235246ac4228e210fc648223bece01042a38223b4c77d1f06085c718434386861da23c6c78d150a3882465c04d008e3662419c013087610f476847f1a8ee52223f3c6fd00263b7c76a8dbb001a36123f1c01307f239aa3edc6fd00263ac46d894571bdd1f360af87ab9a7a4dbc3d74489892212223c6c149028e38223becf831cb51da6710813d1b851cee02580491b891cdea2e8217232a524c721471f842e)))) (q (q (ReplayFast.packedGroup 6 0x244a61864d0c7651141c1827302761494236812b004504ee326863b04e604b667c813a8157024405581810a8a04b41ba83a907ba38a46b28169289a066c46541698cca0a2a096c0070c8618ec35482910237171c3ab40ab8122001c2ef8833052216140c087e51a1a1fc41ee8769000e2f144ed893a812317642eb811b02d205fc0b98091016e0f84714878d016e20cc366805d036e1ecc1ec91ed125e02ac65e8317229206843ee815f28b624ea055c24b015635ac1c38d7c816f001c3d1409182d205fc0b9811b000e1f64048812d1ade38346f08dd11c0a02dc704412d8f1a193431d8277129e20cc0db87b323da04b41499311155a24ec0258d731c8a20e46f24293a292359420640918c76190c3ec864d04ee004ca308e711c523a942e6874d07ae06942fe9149053e0bb4388835903621ecc8f687bf01220c22105c71f088238ba0b4c11b01ea0f7c0bc87f1023620cc00983f90bda253c1d483ab03c20f743ec87691c5204840b481b7000a351c6c187b323da02940518257226505a60098ed91b7e361c2948dfc8237001c00985e90bda06040be811b28f24c0c1f08da51dc638a46df805d0a02044208dc5a5030205f40bb85cd0d9a17b43ec87550236149409d8169063207846d28d1f086105a61eb81a68237253c0be87f102ee0604419864d0c76092c056827312a6041ca3a80ed057a046c0b4819907c505a60be818107ae37a4176816904165214118c3871c21082e009803b2356505c0258da682d33834a0b8dae8237253c3f88833002600ec08d8d8f235505064b183188277004c7068e9b1b5e37b46ca85010ed90486009803b079d046e30a87f11066001c6e887e305723812057c64b0c9a027e2f7819b013d02a6090893e80371b3418c948b03b6004c1fc8e5f1b5e38d46bd90f5114e39d2006c8410025001e054800d0e2e001c029815f00a204ec71480550b92004c01d804500a20dfc8d54007801a1c5c054801b000e004c1fc864b0d9a18ec2f68753015e050418b9303093a10aa057c00d015e1d4c38b80a90036001c366817302fa050418b891f044a32f44ad87dd01c2143c08d82930e920f6416082c51d69057e74382151cb10506057800d2292006c3a9814101d21a9c6404141803602a414992070e764ce40068717245204ec1bf82f11c5104b60098e971af60bdc6f640af800e057c00d800d000e02bc18a849101eb00740c140af8152006c5da80071b4a1b343a9800d0e2e004c1fc86c30c9a18ec2f485ed28fa02bc74089bb030e26240c589b30126092c8938e410282395c1bf8574815f004c1fc864b0c7603d424c80a900362ed40038da50d9a0c6c3a98749015e168c011895301da04b405e872d0b96389c6de805d282d03d6006871700260fe4a3e80a900362ed40038da50ea61bf436186cb0d9a17b42f586bd0b4e05ac2c8943d08f21d44366831b002600ecb8580f51cf638f402e82191ca1008e0578177020d006e00386cd00460b34054801b06320c5c00983f90bda1f44345811503ba01bc4a9401b80460b342f6820b015205a4166802300260fe47408e7901ce003400387171dce05bc8d885db0bd25774997801b046207941f18749075e170c05e4169859a008c2f6816904171f440f04169802602a400687171aca001c16686fd1dce05a46d18e091c1a140c1794169800e008c16680a900260fe400687170e9202f41f183af1b4a3b9c74085db1cf217a41328187012605a40f280530416170c997416980ba359439d8168859b008c003800d0c9a1b3431d85ed059a17542488277015212dc18b81dd0ea24dba25bc00d0e2e02a41668d651c5212dc8a484cf02eb05d41ba944c899f0dd42e444b780460b3424880070a8a02a400687171aca17b4326863b04ee07846d28e2904ca17542c983e30e920ebc05e826d02d10d4636186cb0b522bd443b801c82d3004c01d8ba702d22efa166c023000e004c1fc86cd059a0d44753831886a30b3401181db06a202d44b14351800e004c1fc86cd1d4e0c72166c02303b617b416680b503c10b36054800700460d446d282cc86a3004c1fc8ea6859b02a400687171aca001c2c986fd07c61d241d780bd04da004c1fc947d129e00ec7148e511d0d09b62f4894b165a2542011c753059a001c136800d0e361d4c38b86fd002600ec1fc86cd0bda253ca3e835100460bb418b84cf26220774a2e806f0ab626ec0c49203096e38947428d8f1ca1156e009803b0a4a26ec6c792031c4a394474244cf99e605bc3ed402386a2003438b801307f251f44a7826d0e361d4c01d8d652292008c4dd92031c4a531c6ec4351801a1c5c003826d0e361d4c366831906a24934215c9bb0e6d0d4600386cd001a1c6c18c87531b4a1aea136c75304da0b363a884d084db003438b80070e361d4c325864d0c7617b4136817302fa169c13b82cd03ba45ec44942cd8d9a1af436586c30b2250f400983f928fa253c01d83170ed238a48a4813b289a46aa145c0130076133a136c0070d9a003438d83190ea61b0c36585ed0bd61af42d3826d03c2077c9268cf3015a224c0b581070a5a1642136c00d000e1c6c3a9801307f21c5c36683191aca51f431d86430d52253c3268273059a156c13680f504ca0a2a136c5a7000e0d4413681828517253c009803b0bd217ac292842b05151aee0098ba72dde) (q (ReplayFast.packedGroup 6 0x506a048ceeb0c961b2c00485891dc61b0c29b8ecb0a22311c2cc8cca80cb001c2f486170012006c0068dbf1c52017400983f91d02177476c85a908ea312c6288c4f081e17e4088401b800e17a430b800b9dce0026004800b000e01b403885690035008e035807109b1006e004800b000e1c2402a805108322d1c503400b8012015402880070d861b2c2d285cd10ee23ac054400980461b0c00d8091000e190c005800902fa0192005c6a70015006e00d80090122001c009803b0c9a18ec2f6854502fe09dc0328b39013e0294a3081dd22561e3410783750b92102c3b987b5036e38a2052c64d0c7609dc0038e711d4a155c04d80951585027e00d8065000e177a032c6cd0d7a1b2c01186c3001205cc2c8809103b6169a00dc17d0013006c07a83df0011006e04880090bda4c0c0c0801b1b4a1b3418e80b680370f84004400ba5721d5a004c64d0c76006c005809f04ee15140558e291ce23a942ab80590aae004c7218dbf1b0e4c0410b8009027e29ec1ff8064813f002c01180910d861b2c32686cd0d7a027c0558177233a16442d3409f80361af404f86cd0016008c04886c30c861b2c31d81770b2202946d2864d0c7609cc366831900260fe49be8e711d4a390c095825511c1027e36686bd0d96008c36181770b22006c04886430c76027c052c6a90922169a04fc0230d860244003864307ae1d143ab400b8046024404f83dd0ed2060400d8e290a8a05e432586cb2e06001c2d3846b09ce17245e28265002636d4480812d272a002c781409f8bda027c0f082ed003604dca2e86a307ba06042a281790c96008c36597030122001c2d392bb08d61e3427385c9081602946f08da31c421f8c08740a5800e2f146998db4813f0f740c081790c96008c36597030c76006c04886c30c9a1b2435e824b075a09d46bf831f1aca1514003801307f2169c95d846b0f1a139c2e4840b1186360c04f401b804602442c980070bda17ac2ef80a50226060c0b586cd0bda193431d827718ea0c740c180070bd2185c34a8013007602bc00d8da50ed21d2c1f18351017a0ebc7138e6f1dae096c13682650876512a089c0a50046024436186cb0c9a1b342f686bd02ee16440898c75233a169a089c0a50d9a0c7401180070bbe02440578da5012202de0038d2a815f193431d8273129e001c009803b07f217a49c394c30fe205042238bc513b6355ca2a40a5800e177c01180910c961b2cb8182908047008c052831106ea172423c8091000e044c08d8b3902fa05cc3c686a7016e32f412582c109a23e14057846b02be0dfc46185511add046e0898023014a0c441ba85c908f22ed47148e871c86017410c828a814b02940118091000e004c1fc811302423a9c05b8cbd059e046c2d340b78122008c0528113024205f405b82790d9a0c5c67c8ea482573a947148e871c8636fc6fe805d04ca08640f44121800e1b345da83190275044e1f08022814b0f7c011409f9ade35ac6b4805d0ee90226074844f05a5008e0118091000e004c1fc86430c9618ec0b980891672157ca368ea70d6a169cb7d87568113008c0be85450226193431d827702e602442c98007002600ec2f685eb013e04ac1ba866502d21e34090869502ea07840ee912b022a0214107840b0062256c3b780892a6e47b423580a51b0d05d6009803b1ce21da47528557091245920b4c5930122008c089817d02e6027c09585451c5239c44ef837514ca19940b9817d0aa20d0c588838a8257001c321863b0d52048431d86430d52193413b800728c238a47388ea513be155c3ab874302d204ac0a38df7070e3ac20b4c0070bd2012c483890327ea243204fc0070bd2185c350864d0c7605f413b85ed18ea001c2f4861702e6164c366809f0f1a0c5c3b4812b00960f8c3a583af017a170c13689031fb6292204fc0070bd218ec326817d04ee05cc32594c3088e29940a0812b013e0d0a0a0c5ed18ea082c15083670282085c67c8e5e828333e471a412b9066151449d411382fe008a055c6cd0bda05040f0402381560244011863b0c86044c35486b502561a5c07a4023815604ac0488007024205a40038091015604ac090815502ea008c1ed818282eb113c2b440238c9a18ec09582730156001c04887570e8657dc0bb802314d105a64b18cf3015a05dcafb8106825717b409583ab239504ae089809101560f74a1e85c9000e190c31d87691c5204ac354856702e904ae1e9800700260fe4325863b0eae04ac65a8390825b367c145860313c504ae00386430abe4fe42d341138122001c055845325761482055c01d0c76190c0958007012202ac08981210d520dd433286cd063235940c18491025a14942898e2900ba0a2a096c091000e02ac0898121030618ec321812b0d521b3418c85ed220e077c042869682431a443ab4113803a04ac055809103060f5c09683750922199453284d10226258c056947528ba048470682311bc1044e34a864d0c7609cc29291db16de04847028de11c22044c6c641218fe20482096c091015604ac00386430c9a1b3431d86a90eae04b418e8963233a18c2096c091000e18ec321812b0d521d5c055818307ae19346f482730c62008c9c9829f28be04b2095c0ab0122001c36685df07b604ac18c944502773694695412b800e17a430b80910e9604ac1b381c0825702ac0c180070bd2) (ReplayFast.packedGroup 6 0x26436784ed0a720d2c20981e503fa080492e83c916ae0ed48b540bd8b2616942d080bd265a22cc866810718aa45e461c41078b264cb445d88670cb61684083962b192d041e2c98753265a22cc86685a122f2099205ec3bd0cb602f466585bf0f8214541bb81310df658bc5d280990d9e13b41a5847303fa2cea05ed32d116643348bc8c88816f16842d28c6919c232b455c8d348087005c2d085a50b26010c99688b3219a02dc3008bd8816f164c2d0865b00864cb445990cd1176219c300962b17d1010e2d08ce10ea60fc200bc5a50b2602dc00b8107017a313c27083bd025631642df87c10a2a0ddc09886fb2c5e2e5404c86cf069605641d0857f00860e5c0fe8b26817b199c1de80bd16d6462493881592c5e327205ec0bd19a204ae5b28753090d041e641866708b633ec0838d212bd6331a083c3bd0f8258bc4e58bce802f02dc00b81070cb6164c2d281410e4a22cc86688b910be22ec43a8b6b179a0ef412f827706ee04c437d87530d9e4bd4621812b187d09de2c98bcd0b4a30da12fc3bd0cb6097c2df87c10a2a0ddc09886fb2c5e026436784ed0a720d2c20981e5040249744db8b9284bf2c741da87532856316a0a0cbcd1869041e00b8593179a19dc05b898f020e49c40ac83bd2c5e25cc64d41078cee263c5e68c87017b0ef41bb825f2c5d005e32d80b70b4a164c1de8017017a314c39288b322fe041cb4f814118ba0ddc09886fb0d9e09d627681fd069502f61de865b0b4202f428e92712e32056445d87532c5e219c78c8ca32c56328205ec5a10b2627e43a98cfd04ea335405e8377026210a467b42758a16344442440178b26169405b83bd0cb6005c5958239028231743e0962f1732056405441418cb61c94459917f27c23112083c5a923a2311200bc5a1016e0ef4083927102b21d4cb1785d902825c6445d8867104e22cc938851d0b3e116c32d8b51142a19ec11c827702b6057444085b90bca179c00b41418a3a328c78c410788b6164c2d080b7077a196c5a2959304721c9408388bb11660564440917f2c5e1ac46889218816f164c13a82790ea6121c05b8141070109e63a9856284eb164c2d2827504f22f345a58bd3179a25cc5f6428ba19a180213ccbcd0ea62f941aa8c9284ef49c432d84bb0ef22a2425a889923da1ecc0d88e1b2b6109d62c98753265a22ec43385a522b6196cb15833484db09245ba42659ffe32aa131c5ab1665008633d802084bf1374234425b816e121a124cb4501822c62003c00715a508ee0038a408463001c9d0420b800e0fb20f4c00714dd078600383b683bf001c48c41db800e098a0e5c0070c4d06de00388ac835b001c4024181800e1c520bfc00705fd05e600394c082eb001ca0c4103800e040a07ec00701f905ae003913e82d3001c32a4161800e1b420afc65b0b39052636c8388828316bc12f413b85523c5a09bc10f090d04b61f3842082573b749fa41218a3e1a2208dc3a121b1044e3eb823a82230d545ef410f9a7e0d5460940bda65a22e442f88bb10ce196caf493f5060659b4aba804b0426130405e410788b6196c99689c3257e22ea07ad32d1172217c33a82e727e902f60a484d6816f23f45fd40af990a12ec66440ab8b5a1252054c3a11801029634284ac813f03a40b04093878e127a048c13107a101962ea8b3880bb0e9c6b0401b8b3245b445a845b0d5a51cc2bd4013828e2172006c44711d1002e06c8f1e801319a416c4007800e006c3848e29000e006c38480550b9201441bf806b00a60114038800b0012004c01d83f90c963b9c6ee800d0272529c15e91aa803b06b43b1401b80160024003801307f2006c02e8e81089e51b4004805d00260fe4345801b1d02113c00580070ad2053c00e810680bb019400d800b000e414495d805d0122352c76c4091800e004c23a827a80cb002400d800b000e4aec773805d800e3f4200dc01b0012002c009803b0c7617a47738e291dc6017421e84fd028e338c4ed89bb19ae480c4d985990e1601948a089010a1622bc76540658bda083c0e581dd1c85006e004800700260fe400d85df1d01006e00385df0012002c3d3800b000e002413d88330bd217ac7128edf1daa01740a3801b29da111c8d3850b228a530c72b83d50a31006e004800b1c4a3b7c0a3805d10ba002c003809b012a00240098ce307f6389476f81471d8e509423b8d8508ca024c8d8884919ad003602780550012004c1fc8e81000e1c2476c8d9d08ea216c4c5400b801a176c00685e90bd6092400587d90036192c36580090b12004c1fc8e811db23b2c7758475094a3c3200dc5d10019002e004800d1c4a002c00980091daa10ec003803b0bd245442298e6d2986148474282231cae012c477400d8eaa01941ba80650ba6006c006800900260fe4325863b0bd60244afc868b02de17bcb624091800e17a430b80131dc613f404840658036001c2f486170012004c1fc8e8128fa01942098e291dc63b6402e84fd08ea312c6268c4f131a314436c86750bee21c443a8865115656f429e957480cb004c00d80070bd2185c7148ee31db23b2c03284fd028e11d41f3850b2835019600983f928fa002474085e91c523b8c76c8ecb00ba13f423a83e7189a311c201841b102220b4261400d800e17a430b80130fe2006c0068ee300ca174c77583751d9602441f3851108d6))) (q (ReplayFast.packedGroup 6 0x5640d141938326298c4ea419385ee064c5e28a43143622145039179118a1d94b8c96c11335064e17b805500a6013c0288a63145e1a0c27981a3075e056413f8a032a9a05ac51585430cae0d541a6819312d909fe1d7827f11e245e4462876511be5c644a083d9132e1694b1e42f793720bdc4da86b70b4201b403887532bdd0bde02a89cd00a21d544e2865b05ee26c4aa6816b1392150c36b89ad0b2e4fea17bcb6b13590bce1de91f885e312ac57542e983122ec40c542e787521c42172c8e302c10b7e16e86e3019d0b663aa809a859b026c3aa874d17a20b345dd84870cb61d9c5d042cd8136467c04d85a1059a026c3aa848705a62e5c3338bab05b2166c1ce83dd248e11fc58481ab17090b665d5971911664334300826517090b4eb0c809a859b5c4c5d94251816e1772123c2510e4d04beacf820321961a3c7578247084e08fc174812f25e90b0e3338f00857b283c003417981f204ccaab8178821b280408642b9a70a029a14fc51100250a4e1958139264505e6293817885231144526427b89fe153a13cc0f7065a047212ec4e5090d087604d8095812a03d2103c3a1143907ae07785030219070608385dc82f719a4989958b04b905ae02890f281eb0a445d3829319ce05ac5fb80f519d6070433b860115422314561876502f6338c9518593258609ec901417b81ea33ac1498ce702d62fdc30088c50eca438433b81c115422b0c4648291174e2cf411c887f19c64a8c22a85930ae609ec66b40f58e9203d495b8507167a07ac67240f58526339c13c8291174e03d41038cd7189205ec4549177043907ae1498ce70cea05ac5fb82dd076207ac92191c110f20d343b59167110e0aa456183c51b9d05ae1488ba705c20a4c673956506ce5adc1de8ccd07520f8c154816b244a1d240f28ceb0dc21e6c78b888d076a21cc59e889f053d05ae673816b0ead0a8617083a90e2244ac912429f84063392149d5630ea21cbc1488ba70136070436b83a90e2207241498b3d076a5b9c464921f2b7a338a149c72f03820a44b708ba685230a4c14895650ea207041d093a9077a1bcc14f82ed2b390a4e1d0829119d6339c14983b5167a0ecc5fb95650eae4ea41b9870d053f2b0c3058ce285270a4467586772aca4ea446088df1166222c11c8b3d046619dcab290cd0e7e463c5fb968d19c90a463a58ce705b655941d093a91176209c3a482790f5a087466b925101e909ee13d874919d509ee4ee837d0752247c14d83330e461cbc13d829117ee1bbc11d858709de41cc01842918dc60b744ee837d0752247c14d956519c617840b2870d0b1e465cab58b3d191613746248239071d09ee1d3805d05c6075c73b81c081eb33340b289c70dfa03d45fb816b0e96148a07ac5c7078a1d2c9c191b701ea148a13cc09b012a08dc11c8ac3167a4adc66683c30e1a07941a692c31916573413d8ce52bd61bc41e68cd682f7026c04a956502f602a4695417b81360254103827b13861ac4271817b199a4adc59e421d813602540ad815d04f208745d34279813602540b58bf705ba1b74ab289d713b6545c1d083a506a622e44598b3d0fd2217c95b82fb144633340a1810d09c60b543c982df0eb1087604d809502b215acab283a9040e09ec90085a708b6062405084850976322a103c09b012a05ac5fb82dd2aca5b0c66b8207158609e411b83a319ca1c9c3d68675117622e4b9192c4840f026c04a96c319ae0ea40b58bf705ba1b7496180b509b6338c33d82390bc205ec0ac81890b264cb494488bb0af211520bdc239013602540b58bf72aca21fc10e880082d7026c04a956513ba1a5439083cb0dea05ec9d48727174e0e741d1800306ce3f543888ac30e1a05ac6e781bd040e076c4aa82c282f7026c04a8291199a322c1e588bb116621d48bf88b119ca1a349c196c70b52335c424845d09c64f840bd827b0b06164c56181592a4d0a4604d8095191619e44eb89db0a16141c3e08ce51a560e840f640f58b2603d467242798136025466b817b874619a404d8727116643348bf809504f2141c666817b27c2322a13cc09b012a2c3c36b9333191505ee04d80950cd20e8c11b8507199a138c732859913ae276c39388b322fe22e43f488bb078a4e0c2d48c8b0cf212cc22e88810b0617942f386b302b605743ae875f0eb22d843da877f0f321ef40d893151c1636841d483df02f634ac7018d6d0fd60bf20fcc1310cfe5c6c1c686c111da07e213bc4e905ca45ea135cc5704d61d4c62d426b84ee315c3a68c5d0dae0ef41358c5518ae1d3462e8c47253630da13bcc570e9a31743a9832484d726442de816512fa16840d381a50b1a194c323826b04ee4522135c18504d65a64a2f4277932225f41d485bd02ca069c2d081670312570429242758df21a7a132d2f10b4213c444a811928b1010e171804284bf1e1467742018cf221ea055c45d0155050636c82ba827b04f4077889d09fe4d62095c3a30da5044e9388cfc820f1d5405b40bd87461e5205bc74d002d010e0eb8316802f010c00b85a11a7e16946328cdd013202f45ac97191166433408385bf016e0dda083c5a11a0a45e465440bd876a1d4c24381132e3102663a981368087005c04c8042816f1b3c37d8131078e5a7c13a40998b42164c1de80b7265a22ec4598875219a1d4c05e85bf0a2a0ddc09886fb2c5e) (q (ReplayFast.packedGroup 6 0x1bfc1a682612cf244a42d4839d2afd09862f1888d111622244398765219a59843f6942b2e2207941c28261068204c4665434b96760ed43aa87532e02337466f8ac10cb650ac23988c9174a487c49181c90be233621a3c33319c20e7c1a1c75301e90cce3a680f4865b471c45f93a8864b0d9c386431b829e09fa18cc68511050c4e2e685d90bae006a188c5e10cc20c4a128c2390151006e00d8250825f006c09741c180360702184c01b133907e600d81f884ef006c13b40b7803602da00bc01b002d041e00d81068113006c04442f7803616d2179c01b2581004600d801085e3006c26441e38036078a16fc01b14110a8e00d95ca853b006c71b429b803624d213fc01b126d099e00d8802849f006c48b41ed8036242a0eec01b135d068600d829a832f006c1b14193803613320b5c01b1305025600d897c810f006c1994071803625ba037c01b235901b600d84ec80d7006c4ae40538036255a028c01b12a900c600d8030809f006c04340258cba58aa011c67903d9006e028801b07820bc200dc095003601bc0368a248037014401180250dc201c400d84b900a6013c03583c1053a0aa432d86770d3501ae028807100a6013c1e082f1053a0b044e289090cd20e8c63b89f280a301bc3aa806f003602542e98753090e008c03580512daa0ef41aa897a812b008c32d8677003612e403880250dc24e9445a402580de006c2e9802500e2008cb8f84f302b20ef41e0896905be2482038c025004616a403885ad2e3e056427983bd078225a4a8a892080e316a4011804f00a2064c0d184f302b20ef41e082f280df01c44b88025140e008c0378a1b0e5e013c02883b305ba18b40ac866a80e308741b983bd14a101be00d821d012a28dc0128a070046093c18c89710782099a02ac6591c3d009600d816b00a20094011804f0a2a068c279897102b20f04a8a8928804b006c03580710b7e13642df89b9004600942df805502b216a40cb82f100de0ed4494406f8046466446290e105e2008c02990df00de0b5c16e853f12e101be1cd90fd0466597446e40558b7e01ba012c04f00a206841d783c1077a16fc00d806b00e2136402a80250a9a171401182a303ba1b8c50d89b900465b6c27080f483bb257c4b6897712ce1b7c94d416b8bb6174c0b541938b52298a04ac06b00aa01c40c9402383ba008c00d80950ba609fc5318a2e84ff008c04a801b139a132c53585d300aa01442ed8539142e15ac2d5827e83bb006c035807109aa1d5404a41938c261362011c74d0e96008a04ac01b00d601c452184d90e8e0872037c7e70035008e011801a80db16f453140458c360b3200dc01b0326025417b8a39008a1d242e38a2b1392196c2d48b3313ed011600d8a4300360bdc3ab819314720c2403685a900de47e40ac82a3008a212c50d406f832616a400d82f7147219dc1d78739118a1d943ab830900da0a8c996406d80da009403785a326ea118c0b281b306321b3c1e9945901fe077473b43098b520c241888b3f075e0c660b291f8862323143b280f52e32266a184c5a914ba011417fc8c50eca4cb2022c6770cb6013c0288b3f0e660ebc37181a102b215f44b6886d00890bde04a801b0ea2026a179c96d2a2a2492178c053009e0e5204ac01b0129093e0b282f2808b28bc1da89248037064c17882ff003616a48d988c910ea1b7c45882f68037064c17882ff0ea60c242e885cd0b52011400d824e808b01bc17885f503260bfc3a9807106121a5430f865b0b5246cc463885f1192219c43a86df0ba2011402780510622225caba966d0d3a1bfc2ce854b063610e42dd89b111aa0c6218dc045009e235c4da84170633289c2538f3e849f196c8d988c710be23244338875118a1b7c022804f00a2476412789a31316234c44b95752cda105c34e92650dfe152c8a0424fa36623148ec89f7236623148ec865b118e217c464886710ea19f436f8045009e0144aba966d2afe1a7493286ff0b3a0aa42a585c10606135cb49824f119d0c260c982f105fe0c242d491b3118a47643aa89f286131d541844311945616ec50843098b7a289217fc7530e9a064c17f85bf142d0bfe1788a730eaa29ac4ff927f13990bc63a982f1138222f44e689c90dae064c17bc5a9135a4a7c2de89b485e30bc44f582f103261d5452b85a90cb62ccc2de8a2085e3064c45e82f105fe1a0c2e685a90ea61d5424382f712fe1b8c39988c910ce196c34196552c560aa44d183031542243a181c3ab2c750bde02a805300de01c417b42ff8ea629ca178c05500a601bc03886fd0eaa0bc417bc6212c590bc62df88bd0b52015402982ff0c2219cc17886fd130e25a41b282f685ff16a436a82f1130e25a434182f78e66231c42f90e912cd0bc61aa80c113fd09fe517870513fd06ee2cb8bcc8327064c1e284f28327013c02882f70326117417f81bb0b5609fc52141bb85fe290c17f8a0703260bdc2d782ff00da0154029805100e205ac17885930ad22bcc376871b037621dc26e86cf21ae0d1c37186df12ed0bc6027805505ee064c17f856b05460bc217fc19305ee0154027805105fe0c0c0b5954d0a86175c178859713fe27dc2d786d727d62582181c055009e285c8c5826b0b4a0bc42cb89d085ff064c17b85ab05fe27fc3aa8b330cb629aa17fc5af08ba013c028827fa2f2138c46291870b06) (ReplayFast.packedGroup 6 0x76c6d681d31c6602c4751844d1e2a510a0e9c5e70bc20bd40e941db9ce601a472482151d46359c0c18e8d2292072e22689f5057a08a437794f883070c842f385e300d239240f887c910221f1c025800d1d32018c2f285e1007610f43b1840709fa3a740be81219c16034c6bc406980d23a8a082c5e50bc214042034069867639cc19f833d0642359c2f385e10306048419f833d1ace1afc0e58201020a39740c1833b1ce6382c06c8069141e3a320e5c1051cba060c19d8e73001a3a6419080630bca178c28585331d22013421c84211046206c3fc911f05da45246d6828d1c1504160988183067639cc19f833d0642359c2f385e1020a04860b0823b11c645247198dad05ea04840e94105867e0cf46b386bf020a076c0e582019d22111c47241db83b63a540f6c0db1c15076e06481250521072e0068e99087201340c1833b1ce6018c6b385e70bc201a4746820b13ea38cc8a480391b5a1dbc17a8d4c80d3003474c8439009a0c8403185e50bc6178401d94a100d21fdc41288190842101c2a3850106c225946d64183867639cc6b381830432086c0828e331cba06f414b81312256076c0f683f4830311dc409400d801a08cc0c08e49067639cc0588219040106061198d67042a08441728e731c663a8c37d85270a5e0cdc0c0845303950b9610a82d19ce653a475142339c160c842f385e3046639240f887c72a4909ce22787828467382c006833b016239cc6d6814f0642087c61787b50fea1a24100c2011c65087e06d80d91d2a397410f827e840356fc75141839ace085410c8e491c660cf419f82e4826b4d746f5400d801a060c705400d826a39cc0a78d67041e086c10a82191cba39247518e3304fe0cf419f9149057a114c0038e951d1a013c529852701ca364c0068d7905a23a420c1d149026a39cc190806305da0d743fa958e826b03e40a780631ace0ce419d8131229239249b684a306d20c2c025807f1d1a1ae471994e92aa600ec1088e951b52382a031c5e70bc6018c705813f028a04e46d68e731b9604d4190833b229239249a8811a826b382c09c8dcb027e36b40a28e73028e3a6409a8d6702f1046e2f385e105da0c2c0e98e32810b44e4709407d810a1d5408d807d010a165c18788bb243e1784330818304022af405a95bd03921872100c8bb15da3294954418392b22f1a042c07d010a060c5e78a93046e19642f091130b2e1cac4598ba303c711741004183810a01f40c1862f15f5060e04281830cb20b6c03e91130c5e165c39588b322fe43fc119815903c62b6417e863715020f0413942fd875e09ceb178aa501821d4c57e41e3ad062af20c1c08500fa18bc5764085823601f404292c31616060c45d830e830719842f08ca51745021603e85970cc2046c2f083a10e5622ec04292c316e63294663408580fa198416d83a10b2e1cac45990ff0466056445c87e91176219c08d80b503c60eac0c1810905fa22840424233ac5200ca0f1d2c30235021632c81c9278e09c203ec079175a046c3308085016a0b3c96183ab00fa2d12042ccfb0cc201e45d6811b016a0eac9618b452b2609cc154807d8082021403e81e3046509ce5d683a10d0108ce1d28bfe82871654257411b8466314c08d8659028622ccb6b41438466050c08d827308ba3112139cc5309c2196434a85e104e632149e68be305b6287c4308b2b0db21b6c63f8c5d065e080c3cb42738ea631ca119c11b12e6046c32c859910164cb208dc143023633ec04383a10b32256456683ab059e19bc33185e10e5622ec459921f2b7a072413991b504662d145a48c9482370d2c08d875519050d2e639811b8236050e2f08b99175a116c2ca866309c22f1c1a585a91262440492a854901ae218c4358543087e12e48bf88372c0614240a1808d2cb21e64410878101460d6426284a9046e21ea1acc69500350d4645d9718828713842ca84010a12050c282434b90d22eb2199c59716c909de376827685770b6c27c4241848241c20fcc36903b227d207ec0fd0231021e043833318a5021e1a18c51010e2c6c0fc835517aa0eec1a58fd50df231343e08c4706ce1b5c1a3870d154e0e8c15d434b83f20d0c628808716360d545ea87c1188e080c6268693186907e61a18c5117161b5c0438b1b068e19dc0fc801706a20d2c62685e3186a4ccc22e85af11925bcc4df8aa7069a1c321a8c347188e0d64b7e41f9810e2c6c1e0834318a20d1c0b28355186a2f540fc8c4706b245e2043c3470cee0d441da8087074e0024553408786a20d8c5ea836704720ed44fa81c906ce0d1c33b865b00122a9c62585e12b7a4d6c4318593219a21ec39c84570b5215b4043801686c708e41da8351068e19dc37183552326545487d8c51119223141ce837d10ce1d94398865b06c62a9c78b81c9055239dc62586cf08aa4a8c4898573002d0d8e8c988c9243e56f46254359918a1d94a8b435197160f941a3427782ca09da1a5c30906aa2f521a3cc4f0eaa03d20bdc3a3046e05ea1a0ca9906aa2b2a00bc0f5002e1d34670401781ea0d1c00b834a84c31d5418940178eaa33743a98cdf0dae0eec39783410dfe150c00b83bb0eaa33743a98cdf06821b5c32d867704c2336c7348ac107464c4cabf88bb0b52219cb3c43418cb622ac45288670eca1e6ca8b87ed05522e941ce836e84c31b5c32d86770e02))))) (q (q (q (ReplayFast.packedGroup 6 0x55da023c517041900f6069801382de35e2006c03b101e382c0068deb1c1620443d980011b9605bc4998d78801b1e7c0008dcb0092018c2f385e5014e03dc39e850b0a2e04743ac8ea11d220c840478d93033e3a2413c80079c92446475140059c9239cc3228e328003003401e8deb000236b473080070a16004c7484001807a37ac0c68d9300023a340028e99087a382c031810510221ecc9d1403d80023a340028e99087a382c01e8dad0a0204149b88096807b000474680051d3210f400680630bca178c2f08e610a16001c748812d103a206c408883f080e03cc27e80e4800f382c00380d901b639740378e94800f003473085330a6a382c0318d670bce17848a482ed0006001c0ba8e33060239cc10c87b90369001670580011d1a00ec0068063029e001458b8deb007a3a840cd8d93008e033404780b0807b053c00680051c1639846d6813301da0004746804b00c617942f185e1086a04342818e9d04e63a5470984a5290e1ec2002ce0b00023a342f285e30bc2142c296852f1d423a4421a812d103a206c40688110f621e2c42c840508d6004c6f5803d1b2601342d9856f000a3a72026ce91094a3a542ed863c807b0334194401380023a3421a85e3025a20347058063031a0a946c9400588d6018c0d78e13019228d474a4001802639740008e9501ba018c002818d031e06447058d931d123a8414291f3017d00160098e5d00023a5406e80631bd60014750819b033a382c6c98e8923e61f7a002c03d1d2200040028e990b52004c70581c11d2a10fc72e80dd00c606d43da88431a6e03ca01ec0011d2a001474c85a9087e018c2f2841d0a22206c41f81c101e500160098e5d00023a5406e800d1ace053c705803d1bd600146d680f91cc24524a1095570a4e05e40038e911ce638cc02684370a7900f60008e950026397400685e5032204040c78d89031a3a84a108e890a16364c74882852a1a1e4401e4005806e382c225814f002639740008e9501ba018c04f8005011e02346c98d7919e2083c8d584370faa3a4204fc0f11c1600dc0008e95001a018c2f385e51c261ec43ac804d009722dc74840019c16004c72e80d900023a640a7800d00c6359c2f385e1009636b407c8e612aae149c0bc91491ce60bb4003821b035e1ee4719404b813e3a4402680131cba03640008e99029e00340318037035e1ec440d87c7297a3a840258133162e02c40168deb039e02346bc404b829e17942f1850b0842108c75180670962012c6c98e4904462a2a04fc0011d3214bc47d401d8bca178c21c801c80033a8c70580131cba00346b3809f0002392404e8e91020604d410d82171ce638cc0de891d129a07a2081cd670bc600dc01c8483020636b47198605005e0af4a214135809a036400680630bca178c8d487630f6e206c210850b1cc230bc6d64103806a2e6c6bc409d87d64e3c246809c8003084c000409f8026397470580d9001a018c6b3806708723a441f5938f091a0274724803f00950276a7a86070386494c0b4404b8bce178c0f7828105063a240cc8d928003036403185e70bc600046c981991d120a040f7803facea06d2000c04b0bce178c14181ef0f8e1f2c3b1878b000202ea009ce0b002600fc739800d020639846d6809f1d320c6c6c4820f044a37ac04e8e32813f004c00681031cc236b4031809f1d3a13fc09a846b091e35e406985fa826b004c07486a711b1027e2a1848b020e027a01fc22b007d040e0098ea3024e01c2072c1071d3901be0a5806980e23a8a009c06f00d2142c7058e951d3210fc06d800d01ca004c49581c081cb3a6470580631b5a4e2c74e810710b901a67058e9501b6003403185e70bca39846d6803700d2364c02380e501da04046f5808f051d03960348d93008e00347308dad006e382c74a806f1d3210fc06d83e11ce6018c90280631ace1dcc7518219042a38cc1058e4880d3382c74a806f1d3210fc03480e1a51e3a42058c5e70bca04cc076828e80df3a540068d67029e112c751822d1ca601bc6c980e51af202c409981030ac902c62f2850b0a5a14bc7508e911a4e1e44a86409d8d4a074a034ce991d2a036c0cd8ea103820a7a006c06300d23924058814d06723a2409a8e8d001a083c1098ea31cba01bc07080e51c16364c6bc828713c900360c18dad006e04d474680b100d23924025800d1d320c8403185e70bc607c43e7809d044e076c72e803f1d2a10fc0f68770807f1124074803e83b702c404e82270642179c2f180691c9207c43e387b1030636b401b81351d1a012c0068e9900c6555474a8449007e382c0738c711af1027619085e70bc601a472481f10f921efc09a8e8d016205340068e990bc238cc04e824b03b610fc74a8ea300e208bc72e801904ae35e20f9c7bf23da1784a9e94e51af211ac3f541db8642179c2f180691c9207c405881830f9e36b401b81351d1a053402580630ee2032414d8ea2830702c40348e490642179c2f185e101f245249c482ed1c6608449a94135816201a472481351b5a03e40c18211271238ca09ac00d1d3210f405883391d1201a4724832100c6179c2f18501020a205c40c87cf0f3a07cc1438d93031a04d2058c0691c92003474c83210bce178c739821503e21f2440881db1b5a02c47468201887a0412058ce7300d2392410a83210bce178c0f887c90f7e) (ReplayFast.packedGroup 6 0xb400e8153000e3a3400984490bce1784002878f001e013c00f82290f9238cc3df81d0800b001403080011b96382c01787b12af9003e00e800500c200b40098e0b001e3a440718d9302a6535c2588ea10b9e2bca017c013000e3a34224802d003a1f3c00f80e31b26022c3e280350002372c0248d670bce17943c3875919de03b413e82832bba392408d81cb04090016016801d000e3a3400984490bca178c017881b0f0e1f1c0028e5d01aa3a8c00f80e31c16364c00794d71d2212c42108ea10a16173c4f74005803a054c0038e8d002611240008dcb0bc60224074827f1a720894002402f805a00d40008dcb0092018c3b180d31c1500b600e81530026083c13f8e5d0436085c73985811c65007600980071d1a00046e58e99001a00b46bc801d1d3a54e474884390076209470587a9014e019a016c00d0026001c74680011b9654f40b78e911c1637ac21c82b9007500762c980a1003a38cc023859301420074719804d000e3a340008dcb1ace179c2f18e73005a3a8ca5c802f07de0fac7619329123a3a440b081cb087200ec4a688231c921f3c427402d800e3a3401694b91d4501360038e8d1ace011c739821b042a3a8c72e8e49297200b41054047a71200e607d8188803b001c74680130892007410b82191cba39cc07482f2803b007475140379266382a00ec0371ce6382c00680350026001c74680011b9601240318d6701a600741778e9106420cac04e8e48806f003401a80071d1a004c22480011b9601240318151049e01c470580c91cba00740d78e9103e61eca01ac0071d1a004c01a8d79091e11242084013800e3a340008dcb1ace178c74a80131d32112c70580db008e00dc01c8035090636b47198d7902a605bc6f5804d241a142c2b28ea30e260af40f0404d8dd61bdc2b240479d2a382c06d80071d1a00046e580630bca0134750805f1b5a03bc0d787b110361e7c5438047289d017e74a8e0b00ca35e402f80071d1a004c74c844b0002372c0a981731d3a11ec28585650e2e3a8a026c04d032a017a032ce951c16017c0038e8d009a05bc6d680011b9603bc0318e130f621e7ca27806f2901013602f8d9300ca36b40008dcb01de382c6c98e95000e3a340318e130f62206c3cf944f0a16038421b804c80cb382c74a806302de05cc6bc8e9d010a544202fce950002372c6f580f700ca364c047805e80cb382c0008dcb1bd63a5406d80071d1a01940468d79241a4d54037c50b01c23a54705806301b6001c74680131d32112c0008dcb009227a4107804b19e23974a2f815505320a5419340658002372c07b80490bce17943ad87b31c1600046e58e9501b655f2009c0131c15017e06880071d1a00046e5804900c6179c2f2875b007e1e84253811f008f34dc748403f8bce179442a40139d2a10fc06d80131b5a018c01f8847001a09ec01e8e9c807f018c3dd81ae807b001c74680011b96018c4128847007603cc74885a529c900360038e8d000200346e540139d2a036c21f80071d1a00046e58063035e1ec440d803b1d225394235928f0a16483407580131bd500ee2f285e30a2e1082006c50b0a2e0382003c5e50bc200340038e99087a08042028dad00be001c74c85e10bca003421e840709fa3a741008dad0002372c2f181731bd603dc01e8e91020e00ea01ed363270a011a01dc00d000e3a641008dad0bca178421e840508d6101c27e8e9d1c1600046e581731bd603dc01d804900c6179c4e984430d32364c2698d791de6023c074875b0eb239743c4876f0ef622641558cee800f382c01f8e950002372c01e8dad01de00342f285e1000e175474e85032a8a01842034007807e3a5422780071ce6055438d8568800f00f46d6800d0002372c2f080651d3a140c336947f103e3a44190832b0a16001a032c06f1af201942358ea301a600f46d680011b9603bc031941715f20bb417a824b279e38ca032c0d3007e3a540008dcb007a36b4077803b00ca10d474889d31b2653ec40a406f807e3a54227869680cb00046e5804900c6289c18a8e5c807f00342f285e11a2a10ec202803d1b5a140c74e84771af200fc0bb8dea807f00f46d68e0b01b600fc73980011b96595c9aa834f1b6500fe0aa85e50bc2003401e8dad1a2a140c74e8ea308a61c748aa403d9d46054c01d803d007e3a540388e5d00ca39cc705821b0002372c06c94c680cf05cc6f54065807e3a542f285e1001a00f420281530e3a099c03280e71d3a11f46bc403f8bc21794006803d007e101202fce95007f11dc23a8d7902fa3a7201ec06700c210ec21a8e951d22382c007c45300c6003c6c980e3007e007a007c15300e2397422980011b9600f41278a4d1ce6003c724403d8bce178c0738d79007a3924141825f03dd00f60738d790002372c031860729e610bc017850b29ea162c190827d038a048a00fc0011b96179c2f18153049e2934739884f1c910036705880f0f3e00046e5800d1d32007c6d6815300be036406d821f007a397474a8e491bd602241498e7280bf382c40887b3000255f46e5404d8bca178c026401f9c16003474c88110f66007c617404d894e107a00fce0b10321e7440b87c50002372c031805f01b2034c06d8e5d1af23a54044810b03d639cc1768e9d03a6124400f8e328097086c168400d9c1620643ce80011b9600346d680ef0a02)) (q (ReplayFast.packedGroup 6 0x197c18480ed1a8212cc6af40eda19a180460a81e30d564cca06ec0ef1a460374b808b4f05b2121c33b8aa1181603b445d921f01e603c468b40ed81ba03b498940f39a36178c06e80ef1a460b6424386772de6327cb98845d04d60b4c68340f1813a4b3416640dd95ae03bc69180ed01ba0b3415b8c0b01e2121c32d9517248e22ec5a7921f10ce0eac73492c30eae09ac1308d1b090e03b468b80558c2e547402a8475214103c60778d23059a0adc60580ed1a2e19849238b4f07765672076c3a1074603b2077c74d013503b606e82cc81cf08e41da8685237d037656b83a705b2121c669809b0e9a0c4c69180e7265a037445982c105960f848668b4f123e464c0458c0b04d6345c4fa80eb839217fa073ccd30b2e166c68395b304d5037604d8cd3074e4cb445d8d17104e037418180eb04d612ec64f40dd99a64cb445990cd1176209c68b83a70972039c07683e3123e09ac1d7808d01b903ae075826b01db10042ff848103925aea075c0b5233a13ec0fd81c907f2466a073c37b06f2064c64f826b1572345a064c2db177101c639192f12d82059435f86c509e20694069882f026501beb22969f019101761d4836713ea072403780030f820ef4493891f002e0f8c154817b15c60174009829d059e09a469a85ff18d2007c028849904c209cc03884710ead01be0378367075227d40e483f9233634d2037c01706ce0ea44fa81c9123e039c69f85932d2234b40468ae302f60aa4156806f07c5039e3aa8d2c81cb3f1c4a28fc081c72cbc0ee4015884e0052023c9ef008d038618396ae816f038416d83a109be087407186db0182039407380ed01e203bc0ac80b701d60cb41c940f18c5218cc89140ef8f5a0e64312910281db0b6c46388c511361d9419840b7875e039c10e850b016d03ae31186670cd2196c06d80eb0e6645e42d4940b17a503ae8ad96490ac5039e07280e30db6038416d83a109be03ac312889b1172231c394859701cd03ae07180e12da24ea2073c3f122f20c8a071c21d0e9a038416d83a10a16038c07382b70dd20fc478c884c81cf30cc5b58c1481c708740718c332c322f848548bf081c7087407082db0742137c28582b70dd202dc1d783c1220a091c5ba40b78e4616f40ee85a125e258640b2802b016e1afc36281a5034e034c09980c30382020c3aa84d481c30b3407180e101cb1d3410e40e3859a038c1aa8b7a81c7038c16683550dae039425e929b16f1039616683550d6e2e02071c72f059a03841aa8b7d16d612f4166835516fa038c5bb96191701038e16683550b3642045bc40e1970e03045d640dd86ca45aa039c563090e04dc12d833300e5036e06d8a9b153e1d343aa8aa515461b8433b80dd0e6623143b28a9916d65c6454e96191529037606d8a9b0b622a5a06dc0db153e1adc54e85971531036e06d8aa501ba2a8c32d8a9f01c22a6c35b8a9d23122a5a070c0db154a03745518a9705fe45e206ec755153d036e3a68a9e81b3029453c40c5878e14fc0fe806d02c6031487b40d580fa2f22069c14f0461034626f82a6819b5a4c664404d8bc61b7c48a837111360132065cc9f190e03045f340c9adb24b540ff89a0817f08dc16d93c907320ebcb3540b7834a069c8a48288812f025c27a900509fe3d7a058c2a902f5029e22d88e724e1027e2aa8559009d02761b382e10df20eecb10409789ea13f42818f62811f058c839408d875a07e4045cf7b0ce202d40c98241054502261df8b328037114c228801a810b04fc8f7404782e2011a039c355181101be1dd8b5c80cf019c576406b91ee319a034c2e303a9019e04d8355153d019660c80650eaa3092032cc1900ca1d346144065983201943a98c2680cb019460c8b832a2e22cc866806718221b5c9998bec80cb2fe432d8c1900ca016430c83a3116643340338c1108be2fb2033c6b700cd01961d48c190cb61a5403488bb117222cc433885f219a01941d783b50ea62c4c61382c10dae5c44894831317da16a46119333273e05ac608406998322fe432d87252e32165c5ee95b31821019e602917917d9019633b87350dc230140328c1116aa2fb2032c6b71831018e1bd8379009d018611589d880bf054c008404d8ffe15dc1cc404b8d2a071a024cd3f00fa3572023c173002100fe0a89606807b0fc400b403b8b32166c00b403780d60f8a01ac2af056246a2017c4ef07ed007e05a801e80270e9c009402d8e1e077a00fc67100a22b1494e401d816a09c4496887d0892014a009c71106ce33b2007c695016d00361ef8e02800f165c6334005828a051c73f4001800e3a640008dcb001a00146d680ef00e61e7c3d887a900c604f47058e9d035e018401e4007800e00146d680131c16003c6bc80d3003a3a440008dcb00c6173c0d78ea10f62146c0fa4007800a004c00f8d93001e001c7468f050c79007e2f285e70002372c0028dad01de00d4024800f1af2022c3ad87a10f121d6400e8e910026018c00f889d290233bc2858415064209f425f81e71c924f14719804b043239740448e72803f00046e580051b5a03bc01a8049001e35e404580cb007d007600f80071d1a0fac0078d7900265344285934908d6007200fc00f024100760008dcb00c603ac01b400f8026001cac08e8c800b001c746801308920014a5f8d78800b00740a98013000a01a472e40059d46) (q (ReplayFast.packedGroup 6 0x58ca00cc1272c61005607380150e9a166c2cb859300323b9469f803f077a1d4c2438055177203241d096e516b24b0c56f8ca90cd2193c34181592afe58bc249405587520b9c1b381c907c6247c154808d02f62b7a01fc74d013100663a696190ea601246418111090d00560738753090e1d341898015007e158c08886d72e3222cc866922704ba0f0400c83a900aa16f4b89807080ab5c6445c88351176209c2438073021e16fc0534019890e030405b8c090d6e006201fc0e7009200fa009c3bd034e06940c481870a4a004c8a44049877a03cc2de8165034a0124132816706ce06aa024c16507561c1c02a403f81ce0ef400a87530626121c3a680490dae00fc6328ca92e32420445c88b31a0a217c86687c1244e2ee45ac83a101260f7407b403f8dae0ef401f833325360e8464e8c412cd60b0a024cd3f1906138428e80eb138500560738753090e03043a696190032005439492a30e4a0e8469891f5007f1b5c199929b193a1f045cf4019890e158c08796c917dd0056459917f1172217c073875306265864243874d077a005413e92c3007e047407b83dd012600642d480ff1a7e331c94691ae8033039c3a98487062658641de827d2586047407b83dd01261d3404f81c1098e04240c981f7123645240c6818500321574249804882130204092815702e2065a04fc0e7077a1d4c24383132c3209f4961811d01ee0f74049874d0a861d040848083024a299c217861f013d04262a184870aca5074229809f9a3a1bfa049c3bd0b7e1454049850d0186027a07bc0c11ff2420c0d887b10f3e201c1dc86d701fe224484f84930a1604c40918fb8807f217c41a83a905ce02441b382e11976072407b82a902f62b5200ac74d002a0ea41b38061123e023200ac3bd117220d44599619090e1d3408f83ab011e02d4b0795f105d2042401f91492c0e582c6e78081234a005407f8d20823f43fc3a68135023a34fc5b98afb198e2f3c34380bf023d04d624386d70e9a433487f922704ba29f45ac806107460ccc58380bf169903fe36b85a9253e32a497f8bb881d70564b17811e81cf03fc6a98135043a039c5e183a901d62d8c1da81371cee0b9c16b86cf183a1b8c20495152b5631bc0ac92ab1a5104deb808ae90d0a08e41da8135039235142f08661254617fc8cd88bb116631bc1fc888122fe433487f90dd0632489c69486ad0d5d03ae10e80e717860df409a8137183a15c41d986e305ba2ba4ad5862b05824b0c69484dd122631bc0758d44826f039c5e183a9043a0df417381c90e1a32ec0588ae881cf04d40738ae912b23512073c2b7183a0e8409a87291166039c5b1821d06e61c3209ac5971a52164c09a8ae90c3222cc86680ff1aa604dcb898d0e826f45e465941358b2e34a42cd8c6f21ba118c2c9929d025b112450681b282431b8417c411f8926574c663411d87420e8c54840918b7e0f1c04840f38b7a03ca083c0d1118d04063a680ff8e92087200ac6fb2d6e10b410486cf002903ee3a88755043903ce0b281a680bf0594b89945900be03fa062c3a105990246170809102621bec29f80c504420dac0d485410a76030c35c40ed888a0fca074c69501d1033609381a4815f1be430440558b425864b0a40058eaa03a467e80f3019a3214b8c88bb243e219c0028afd07560b0405783bb1cd2373c1b382cd07420152057ccfd019a3214b8c88b9186602bc0ac81071a821adc06e80d11abd02be0028afd075633f40668c852e3222e441a88bb104e357c0a180d11a821adc06e400599fa033464297191176219c413859b0eaa121c0748a7114da08dc1d18cc9015e19e422c8a892b32040415a82b30002388c76991ab07ba176c00240cd819a58646a040cd819a03cc9618afd07464c4c45990ff01f60b348bf8cfd017e4b92066c0f325862bf41d1931301f61d54243865b046e22ec67e80b701ba1adc0768d41019a358a07dc0f325862bf41d19313116608dc3aa84870cb60ea400096191a82078c66440f38eaa121c32d80e916ea03cc57e83ab023a3214af880b50312056407d8251059a3dec04581d90039047608e85e11abd047667e8755090e5c644598b750cb656c466440559abe121c02a8d6282370e8c32741138b4a549a014c65b105223ca00cc48f00520062086c739298a45b4043410b95c216f4b6086b7155e2b2c56b90a91575041e0898c84820b16a4053c66709c2029a081d7191152005a080c65d07f903e6170922481a3178406840f7ac1626f4aef40ef91be23141d08cb92376439205cc1310df6145405c8540808b03c453f869501ee03bc3208597265a22cc86690ff01361d3457e9193008a036a077c0f105a62abc07780f115fa29fc34a859b2e32102445980db21fe0116030804481ef2b2c078c0f101de24f40798677001103ce07780f1127a197c5ba8c3307460b7412340e984c21d5a030c3bd06ce0b843e083a905ce249c1f180610eae098451f85f3009e15940c480e90bba064413a8a2881e303c41d187ed1176219c39840f181de2dd433b8009075e0e8c11b86191166433445d87d30cbe03c416680a902b2026cb1780dd22f22cd2078c367075243bc17340ed81361d3445990cd01da33240738601166a0c245f840ed8d6e1d34078823721fe197c07b80f301d903de5ba9233186603ce05f87c1059903c611b86b70e9a) (ReplayFast.packedGroup 6 0x399488987ed117622e4433885f0ba20f5c013865b07ba001485191292ba1004e732815529d20d342a180070e36157caa9941d0aca10cc22585d107ba009c01a838305d20284009815900e2406485081b10f62215c863932d117622e4459882710be45fc186805b0b6e0d7c2dc405b91a2031201ac36705da009c1ee83e1000e00ec80c90a10a6206c43db80870316038402d8e631cc209c479880e5092e096409c8059006a14ac9ad4087800e00ec050923f117622cc41390cd061a032c19a96fd15c901c601d800680d700cc00340498b3e27e2022cb4504c62d42019d375025a4372011c45d0cb6165cb6b803311760564b79800d8bce17946fc909d1c45001e080800d000e31ca006c0730ea6196c003874d005631a402283bd00460e8416d800d04d658bc043815901da00ca006c0070e9a01140119517116643fc45c82db07420c84642865b005631a44d289a909c61b6c16a889b0c66179cb44800101520eac0ae815b15621d843ad88090f660ee40d882ad00190116003915a8047001c5cc8753190a0b9c0e48c7b010e001c9ad95bd0092487c35b88ab21d209aa003c06b000e008c1b383a900e619dc17381c9010e1d4c170802b077a3ddc3fe82a904d61b840228b6b18c2385c9ad402380d61d4c0358023012202e41d082db014a2ca401586d700e22c7a05cc06b018e02440118aff076a1a1408640958dae0d340398f770cb604ea048c06b0b52009c04880b9171d024603585a9004e008c1d082db01220eac00080730cb6545c92388b9163e2ca436b8851010d024616d806b0b52009c011800701222c7c53b85ad023609ac0ac83bd2c5d02461d097012dca2aba011c06b0ea601ac04885a9004e001c01183a3074202542d685af04d61f045c4409595520c945c74023812a001c035809100e6196c01185ad0b5e09ac3e080930e4e310c61f8b89010e0d3445c86d70bc60aea011c06b012216a401389951326319c6318141004630e204ac00700d602442d480730cb619dc1dd8027013a39a44f387ed117622cc43390cd025e09ac8bc85ad1871024604a806b005630e4003875318ce258446488c510ea1d94039951701a62e3c048826a81a7545c4588b8f013a318a04ac007012a0c24069409580d61d4c003806b012a0244069c26b16d6021a04ac06b012a0b3463e83a10dbe13ac03940958dae01c694f808680d70874003806b00e20db41da83a9012a3ddc1d18b2105822aaa038c06b076a001c0388373012b01ac1da83af000e02643f688bb116621d48668095239e09aa04ac7e116420c240758c6c80e30dcc1d0807113cd01ae10e8007012a03bc035826b01322cfc4628765172206dc901932c812b01ac135800723aa00fc62f406b987608743418007001216c407792ef1192487c5c88aab05c20db41d683172e7631aa003c00700d60adc5c8800700d60adc04a80c780562e3a05cc5af1711025603583b30dc6001c07d95ab010d01ae0038b7717b601ac0158bd880d70e845e9846f010d001e0038bdb010e001c3a98be10dae00ac035929b17a5001e04a835507661b8c3a980b922d6196c46280870eca1c940158006817301cc04ac3b305ba1b8c10e809922d6231ca5183a9010e025410e837d123e480c1d980990cee002455581a10b2613744ba40958766090c04c8bc4811b1b5c9fb405788a2015a03fc26f1a590126b48803b010d01165b58c66805716f4013c6b7005607740138049008a54fc6c540458092077401385a1005617740b281a50346517c0638189030a01ec03f80e3011a0eb4022404980560594ab0402b8e465b042d092f10d7e1b1401580490bb900ae015809480930124069402b8056012403980b9026503fe07f865b127a04246a08d6319fa0b742f186e7084a5b5a084c65b01e2501c462876502165b5c084410b95c2005c5ad95152e32056404d811318cd042667a8a8f168503fe32d893d186630542a9916b118a1d94b6b8bfc81f70b6c52a4037878200da076c6350f5901c63868afe80cf2f1c57684f71a9101161e283af07820ef4022807101f65c04a8a815901f60b741aa9407118a1d9432d80ed00ce0d04b6b810a81db1d4c07640fb8cee002406d40718cee002406d835500e21d4c53c40ed81ea196c3a9837d01b6501c4628765118e1b8c1d495ab0e4a5c6456d8593155609dc16f81b300222b449e286c50e2e03b4b45860f15cd01161e280450ea60ef41d7951b184101161de83c104da011433d812b0d010116136804509360ab406080da81ef151c72640f3820e1802075c1e5113d015602a83ad123d039e5c69526802b03ec00a40618d2a018200dc6950035032634a831281731a5474140a785e2005204fc695190102663a88014811b1d3c00a40738eaa0052038c0f114fd01562d2808c803b0eac00e402f88ce00ba00ac0151922015404c807100e6462c2d7845d002a1d4c2438961118a461c04f80a7068e0eac03880152c1e502466840a7802a2b2204fc073002a2b2403885af0ea6121c4b088c91056462c3418015010e19c42df87530e9a0c4c038845d002a021c12d83bd017204c41d592c3011e02d48d282f681330154039868300e216bc3348753090e0e8cabf40738e9a005467d407180e601c4190801500aa1d3412d4073802a0d0a038c015002e00545fd804900ab005407a403f877a)))) (q (q (ReplayFast.packedGroup 6 0x19c405a82ea80234b0c33880b50756000c2c995f103124524b038083010200441ec91a50ba60baa008c0b50082000e2c983ad000600447bd8013003a04540ec808a8023004403840038022164c0019203075a02d433882410026045c08a801d0546076407280a6802702d477740038022164c90180b51dde0eb41be8043123e007c33880b500a212745068003022e00740298305233a19440b081890dda011a008c02b075a164c075971302ca004408a8117075a27bc2b080130312111402180ad005e00c2075c593075a5162024c10100910116080804481d3040407f40e7820203a2072c10102510016080800481c7040452740618202018202ec10100b9011e080804681c30404095407d820201f206cc10104910356080833481a704041f8401182020042068c1011e31033e080893c80f3040403c40cb8202444a063c101114103160808bfe817304044fe40af820230b2052c101130902860808980813f0404650409b8202285204cc1011985025e0808b3681230404606408d82022ef2043c10116b901fe0808d0880ef040469d40758202305a039c101195901ae0808ba280cf0404549406582022a0202fc1011579016e0808ae280af040456c404d82022bda01fc1011a3100f60808cbe806b04045d6403382022b32014c1011929009e0808cf6801704045a240098016009c190800900ca026c04c81010052002c00480271a5a0ecc9018242805304040058009004e34b4014825315b500a6080800b004e0c840048065013634b41d992c316a60264121859301cd002607a8101004e0024371832100520b147674009820200a40048b67047220ec65b40298202165c2708bc5004e0b7400492890dc601f41be80990e1a32dc2598aec804f040400580f5178a009c6078c210b2e02645e68bea804f03d45e280990052009c2cb803316d62f345ce87c1193100ce0808bc50012026432c80d50f82344c1318cb6804f00a40048bc500162edc17381c90bfe001c0138b5301f2079408083a9001634b41b987c11eee33fc15486e11dc20d22014c10100122f1404c865900160bb4014847300fa34b2014c101178a0264a8b88bb243e22e41d082db0016002401480331a5a2d4c090830919fd00ce08083a1178a02641b9800905da196403e845f00ee2cc43868ab6805304041768009178a026432c83730bc200a403e845f10a21b7c6584029801600245a9870d259a2b6a013c2e707764b0cb28400b8202087400580330052002407a8099004e2bb406d8075010e2b42013c101043a0264005803300520e8c0138c2118060afc37088b3219a00f2013c1010746002407a8029004e034449c402791721862005c035043a040401980290e46002437782a119f2002c0b283bd02da00fc2d1846303665b0402f80270d9e395404f85a907be02841a283910336509c3fd82db057e22ec3e9804d046e0732026c10100660364576403f807e03d2005c03300120a8467c80f50016489436781b3000e100402d400b801200cc150831f009a0f7c37783730dfa0c84391816500ce0fe420080070b4606ccadd86bf0d9e4ebc44a80fd068a3de404b81850336002c02b8ce92772385427e86e480cf00cc1508cf900b71ddc004404d820200a400880f50012168c00384010b260dcc01980670cee3ddc154964e806703d4019803f800e09340044029801213a40b281b32e2645ec00385930c7e115c329821d01ea100401f8277013200a41d595ed06a100a6080806719f200a41ab8bea8013013402d821d0132196c039806b05da01fc67c8727116643fc866867700b2002495783af02b2228c6859179195d013602d821d0132196c039806b05da01fc67c8727116643fc86688bb10ce19dc02c8d2505b611cc11b8009255e5bf45af83af2e46342c097804d1a8501fe039805b043a0264035865b06e611cc3868b5e80e7016c10e86ef06e60ef45df83a905ce1f047ea8f7722560aa402d821d0dde3f540f2806b0582342c5af86e1076a08e48a685b1195d01ae0808d4880b7016c10e4065820201fa01ec1010cee45ac399803d0b620d6a02dc05b00ca04046a482b7177d016e0808003013203d46a480650cee1b8c02d86ed00d6090c2c985970b36349400381ad11b6298416b81590b522a84067956880d704041d98d4880b703d404c8d0b020235245b58d2509be1b8c33b82dd07662a8431580590b3601aa01ec3b3180500d604c821c805b2ad42cb8ab2804f06240c283a90059004e00980732949004e73280130e3603a2009c71b00260554a74834d0a86157caa9941d0aca112c31c95e7016a00d41d48367007a19dc1b2805b06aa019406d87f3277a1bfc1f482370b5222ac12a8455004e425c85090910ada1284191405b81ba004c0aa85650c72554c22595e7006a00f41b380b500b6016406d80f30681021e083940680b700d41d4855f1cca53a42e880271e320e8c851403d8abe399400280b529d205547878367075250742af8e65069a150c02d928b0c1a1b1c36286d522561c0c18e88a502de1d9459187ed007a5b5c527405b980e1c0c452876502561fb201ac1550aca004c31c80b50abe3994a748543006a174432d834d004e0f7402d8207018a02f404696d680b71fb485188b91e32217c468403582aa5074a7495530026159422595e7070602bc31c80b50abe) (q (ReplayFast.packedGroup 5 0xd40d883531c0d0096004802b020622ec4338024801b004c002800901b20354063802b0cb608e400680c1074a0ec400b80350c921174071800306222bba006c013000a002406c80d50056196c05080a500ea0314b6b8597117622cc652917f001a57fa00ec0d3002d00360ac80e70019004e002801311664334b8885a91172217c45d88670dae19dc004865b2cf2164c002801311664334b8885a91172217c45d88670dae19dc004865b27f6011cb3c4019813a0182009c0050fda0e8c1aa839d265a00642cb88a9000e004406d8013070e02f43e08abf01562aca00cc0050fda0e8c1aa932d0dae00240158103002e001c008820701b61f041738acf039203dc02c40138012001404a8904800b0024002801301ba006400e82cd016e0adc5fe401d803a006400980dd001200ac32d8725187a22cc1458c14803b00640098009005619dc32d800301a200dc0168acb16662b8200cc01301ba1b84004802b0cee196c00c83a905ce0d9c0e48f770552034439988c50eca00740bd932d2cca2b2a00ec0030e49006606e86e1059a0e8406894008027002433b8013073a0ea41d587ed059a46ec0184013801200ac33b865b00260b3423982db27520e8415b88bb117222cc3f490ff006200640738867104e00ac017813101260074961834d1ff23ee400382fb0fde0212018c2b7074200ac01880bf15962b842378aba806300dc06d4013801200ac33b87c1006e004c02980e7011d004e33b800900561f0401b85bf01ce004c003803b009600c41f0837b06f20f5cb228043037e030c027923f0aaa22ec1ac88670972057a021c7c105da033c074905320023acc0d887b30f7e010c0dc81d7111e40aa021c6f700da0b240bf954280631f042df802b123e1c3402180e9006201b44d086f7139e091201bcaa1074600665fe8c1508de2fc2009c00900a2004c08b801880270024028891f0f8216fc015801306b2064c2638069006e00c403680e9084e4fba009c0e7001200ac2ed8555006e004c078805395962b840dd8aba80a3039c3e085bf07c20dec1bc819306b20c0c2aa80631d7202cc0ac82c701e229fca8a80da80972b848c58aba808f150c0074041ae3222cc8bf88b9106a22ec413859b020a432201cc01f000e040c45d802f90ce209c00f800707560ef4064802f0312061ca2f8a82805f0eac01d865b0496056401783a101523fe411e81b10fde1ec43d9878723da02ec0518f4d1e42037cb69402f960249c4581401f8756169405a95f10312581c041807b00265b4c2e9886e803b01c4008c0b50756164c00880390315004605a83ab0b26062c00a801100060464041804b0027) (ReplayFast.packedGroup 4 0x64065800b011a016c05f807f21d2005a005c013001200ac00680111176219c007802100161cc401940218b2e003c00c801300fa002406580050056003400888b321fe45fc45c88351176219c3e983bd0cb6031c01280270046025c035809f046a008416d86db05aa4b2c06b81808047012432d8263008a026c3bc80230b4a001a013d62f017e0564aff806a804b019402f80672852098c012400f8012004c015800d002222cc8bf83bd0cb6003c02f803308ba098caec8025acd6015a007c00900260064065800d009200140158011117222cc1de865b046e009400e936b2196080c18484472b9e003c03c8ca3013e026c33c8022804b178c36c96cb00d61184014401d804e022404c4019800a00240158013001a004445c885f1176219c1de865b07520d9c173801922523ddc0e480b10099004632d87ed265a0044065805d2dae038a008c0030022001c2cc93a90119006e01e95eb007d003600980090056007400683c100260024002865b01aa19e422e80252dae03045998263117622cc2d4809110ea219c8bf969f2c8a0524aec80af02b21a3c03781a7019a006c75780c3149a08fa012c013000a003406a845d0cf2012432d80c501720b7401280072586038401987ed046e046c45d888102b605742f285e700021d741d483dd0f6a))) (q (ReplayFast.packedGroup 2 0x3400888b30cb609f400f800708b6287c000800f001209f4005800d003e001c00983ab074200d40738040801f0014004802b0026003400888bb10ce22e442f83bd0cb6002c1d591291166017403b808d1cd20e84043800104a20564b0780072b6201ca005c005001200ac009800d002222cc87f88b910be) (q (ReplayFast.packedGroup 1 0x724003935b00350006000800f000a00240158013001a004445d88671172217c1de865b00160eac89480391cd20072000c00f00160eac004802b0026) (ReplayFast.packedGroup 0 0x540008753001100060048013001a002c00780010f820d9c173800300aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37330 : (runProg 6 (evenMask 217) (s37330,get4 s37330 0) p37330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h29 h48 h52 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z7457 u80 80),(R u1 Z4 1)⟩,⟨Z958,Z4590,Z958,Z958⟩,⟨Z1729,Z5473,Z1729,Z1729⟩,⟨Z2645,(R Z6298 u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z171 68),Z3806,Z7736,(R u68 Z171 68)⟩,⟨Z1134,Z5072,Z1134,Z1134⟩,⟨Z1946,Z5702,Z1946,Z1946⟩,⟨(R u53 Z2819 53),Z6514,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4170,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5198 u106 106),Z1317,Z1317⟩,⟨Z2151,(R Z5790 u114 114),Z2151,Z2151⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),Z6760,(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4365,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1439 96),(R Z5320 u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2320 u61 61),Z6006,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3376,Z7129,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7510 u52 52),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4632,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z5493 u48 48),Z1789,Z1789⟩,⟨(R Z2718 u114 114),(R Z6330 u80 80),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z228,Z3854,(R Z7764 u52 52),Z228⟩,⟨Z1178,(R Z5096 u114 114),Z1178,Z1178⟩,⟨Z1978,(R Z5724 u103 103),Z1978,Z1978⟩,⟨(R u128 Z2902 128),Z6557,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z517,Z4220,Z517,Z517⟩,⟨Z1341,(R Z5251 u48 48),Z1341,Z1341⟩,⟨Z2213,Z5813,Z2213,Z2213⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6844,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4502,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5370 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u78 Z2378 78),(R Z6109 u80 80),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3424,(R (R Z7200 u52 52) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,Z7601,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4671 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R Z5659 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6386,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3880,Z7837,(R Z307 u15 15)⟩,⟨(R u96 Z1210 96),(R Z5149 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2046,(R Z5744 u103 103),Z2046,Z2046⟩,⟨(R u121 Z2934 121),(R Z6622 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4284,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,(R Z5273 u106 106),Z1388,Z1388⟩,⟨Z2241,Z5836,Z2241,Z2241⟩,⟨(R u128 Z3246 128),Z6964,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4536 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5398 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u79 Z2437 79),(R Z6164 u52 52),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3491,Z7268,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,Z7678,(R u4 Z154 4)⟩,⟨Z1101,Z4710,Z1101,Z1101⟩,⟨(R u117 Z1903 117),(R Z5681 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6458,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),Z4127,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),Z5169,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z5767 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),Z6678,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4329 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1418,(R Z5293 u48 48),Z1418,Z1418⟩,⟨(R Z2290 u106 106),Z5865,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3325,(R Z7076 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4566 u106 106) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5451,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6234 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R (R Z7409 u52 52) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3611,(R (R Z7466 u52 52) u80 80),(R u1 Z10 1)⟩,⟨Z967,(R Z4598 u114 114),Z967,Z967⟩,⟨Z1739,Z5477,Z1739,Z1739⟩,⟨Z2660,(R Z6306 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z175,Z3826,Z7744,Z175⟩,⟨Z1151,Z5079,Z1151,Z1151⟩,⟨Z1950,(R (R Z5709 u103 103) u106 106),Z1950,Z1950⟩,⟨(R u117 Z2833 117),Z6533,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,Z4176,Z440,Z440⟩,⟨Z1326,Z5205,Z1326,Z1326⟩,⟨(R Z2161 u58 58),Z5795,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u128 Z3085 128),(R Z6787 u80 80),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4470 u103 103),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u29 Z1453 29),(R Z5352 u103 103),(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨Z3384,Z7139,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z7533,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z4639,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1813 u103 103),(R Z5498 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),(R (R Z6342 u52 52) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3861,Z7787,(R Z253 u14 14)⟩,⟨Z1182,Z5130,Z1182,Z1182⟩,⟨Z1985,(R Z5728 u103 103),Z1985,Z1985⟩,⟨Z2908,Z6574,Z2908,Z2908⟩⟩,⟨⟨Z529,(R Z4228 u48 48),Z529,Z529⟩,⟨Z1347,Z5255,Z1347,Z1347⟩,⟨Z2220,(R Z5819 u48 48),Z2220,Z2220⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z6861 u52 52),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4511,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5378 u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2401,Z6122,Z2401,Z2401⟩,⟨Z3430,Z7232,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,Z7639,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u93 93),(R Z4675 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u68 Z1857 68),(R (R Z5665 u48 48) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6409,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R u96 Z1217 96),(R Z5153 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2068,(R Z5751 u103 103),Z2068,Z2068⟩,⟨(R u121 Z2939 121),Z6642,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4288 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R Z5278 u48 48),Z1392,Z1392⟩,⟨Z2250,(R (R Z5842 u48 48) u114 114),Z2250,Z2250⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6978,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z864,(R Z4544 u103 103),Z864,Z864⟩,⟨Z1597,(R Z5407 u114 114),Z1597,Z1597⟩,⟨(R u79 Z2446 79),Z6190,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3500,Z7287,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,Z7693,(R u4 Z158 4)⟩,⟨Z1115,Z4719,Z1115,Z1115⟩,⟨(R u117 Z1917 117),Z5686,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6473,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4150 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),(R Z5174 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R (R Z5771 u48 48) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3015 57),(R Z6696 u52 52),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4336,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1422,(R Z5298 u114 114),Z1422,Z1422⟩,⟨(R Z2294 u106 106),Z5958,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩,⟨⟨Z924,(R Z4571 u106 106),Z924,Z924⟩,⟨(R u1 Z1666 1),(R Z5456 u103 103),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6250,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,(R Z7428 u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R (R Z7477 u52 52) u80 80),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4612,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5482 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2665,(R Z6314 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R Z7752 u52 52),(R u65 Z202 65)⟩,⟨Z1158,Z5084,Z1158,Z1158⟩,⟨Z1965,(R (R Z5713 u103 103) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2847 117),Z6541,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4186,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1331,(R Z5215 u48 48),Z1331,Z1331⟩,⟨Z2194,(R Z5799 u48 48),Z2194,Z2194⟩,⟨(R u128 Z3091 128),Z6803,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4480,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u29 Z1464 29),(R Z5356 u48 48),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨Z3390,Z7167,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7574,(R u65 Z34 65)⟩,⟨Z1018,(R (R Z4651 u48 48) u114 114),Z1018,Z1018⟩,⟨(R Z1817 u103 103),Z5505,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),Z6358,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R Z7806 u52 52),(R u78 Z268 78)⟩,⟨Z1192,Z5137,Z1192,Z1192⟩,⟨Z1995,(R (R Z5733 u48 48) u103 103),Z1995,Z1995⟩,⟨(R u57 Z2926 57),Z6582,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4242,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1364,(R (R Z5261 u48 48) u103 103),Z1364,Z1364⟩,⟨Z2225,(R Z5824 u114 114),Z2225,Z2225⟩,⟨Z3231,(R Z6879 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4520 u103 103),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u29 Z1564 29),Z5386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2418,Z6134,Z2418,Z2418⟩,⟨Z3469,Z7242,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7655,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,(R Z4690 u114 114),Z1081,Z1081⟩,⟨(R u68 Z1863 68),(R Z5669 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6422,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3915,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),(R Z5158 u48 48),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2077 u103 103),(R Z5757 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4295,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1397,Z5284,Z1397,Z1397⟩,⟨(R Z2267 u48 48),(R Z5847 u48 48),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7018,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z887,(R Z4556 u106 106),Z887,Z887⟩,⟨(R u96 Z1634 96),Z5416,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u128 Z2486 128),Z6206,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3527,Z7357,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,Z7707,(R u68 Z163 68)⟩,⟨Z1123,Z4727,Z1123,Z1123⟩,⟨Z1931,(R Z5690 u48 48),Z1931,Z1931⟩,⟨(R u117 Z2789 117),(R Z6486 u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R Z5179 u114 114),Z1299,Z1299⟩,⟨(R u121 Z2128 121),(R (R Z5776 u106 106) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),Z6719,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4344 u48 48),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1426 96),Z5307,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2302,Z5974,Z2302,Z2302⟩,⟨Z3352,Z7113,Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z4575 u106 106),Z941,Z941⟩,⟨(R u65 Z1698 65),(R Z5461 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6262,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3579,(R Z7438 u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7484 u52 52) u80 80),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4622 u48 48),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1773,(R (R Z5488 u48 48) u114 114),Z1773,Z1773⟩,⟨(R Z2714 u114 114),(R Z6322 u80 80),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3835,Z7759,(R u65 Z212 65)⟩,⟨Z1163,(R Z5092 u106 106),Z1163,Z1163⟩,⟨Z1973,(R (R Z5718 u48 48) u103 103),Z1973,Z1973⟩,⟨(R (R Z2881 u52 52) u64 64),Z6549,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4206,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z5221,Z1337,Z1337⟩,⟨Z2202,(R Z5806 u114 114),Z2202,Z2202⟩,⟨(R u128 Z3096 128),Z6823,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4487 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5362,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u62 Z2356 62),Z6074,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,(R Z7191 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R Z7586 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z4660 u48 48),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u4 Z1827 4),(R Z5655 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6370,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3876,(R Z7821 u52 52),Z281⟩,⟨Z1205,(R (R Z5142 u103 103) u114 114),Z1205,Z1205⟩,⟨Z2030,(R (R Z5738 u103 103) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z6606,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4266,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R Z5268 u106 106),Z1373,Z1373⟩,⟨Z2237,Z5829,Z2237,Z2237⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6935 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z811,(R (R Z4528 u48 48) u103 103),Z811,Z811⟩,⟨(R (R Z1578 u15 15) u32 32),Z5393,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6150,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3473,Z7253,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3753,Z7669,(R u4 Z144 4)⟩,⟨Z1090,Z4698,Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z5676,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),(R Z6442 u52 52),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3954,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),Z5164,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u103 103),(R (R Z5762 u106 106) u114 114),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z3001 57),(R Z6666 u52 52),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,Z4311,Z599,Z599⟩,⟨Z1409,Z5288,Z1409,Z1409⟩,⟨Z2275,(R Z5856 u114 114),Z2275,Z2275⟩,⟨Z3317,(R Z7038 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z901,(R (R Z4562 u48 48) u106 106),Z901,Z901⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5446,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2494 128),Z6218,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3540,(R Z7386 u52 52),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3792,Z7723,(R u68 Z167 68)⟩,⟨Z1127,(R Z5066 u48 48),Z1127,Z1127⟩,⟨Z1938,(R Z5695 u114 114),Z1938,Z1938⟩,⟨(R u53 Z2809 53),Z6502,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4165 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1310 u58 58),Z5187,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2140,(R Z5783 u106 106),Z2140,Z2140⟩,⟨(R u121 Z3040 121),Z6736,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4354,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1431 96),(R Z5316 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2313,Z5989,Z2313,Z2313⟩,⟨Z3359,Z7120,Z3359,Z3359⟩⟩,⟨⟨Z950,(R Z4585 u106 106),Z950,Z950⟩,⟨Z1712,(R (R Z5467 u106 106) u114 114),Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6277,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3586,(R Z7449 u80 80),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R (R Z7459 u52 52) u80 80),(R u1 Z7 1)⟩,⟨Z961,Z4592,Z961,Z961⟩,⟨Z1734,(R Z5474 u48 48),Z1734,Z1734⟩,⟨Z2646,(R Z6301 u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z172 68),Z3808,Z7737,(R u68 Z172 68)⟩,⟨Z1135,Z5076,Z1135,Z1135⟩,⟨Z1947,Z5704,Z1947,Z1947⟩,⟨(R u53 Z2820 53),Z6517,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4171,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,Z5200,Z1319,Z1319⟩,⟨Z2154,Z5791,Z2154,Z2154⟩,⟨(R (R Z3075 u58 58) u64 64),Z6772,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4366,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1444,(R Z5321 u114 114),Z1444,Z1444⟩,⟨(R Z2321 u61 61),Z6010,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,Z7132,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7516,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4634,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1791,(R Z5494 u114 114),Z1791,Z1791⟩,⟨(R u53 Z2721 53),(R Z6333 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3858,(R Z7766 u52 52),(R Z249 u14 14)⟩,⟨Z1179,Z5098,Z1179,Z1179⟩,⟨Z1979,(R (R Z5725 u48 48) u103 103),Z1979,Z1979⟩,⟨(R u128 Z2903 128),(R Z6561 u52 52),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z518 u15 15),Z4222,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1342,(R Z5252 u114 114),Z1342,Z1342⟩,⟨Z2216,Z5815,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6845,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4504,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5372 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u78 Z2383 78),(R Z6110 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3425,Z7209,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,Z7619,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4672 u48 48),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R Z5660 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R Z6394 u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3881,(R Z7838 u52 52),(R u79 Z315 79)⟩,⟨Z1212,(R (R Z5150 u48 48) u106 106),Z1212,Z1212⟩,⟨(R Z2052 u48 48),(R Z5746 u103 103),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2936 121),Z6630,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4285 u48 48),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,(R Z5274 u106 106),Z1389,Z1389⟩,⟨Z2242,(R (R Z5838 u48 48) u114 114),Z2242,Z2242⟩,⟨(R u128 Z3247 128),Z6967,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4538 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1588 96),(R Z5399 u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,(R Z6174 u80 80),Z2439,Z2439⟩,⟨Z3493,Z7272,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,Z7682,(R u4 Z155 4)⟩,⟨Z1103,Z4712,Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z5682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z6462,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4130,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5171,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R (R (R Z5768 u48 48) u106 106) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z6682 u52 52),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4330 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1419 u32 32),(R Z5294 u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2291 u106 106),Z5867,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3327,(R Z7077 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4567 u106 106) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5453,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,(R Z7416 u80 80),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7470 u80 80),(R u1 Z11 1)⟩,⟨Z968,(R Z4600 u114 114),Z968,Z968⟩,⟨(R Z1760 u106 106),Z5478,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R Z6309 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3827,Z7745,(R u1 Z176 1)⟩,⟨Z1152,Z5080,Z1152,Z1152⟩,⟨Z1961,(R (R (R Z5710 u48 48) u103 103) u106 106),Z1961,Z1961⟩,⟨(R u117 Z2836 117),Z6534,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4178,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1328,Z5207,Z1328,Z1328⟩,⟨Z2189,(R (R Z5796 u48 48) u114 114),Z2189,Z2189⟩,⟨Z3086,(R Z6789 u80 80),Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4472 u103 103),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u29 Z1455 29),(R Z5353 u106 106),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2344,(R Z6041 u80 80),Z2344,Z2344⟩,⟨Z3385,Z7140,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7535,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4640,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1814 u103 103),Z5500,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2726 53),(R (R Z6344 u52 52) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3862,Z7791,(R Z254 u14 14)⟩,⟨Z1183,(R Z5131 u48 48),Z1183,Z1183⟩,⟨Z1986,(R Z5729 u103 103),Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z6577,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4230 u114 114),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1349,Z5257,Z1349,Z1349⟩,⟨Z2221,(R Z5820 u48 48),Z2221,Z2221⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6872 u52 52),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4514 u103 103) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5379 u106 106),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2412,Z6126,Z2412,Z2412⟩,⟨Z3441,Z7234,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R Z7641 u52 52),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z4678 u114 114),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R (R Z5666 u106 106) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6410,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R Z5154 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2070,(R Z5753 u106 106),Z2070,Z2070⟩,⟨(R u121 Z2942 121),(R Z6646 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4291 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R Z5279 u114 114),Z1393,Z1393⟩,⟨Z2256,(R Z5843 u48 48),Z2256,Z2256⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6980 u52 52),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z877,(R Z4550 u103 103),Z877,Z877⟩,⟨(R u79 Z1598 79),Z5411,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2448 u103 103),Z6193,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3501,(R Z7288 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,Z7694,(R u68 Z160 68)⟩,⟨Z1116,Z4720,Z1116,Z1116⟩,⟨Z1924,(R (R Z5687 u48 48) u114 114),Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6474,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4151 u106 106),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1282 u93 93),(R Z5175 u48 48),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2123 121),(R (R Z5773 u48 48) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3027 121),(R Z6702 u52 52),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4338,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1423,(R Z5300 u114 114),Z1423,Z1423⟩,⟨Z2295,Z5966,Z2295,Z2295⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩,⟨⟨Z935,(R Z4572 u106 106),Z935,Z935⟩,⟨(R u65 Z1689 65),(R (R Z5457 u48 48) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6253,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3568,(R Z7430 u80 80),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7479 u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4618,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨Z2697,(R Z6317 u80 80),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z206 65),Z3831,Z7754,(R u65 Z206 65)⟩,⟨Z1160,Z5087,Z1160,Z1160⟩,⟨Z1968,(R (R Z5714 u103 103) u106 106),Z1968,Z1968⟩,⟨(R Z2857 u103 103),Z6542,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z467 78),Z4190,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1334,(R Z5216 u114 114),Z1334,Z1334⟩,⟨Z2195,(R Z5801 u48 48),Z2195,Z2195⟩,⟨Z3092,Z6811,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z745 79),Z4481,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5358,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2348,Z6061,Z2348,Z2348⟩,⟨Z3412,(R Z7168 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7576 u52 52),Z35⟩,⟨Z1023,(R (R Z4652 u48 48) u114 114),Z1023,Z1023⟩,⟨Z1818,Z5507,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6361,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R Z7810 u52 52),(R u78 Z269 78)⟩,⟨Z1195,(R (R Z5138 u103 103) u106 106),Z1195,Z1195⟩,⟨Z2000,(R (R Z5734 u48 48) u103 103),Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z6588,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,Z4250,Z543,Z543⟩,⟨Z1365,(R (R Z5262 u103 103) u114 114),Z1365,Z1365⟩,⟨Z2230,(R Z5825 u114 114),Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),Z6889,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4522 u103 103),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u29 Z1566 29),Z5387,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6138,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3470,Z7244,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,Z7656,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z4692 u114 114),Z1082,Z1082⟩,⟨(R u68 Z1864 68),(R Z5671 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6426,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3926,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),(R Z5159 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2078 u103 103),(R Z5758 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2976 121),Z6657,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4298,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1398,(R Z5285 u48 48),Z1398,Z1398⟩,⟨(R Z2268 u48 48),(R Z5849 u48 48),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7020 u52 52),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z888,(R Z4558 u106 106),Z888,Z888⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5443 u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2488 128),Z6210,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3531,Z7358,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,Z7708,(R u68 Z164 68)⟩,⟨Z1124,Z4728,Z1124,Z1124⟩,⟨Z1933,(R Z5692 u48 48),Z1933,Z1933⟩,⟨Z2806,Z6493,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z395 1),(R Z4162 u48 48),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1300,(R Z5180 u114 114),Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R (R Z5778 u106 106) u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3037 121),Z6721,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4345 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1427 96),Z5309,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2304,Z5978,Z2304,Z2304⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩,⟨⟨Z943,(R Z4576 u106 106),Z943,Z943⟩,⟨(R u65 Z1700 65),(R Z5463 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u58 58),Z6270,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3582,(R Z7440 u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7499 u52 52),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z4624 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z5489 u48 48),Z1782,Z1782⟩,⟨(R Z2715 u114 114),(R Z6325 u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3837,Z7760,(R u65 Z213 65)⟩,⟨Z1174,Z5093,Z1174,Z1174⟩,⟨Z1974,(R (R Z5719 u103 103) u114 114),Z1974,Z1974⟩,⟨(R Z2883 u64 64),Z6550,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,(R Z4210 u103 103),Z493,Z493⟩,⟨Z1338,(R Z5248 u106 106),Z1338,Z1338⟩,⟨Z2207,Z5808,Z2207,Z2207⟩,⟨(R u128 Z3097 128),Z6825,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4488 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5365 u103 103),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u62 Z2365 62),Z6078,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3418,(R Z7196 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,Z7588,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z4662 u48 48),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u4 Z1831 4),(R (R Z5656 u48 48) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6374,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3877,Z7827,(R Z302 u15 15)⟩,⟨(R Z1206 u32 32),(R Z5145 u103 103),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2033,(R (R Z5739 u103 103) u114 114),Z2033,Z2033⟩,⟨(R u121 Z2931 121),Z6610,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4270 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,(R Z5269 u106 106),Z1375,Z1375⟩,⟨Z2238,Z5831,Z2238,Z2238⟩,⟨(R Z3237 u61 61),(R Z6940 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4530 u103 103) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1584 96),Z5394,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2428,Z6154,Z2428,Z2428⟩,⟨Z3475,Z7254,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3754,(R Z7671 u52 52),(R u4 Z145 4)⟩,⟨Z1093,Z4705,Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z5677,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6450,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z352 4),Z4122,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5165 u48 48),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2082,(R Z5763 u106 106),Z2082,Z2082⟩,⟨(R u57 Z3002 57),(R Z6668 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u29 Z618 29),Z4322,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1410,Z5289,Z1410,Z1410⟩,⟨Z2276,(R Z5857 u114 114),Z2276,Z2276⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨Z911,(R (R Z4563 u48 48) u106 106),Z911,Z911⟩,⟨(R u96 Z1643 96),(R Z5447 u48 48),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2497 128),Z6222,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3543,Z7388,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7725 u52 52),(R u68 Z168 68)⟩,⟨Z1128,(R Z5067 u114 114),Z1128,Z1128⟩,⟨Z1939,(R Z5697 u114 114),Z1939,Z1939⟩,⟨(R u53 Z2810 53),Z6510,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4166 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1311 u58 58),Z5189,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2141,(R Z5785 u106 106),Z2141,Z2141⟩,⟨(R u121 Z3041 121),(R Z6749 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4356,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1432 96),(R Z5317 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2316 u61 61),Z5990,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3372,Z7123,Z3372,Z3372⟩⟩,⟨⟨Z952,(R Z4586 u106 106),Z952,Z952⟩,⟨Z1718,(R Z5469 u106 106),Z1718,Z1718⟩,⟨(R Z2636 u52 52),Z6278,(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3589,(R Z7450 u80 80),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7463 u80 80),(R u1 Z8 1)⟩,⟨Z964,(R Z4594 u48 48),Z964,Z964⟩,⟨Z1735,(R Z5475 u114 114),Z1735,Z1735⟩,⟨Z2648,(R Z6302 u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z173 68),Z3809,Z7738,(R u68 Z173 68)⟩,⟨Z1137,(R Z5077 u103 103),Z1137,Z1137⟩,⟨Z1948,Z5706,Z1948,Z1948⟩,⟨(R u53 Z2821 53),Z6518,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4174,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R Z5201 u48 48),Z1322,Z1322⟩,⟨(R Z2157 u58 58),Z5792,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),(R Z6781 u80 80),(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4367,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u29 Z1448 29),Z5324,(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨Z2325,Z6014,Z2325,Z2325⟩,⟨Z3380,Z7133,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7520 u52 52),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4636,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1799,(R Z5495 u114 114),Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z6334 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3859,Z7778,(R Z250 u14 14)⟩,⟨Z1180,Z5101,Z1180,Z1180⟩,⟨Z1982,(R (R Z5726 u103 103) u114 114),Z1982,Z1982⟩,⟨Z2904,(R Z6562 u52 52),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z525 79),Z4224,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1343,Z5253,Z1343,Z1343⟩,⟨Z2217,(R (R Z5817 u48 48) u114 114),Z2217,Z2217⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z6850,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4509,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u62 Z1518 62),(R Z5374 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u78 Z2389 78),Z6114,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3427,Z7217,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7627,Z88⟩,⟨(R u117 Z1062 117),(R Z4673 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z5662 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6402,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3882,Z7843,(R u79 Z321 79)⟩,⟨(R u96 Z1213 96),(R (R Z5151 u106 106) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2055 u48 48),(R Z5747 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2937 121),Z6634,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4286 u48 48),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,(R Z5276 u106 106),Z1390,Z1390⟩,⟨Z2244,(R (R Z5839 u48 48) u114 114),Z2244,Z2244⟩,⟨Z3263,Z6973,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z851 65),(R Z4540 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5400 u48 48),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u79 Z2440 79),Z6182,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3495,Z7274,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,(R Z7685 u52 52),(R u4 Z156 4)⟩,⟨Z1113,Z4717,Z1113,Z1113⟩,⟨(R u117 Z1907 117),Z5683,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z6466,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4146 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5172 u48 48) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),(R (R Z5769 u48 48) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3013 57),Z6689,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4331 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1420 u32 32),(R Z5295 u48 48),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u106 106),Z5870,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3331,(R Z7078 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z917,(R Z4569 u106 106),Z917,Z917⟩,⟨Z1659,(R (R Z5454 u103 103) u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6242,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3550,(R Z7419 u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7472 u52 52) u80 80),(R u1 Z12 1)⟩,⟨Z969,Z4602,Z969,Z969⟩,⟨(R (R Z1762 u106 106) u114 114),Z5480,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2662,(R Z6310 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3828,Z7750,(R u1 Z180 1)⟩,⟨Z1155,(R Z5081 u48 48),Z1155,Z1155⟩,⟨Z1962,(R (R (R Z5711 u103 103) u106 106) u114 114),Z1962,Z1962⟩,⟨(R u117 Z2843 117),Z6537,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4179,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1329,(R Z5212 u106 106),Z1329,Z1329⟩,⟨Z2190,(R Z5797 u48 48),Z2190,Z2190⟩,⟨Z3088,(R (R Z6791 u52 52) u80 80),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z742 79),(R Z4475 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u29 Z1458 29),Z5354,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2345,(R Z6042 u80 80),Z2345,Z2345⟩,⟨Z3386,Z7141,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7555 u52 52),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4646,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6350,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3863,(R Z7792 u52 52),(R u78 Z262 78)⟩,⟨Z1186,(R Z5132 u114 114),Z1186,Z1186⟩,⟨Z1988,(R Z5731 u103 103),Z1988,Z1988⟩,⟨(R u57 Z2921 57),Z6578,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4233,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1358,(R (R Z5258 u103 103) u106 106),Z1358,Z1358⟩,⟨Z2222,(R Z5822 u48 48),Z2222,Z2222⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),(R Z6876 u52 52),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4516 u103 103) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R Z5381 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2413,Z6129,Z2413,Z2413⟩,⟨Z3445,(R Z7236 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,Z7649,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R Z4682 u114 114),Z1077,Z1077⟩,⟨(R u68 Z1860 68),(R Z5667 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R Z5156 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2071,(R (R Z5754 u48 48) u106 106),Z2071,Z2071⟩,⟨(R u121 Z2943 121),(R Z6648 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4293,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z5281,Z1394,Z1394⟩,⟨Z2258,(R Z5844 u48 48),Z2258,Z2258⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6997,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z882,(R Z4552 u103 103),Z882,Z882⟩,⟨(R u79 Z1599 79),Z5412,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u128 Z2483 128),Z6194,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3503,(R Z7301 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,Z7699,(R u68 Z161 68)⟩,⟨Z1119,Z4725,Z1119,Z1119⟩,⟨Z1926,(R Z5688 u48 48),Z1926,Z1926⟩,⟨(R u117 Z2782 117),Z6478,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,⟨Z1288,(R Z5177 u48 48),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z5774 u106 106) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3028 121),(R Z6704 u52 52),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4340,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1424,(R Z5302 u114 114),Z1424,Z1424⟩,⟨Z2297,(R Z5969 u80 80),Z2297,Z2297⟩,⟨Z3341,Z7111,Z3341,Z3341⟩⟩,⟨⟨Z938,(R Z4573 u106 106),Z938,Z938⟩,⟨(R u65 Z1692 65),(R (R Z5458 u103 103) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6254,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R Z7431 u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R (R Z7481 u52 52) u80 80),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4619,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,Z5485,Z1770,Z1770⟩,⟨Z2700,(R Z6318 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z207 65),Z3832,Z7755,(R u65 Z207 65)⟩,⟨Z1161,Z5090,Z1161,Z1161⟩,⟨Z1971,(R (R Z5716 u103 103) u106 106),Z1971,Z1971⟩,⟨Z2859,Z6545,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z472 78),Z4194,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,Z5218,Z1335,Z1335⟩,⟨Z2196,(R Z5803 u114 114),Z2196,Z2196⟩,⟨Z3094,Z6820,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z746 79),Z4483,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5359,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2353,Z6062,Z2353,Z2353⟩,⟨Z3413,Z7182,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,Z7578,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4653 u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R (R Z5653 u103 103) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6362,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3874,Z7812,(R u78 Z274 78)⟩,⟨Z1198,(R Z5140 u103 103),Z1198,Z1198⟩,⟨Z2001,(R (R Z5735 u48 48) u103 103),Z2001,Z2001⟩,⟨(R u57 Z2928 57),(R Z6594 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,Z4252,Z546,Z546⟩,⟨Z1367,(R Z5265 u103 103),Z1367,Z1367⟩,⟨Z2235,(R Z5827 u114 114),Z2235,Z2235⟩,⟨(R (R Z3233 u61 61) u64 64),Z6910,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4524 u103 103),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u29 Z1568 29),Z5389,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6142,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3471,(R Z7246 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3746,Z7661,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4693,Z1087,Z1087⟩,⟨Z1865,Z5672,Z1865,Z1865⟩,⟨(R u117 Z2752 117),Z6430,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3938,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,Z5161,Z1231,Z1231⟩,⟨(R Z2079 u103 103),(R Z5760 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4302,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1403,(R Z5286 u114 114),Z1403,Z1403⟩,⟨Z2273,(R Z5851 u48 48),Z2273,Z2273⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7023,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z892,(R Z4560 u106 106),Z892,Z892⟩,⟨(R u96 Z1637 96),(R Z5444 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2491,Z6212,Z2491,Z2491⟩,⟨Z3534,Z7365,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R Z7710 u52 52),(R u68 Z165 68)⟩,⟨Z1125,Z5058,Z1125,Z1125⟩,⟨Z1935,(R Z5693 u114 114),Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z6494,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4163 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,(R Z5182 u114 114),Z1302,Z1302⟩,⟨Z2137,(R Z5780 u106 106),Z2137,Z2137⟩,⟨(R u121 Z3038 121),Z6725,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4346 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1429,Z5311,Z1429,Z1429⟩,⟨Z2308,Z5982,Z2308,Z2308⟩,⟨Z3355,Z7115,Z3355,Z3355⟩⟩,⟨⟨Z944,(R Z4578 u106 106),Z944,Z944⟩,⟨(R u65 Z1703 65),(R Z5465 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6273,Z2613,Z2613⟩,⟨Z3583,(R (R Z7442 u52 52) u80 80),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7507,(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4629,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R Z5490 u48 48),Z1787,Z1787⟩,⟨(R Z2716 u114 114),(R Z6326 u80 80),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3839,(R Z7761 u52 52),(R u65 Z214 65)⟩,⟨Z1176,Z5094,Z1176,Z1176⟩,⟨Z1975,(R Z5721 u103 103),Z1975,Z1975⟩,⟨(R u128 Z2894 128),Z6553,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4214 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1339,Z5249,Z1339,Z1339⟩,⟨Z2210,Z5810,Z2210,Z2210⟩,⟨Z3098,Z6826,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z750 79),Z4493,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1500,(R (R Z5366 u48 48) u103 103),Z1500,Z1500⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6094 u52 52),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3420,(R Z7197 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,Z7593,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z4664 u48 48),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u4 Z1833 4),(R (R Z5657 u103 103) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z6378,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3878,(R Z7828 u52 52),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),(R Z5147 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2040,(R (R Z5740 u103 103) u114 114),Z2040,Z2040⟩,⟨(R u121 Z2932 121),Z6614,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4274 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1381,(R (R Z5270 u48 48) u106 106),Z1381,Z1381⟩,⟨Z2239,Z5832,Z2239,Z2239⟩,⟨(R u128 Z3242 128),(R Z6942 u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4533 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5396,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u79 Z2431 79),Z6158,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3488,Z7259,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,Z7674,(R u4 Z152 4)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨(R u53 Z1885 53),Z5679,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),Z6453,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4124,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5166 u114 114),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2083,(R Z5764 u106 106),Z2083,Z2083⟩,⟨(R u57 Z3003 57),Z6673,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u29 Z619 29),(R Z4326 u103 103),(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R Z1415 u32 32),Z5291,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2278,(R Z5859 u114 114),Z2278,Z2278⟩,⟨Z3321,(R Z7071 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4564 u48 48) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5448 u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2502 u80 80),(R Z6226 u52 52),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3545,Z7392,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,Z7727,(R u68 Z169 68)⟩,⟨Z1129,Z5069,Z1129,Z1129⟩,⟨Z1942,Z5699,Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z6512,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4167 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1313 u58 58),Z5191,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2147,(R Z5787 u106 106),Z2147,Z2147⟩,⟨Z3052,Z6757,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z696 78),Z4358,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1433 96),Z5318,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2318 u61 61),Z5994,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3373,Z7124,Z3373,Z3373⟩⟩,⟨⟨Z954,(R Z4587 u106 106),Z954,Z954⟩,⟨Z1723,(R Z5470 u106 106),Z1723,Z1723⟩,⟨(R Z2637 u52 52),(R Z6286 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3591,(R Z7455 u80 80),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3606,(R Z7464 u80 80),(R u1 Z9 1)⟩,⟨Z966,(R Z4596 u48 48),Z966,Z966⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨Z2649,(R Z6305 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3823,Z7743,(R u68 Z174 68)⟩,⟨Z1146,(R Z5078 u106 106),Z1146,Z1146⟩,⟨Z1949,(R (R Z5708 u103 103) u106 106),Z1949,Z1949⟩,⟨(R u53 Z2822 53),(R Z6526 u52 52),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z4175,Z436,Z436⟩,⟨Z1325,Z5204,Z1325,Z1325⟩,⟨(R Z2159 u58 58),Z5793,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u128 Z3084 128),(R Z6782 u80 80),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4368,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u29 Z1450 29),Z5326,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2334,(R Z6022 u52 52),Z2334,Z2334⟩,⟨Z3382,Z7134,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z7525,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4638,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R Z5496 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6338 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3860,(R Z7785 u52 52),Z251⟩,⟨Z1181,(R Z5128 u106 106),Z1181,Z1181⟩,⟨Z1984,(R Z5727 u103 103),Z1984,Z1984⟩,⟨(R u128 Z2905 128),Z6570,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4226 u48 48),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1346,Z5254,Z1346,Z1346⟩,⟨Z2219,(R Z5818 u48 48),Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z6852,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4510,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1537 96),(R (R Z5375 u48 48) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6118,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3428,Z7221,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,Z7637,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4674 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z5663 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6406,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3883,(R Z7849 u52 52),(R Z330 u103 103)⟩,⟨(R u96 Z1216 96),(R Z5152 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2067,(R Z5749 u103 103),Z2067,Z2067⟩,⟨(R u121 Z2938 121),Z6638,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4287 u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,Z5277,Z1391,Z1391⟩,⟨Z2245,(R (R Z5840 u48 48) u114 114),Z2245,Z2245⟩,⟨(R u128 Z3295 128),Z6976,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z859,(R Z4542 u103 103),Z859,Z859⟩,⟨(R u79 Z1596 79),(R Z5402 u48 48),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u79 Z2443 79),Z6186,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3498,Z7279,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,Z7688,(R u4 Z157 4)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z5684,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6470,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4149 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R Z5173 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),(R (R Z5770 u48 48) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3014 57),(R Z6694 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4332 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1421 96),(R Z5297 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2293,Z5914,Z2293,Z2293⟩,⟨Z3335,(R (R Z7080 u52 52) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z922,(R Z4570 u106 106),Z922,Z922⟩,⟨(R u1 Z1663 1),(R Z5455 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6246,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3563,(R Z7427 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7475 u80 80),(R u1 Z13 1)⟩,⟨Z970,Z4606,Z970,Z970⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5481 u48 48),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2663,(R Z6313 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3829,Z7751,(R u1 Z186 1)⟩,⟨Z1156,(R Z5082 u114 114),Z1156,Z1156⟩,⟨Z1963,(R (R Z5712 u103 103) u106 106),Z1963,Z1963⟩,⟨(R u117 Z2845 117),Z6538,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,Z4180,Z464,Z464⟩,⟨Z1330,Z5214,Z1330,Z1330⟩,⟨Z2191,(R Z5798 u48 48),Z2191,Z2191⟩,⟨(R u128 Z3090 128),Z6800,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4478,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u29 Z1461 29),Z5355,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2346,Z6050,Z2346,Z2346⟩,⟨Z3388,(R Z7156 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,Z7561,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z4648,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1816 u103 103),Z5503,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),Z6354,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,(R Z7801 u52 52),(R u78 Z263 78)⟩,⟨Z1189,Z5135,Z1189,Z1189⟩,⟨Z1990,(R (R (R Z5732 u48 48) u103 103) u114 114),Z1990,Z1990⟩,⟨(R u57 Z2922 57),Z6581,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z535,Z4238,Z535,Z535⟩,⟨Z1363,(R Z5260 u103 103),Z1363,Z1363⟩,⟨Z2224,(R Z5823 u114 114),Z2224,Z2224⟩,⟨Z3211,Z6878,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4518 u103 103),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1553,(R Z5383 u48 48),Z1553,Z1553⟩,⟨Z2415,Z6130,Z2415,Z2415⟩,⟨Z3446,Z7238,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,Z7654,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1078,(R Z4684 u114 114),Z1078,Z1078⟩,⟨(R u68 Z1862 68),(R Z5668 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3902,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),Z5157,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2072,(R Z5756 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2944 121),Z6653,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,Z5282,Z1396,Z1396⟩,⟨(R Z2264 u48 48),(R Z5846 u48 48),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u128 Z3307 128),Z7005,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z885,(R Z4554 u106 106),Z885,Z885⟩,⟨(R u96 Z1633 96),Z5414,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2485,Z6202,Z2485,Z2485⟩,⟨Z3505,(R (R Z7305 u52 52) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,Z7701,(R u68 Z162 68)⟩,⟨Z1121,Z4726,Z1121,Z1121⟩,⟨Z1929,(R Z5689 u48 48),Z1929,Z1929⟩,⟨(R u117 Z2783 117),Z6482,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4158,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1291,(R Z5178 u114 114),Z1291,Z1291⟩,⟨(R u121 Z2126 121),(R (R Z5775 u106 106) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3029 121),(R Z6716 u80 80),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4342 u48 48),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1425 96),Z5306,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2299,(R Z5970 u80 80),Z2299,Z2299⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z4574 u106 106),Z940,Z940⟩,⟨(R u65 Z1694 65),(R Z5460 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6258,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3577,(R (R Z7432 u52 52) u80 80),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7483 u80 80),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4620,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1771,Z5487,Z1771,Z1771⟩,⟨(R Z2713 u114 114),(R Z6321 u80 80),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3833,(R Z7757 u52 52),(R u65 Z208 65)⟩,⟨Z1162,(R Z5091 u103 103),Z1162,Z1162⟩,⟨Z1972,(R Z5717 u103 103),Z1972,Z1972⟩,⟨(R (R Z2880 u52 52) u64 64),Z6546,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4196,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,Z5219,Z1336,Z1336⟩,⟨Z2198,(R Z5804 u114 114),Z2198,Z2198⟩,⟨(R u128 Z3095 128),Z6821,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4484,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5360,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u62 Z2354 62),Z6070,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R Z7188 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,Z7582,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4656 u48 48),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u4 Z1825 4),(R Z5654 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6366,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z277,Z3875,Z7819,Z277⟩,⟨(R Z1203 u32 32),(R (R Z5141 u48 48) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2003,(R (R Z5737 u48 48) u103 103),Z2003,Z2003⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6602,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z548 4),Z4254,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1370,(R Z5267 u103 103),Z1370,Z1370⟩,⟨Z2236,Z5828,Z2236,Z2236⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6934 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4526 u48 48) u103 103),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1571,(R Z5390 u48 48),Z1571,Z1571⟩,⟨(R (R Z2425 u15 15) u48 48),Z6146,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3472,Z7248,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3750,Z7663,(R u4 Z143 4)⟩,⟨Z1088,Z4696,Z1088,Z1088⟩,⟨Z1871,(R Z5673 u48 48),Z1871,Z1871⟩,⟨Z2753,Z6434,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3942,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5162,Z1235,Z1235⟩,⟨(R Z2080 u103 103),(R (R Z5761 u48 48) u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z3000 57),Z6662,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4310,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1404,Z5287,Z1404,Z1404⟩,⟨Z2274,(R Z5854 u114 114),Z2274,Z2274⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7031,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨Z895,(R (R Z4561 u48 48) u106 106),Z895,Z895⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5445,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2492 128),Z6214,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3538,Z7384,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3791,Z7719,(R u68 Z166 68)⟩,⟨Z1126,Z5061,Z1126,Z1126⟩,⟨Z1937,(R Z5694 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6498,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4164 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5186,Z1305,Z1305⟩,⟨Z2138,(R Z5782 u106 106),Z2138,Z2138⟩,⟨(R u121 Z3039 121),Z6734,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4352,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1430,Z5315,Z1430,Z1430⟩,⟨Z2310,Z5986,Z2310,Z2310⟩,⟨Z3357,(R Z7116 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z948,(R Z4580 u106 106),Z948,Z948⟩,⟨Z1706,(R (R Z5466 u48 48) u106 106),Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z6274,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3585,(R Z7448 u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7509,(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4630,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R Z5491 u48 48),Z1788,Z1788⟩,⟨Z2717,(R Z6329 u80 80),Z2717,Z2717⟩⟩,⟨⟨Z225,Z3841,Z7763,Z225⟩,⟨Z1177,(R Z5095 u48 48),Z1177,Z1177⟩,⟨Z1976,(R Z5722 u103 103),Z1976,Z1976⟩,⟨(R u128 Z2900 128),Z6554,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4218,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1340,Z5250,Z1340,Z1340⟩,⟨Z2212,Z5811,Z2212,Z2212⟩,⟨Z3102,Z6842,Z3102,Z3102⟩⟩,⟨⟨(R u79 Z751 79),Z4498,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u29 Z1505 29),(R Z5369 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2376,Z6106,Z2376,Z2376⟩,⟨Z3422,(R Z7198 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7599,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4670 u48 48),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R Z5658 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6380,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3879,Z7833,(R Z306 u15 15)⟩,⟨(R Z1208 u32 32),(R Z5148 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2042,(R (R Z5742 u103 103) u114 114),Z2042,Z2042⟩,⟨(R u121 Z2933 121),Z6618,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4282,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1387,(R (R Z5271 u106 106) u114 114),Z1387,Z1387⟩,⟨Z2240,Z5834,Z2240,Z2240⟩,⟨(R u128 Z3245 128),(R (R Z6944 u52 52) u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4534 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1586 96),(R (R Z5397 u48 48) u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u79 Z2434 79),(R Z6162 u52 52),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3489,Z7265,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3757,(R Z7676 u52 52),(R u4 Z153 4)⟩,⟨Z1100,Z4708,Z1100,Z1100⟩,⟨(R u53 Z1888 53),(R Z5680 u48 48),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),Z6454,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4126,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1250 57),Z5168,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R Z5765 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),Z6674,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4328 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1417 u32 32),(R (R Z5292 u48 48) u114 114),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2289 u106 106),(R Z5861 u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3323,(R Z7074 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4565 u106 106) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5450,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2507,(R Z6228 u52 52),Z2507,Z2507⟩,⟨Z3546,(R Z7405 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3805,(R Z7728 u52 52),(R u68 Z170 68)⟩,⟨Z1130,Z5070,Z1130,Z1130⟩,⟨Z1945,Z5701,Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z6513,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4169,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,Z5196,Z1316,Z1316⟩,⟨Z2149,(R Z5789 u48 48),Z2149,Z2149⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),Z6758,(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4360,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1435,Z5319,Z1435,Z1435⟩,⟨(R Z2319 u61 61),Z5998,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3375,(R Z7126 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z956,(R Z4588 u106 106),Z956,Z956⟩,⟨Z1726,(R Z5472 u106 106),Z1726,Z1726⟩,⟨Z2639,(R Z6294 u80 80),Z2639,Z2639⟩,⟨Z3593,(R Z7456 u80 80),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37330 ok37330)
