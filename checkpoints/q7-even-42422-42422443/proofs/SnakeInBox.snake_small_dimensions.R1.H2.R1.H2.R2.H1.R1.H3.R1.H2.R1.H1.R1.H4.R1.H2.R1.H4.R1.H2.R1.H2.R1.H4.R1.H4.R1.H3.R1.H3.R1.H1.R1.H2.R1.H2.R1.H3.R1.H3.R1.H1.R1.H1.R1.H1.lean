import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33271 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 442373) (lf 120959030493246) (lf 155653)) (node (lf 11342766245) (lf 138553901154406) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 1022438071088152588) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 7305793436785970806798) (lf 2023603) (lf 2023603))) (node (node (lf 1646761) (lf 138547525812270) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 963872580610506798) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270018969750) (lf 1022439171941974048) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980541676) (lf 7010510428015306260502) (lf 16980541676) (lf 16980541676))) (node (node (lf 10134659219) (lf 131950455947360) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399003) (lf 1135006070466183220) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 1022438076188426328) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 990879885126238240) (lf 3359023) (lf 3359023))) (node (node (lf 1812127759) (lf 12080414772) (lf 1812127759) (lf 1812127759)) (node (lf 963880284776317062) (lf 112156897558604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389533805) (lf 122055186694156) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 120957419880486) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335431) (lf 1089636) (lf 8560262136579375169606) (lf 1335431)) (node (lf 11611234467) (lf 7527082324569524437036) (lf 11611234467) (lf 11611234467)) (node (lf 62127843418129) (lf 1022439170734014478) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 84672327663636) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 1144013270325116980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 131948912164910) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 124805710315558) (lf 16711885001) (lf 16711885001)) (node (lf 140204243140798) (lf 7674701301061115166742) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1677910035) (lf 1117019159478976517) (lf 1677910035) (lf 1677910035)) (node (lf 68723570810925) (lf 117653516173366) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 7305550241306580729868) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 8191327234213792120864) (lf 3473719) (lf 3473719))) (node (node (lf 6509830161) (lf 17046683702) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 1135024762163740750) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 8191029986742780477454) (lf 1957999) (lf 1957999)) (node (lf 3506535) (lf 7969885249331675054128) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1351813) (lf 810742499852582956) (lf 120960775323736) (lf 1351813)) (node (lf 95119232770189) (lf 9371783753541599313964) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482329) (lf 15234924564) (lf 16443482329) (lf 16443482329)) (node (lf 16577781975) (lf 1044916484390223892) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 102263507681338) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319140) (lf 1135039055815114798) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353229) (lf 15235153968) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 8191345243114743496726) (lf 3326217) (lf 3326217))) (node (node (lf 2214797333) (lf 98967589650476) (lf 2214797333) (lf 2214797333)) (node (lf 12819308721) (lf 139646433263670) (lf 12819308721) (lf 12819308721)) (node (lf 132506789404841) (lf 6789140486433576091660) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 131955086458956) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663115) (lf 126450683117664) (lf 1663115) (lf 1663115)) (node (lf 62129454063665) (lf 8560009904213916385294) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359091) (lf 108863999754296) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598057) (lf 3624255493) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 9372026947921477763116) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 1022413882771505178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521933496) (lf 8117261029244364079126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5436088337) (lf 9060483150) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136309) (lf 9371783757939645825076) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690051105) (lf 1859644) (lf 53332690051105) (lf 53332690051105)) (node (lf 3490079) (lf 104463939911706) (lf 3490079) (lf 3490079))) (node (node (lf 7969822190145161576596) (lf 13690830894) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 1080966172667134010) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 7674674273965792755724) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 96768163708966) (lf 3490127) (lf 3490127))) (node (node (lf 92370185240710) (lf 136353804124246) (lf 92370185240710) (lf 92370185240710)) (node (lf 121510062301381) (lf 9372063008604333998182) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085497268139327664) (lf 8191147080333092323342) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3539325) (lf 990906273405468732) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548871) (lf 12483338298) (lf 8191246189211708604484) (lf 548871)) (node (lf 11879653541) (lf 139654083887216) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 1022398488803180558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 7674737325460087685134) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812045835) (lf 837768495663366196) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 1116994970222805038) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1022413883442593828) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 7010555464011580047382) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 126452897726564) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 9372026952319524274228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280612) (lf 1022439175968505948) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506479) (lf 7969849211738563002400) (lf 3506479) (lf 3506479))) (node (node (lf 6375563279) (lf 138550545711156) (lf 6375563279) (lf 6375563279)) (node (lf 1035945575395639430) (lf 112156897706060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693645) (lf 81373390077966) (lf 7315693645) (lf 7315693645)) (node (lf 3473761) (lf 7231952435987167510576) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597579) (lf 16643981317) (lf 127556637229126) (lf 1597579)) (node (lf 12550758539) (lf 9371756731943835041836) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 1022399588717477908) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147447) (lf 6493992585651732906004) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 112159112134710) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661720085) (lf 1080981565829988398) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087259) (lf 1022431475763118118) (lf 14967087259) (lf 14967087259)) (node (lf 3260675) (lf 107762206408726) (lf 3260675) (lf 3260675))) (node (node (lf 5838659603) (lf 1135033558861054054) (lf 5838659603) (lf 5838659603)) (node (lf 34638576148527) (lf 131948912164918) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 78074720927756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 8560280130087163756576) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 12483035194) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 131948912312398) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 7010456380421731205134) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 114361021104176) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 94566926106668) (lf 127558113624156) (lf 188423)) (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449493) (lf 1022408384944848918) (lf 16443449493) (lf 16443449493)) (node (lf 13872496543863466164312) (lf 7305793440084505690132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 79174434898054) (lf 1135009369605242938) (lf 79174434898054) (lf 79174434898054)) (node (lf 1098979476296204436) (lf 98961281433652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338135) (lf 1022425979412856888) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 127553416003606) (lf 3293453) (lf 3293453))) (node (node (lf 5972959257) (lf 11543363628) (lf 5972959257) (lf 5972959257)) (node (lf 104465954111648) (lf 1135039055815114806) (lf 104465954111648) (lf 104465954111648)) (node (lf 1117024664621465800) (lf 7010510422517748121612) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3342661) (lf 999889283538452516) (lf 3342661) (lf 3342661))) (node (node (lf 99517413499043) (lf 14362001486) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132458688525) (lf 1080990361923141728) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510795824) (lf 7674584203072756809742) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375481) (lf 118759604551736) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253511) (lf 102263641554990) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1080962874132037678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881991) (lf 1022431474957811738) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121530463204868280) (lf 720658407778156566) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11879456911) (lf 136347495546887) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289750364200) (lf 98962489589812) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555800657) (lf 1022431477910601798) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277089) (lf 122056126218266) (lf 3277089) (lf 3277089))) (node (node (lf 12550627467) (lf 819246) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 963872581550260282) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941731) (lf 9395732492) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 8560118003799113007142) (lf 3260753) (lf 3260753))) (node (node (lf 126455045701766) (lf 15435874400) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 1022398488668962828) (lf 130306155323533) (lf 130306155323533)) (node (lf 958515) (lf 7969822180245194080270) (lf 958515) (lf 958515)) (node (lf 3441023) (lf 14764703804) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 638981) (lf 8560226106682844512324) (lf 548883)) (node (lf 15637815465) (lf 810742494416715820) (lf 15637815465) (lf 15637815465)) (node (lf 44535523156041) (lf 1022407284896333838) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566517) (lf 118756785979406) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403029131) (lf 98964972765236) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 112156629106734) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1022425978070679588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544365527102) (lf 96767089967126) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1243006692703223812) (lf 136348368306276) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 104466155454634) (lf 963872580610506806) (lf 104466155454634) (lf 104466155454634)) (node (lf 108203214782563847118798918) (lf 15235530846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 107762877497376) (lf 3260721) (lf 3260721))) (node (node (lf 6375858199) (lf 639030) (lf 6375858199) (lf 6375858199)) (node (lf 5973286983) (lf 1035940071327170636) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 6493929531958414721038) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 101166881374256) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 16912449541) (lf 118761215164496) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1116987273641377836) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912656949392) (lf 1022413882368851988) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798679) (lf 7010510426915794632724) (lf 7986798679) (lf 7986798679))) (node (node (lf 112709673787531) (lf 8926298166) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593222676) (lf 126450683117614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14899970202) (lf 15235072038) (lf 14899970202) (lf 14899970202)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 1135039056419192944) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 1035945568885194806) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642341) (lf 6124994649384040972300) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 127554087092256) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1080990361923141710) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 6125039686479826386958) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 127555160834096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 1080958477495304236) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 1080958476085739564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120960776175764) (lf 1022431474689376278) (lf 120960776175764) (lf 120960776175764)) (node (lf 136905775456473) (lf 108861583835156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140973581) (lf 112159112298572) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 1080962874132054068) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364418639) (lf 1044959920468590648) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 87971265249306) (lf 3227925) (lf 3227925))) (node (node (lf 12416393367) (lf 126455380754476) (lf 12416393367) (lf 12416393367)) (node (lf 104465954111648) (lf 1144052852273938486) (lf 104465954111648) (lf 104465954111648)) (node (lf 9150666052579047833768) (lf 7231916387398939181068) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260743) (lf 7674728330355460833316) (lf 3260743) (lf 3260743))) (node (node (lf 810740302977712260) (lf 16107044942) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132458639373) (lf 1144052852273938528) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 6789149494732342476814) (lf 132507057856689) (lf 132507057856689)) (node (lf 3187075) (lf 999903577189630012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1253509) (lf 8926265390) (lf 1253509) (lf 1253509)) (node (lf 62125695688721) (lf 112155286749230) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 15234973722) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 8117288050842128351254) (lf 2072701) (lf 2072701))) (node (node (lf 14026940557) (lf 117656804655190) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 8855401024664405458996) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738600517712) (lf 1044959921408114758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260709) (lf 8560036935707285307424) (lf 3260709) (lf 3260709))) (node (node (lf 4228128795) (lf 16912449582) (lf 4228128795) (lf 4228128795)) (node (lf 1630279) (lf 1080966172667281466) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 8560172032700990390284) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 891803990382575654) (lf 3424599) (lf 3424599))) (node (node (lf 3825541159) (lf 17046683744) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 1022407284762116108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 9529950222) (lf 811091) (lf 811091)) (node (lf 136348368306183) (lf 8191246185913173721150) (lf 136348368306183) (lf 136348368306183))))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 122058944790596) (lf 1335429)) (node (lf 3959791659) (lf 1135001672419229740) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 1022425976594284558) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114357) (lf 122055320911886) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476787339) (lf 1080962875541815348) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 117653516173358) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 1044959919126413348) (lf 14564384969) (lf 14564384969)) (node (lf 140204310257855) (lf 891795194289553430) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12147925139) (lf 139646903238756) (lf 12147925139) (lf 12147925139)) (node (lf 855786745484361882) (lf 1135009369000722486) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407277777063) (lf 6124958620587021942796) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 8191291205416773091360) (lf 3473717) (lf 3473717))) (node (node (lf 10551960982613844475918) (lf 15435874358) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 7047028805) (lf 9372026965513663807564) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301)) (node (lf 3359079) (lf 104465416306736) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 17046683653) (lf 122059750096976) (lf 303109)) (node (lf 90673421238059478307651620) (lf 7896044227642150830124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080978823225868432) (lf 1022431474555158548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16712130791) (lf 792714902304587796) (lf 16712130791) (lf 16712130791))) (node (node (lf 918813498284261508) (lf 138547391594550) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 139646433263662) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057741) (lf 1022431476434206768) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 8560226081394077073430) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 1144050653854679160) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 131948912312374) (lf 8523341879) (lf 8523341879)) (node (lf 66527500738601) (lf 7674566187574735667212) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522875) (lf 7674593222366639472676) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 117661435084876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1144046255204073550) (lf 13758980291) (lf 13758980291)) (node (lf 17114734831) (lf 7674566188674247294990) (lf 17114734831) (lf 17114734831)) (node (lf 3457393) (lf 12348522552) (lf 3457393) (lf 3457393)))) (node (node (node (lf 335879) (lf 1144008872278605868) (lf 335879) (lf 335879)) (node (lf 34637904994347) (lf 1144008871808598060) (lf 34637904994347) (lf 34637904994347)) (node (lf 1761367) (lf 1044959918186889238) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 122055723565076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214731789) (lf 1117004866700378188) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 837768491972378676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587351) (lf 124808529051708) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 101165404979226) (lf 3162391) (lf 3162391))) (node (node (lf 14563877013) (lf 139649520484396) (lf 14563877013) (lf 14563877013)) (node (lf 5570601027) (lf 9298077849736501100602) (lf 5570601027) (lf 5570601027)) (node (lf 893003) (lf 96766418878476) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 6789194543922755797030) (lf 3359055) (lf 3359055))) (node (node (lf 56628540153895) (lf 14362083414) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301387) (lf 1144050653250650212) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085498367919587504) (lf 91268994875406) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3416479) (lf 936857579513495612) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384593) (lf 131950321729582) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 6711328814) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 124805307662368) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 6125057705276382412822) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7674638256168252850316) (lf 9060515936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 1144013269855109172) (lf 16711622825) (lf 16711622825)) (node (lf 827491) (lf 1022439175163199568) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 828750296393383968) (lf 3309863) (lf 3309863))) (node (node (lf 6375612439) (lf 112162266251316) (lf 6375612439) (lf 6375612439)) (node (lf 98531217821732469624815622) (lf 9298239979323086733370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 108861046964236) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 108862791794726) (lf 3211609) (lf 3211609))) (node (node (lf 7046766629) (lf 16912449636) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 124803965485068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 8117423154432903200782) (lf 2023669) (lf 2023669)) (node (lf 1089582) (lf 8191291221909447508030) (lf 1089582) (lf 1089582)))))) (node (node (node (node (node (lf 548869) (lf 1089590) (lf 122058542137406) (lf 548869)) (node (lf 11879653543) (lf 139653412798566) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 1022439170599796748) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 7674728318260832927758) (lf 1859763) (lf 1859763))) (node (node (lf 7379454317793767374980) (lf 139646903238702) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 102261024309294) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553853078) (lf 1044959918857977888) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980541660) (lf 7305658333195195957270) (lf 16980541660) (lf 16980541660))) (node (node (lf 10403094675) (lf 138547391594592) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 1144013269855141940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859747) (lf 1022439175700070488) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 999887084515196960) (lf 3408175) (lf 3408175))) (node (node (lf 4228079639) (lf 126455917625396) (lf 4228079639) (lf 4228079639)) (node (lf 1035937878814244998) (lf 1035940071326990412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194637) (lf 127552744914956) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 122056931524646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 1106020) (lf 118760544075846) (lf 1597575)) (node (lf 12550774955) (lf 810742496161595436) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192777) (lf 1044959917650018318) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523817079) (lf 6125039689778361270292) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 1144013270459334708) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 138546787237934) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 1022421580158320678) (lf 16711884953) (lf 16711884953)) (node (lf 140203706269886) (lf 8117423158830949711894) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3691192343) (lf 1117019160351539302) (lf 3691192343) (lf 3691192343)) (node (lf 1423171021246464044) (lf 6443089974) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8781695141208057757862) (lf 7674485122781442850828) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506487) (lf 8560262115688654241824) (lf 3506487) (lf 3506487))) (node (node (lf 1297089471455625232) (lf 112162668904506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 1144031961552699470) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 8559964868217642598414) (lf 7584211047) (lf 7584211047)) (node (lf 3539303) (lf 108863462883376) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1613957) (lf 94566925910060) (lf 122060286967896) (lf 1613957)) (node (lf 97318390243469) (lf 918828887218683948) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836757) (lf 1022401787874983958) (lf 14832836757) (lf 14832836757)) (node (lf 1144050661371723990) (lf 9932603412) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5301985295) (lf 1035930177802911802) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319124) (lf 1144046255204073518) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 11812167728) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 120956346138646) (lf 3195149) (lf 3195149))) (node (node (lf 3825410069) (lf 11543167020) (lf 3825410069) (lf 3825410069)) (node (lf 12819308705) (lf 1080990361923141686) (lf 12819308705) (lf 12819308705)) (node (lf 136904835915945) (lf 7674584201973245181964) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 96768029491236) (lf 3178821) (lf 3178821))) (node (node (lf 88253503491431971867082756) (lf 136353133035596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 131948912345184) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 87970459942926) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391859) (lf 7969930289725995352120) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605869320014184452) (lf 8925921326) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 9372080991117006307372) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151126) (lf 1022418280818081818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 8191048005539336503318) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 8926298190) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136297) (lf 918833285265195060) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690018385) (lf 12751495230) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522847) (lf 8117504225823265783834) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 639022) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 1116994970222968890) (lf 55530505150531) (lf 55530505150531)) (node (lf 614443) (lf 101164465455116) (lf 614443) (lf 614443)) (node (lf 3539279) (lf 828753594928267302) (lf 3539279) (lf 3539279))) (node (node (lf 1035920284480454790) (lf 138552827412566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 9372081023002843512934) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 96766553096206) (lf 974965) (lf 974965)) (node (lf 3359103) (lf 13959299132) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 12483354682) (lf 108864805060676) (lf 155659)) (node (lf 12416524453) (lf 138555109113976) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929432590) (lf 1022399588314824718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131109) (lf 108861181181966) (lf 8121131109) (lf 8121131109))) (node (node (lf 2885787659) (lf 918833288956182580) (lf 2885787659) (lf 2885787659)) (node (lf 3959857203) (lf 1135009369000722478) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 1022418281489170468) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529118) (lf 7305703369191469744150) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 131950321729636) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 9372080995515052818484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076771388835266596) (lf 1044959922884509788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 8117423164328507850784) (lf 3522863) (lf 3522863))) (node (node (lf 6375858203) (lf 139650057355316) (lf 6375858203) (lf 6375858203)) (node (lf 1646665) (lf 1080976068271931468) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 5682272792713718054926) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 7305739412282139934768) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 16644087928) (lf 8117540284307098763344) (lf 1335443)) (node (lf 837764100167843978) (lf 837764092583657516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178579145) (lf 1022401787740766228) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800679) (lf 8560027921910960783380) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017446539126980612) (lf 8926117942) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 6711672878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832722075) (lf 1022435873809694758) (lf 14832722075) (lf 14832722075)) (node (lf 3293443) (lf 7674737329858134196246) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 1135033558995271782) (lf 5838921751) (lf 5838921751)) (node (lf 4228341815) (lf 136347495546934) (lf 4228341815) (lf 4228341815)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 120957017227296) (lf 3277113) (lf 3277113))) (node (node (lf 2885984291) (lf 12483067962) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 138546787385422) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 8117261024846317568014) (lf 8523735143) (lf 8523735143)) (node (lf 3441003) (lf 118759067680816) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 94566926286892) (lf 127558247841886) (lf 319495)) (node (lf 792728653582860428) (lf 963864884029276204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832672917) (lf 1022418280549646358) (lf 14832672917) (lf 14832672917)) (node (lf 13872496543863466164280) (lf 7674728321559367811092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9664848006) (lf 1144016568860000314) (lf 9664848006) (lf 9664848006)) (node (lf 31339772796967) (lf 963869282075590708) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825498701903) (lf 1022431476971077688) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 7010483408616565243930) (lf 3326221) (lf 3326221))) (node (node (lf 5973155865) (lf 117659287601196) (lf 5973155865) (lf 5973155865)) (node (lf 12752191664) (lf 1144046255204073526) (lf 12752191664) (lf 12752191664)) (node (lf 1117024664621465768) (lf 7231871351402665394188) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162439) (lf 11006345252) (lf 3162439) (lf 3162439))) (node (node (lf 99517413531813) (lf 786510) (lf 99517413531813) (lf 99517413531813)) (node (lf 51132727140421) (lf 1144040757645852768) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507192074417) (lf 8560027918612425900046) (lf 132507192074417) (lf 132507192074417)) (node (lf 3408249) (lf 120958627840056) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384583) (lf 112159112134702) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 1135006070465789998) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 1022435873004388378) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 7010483406417541988374) (lf 1024123) (lf 1024123))) (node (node (lf 14026940559) (lf 138547391594574) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 1080962874132250676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555800609) (lf 1022435875957178438) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178789) (lf 127553684439066) (lf 3178789) (lf 3178789))) (node (node (lf 102264984453258) (lf 15435874350) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758931139) (lf 8855401027962940342330) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 8191210129628363997196) (lf 1941707) (lf 1941707)) (node (lf 3342673) (lf 101166210285606) (lf 3342673) (lf 3342673))) (node (node (lf 1384489) (lf 16107044960) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1022399588180606988) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 101164599672846) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 14898937916) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 638983) (lf 114362363281476) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 94563234857004) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 1022408384407977998) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 8191345238716696985614) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476770955) (lf 98964972798004) (lf 11476770955) (lf 11476770955)) (node (lf 3691405347) (lf 112156897542190) (lf 3691405347) (lf 3691405347)) (node (lf 12691900403601495359512) (lf 1022431475628900388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 115457101795695841518534718) (lf 828744798835245078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10182836929063844724740) (lf 136347495727111) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104466155454618) (lf 102261024309302) (lf 104466155454618) (lf 104466155454618)) (node (lf 108203214782563847118798886) (lf 15571116136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 108862389141536) (lf 3309873) (lf 3309873))) (node (node (lf 6375858191) (lf 14362001462) (lf 6375858191) (lf 6375858191)) (node (lf 7047028807) (lf 1080976068271964236) (lf 7047028807) (lf 7047028807)) (node (lf 16980517101) (lf 6789077437138304417806) (lf 16980517101) (lf 16980517101)) (node (lf 3424613) (lf 999895880608219184) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 16912523388) (lf 8191345275000580702288) (lf 1089541)) (node (lf 26941055082509) (lf 1135001672419295276) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823225868432) (lf 1022418280415428628) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798647) (lf 7231871355800711905300) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835723) (lf 126452763508790) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 131948912345134) (lf 101716973740197) (lf 101716973740197)) (node (lf 14765605018) (lf 124806381404208) (lf 14765605018) (lf 14765605018)) (node (lf 3547567) (lf 7969930271034297679894) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 1144046255673950320) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 1080981565829988406) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 7674521151578461880332) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 747687702123823140) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 1135033558256894030) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087)) (node (lf 3375473) (lf 882806686598266936) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1368199) (lf 1116987274514333740) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 1135001672419491884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134155184308372) (lf 1022435872735952918) (lf 134155184308372) (lf 134155184308372)) (node (lf 136905775456441) (lf 114359142055956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731791) (lf 112159112331340) (lf 2214731791) (lf 2214731791)) (node (lf 34638307581975) (lf 1116991671687888948) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054863) (lf 15235219512) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 90170288537626) (lf 3277077) (lf 3277077))) (node (node (lf 14563877015) (lf 131952938975276) (lf 14563877015) (lf 14563877015)) (node (lf 12349472928) (lf 918836583800078394) (lf 12349472928) (lf 12349472928)) (node (lf 1117024664621220008) (lf 7305703363693911605260) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3342663) (lf 108862657576996) (lf 3342663) (lf 3342663))) (node (node (lf 810742502000967812) (lf 16643981390) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100344827939109294114947140) (lf 1080990361923141732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057660081) (lf 747675607495917582) (lf 132507057660081) (lf 132507057660081)) (node (lf 3219847) (lf 12751192124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384581) (lf 8926298158) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 5234933806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 1022407286104293408) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329235005) (lf 8191075027137100775446) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11879587985) (lf 1035945570965700694) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 1035926877187604532) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600517664) (lf 15235334214) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309861) (lf 91270202834976) (lf 3309861) (lf 3309861))) (node (node (lf 6375612443) (lf 17046683694) (lf 6375612443) (lf 6375612443)) (node (lf 56630687948871) (lf 1135009369001033786) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 107761535320076) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 11140562982) (lf 3473751) (lf 3473751))) (node (node (lf 7046766631) (lf 15435874404) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 1022408384273760268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7305766415188206534670) (lf 811059) (lf 811059)) (node (lf 11543814188) (lf 108864402407486) (lf 11543814188) (lf 11543814188))))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 127556503011396) (lf 1597573)) (node (lf 3959808043) (lf 1144008871808188460) (lf 3959808043) (lf 3959808043)) (node (lf 53331750395977) (lf 1022431474152505358) (lf 53331750395977) (lf 53331750395977)) (node (lf 2072821) (lf 127552879132686) (lf 2072821) (lf 2072821))) (node (node (lf 13624270987) (lf 1116991672560844852) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 6443089966) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 15235055652) (lf 16711885015) (lf 16711885015)) (node (lf 140203773386943) (lf 936831191234347030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12147957909) (lf 139647037456484) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504365) (lf 1144016568389681206) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608413863) (lf 6493893502061884063756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 8560226086891635212320) (lf 3522869) (lf 3522869))) (node (node (lf 10551960982613441822734) (lf 16107044918) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5973352521) (lf 117654187327566) (lf 5973352521) (lf 5973352521)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269)) (node (lf 3408231) (lf 7674728336952530599984) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 17046741118) (lf 127557308317776) (lf 565253)) (node (lf 90673421238057828838834188) (lf 837764095133827116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839151171) (lf 1022435872601735188) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 96766955749396) (lf 16712130775) (lf 16712130775))) (node (node (lf 918828891447050372) (lf 139646903238710) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 1080990361923141678) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810637) (lf 1022438073504071728) (lf 1810637) (lf 1810637)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 1144052852743716988) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 138546787385398) (lf 8523341871) (lf 8523341871)) (node (lf 108807751488355205487591464) (lf 8191075021639542636556) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244349) (lf 91270471270436) (lf 3244349) (lf 3244349))) (node (node (lf 1351717) (lf 13690994764) (lf 1351717) (lf 1351717)) (node (lf 1679563) (lf 117654455844950) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 7969714093854136991758) (lf 17114718439) (lf 17114718439)) (node (lf 3482023) (lf 104465953177656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598023) (lf 1144008872412823596) (lf 598023) (lf 598023)) (node (lf 26941189349391) (lf 1144008871808630828) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106587207) (lf 15234940950) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 127553281785876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3288473613) (lf 1135019265209892940) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 837768493180338228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17047478486) (lf 124809065988156) (lf 17047478486) (lf 17047478486)) (node (lf 3227927) (lf 999883785980313626) (lf 3227927) (lf 3227927))) (node (node (lf 12416458905) (lf 12080021550) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 963872580610670650) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 828739301277106188) (lf 892971) (lf 892971)) (node (lf 3408207) (lf 7305703377987562766374) (lf 3408207) (lf 3408207))) (node (node (lf 56628540203047) (lf 14362116182) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 1144052852273938532) (lf 114912724082829) (lf 114912724082829)) (node (lf 8892402629997261095088) (lf 6789194530728616263694) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3441021) (lf 972886377069330492) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1646737) (lf 131948911902727) (lf 1646737) (lf 1646737)) (node (lf 11879686289) (lf 136347495350318) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621101254) (lf 1022425977802244128) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14020088513050138345532) (lf 738672806287671318) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1204243) (lf 126452763508832) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 1035926877187637300) (lf 16711622809) (lf 16711622809)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 101165807632416) (lf 3375405) (lf 3375405))) (node (node (lf 4228128783) (lf 12080234548) (lf 4228128783) (lf 4228128783)) (node (lf 98531217821735768226848774) (lf 9372026955618059157562) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986468854513834) (lf 114358605185036) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3227993) (lf 8191291208715307974694) (lf 3227993) (lf 3227993))) (node (node (lf 3825606697) (lf 17046683748) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 1022425976460066828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 8191210130727875624974) (lf 2007267) (lf 2007267)) (node (lf 1105966) (lf 114361960628286) (lf 1105966) (lf 1105966)))))) (node (node (node (node (node (lf 90119) (lf 442375) (lf 127556100358206) (lf 90119)) (node (lf 12416524455) (lf 136355548954736) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 1044959917515800588) (lf 52232104501263) (lf 52232104501263)) (node (lf 135256306630834) (lf 8191237152325639897102) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 1138699) (lf 139647037456430) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 102261292744750) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 15235022880) (lf 1777753) (lf 1777753)) (node (lf 16980476124) (lf 8191102048734865047574) (lf 16980476124) (lf 16980476124))) (node (node (lf 12013707411) (lf 139646903238752) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 8855473082258443518004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 1044959922616074328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 10737909792) (lf 3440943) (lf 3440943))) (node (node (lf 6375563287) (lf 131953475846196) (lf 6375563287) (lf 6375563287)) (node (lf 8486466154191170060422) (lf 1117004865827618892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 6124985643284297842702) (lf 7584194605) (lf 7584194605)) (node (lf 3375457) (lf 127554489745446) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204363) (lf 15436144742) (lf 120959567364166) (lf 1204363)) (node (lf 11611234443) (lf 7896017206044386557996) (lf 11611234443) (lf 11611234443)) (node (lf 101553310987325458780586000) (lf 9530269710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 6789122476433113088020) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217674763) (lf 102263507337270) (lf 42334217674763) (lf 42334217674763)) (node (lf 33538930286613) (lf 139646433083438) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 1022424878693253158) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1148553160883421374) (lf 8191210135125922136086) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5838675991) (lf 1117019159478976519) (lf 5838675991) (lf 5838675991)) (node (lf 1423205656064114732) (lf 6711525430) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9076870067985174806694) (lf 7969633027961332547596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 118757993938976) (lf 3522871) (lf 3522871))) (node (node (lf 10805772432) (lf 12482887738) (lf 10805772432) (lf 10805772432)) (node (lf 14564270279) (lf 6711672910) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 82472901722126) (lf 8523751535) (lf 8523751535)) (node (lf 3309929) (lf 7969930285327948841008) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 837764097616855084) (lf 127557845188696) (lf 1105927)) (node (lf 130304007577765) (lf 918828888426643500) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443449541) (lf 1022405086409916438) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 8191210134026410508308) (lf 2039929) (lf 2039929))) (node (node (lf 79174434898054) (lf 1080966174076698682) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 1144050653250650158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690001999) (lf 101161714024504) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 8560289131788860375062) (lf 3244301) (lf 3244301))) (node (node (lf 5972893717) (lf 102266124582956) (lf 5972893717) (lf 5972893717)) (node (lf 12819243169) (lf 1135033558256894006) (lf 12819243169) (lf 12819243169)) (node (lf 136905372803273) (lf 90169349013516) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 828752495416639524) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414894044227608580) (lf 138552156323916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 51132458688581) (lf 138546787418208) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312605488510992432) (lf 6125057700878335901710) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424627) (lf 8191291218610912624696) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1106053) (lf 3624255495) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 98959670804526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215052822) (lf 124804905009178) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9187586568371679461560) (lf 84672461881366) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731956877) (lf 131950321729614) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119913) (lf 918833286473154612) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690018337) (lf 15235268670) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 114359544709146) (lf 3211553) (lf 3211553))) (node (node (lf 3959644171) (lf 14362001454) (lf 3959644171) (lf 3959644171)) (node (lf 55530505183301) (lf 1135009369000886330) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133264657432618) (lf 891789696731414540) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 7305739406784581795878) (lf 3211601) (lf 3211601))) (node (node (lf 1035920284480454790) (lf 139652339056726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 9372063014101892137072) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 828740400788733966) (lf 958563) (lf 958563)) (node (lf 3383707) (lf 990910671452045372) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 13690830853) (lf 7969930296323065118788) (lf 286731)) (node (lf 15637749925) (lf 139654620758136) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 1022401787338113038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131061) (lf 8560226076996030562318) (lf 8121131061) (lf 8121131061))) (node (node (lf 5033271307) (lf 98964972617780) (lf 5033271307) (lf 5033271307)) (node (lf 3557187619) (lf 1144016568389681198) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 124805576097828) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 7674638250666331865110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 801725406134829203) (lf 131950455947364) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105015911276699) (lf 918836583665713206) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 15235514460) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 8191210140623480274976) (lf 3211569) (lf 3211569))) (node (node (lf 4228046863) (lf 12482723894) (lf 4228046863) (lf 4228046863)) (node (lf 4899528773) (lf 1135019264605683788) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 5903633721598635327502) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 7674674293757002055728) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 16643981319) (lf 8191327260602071187536) (lf 1597587)) (node (lf 1417261) (lf 918828887084285996) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 1022407285298987028) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 90169885884436) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797121270128132100) (lf 117656670355510) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568007182266614972436) (lf 131948912312366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14966939803) (lf 1022438072832983078) (lf 14966939803) (lf 14966939803)) (node (lf 3416479) (lf 8191246163922941165590) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546404981246148614) (lf 1144040758115811430) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 138546787237942) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 7231790286609372577804) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309881) (lf 8560289137286418513952) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 139646433230926) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 8191048001141289992206) (lf 7449927759) (lf 7449927759)) (node (lf 3457387) (lf 120958090969136) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 1035922481221517356) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 94564443078700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16443285653) (lf 124804636573718) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466033208) (lf 8560172037099036901396) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9597698182) (lf 1144016568994218042) (lf 9597698182) (lf 9597698182)) (node (lf 34638441930791) (lf 98962489393204) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510338127) (lf 1022435875017654328) (lf 6510338127) (lf 6510338127)) (node (lf 3178773) (lf 8117288053041151606810) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 11543511084) (lf 10268893333) (lf 10268893333)) (node (lf 12752191648) (lf 1135043453861691446) (lf 12752191648) (lf 12752191648)) (node (lf 1080992019110232232) (lf 7305658327697637818380) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211591) (lf 8191210142822503530532) (lf 3211591) (lf 3211591))) (node (node (lf 6641602578041397330052) (lf 819278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 1135039055815114848) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 90169483231246) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424633) (lf 122058139484216) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646727) (lf 8926117934) (lf 1646727) (lf 1646727)) (node (lf 62125695688749) (lf 1144013269854748718) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 1022438072027676698) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 7674566193072293806102) (lf 1040507) (lf 1040507))) (node (node (lf 10805715085) (lf 139646903238734) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 1135006070466002996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555735073) (lf 1022438074980466758) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195173) (lf 6789140497428692369440) (lf 3195173) (lf 3195173))) (node (node (lf 2214813719) (lf 16107044910) (lf 2214813719) (lf 2214813719)) (node (lf 13758963909) (lf 9298122885732774887482) (lf 13758963909) (lf 13758963909)) (node (lf 1941675) (lf 104463000387596) (lf 1941675) (lf 1941675)) (node (lf 3359063) (lf 855775192826740774) (lf 3359063) (lf 3359063))) (node (node (lf 2751782949) (lf 16643981408) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 1022401787203895308) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 999877188910546958) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 15570108476) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 1105998) (lf 8560262135479863541828) (lf 1138821)) (node (lf 1400875) (lf 1080958476085477420) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1022418280012775438) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980582645) (lf 120955809267726) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624254603) (lf 98962757812231) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1035940071326973998) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 1022435873675477028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204310388959) (lf 7674674279463350894614) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1243022086067363844) (lf 136348502524004) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 104466155389082) (lf 102261292744758) (lf 104466155389082) (lf 104466155389082)) (node (lf 108203214782563297027211302) (lf 5534662810227242549260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 7969930276531855818784) (lf 3375413) (lf 3375413))) (node (node (lf 10551960982613844508694) (lf 786486) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 5436416069) (lf 8855473095452583051340) (lf 5436416069) (lf 5436416069)) (node (lf 16175177933) (lf 675618013457858574) (lf 16175177933) (lf 16175177933)) (node (lf 3457381) (lf 1044931877553012784) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106501) (lf 16912449543) (lf 8560280156475442823248) (lf 106501)) (node (lf 33538393350157) (lf 1144008871808253996) (lf 33538393350157) (lf 33538393350157)) (node (lf 131955422757008) (lf 124804502355988) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986667575) (lf 91269397528596) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 131950321729590) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 136347495727150) (lf 101716973740181) (lf 101716973740181)) (node (lf 14899822746) (lf 1022425978875985968) (lf 14899822746) (lf 14899822746)) (node (lf 3383707) (lf 8117504223624242528278) (lf 3383707) (lf 3383707))) (node (node (lf 117657945956486) (lf 1135043454465704056) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228309039) (lf 6711672886) (lf 4228309039) (lf 4228309039)) (node (lf 62129454227497) (lf 8191029985643268849676) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473723) (lf 7010510435711887654948) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1144040757645852750) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 720654009731645454) (lf 7449731119) (lf 7449731119)) (node (lf 3408241) (lf 891813885987225656) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 1116987274648551468) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 1080958476085887020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134154915709076) (lf 1022438071759241238) (lf 134154915709076) (lf 134154915709076)) (node (lf 136905775325369) (lf 118757188632596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473615) (lf 1035940073407561804) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 1135006070465806388) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 124807723647036) (lf 8523604055) (lf 8523604055)) (node (lf 3293461) (lf 91269800181786) (lf 3293461) (lf 3293461))) (node (node (lf 10805780629) (lf 136350985551916) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 918836585008037946) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 7674638245168773726220) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 114360215797796) (lf 3391821) (lf 3391821))) (node (node (lf 810742502202318980) (lf 16912449614) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 100344827939109294114947084) (lf 1144040757645852772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789224625) (lf 7010510423617259749390) (lf 132506789224625) (lf 132506789224625)) (node (lf 3375485) (lf 936856480001851452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1646725) (lf 126452763508782) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795094032) (lf 117653515976750) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976533143) (lf 1022408385615937568) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 8560009908611962896406) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14027071633) (lf 6711672837) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280873) (lf 1080962874132398132) (lf 136901614280873) (lf 136901614280873)) (node (lf 12986944728738600452128) (lf 1022435876628267088) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162407) (lf 8191147090228696973344) (lf 3162407) (lf 3162407))) (node (node (lf 2214780943) (lf 12080037940) (lf 2214780943) (lf 2214780943)) (node (lf 98530627489893313900199942) (lf 1144016568389992506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 7674737324360576057356) (lf 1859787) (lf 1859787)) (node (lf 3490135) (lf 7231979452087373643814) (lf 3490135) (lf 3490135))) (node (node (lf 3288670245) (lf 16107044964) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7674701296663068655630) (lf 679987) (lf 679987)) (node (lf 11543830572) (lf 7969930293024530235454) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1138823) (lf 786437) (lf 8117504250012521594950) (lf 1138823)) (node (lf 3959775267) (lf 810742494550982700) (lf 3959775267) (lf 3959775267)) (node (lf 62127843418185) (lf 1022435872199081998) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549813) (lf 6124994653782087483412) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476885643) (lf 1116991671687872519) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 6711525422) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 1022413883576811558) (lf 14564384921) (lf 14564384921)) (node (lf 140204243271902) (lf 999881586957058070) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 810731505810817156) (lf 1080990363332509798) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860085) (lf 112155421147190) (lf 68723570860085) (lf 68723570860085)) (node (lf 135805189808295) (lf 6789041407241773760524) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 114359947362336) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 16643981366) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 117654455763022) (lf 7047094345) (lf 7047094345)) (node (lf 15906480301) (lf 7969669057857863204878) (lf 15906480301) (lf 15906480301)) (node (lf 3424615) (lf 107763951239216) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 17046683655) (lf 8191345279398627213400) (lf 1155205)) (node (lf 97318390292645) (lf 8855274919476792344620) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 1022438071625023508) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 828743699323617300) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828891648401540) (lf 139647037456438) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 1117019159478976558) (lf 134702322458773) (lf 134702322458773)) (node (lf 2072797) (lf 1044959919931719728) (lf 2072797) (lf 2072797)) (node (lf 3260681) (lf 8191327228716233981974) (lf 3260681) (lf 3260681))) (node (node (lf 3825410071) (lf 1144052852877934716) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 139646433230902) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803303) (lf 87970325725196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309885) (lf 6789194542823244169252) (lf 3309885) (lf 3309885))) (node (node (lf 29140078338083) (lf 13691027532) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758980235) (lf 1144031961552781398) (lf 13758980235) (lf 13758980235)) (node (lf 139654084813030) (lf 8117288046444081840142) (lf 139654084813030) (lf 139654084813030)) (node (lf 3506545) (lf 7674737348549831868472) (lf 3506545) (lf 3506545)))) (node (node (node (lf 335889) (lf 98959536537605) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 9150620983040286703660) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775720983) (lf 1022405086678351898) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 5903651740395191353366) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957261) (lf 1144026464464650316) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 8855274923874838855732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690051161) (lf 127558583386172) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277079) (lf 10335256602) (lf 3277079) (lf 3277079))) (node (node (lf 14563942553) (lf 442414) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 102261024473146) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 7231952416195958210572) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 7674638259462424887334) (lf 3440975) (lf 3440975))) (node (node (lf 88859811084653856798556166) (lf 126458199326806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 9298240003512342544486) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919390896) (lf 7305703364793423233038) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3473789) (lf 13288128572) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384601) (lf 136348368306222) (lf 1384601) (lf 1384601)) (node (lf 16174686381) (lf 138546787041326) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962077846) (lf 1022431475360464928) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 114852565098911132447113276) (lf 90170020102166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1543675923) (lf 126452897726560) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424494424216) (lf 1080962874132430900) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811075) (lf 13959454800) (lf 811075) (lf 811075)) (node (lf 3457325) (lf 936836688792485920) (lf 3457325) (lf 3457325))) (node (node (lf 6375612431) (lf 117659824472116) (lf 6375612431) (lf 6375612431)) (node (lf 127008023060679) (lf 9372080998813587701818) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 114360350015526) (lf 3277145) (lf 3277145))) (node (node (lf 7046832169) (lf 131956831289446) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 1022431474018287628) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 8560145012202737745934) (lf 2007219) (lf 2007219)) (node (lf 12080685108) (lf 8117540274411494113342) (lf 12080685108) (lf 12080685108)))))) (node (node (node (node (node (lf 155655) (lf 1105974) (lf 7674737355146901635140) (lf 155655)) (node (lf 15637749927) (lf 138554572243056) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 15234859020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 98964972421172) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1080966172666970158) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1022408385884373028) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104597410012) (lf 91269531746326) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10403111059) (lf 126452763508836) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 9371981916323250487348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076773038304280644) (lf 15235481688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 7674701306558673305632) (lf 3457327) (lf 3457327))) (node (node (lf 4228079631) (lf 136351522422836) (lf 4228079631) (lf 4228079631)) (node (lf 1035945575462789254) (lf 1144026463994495052) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389501029) (lf 8559955861018387841038) (lf 8389501029) (lf 8389501029)) (node (lf 3408225) (lf 828759092486406192) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 16107217008) (lf 122059079008326) (lf 1335435)) (node (lf 12550758563) (lf 810742497369554988) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298454544) (lf 15234875406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 87970862596116) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 102263641554998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 117654455762990) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967087307) (lf 1022425978204897318) (lf 14967087307) (lf 14967087307)) (node (lf 3162371) (lf 104463671476246) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 1117019160485757030) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 126450682937398) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 8190993956846249820172) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 8191345248612301635616) (lf 3211577) (lf 3211577))) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 126450683084878) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 5903651735997144842254) (lf 7584211023) (lf 7584211023)) (node (lf 3359083) (lf 8117504237917893689392) (lf 3359083) (lf 3359083)))) (node (node (node (lf 122887) (lf 918828890909671468) (lf 122060555403356) (lf 122887)) (node (lf 130304007577741) (lf 8855355984270085161004) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564237461) (lf 1022407285433204758) (lf 14564237461) (lf 14564237461)) (node (lf 66527500640313) (lf 104463537258516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 79174434898054) (lf 1116994971095728186) (lf 79174434898054) (lf 79174434898054)) (node (lf 1098977826827436180) (lf 837768490630168628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 124806918275128) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 122055857782806) (lf 3260685) (lf 3260685))) (node (node (lf 3825475609) (lf 112161729380396) (lf 3825475609) (lf 3825475609)) (node (lf 12416589985) (lf 1144040757645852726) (lf 12416589985) (lf 12416589985)) (node (lf 136905372803241) (lf 747674507984289804) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227973) (lf 7231952429390097743908) (lf 3227973) (lf 3227973))) (node (node (lf 95119098552483) (lf 139651667968076) (lf 95119098552483) (lf 95119098552483)) (node (lf 42336231399437) (lf 139646433263712) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225344864161882050265136) (lf 738668408241160206) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3252619) (lf 114361557975096) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187975) (lf 102263507337262) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 98962489376814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038389123694614) (lf 1022425977399590938) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531562716496056) (lf 6493974572352735019030) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805715087) (lf 131950455947342) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 8855355988668131672116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 15235317828) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 118757591285786) (lf 3244321) (lf 3244321))) (node (node (lf 12550627475) (lf 786478) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 963872581281824826) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 999876089398919180) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 7674674288259443916838) (lf 3244369) (lf 3244369))) (node (node (lf 126455112851590) (lf 819296) (lf 126455112851590) (lf 126455112851590)) (node (lf 121510062301325) (lf 1022395190134030348) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 7305739393590442262542) (lf 958547) (lf 958547)) (node (lf 3408255) (lf 14496235580) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 13691314252) (lf 8191291225207982391364) (lf 548875)) (node (lf 12416589993) (lf 139654889193596) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 1022405085873045518) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 114358739402766) (lf 8389566565) (lf 8389566565))) (node (node (lf 9597722763) (lf 98965106835508) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 112155421147182) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769369) (lf 1022424878559035428) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 8191147084731138834454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220629) (lf 136347495727109) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 102259816349750) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 14898978910) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 104464342564896) (lf 3244337) (lf 3244337))) (node (node (lf 6375530511) (lf 13690830902) (lf 6375530511) (lf 6375530511)) (node (lf 5436416071) (lf 1144026463994642508) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 6124994650483552600078) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 8560118009296671146032) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 16644104312) (lf 8560262142076933308496) (lf 1597603)) (node (lf 26941055131685) (lf 94563234922540) (lf 26941055131685) (lf 26941055131685)) (node (lf 131955422757064) (lf 1022408384810631188) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523800631) (lf 6789149498030877360148) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797121270329483268) (lf 8926265398) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025196665124454420) (lf 139646433230894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14899970250) (lf 1044959919260631078) (lf 14899970250) (lf 14899970250)) (node (lf 3482023) (lf 8560181045397803286550) (lf 3482023) (lf 3482023))) (node (node (lf 83573018345606) (lf 1144040758250029158) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228341807) (lf 139646433083446) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 7674512144379207122956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 122056528871456) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 126450683117646) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 84671925010446) (lf 7449927727) (lf 7449927727)) (node (lf 3539307) (lf 122057602613296) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1171591) (lf 1035922481355735084) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1035922479140945964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134155184308420) (lf 1022425977131155478) (lf 134155184308420) (lf 134155184308420)) (node (lf 113643491687329514818043960) (lf 107762072190996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1187857) (lf 112159112151116) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 1035926877187260468) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523620447) (lf 1022438074040942648) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 8191075029336124031002) (lf 3195157) (lf 3195157))) (node (node (lf 10805780631) (lf 11543543852) (lf 10805780631) (lf 10805780631)) (node (lf 12752126112) (lf 1144050653250650166) (lf 12752126112) (lf 12752126112)) (node (lf 1117020816129196200) (lf 6789194529629104635916) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227975) (lf 104464611000356) (lf 3227975) (lf 3227975))) (node (node (lf 774711505958748292) (lf 15435874382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 51132727140365) (lf 1144046255204073568) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057856721) (lf 6494001589552452780046) (lf 132507057856721) (lf 132507057856721)) (node (lf 3449251) (lf 127555697705016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 117656670355502) (lf 1187973) (lf 1187973)) (node (lf 62125695688745) (lf 102258474139694) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415303) (lf 1044959918455324698) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007675) (lf 7969714098252183502870) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 117656670437462) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 1144013269854961716) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 1022439174492110918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 90170691190816) (lf 3227941) (lf 3227941))) (node (node (lf 2214813711) (lf 16643981358) (lf 2214813711) (lf 2214813711)) (node (lf 918844288368394372) (lf 102261293056058) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 7674728317161321299980) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 882796790993616934) (lf 3408215) (lf 3408215))) (node (node (lf 3288670247) (lf 16912449632) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 1022405085738827788) (lf 130306960629901) (lf 130306960629901)) (node (lf 974899) (lf 1044913185855340558) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 7674737351848366751806) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 14362001413) (lf 120959433146436) (lf 1204357)) (node (lf 3154485291) (lf 1116987273641312300) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 124804099702798) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 8560289127390813863950) (lf 2040053) (lf 2040053))) (node (node (lf 10403045515) (lf 1035926879268028468) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1080976068271767598) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 1022438072698765348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140204310388927) (lf 101165136543766) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10268876947) (lf 138547391594596) (lf 10268876947) (lf 10268876947)) (node (lf 102816283967642) (lf 1116994970222805046) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 8117504229121800667168) (lf 3424565) (lf 3424565))) (node (node (lf 10551960982613844508686) (lf 819254) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5973286981) (lf 9298194953222417596492) (lf 5973286981) (lf 5973286981)) (node (lf 16175177901) (lf 7010438366023221690382) (lf 16175177901) (lf 16175177901)) (node (lf 3539301) (lf 11811651632) (lf 3539301) (lf 3539301)))) (node (node (node (lf 172037) (lf 16912539772) (lf 120960238452816) (lf 172037)) (node (lf 33538124849165) (lf 7527109346167288709164) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422724240) (lf 1022425976996937748) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114800375) (lf 6789194534027151147028) (lf 17114800375) (lf 17114800375))) (node (node (lf 774698310208405636) (lf 136348368306230) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 138546787418158) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 936845486160740400) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 8191291199919214952470) (lf 3178761) (lf 3178761))) (node (node (lf 117657878806662) (lf 1144050653250650119) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216672815) (lf 126450683084854) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738633) (lf 82472767504396) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506491) (lf 7305658340891777351716) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 13690847308) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 1135039055815114830) (lf 5302231115) (lf 5302231115)) (node (lf 16175194343) (lf 7010483402019495477262) (lf 16175194343) (lf 16175194343)) (node (lf 3441009) (lf 936849882932019256) (lf 3441009) (lf 3441009)))) (node (node (node (lf 204807) (lf 1135001673023848492) (lf 204807) (lf 204807)) (node (lf 26941189349415) (lf 1135001672419639340) (lf 26941189349415) (lf 26941189349415)) (node (lf 134155184144532) (lf 1022439171270885398) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641238745) (lf 120956211920916) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5435957263) (lf 1080976069681348684) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 1144013269854765108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604047) (lf 124807857881148) (lf 8523604047) (lf 8523604047)) (node (lf 3326229) (lf 96767358402586) (lf 3326229) (lf 3326229))) (node (node (lf 12416393365) (lf 138550008840236) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 8855355991966666555450) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 8560081960708442816524) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 127554355527716) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 17046683726) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1144046255204073572) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367919587536) (lf 7305658328797149446158) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3391869) (lf 13153894460) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1253521) (lf 131948911902725) (lf 1253521) (lf 1253521)) (node (lf 11216124826914660876304) (lf 6442893358) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653068439) (lf 1022413883174158368) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 87970996813846) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14027202705) (lf 8926298208) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 1135006070466150452) (lf 136901614280857) (lf 136901614280857)) (node (lf 12986944728738332016672) (lf 1022438075651555408) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 96767761055776) (lf 3211559) (lf 3211559))) (node (node (lf 4228128791) (lf 102266661453876) (lf 4228128791) (lf 4228128791)) (node (lf 98531217785703672605851654) (lf 1144016568390025274) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859755) (lf 7969885229540465754124) (lf 1859755) (lf 1859755)) (node (lf 3178841) (lf 104464745218086) (lf 3178841) (lf 3178841))) (node (node (lf 3825541157) (lf 16643981412) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 1022418279878557708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 7969849201842958352398) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 376837) (lf 8117504245614475083838) (lf 376837) (lf 376837))))) (node (node (node (node (lf 1204359) (lf 1106016) (lf 114362497499206) (lf 1204359)) (node (lf 3959775243) (lf 6862999537914772619308) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192781) (lf 1022438071222370318) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 82473304375316) (lf 2007221) (lf 2007221))) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 13624369291) (lf 13624369291)) (node (lf 837768498751226002) (lf 126450682937390) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043033) (lf 1022418281623388198) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204243271870) (lf 10066821142) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 112156897542198) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394310) (lf 639588116927201292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 8117540257918819696672) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 16912449590) (lf 6509830169) (lf 6509830169)) (node (lf 7047159881) (lf 1035945568885194830) (lf 7047159881) (lf 7047159881)) (node (lf 1135039063399170220) (lf 8117243010447808053262) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3457383) (lf 7674737344151785357360) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1220741) (lf 94566925844524) (lf 8560280160873489334360) (lf 1220741)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832836805) (lf 1044959918052671508) (lf 14832836805) (lf 14832836805)) (node (lf 17114783959) (lf 101165002326036) (lf 17114783959) (lf 17114783959))) (node (node (lf 1171471) (lf 918836587491065914) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 1144040757645852718) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353229) (lf 11811971120) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 118757322850326) (lf 3293449) (lf 3293449))) (node (node (lf 5972893719) (lf 11543101484) (lf 5972893719) (lf 5972893719)) (node (lf 17047216314) (lf 138546787418166) (lf 17047216314) (lf 17047216314)) (node (lf 132506789404873) (lf 6125057699778824273932) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 792723698397610020) (lf 3350935) (lf 3350935))) (node (node (lf 55528357437477) (lf 126457528238156) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663171) (lf 8855473100950141190230) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 8191075022739054264334) (lf 1974385) (lf 1974385)) (node (lf 3539313) (lf 7969885253729721565240) (lf 3539313) (lf 3539313)))) (node (node (node (lf 335897) (lf 98964972404782) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 9371981911925203976236) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1022407285701640218) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933528) (lf 7010456384819777716246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288604689) (lf 8926265422) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 53332690051153) (lf 811068) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408159) (lf 8191210137324945391642) (lf 3408159) (lf 3408159))) (node (node (lf 14564139161) (lf 12482723886) (lf 14564139161) (lf 14564139161)) (node (lf 1017924579749298371) (lf 102261292908602) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 909355) (lf 7305739392490930634764) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 8560081975002093977638) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 131955757547606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 9372026979807314968678) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367650955440) (lf 7674638246268285353998) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3506557) (lf 972891874627551292) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646745) (lf 138547391594542) (lf 1646745) (lf 1646745)) (node (lf 132503030833297) (lf 102259816349742) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621101206) (lf 1022435873407041568) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139104597410012) (lf 6789149499130388987926) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1812111379) (lf 131950321729632) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1116991671688265780) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 15235416144) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 972865486348320800) (lf 3522861) (lf 3522861))) (node (node (lf 6375858209) (lf 12080382004) (lf 6375858209) (lf 6375858209)) (node (lf 127008023044291) (lf 963882476215320652) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 120955675049996) (lf 7584194661) (lf 7584194661)) (node (lf 3293529) (lf 118758396592166) (lf 3293529) (lf 3293529))) (node (node (lf 7046897705) (lf 136354877866086) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1022435872064864268) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 104463134605326) (lf 2023651) (lf 2023651)) (node (lf 12080701492) (lf 118760007204926) (lf 12080701492) (lf 12080701492)))))))
set_option maxRecDepth 524288 in
private def p33271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c028d3c1c119191c2e385804119361c2c021891719ce141468951a583da32ba8cdd19b00c53936031919b015d39262dc869e9c6700fc0218e331c92143c7264f37807a01042ec8573049d100e10b858b0382100a385c6170e15240e2db85208e171c2c49d86370b7219842ec83410d3d1c2e475870b0996240a385c70b04fa4692385c91700ca006403988570e1624a431c85b703c21482385c58b002a019403780c910fe0064039850d03c622e403a801b00ca14341c1862b042e16c4336803d00820cdc0ed840321aa08c41198d46880718ac2d8866d066e076c6e28f3708061c2a8d2c03d008209523cec79d0f9e1d728d1c49b08f546863dd8794a2e716ac28846bb8f8e1aec0314427884e45cc031517d80c645f40e151918f261f3c3ed518582a2020a24ad19109291f0e8c387c30cc51b663e886d88f87056c8c245f78fb21f0c2fb519f8ef21b3e3e986cea33b1c3413b4a41863a28ea514ca29063a29028cdd18b0d711dee3bd87c723331b9c0d150b98e521c3a361d0b90d85465e3f491958f9e1c7a3e2c7cf0f8a17da8c9c7c70ef546463bd87c70dcd463e31585ab090211fc26183710d2643d4288518da2b21cd23b2c76523171f4c361518985a2430a8c3c15d230b03cc0415183863e0c744205181875e197a8bfc8f711f2020a8bec6ed0d7145ee82d871ca2f3125c35ec0630d7a1df28b9d1730d7545de1cd814909de125c21491758ef645ce3e387668ddf1f1c377491b9232246c041517181d6020a8b7c15f010545b6141828101050c1e10c831f060d45ae1ad844ea2d30a7414d83bca2cf18f42dd869ea2cb19bc196878aa28b18d48a25163843208740e15131a2621a7a3b8c7cf0ee145862d384150aca1ea420347618f1a1d828afc0f7010545763a08738a2b71c848acc7bb0f3d434e2b290d30e694346337832d21a1455e337829106560c0a346c7e30e5e19b434685ef0605455683d87d4a2a743cc2bd51518bf61a028a7c7d90f0d45363ea87598fca1d6286bc4fb21ad452e31585ab0d15452607480c6a28f15d4259514582560b728a1c3730a2145062fe829b089e0dac018513f8b261a0289ec61b0d0544ee1d68082a2730eec25d84b2a1ff44d418b84b3053643fa89bc6bd00c544d62bc84b2a2671b9c394c7c70e511ea63d487d90eb51dfe3bf872d8f061cb2898c601062144be2d2868a8f5b1eb42b2512d8b721a72895c56b0d0944a60958ec6a24f18fc34e50f985360a7487c84b4a24b0e6c8615123877612ba356c6ad0fad1ad635a87d50ced442e8858770a24317f4229511f8c021a9288ec5b30f811a463368690a23708a40b48316a23301ec03f81a4a22f16c434851158b721a8a3c5c62f0d1d1ac6358878aa183018c86082eca227041c09b51118b4a1f02887cf8305a23b1a740c33503b63a02886c5b30cda18bc19b868ca2171f3c3f451098cda19d4398866d0c5616ac346510789f61452882c4ff0a06078a3d3c6b50f4e1592881c67d220315943ea87e50f4d43fe14e90fd878243e287dc09f02ce43e61df8030877b0ef41dc8030a1ef14a428950f5a1ba1fa2879c5010a0600c2878c62d09a21a2a3abc7bb0ead43be2e290ed8fae1f643da50eba09e1eca874c58521b6171438087e50f6542962ce90a4a1cf1694872c66d0d19438e0da81e8a1c309b42e44731a1921f8a385c4fb0aca1ea435687030f361f9c1348515080a1a4a357c4fb0e621cd435686af0e061e6c3d682690a2a100c2b246b38d661c2a86fc70521bb1f3c3ce50db842e09b413250d98ae60c42829d0530ac9435e1b98514a1ab1a4c8628264a1a71eec3d650d185220c0a12dc55b0ac6172412d8408a19f09a42b18408a19b086c148830aa197054c097468b8cda1a2a864c7e50fa9431e3dd8706a18b1c1c3dd87ea82630334065802500ee04c2861c2eb00c6430639586bd8f621af285fc35b070542f6029851903c50b260208201035a074215fc2bf0bfa0b2285dc0530406078285cc7d30dc904160828604a16f0a5418850b58c0211ea859c46b0c0942c601f8157010542be28d83a7212d42b60d681cea153015485450ab8406080412650a986ba0e02853c3a107460fc2852c2230af5425e0299096a147014c1028082a143040c08e509f82d60c3c84ec4ad0af5426e0818157023942661dd857aa12f07940178384a12b0e8c21b509380aa0e9c04150919e62170478e508f86823bda846c4ff0c7a1812845c0b7017242262ce824c816f00f405b508786860d1c7cc46ed8fa61bb2842c20100a606b40f2508380a6080c0f3474b8fa21d2a36fc30b03361cc43ec86dea1030be417d80828f8319b431783390d2515861d880828aaf155c33e87d50d6a1cbc3e083030ac217da2abc5570ab617dc18187c50f9e1cca83fc4b520fb0efc1c1507b8fca1cba83cc66d052218bc185905d0d1910d683484f0885f10bc03d8434a0ef104c1db83d4a0eb15e425a507384460c5282ac4f90c26162c82a50718b3641be30d8680a0db0a54163506b85e60b0a834d04f0f09419e30a8682832b04ac0ca50658b361a02831c1cb010541861dd84b2a0bf18442c783210ced41763f3905b8fb21cc282cc5b11761415e1458302a0ab070428550538fb21ea2828c6090b1a19da827c7e50fc5413625e84ae8a9713141db8373080d15262a480810a95) (ReplayFast.packedGroup 6 0x1ad238ac7d50fca1cbc8ab46fba09e1e3a032c03f008246d40324515908620fc194884483c713ec2d786331a6103264268843107e211427d85af0c66076c10d91ae80cb078c28a88fb0192472c032885f1126222445085870807183c10d867680cb03248e581e30a2a23ec30880650b1e100c43988c11232085c33bc33111e5100e0f1851511f6032403291cb03821bec201886711060cb433b44038fae100a37dc1e30a2a23ec064806510c6472c37d8403808207047a74065a3961454335806510e62304425891904fa3cdc19885b3237a149c82b89070e6a13ec31587bb0f3e144c0ed88b080cb18448e58515007a019400c804100e6161c20181e123821c5441f8867110621d413e824f065a16ac10a868c8e2b145438a87d786520cdc46547158a2a00f40208d3e8807100c4314707a29e1f5a201d1cb0a2a100c37dc8a5066222ea201c5870c22472c28a803d00821c1c38a85b304fa093c10a868d0a2a2292064c1e30a2a23ec3358065003201cc193880303c24704064885f1126222444b858704360a4418181db0c6616bc357888c81930194039801903c6145447d880303c24704193866b125a163c06488731182241c10b905703b618cc2d786af11c503260f1851511f6200c496858f05121844193866b007e010c064886704320c0c39787e50faa1f8a064c1e30a2a23ec401892d038213e400c80150b1e1844032807303c24704193866b00de00f400d8041008601d410b88c320ae1cbc3f2878f0df61f548e3850b047619f42b885b9096e0f44064838307f22354467840311b9230e0e091c1008246dc461492d80ca01cc00c81e123820c9c28a866b125a21cc460884b120e415c13e84fb03b618cc2d787351e6e1eec293879f0a2524b63fc83270a2a00f4020892d1a7f1c1c38a827d049e08542d985870c221a344044d3183b6144a496c06500e600640f091c10a2a161c30883270cd6202410d90570e5e1f943ea867d125a21340ed86330b5e1abc424492d896e16e4037803d0082010c03a827d049e17742bc83f9086123ee01e80412362460c4448321108923ce2d9868d8cd61a3238dc14321851c56308866b107e211442590570b0e1ad2383c91910b209f479b91bd0a4e434c4964515a3860194039801903c24704020803d239a14548e587070e2a1c6c190885f1142225c19b81db1e6a08dc6a4471b807e010441f88591082213419b81db1e6a0aa4718471580ca01cc00c81e1007a010402187f30e2a18bc38d885f1126225c2d98217066e13e40ed8f751e6a352428282330a2622ae86f82648e370194039801903c21c6c4398907066e076c7b6471b8b1e0704144861100ca01cc00c81e1008219dc38d82ab059a3cea38dc66b007e010c38d87410fc21f8e33e84b70e3f185c22b47158082220c4508919125a07040ed83351e691c1e020803d239a22c444388631086161c0e0821706421c1c11c886300ca01cc00c81e1008219dc12e8f3a8e0f19ac37f87410fc2417a33bc0411e9d14560328073003201c40f091c1008200f48e6866b00de005c00a8327067a031409791d3115618bc28a86770642217c44b85b3042e076c3838e791b8a34fc0c7823521a91c1e10b85b3046208dc86a8d31031e346233bc01500de0194062803f008220fc420884d03b63cec15182a91c5e361470e834302ea388a28ac07300320194020803d239a07848e0833d23a60c9c335851510e6224c4258907042e0a240ed905f0b6618bc3ee87db0faa1eec3e787e50e0e1c7c3f1826923aa0b7228ac073003201940388041007a47340f091c1067a474c3178017025e0c9c33585870c1e145438a885f112e16cc0ed8f3311e61eec3ee867691e7085c27c803d00861c1c3cf82650a2608cc2828d4a8e2b18bc1938041051207047998e3310ea16cc38a863b1cf623ca38ac60f0b0e19ac30b87150fca1f8c34984cf11f538ce144862f064e01042d581db1c6618ec4378e7b825639ea719c60f0b0e19ac30b87150fca1f8c71986928e2b13e43c787150a120aac29391d985be1982719c4cf10e1145630785870c5e0c9c8e0866b008220fc420884d0b66076c7998677051213e43ee87db0f761f3c3cf871f0a2a144c16b83710a4e14141538e32a3af183c2c38dc78cd619da455c041007a4734032801500de0314458888710c6210c19081c11156030c6e351d5831e1a4a8e9c06500e600640f080411106228448c88bb10b224b48e8c321239f07040ed8f32a38313fc8e051cd84fa088c12751cb8c6e39228e4c63502561f3c38f82d8a38f13e43c786fb0a1208e4293826b0bb147167a28e7b05a23cca38cc7190dfb1eec37e51c3807e010430c906c8cf319ac33c50578436415a8e0c53d0c72240a8dfc26b04c946f629e90c98b6e1762346c67721921a323afc7bb0ebd434e2c384f90c2219ac01e80431196434c441821b05160c0c1da872f0fca1e3c3ea85070cfa12dc1e283f911b91ad635a872ea1a7232c441821b05160c0c2d790d2a3770a7c30251b98cde086c1948302a36700fc02091b48f2b0aac385c7950f761c620f1d1b300e60194385853d0032078c43f8929008222e48dbc1db1e7546ce01f80412366227c8dac2f3057d46ce48b803d0082070442b91b184fa09528d7c513231a0c0a8d6c5730bb946ae8638734a3530e6c8cd47018fca)) (q (ReplayFast.packedGroup 6 0x4732930c61920d5497e2bc8250a4bb0cac1488304a4b7054c09a5259840a079a92bc07900fa069292ac5670ada44c2929c5f90bfa436434f5251834a01e417e515382d2059c1879152a49f01ec1b7524d86de1142925c36b089d42e685c8276a49301dc21c5247852a0b0a922c14f025d48f626785b12196104c91e88faa4871b3c35b5241867a48ca83fd139097605a483f523f84460c4291ec17b09e948ee14a8604a4731f9c3568674a46f161c3078674a46b02640665233844642da918c093016d48be0e4824ca44b4894279522da09a15ac837522b8c7a16ec34e52298e621a2a913c2f30cc1442e8858462a44b1e1c3c286ad209e19d42aa868aa447149c32f52218a4e487e1b8851ea43b030c6ff521b8e62371a90cc35b0701485e25c91cd082645de8bb87dea42b371c8aa8304a42716ec31e83a50766147a908c5bb0c7a149428f82070aa5483e0b68ea6a41b081c0f0520b836a0782904c105056a0472903c3670e7e018a902c7d30c921f263b687c8a4070db425d844ea4033c94789845f1ced47fe16f82c0a3fb185c2508662a3f7040409751f98d5a1f2a8fbc10723eb054409751f3842615328f8c61523df12f434147138e261ae28f6c157023947ae14f802702d547a604b80cca3cf041408e51e59e623c943238efaa3c71ae43898274a3c33a9c22f8ffe8f9b07fc0f887cca3bf04b436c86a8893f01f424f854d0ccd477604b90aea3b7025c06351d58c6e1a723ddc6310fd61fa48ac87710f76118429384850ccd474e1dd84bb095d473625c91c78b1a19d22a5c4130a9546de07580caa3631664260867ea35f03d40d2518f88d212928bbc6b109e145ce82d87c6a2c7370c0bb8da4a2c307ec861514f841207528a4c2110a99450e13d827901054506084812ea22f00b4097511388fe4426083812ea20b1ae43898276a1ef163425c9108a1e3161c33e50e98912192286dc21b061543561088550a19b03a406550239efe143c811508f86b60e1228ac52b0c91032628a80c8a11719b48c7507f853a4502357c5b50d5d393601a8e4ca0f30edc8b0425b8b6a096a82bc66d21a91b7e33786de8aaf19ac2ab40c5809e03126a5c26d21d134c601e908a8fcb0cd469847d981c245da3e9c63122851f4602a907e8f9f0cb483c454b8b5a152a3e6c4fb1a951f1e33790568f7713ec8b947b98b2e46c23d8c59723991ebe01c9162860f19bc18347ad8b52436a098c05102611eae19490cc8f1719b43c54799875e10c23c8c343211d141e27c85068a2313ec28841c38072070a1b3c03b06cd0da601d8368815700d405540ad806a02b2053c035014d02a601a80a8815f00d4057412d809204b2089c0370225077602581dc83bf012c0ef4115806e04520e2c0390389044601b811086ef01341bb4379809a0de21bac04d06e90dee026837a8d1f19b4347451389f6144a3aac7d90ea91e363ec87908edb1f943cc47698fca1db2009c7b100251bc63d886f08d8f1ec436347118f621c423a8c7b10ed11d3e3d887508e8f1f1c3a346db8f8e1b6a368c7c70da11d063e3874e8e4b1d0439246ff8e821bfa371c7410dc51dd63c687748dc31e3437047a58f761eb23c9c7bb0f711e0e3e787cc8e2f1f3c38b47498f9e1e4a39fc73f0e911e0639f87808ed71cfc3b547538e7e1d4a3a2c7830f491cf63c1873c8e271e0c38946f98f061be2379c7830de51bd63e987448d4f1f4435346c18fa21bd22b2c7af0ac91afe3d5856480c71b0403146b98d7e018a35bc6b900c51aa635b806280271aa400946ab8d56004a871c1bb0a151ce639c87410fde1a4a869c5a309f643da865c66d222d0c0e3378302861719bc18543058cde0c12184c66f061119d633586748cfb19ac33e467b8cd619ea828c66b20a11a4e33686928a1313e4284450b89f2142a83ec05520f9225e2808896a17f014486550af809e4522481c4ff120542b602990e2a143080c85e509b80aa42fa82fc05122253fe62d890f09fe308048564f75807e426a7b6c207215d3cee01f90a083c3014c0f041e580a607920f4c05303d10e1602a8384871301541c4438380aa0e0a1c0c05507010e1e02a838683cf014c0f341cf8082073a05dc03d017502e601e80b88373140c0dc435f8a020d7a08ec03f0239033602780cc8a4b13fc292413380a204ca09bc051026d04d602881348197013c06540c7809e031a05ec03d017904be028812e8a4713fc291452189fe148228fc4ff0a3d073602081cc83ab01040ea41d1808207420e9c04103a50dbe021836e9e6f19ac82f4d3f809e34fa010c04100413cd602991049d9b01e42a647a98f5215926a2c2350462351273dc4891c211a9e35380129cf3185c3304e339f9e0b4476440c5818a026404d857a9c633b54779816f1bb138be7c285c11ef9388e70d816f1dd538762448ebe9b8b15dc3024d859e0a3f8c2778fe6814315dc2ba80a121e5352e2d585129a7f03ac69f4d498bf617fc32f4d3f8136031a698c5b309ae030c3e090c504d124b62c581c104712466281857703a2093a47dc3b708261022479c6170946198a471cdff04be3dda461c63b0c2e126c33146698c7611fa333c6670bf219a244bc3a507560d7a401c15302a2198a3f1c6170c090086035802103a11f5e6fd8ff907fe3fc23cfcecd1ce206046de472f8c2e128432f46b58cd6) (ReplayFast.packedGroup 6 0x934129827b01714dde1df836ea6eb08342a64195867206528ffc7eb0fd246843c185090c9606ec8ff53738c020b028e1d1c30fd54dc63c687b4a5eb188c1dd84af0986257495b82e10ce74bd43f441c78b0216940e386230c1219d48e684b712c20eec25784c30d161fac3f487930f0619cc2988968a6df14c428490d30c95071e0e3896ea1c714c428350d38f1a1f2a339c5c309d219220e3c1c7239a0c163078968838f19cc18289610c2e1fec3fc895f12d2480c25d913923ae113c229936f063a0dac081859d12b60bcc08d91431c6602d405980830062071c14b82c09c67095412881c9044a00c2339c5811c6619cc86986748ce7160471990e30c2e0c1425b867312c2256c79b87fb0ff224fc4b49139077641fc0b38169089e12bc91f90f306c2130c19387e312ba1e2c31c87eb12d646849b6c5290a0d470e3c985c4a1c7371c869c61112b538ce54983050b4a38cc3f590e520d718bc4ae4e33a2b20bcc2d2928b251a199c4b2896b0a4e13ec3e989628df71bec2844a998c220c746e34305860a2a4e19c895c860b126c24285a515321a443f686b120d6258418291d712d10c169b685a509362a4c54c86910fd6468418284a10946185c2c086731c660a8479b90d308ae010c1b087fb127e25a48a182230b3a142c0dd824ca1a73cec89c4e33a6da19cc2d2849b15262a6434887eb22b2468418284a10946185c2c0896912b6470c14a90e302321fec4b2862d223643cc099931f0c0a4d944b5865521a614a4719895ca1c7115c836836121c54db6242849b1532169434887ed0d62160433a84f10c1e106454e506b883e12e42784a93893612142c085a5096e19d42f1860f21ca1fb435884bb1526107c27884c7154d418e30b829520d50c1624d8581060a19ec33a85e30c22169487287ed0d62121454c84f1083e418a54cc4c709962a62831c95f26de418c4b043058b02169425c830526da4dbe4af831f127d4db64b0936d063a257a9b6c95f20c7169489c81630942128c83182150f9e2572831c59d0ff61fe44ad914304a2093405a9062860b371c2f185e921ca1f9c82d895f060a058c89c8960a6d743ac2e1536983c6076c3d1872505b9482e2a1920b0a494d9e2a3806501054d9632b86510c094d8e15381c2a6c3054432d865526bf04cc9aec1090c094c3e0a9930ea51f03f408943fb8ace15c41fa43f38a9a4a3c2a943ef87f615ac1f943df87de0f7c2bd535b8536089c18b535982260b9c9abc72d0da94d561c6835702224ccc1b3535382a2081417e535187c60dba9a7c0d9006a012407e934d8d6e1b3c088534b8ada15e41fb534980c2017c02e877b8ef612429a3c3a70a360e0a352c5bb0d491cfe27790428d970d9c39f86ca8aa315449a2c07d09494cee266933aa68703dc21c534180ee1292811d02320894cfe1f38438a67b03c421b533b89922a6299cc3a7070d4cde2fc8452a66b159c2b883f6a6671cfc36b533182ba1292997c5c120954cb60408079086d4cae32e8550a653041c85f532782120c5a877c58121dd4c961c986baa64704ac96c8ebe87d315ac2bc824c87b70f6c1f4857aa64307dc01c8049027a44da98fc4a50c2e18e4302531d888a181298dc10b0c094c6607e8110a62f06c40e85315856e047215ec20d0056041415e81d0a62708040f053118226002c053530f88e204ca379c6f30d914c369658110a61703fc088530988ea0e02983c09101714c1637986d4a60718fc34f5301811e039406352ffa1ca4bf682e8302a5f7024c07880b8a5f308240e850efa1de19d289dc04322754bde89b80630dba1d4c096801106e94bd63c1864aa5e7187c22a52f18bde0c0a977c39b19f54bb66758cab0a1e3412975c21b04cd423e1d0908ea5d31e0c3f452e78352070a972c243039d4b8e61f82a919314b863179140a5bf41a427a52dd83b61f9296dc5fd062d4b3e398867a954327ac967899b15421fac3af89d112da499425d89c0a5b3053c09a52cfa59e282296bcfd306863ee296ac0e701954b4e2d98692a5a306046db52cf89520cf4966c313062a18042b9869ea5971b1c36952c7a26e4b1a964c6230d1d4b1e3be8492a58b041c09952c385120b62960c21724d94afe09582d896af2d842098b56a57b188c8a052bb8c3e181282bc5b320ad4ae60e086130a114ade19c878aa56b0cec34752af86764aba959c5870ce94ac618e87c6a55f16cc34852ad8a4e142292ac33d24a6495434052ab8c4a1f12954c0f303494a9e30e8680a54b156c33e52a383820aaa940c58d25012e4e2c6858717254a86573841315d54a7e14a8dc5216d4a7616f82daa537076c8a2529981860edc13486b30ac94a5e387872905d9450633a87310d1d436624d86170c76230c23f860505f64502351c6a10d46180486c52958c82181293cc6110b1e49e25c5c58d17154a4e31b86a0a5230cf494386a2a51f18e4292528d8c721862945c63b0c312f96317862917c92a863e0928b0b662a82945c5b10f814a2631b86198c320bcc33152878ae642da942c14d025d4a0e14a8316a503163c523527fa1ea078a93ec6410a4149ee31981db03c6456c16b5279864219f293bc295062549d61148314a4e7149c290527184320c7c8ab526f8f061932936c0c30b6a099a935c2df118549a61489144a4cf076c7bb5265818616d447d52638c12))) (q (q (ReplayFast.packedGroup 6 0x15c02d814f02a6370c70893b7092d1fc63f8804d1c160e941d092f28fe301fc30f804d1c16309c08087f11bd60ad49df47f1809a382c1d2808100fe01ec30f87f0a793191c2828912912b0a9c2828894a78f04cc016935d0a3a0e123f8c04b1bb201347058c270fe2079401581b5277f24dc09947f19c22012c6ec804d1c160144613851b0a3a4efc70d935d0c8e04cc3f8837d010524de23c860491d3013470584751c32309c23c935d1c22012c6ec851b277e48ac70d88e90c8e47d46f548e9926e135c474509780fe01f484b53c5840a07929e0c101029a04ca9dfc51b0a3a197a9dbc04b1bb2013470584ef09ca383c70c83a3261211d4016802f026601f40f053b5829a05446c482a71bd546c630d91b0a75f03bc05b53ad8536089c18853a58a4a483428f52f5883e1064547507fa27212ec83f52b38b3a094a83fc01b052a17f483f836b08ae4ab60ac8f3aa1c7182c8714f938c6e4e927a4c0f501ee0d3a6b3cd671e9208cc7c9512981de03dc1fa51158b2a10b4549c0ed07ed1bee07391da8bdf174c2e6857a838f071c4b685ef0df6259488a897309aa1bec4b285ef152644a42584a93896e1bec4b2862d275a25c418284bb12c216345499140a253257482f9128a4df49bc3f45115867a445294fd0810106151c33346fb8df6259a914c62f21c91bee9da8973099e1bec3ea904f24511bee9d689710bde0c148e68961256612dc89146ed8c824a7a2f7c1c712da17bc30f86ed227e25c2376c6ed12ca4edc4b985ef0df625bc3118295277e4f0291dc61f24751bee37689650bde126c94545ef92b64edc4b986ed12ca071c4b692f512de25a437d893f0bde4ebc4b845ef8b16070431d84c3060a3cdc19087dd0fb61f548d08717209e14248a5852712d616dc28f896308d216c433385e105be17bc15546fba5ea25bc0e3896d0b2e4ab44b586fb27854ab697a896f0c2a25c411193b712e6130c0e3896d22961fac3f391a10d5a1bec95646158c2a41929e1c5b70a7a175a37dc617038e25b42cb82230dda259431d93b712e6130c182906512e2161c24d865f0a4e14f42ea896b049a452c0dd86faa5eb4bd44b352ad9e6e24fc2cb83050b0e09f412685df03764ab297ac1c712da4eb44b893c10fce1ab479b893f0b2e088c9db8973060a1fe43fd91cd12c24acc25b83bb2272059c0b490f30af616dc4b589690a564bd2959c305256625a29e0d3b712e6130c91453bfa77625ac30f830512d24ef62c3852b23fd4eee27f864125754ee622a83eb08a54ede3768965276b18fc0e3896d276716e49d253b18b264a9a2f0d21b0d15177e2f085670bbd1f4e27d87d2a75f185489f46ed88b21bb426d53ad838e25b49d3c59320dd48a695b895c8ddb1164376813502a2053c19e834c8ddb071c4b6895d0256258c4b38459067a472c8b3896f12d612241b986ed1d7e0e94758521f8cea1bde8fc86488d2b14443248371090a11ea2a1c02b03c1071e0e3922912ba18d44b241c7a4521a540e385810b0625c49d18960838f071c4b989670a8648a49d3869512ca130c4b185a708324ebc2e18527275a071c4b9863712ce258c20c85a7060a25841db86f712e247343ee875f0a96101c90f896a8def071c37b53af8c6e0c143da87b30d5a1d649d68961076e152c8e6840712d625c41b884ff0c2a147c9058604a75b18dc3fc87fb2272059c0b490f30fc60c3434f469592ce258c4b2830512de1224902896b038e25cc19e91668a87071c4b9896312ce48a44b283050b7625ac2a1896f091248122a1c1c712e648a49d3896712c6106492a897112ca1a542b785bf0ff21fec3f18543053a41fc4ae8137085e04ac75d52058b4e13ec2979204a757054409a53a98eda1f529d3c1c712e64e6e19e86a2a7131f743c985c2a453259c914841912c548a64b18967038e25cc26c85bf099a46668e9842f207143e625a83c121f141ae35d9198838f071c4b345998a6219220e3d06b099e169434587eb0fce1fb43c986ad0d62071c4b8922912de18543418681096e15f42cc896912c2107c27885c3090a149c294865f0c7225aa914c5a5099e1a2c3f386ad038e25c4837925512e616944b383050ada15f42cc859b12c224fc4b4841f0a624dac2e1939b27111bde92a89728a87160424d896712ca1bdc2a189730b4a071c31692288a87150c4b446f78936128c25086f6a74b0cf434f5229898e48a23b4d14d0ce91bde4ae8965026a04ac376c96b12ca258c1c383731d61150e24d89650946121431b861709fe16ec915916709860cf409a895f12ba04ac31a86ed274e150c4ad878f05e61da49d246ed8c6e1f8a2a1c95d0c6a143418293a712b60bcc14b86611d2e149c2a1920b0a1207841b881f71d0e11940d4876f03ba1ab437b8dc70dda0c7c0e153a7863a3a7a9d2c66108ca0dc490553a38c2e46c29d0d15d0fde43929cfd0d30a114e762db896aa7370c9c85b53998d8a029a9cbc0db04e6029c8c5870ca72b434c32453938c921f2428853918c964e3e3c187b6a71b16e4893538b82c612ca9c4c95b0f6e07043a48508a70f4ba48725385841a07529c1c3ad06dd47be1b083d2860b47bc1828970a7030dcc4b1537f8bd2178c2f38607232a1dc416c846305be121433151ef8c0e47ba9bec5a50b06107c2e1537b84320c0a9b5c5a50c4614c49b590e4a6f3) (ReplayFast.packedGroup 6 0x260048366a99b03bca4854cb854e0452361c6c30345532607883e7260d531e1e18430a98b48442a454c38ace15cc126456184221582a60c09f013a15eaa5fc0f70422175414254bd81ea10e2a5dc517070552e62ea90d4a8ef03c4a3b40b1816200c2a5bc297006152d601781cea62706b498954b3896a52c60b38030a2f70a4416e917b060552be31f8e48a95b03a406243d3876e0f4a876d0ed0b9152ae1d18382a9531144227861f1e754d0603d9340a94f16a413354a58fde1a420cac1950dc61fbc3e05487a90e0fc2a4dc4d52935528e18f89a8a94343cc30b835b0c0a0a6c0185499a932065aa4fc14f22114db62bf936ca93b1364257549ba56e0654a4cc6e10fd9525e014802d02d612caa4ac419291d524e0769491812202daa47c0c31c1d52362c08a98a91718242f0548984361f3aa43c59d016e0fbaa42c5b70a3d4c6609c9318a90711d40995481845a074aa3fc3cf28fb021c06880a8a8f709042bd43db87b602e2a3cc3a50105467e088919f092551de1f280b8a8eb16fc217540181e250022e7c0eb018d09561d885cf0aa5092e125856d04a951ce28681e4a8e3068c98886e4a8df146c0f2546d87460e02a35c3a7070951a6076946787d602e224ac4950345519607680b8a8c70f94218546181ba0f34054545f811202a2a2ec2130105428e0af90a2a8b70e941c054598dca068aa2bc3cb06cd515604780e50171514e1069092a8a30404099544f875e1292698c0911a6151360269324a897005c00f8082a89306c414f5447802a007404142bb85760acc3025311a3164c429abd357022951161e880a8a887047430b8104a88318ec31c8384a87f01341ab9206a87b0acc0e8543b8426153aa1cc1412615024e04980950af550ce2369432800f00dc0d186e50dce1b3c35d800702211dfe24b877f05d94d3601b934ca86f26ac4c0831d13f150d604383cd015509fe2cb827ea867054c962543181ca02daa17c641094950b601e80ed01051d361b386f50e991bce3048dc6815b02b437992e6a8570eb42a9542982a611b409954278d721cb417341df80960e4c28786b90df2077aa12c1450222467c2485423870e0e2403d94218052031aa0fc49b283b185c22a474f8e9e44dc0018374a83710dc218859507f148661d092188ac303dc2b0541983ca009c063541780760e5c89b54158b364542a09c45f18b15046284878d0f3502be06c80aea81f025c87948fd91fa279a9ffcc6b09de31a244ad3f31129331e2bb93fe986b30d46458cc7055230caa06c0d318354ffe129940304a12bfe152814302252bee57d8aff0a5e2bf28d2d3ff234a3262a05c149028230eaa04c6d30221501e020803d04a5501689b86470e560bb2a01c50325f11306260836e986b500c61a82a31859500e15282a7191950061f380b8a7ff07e40f98c86a7fb00ec01c8c8ea2fb06a48be53fb81b203845fe53f9a7ca27b29fbc6bb0d6e1b14988c6cf26214fd64df852b13794fce00e806701714fc615c8936a7df33ec2778d04a7db012c0238c12a7d7023c06353cda156079264ecc9d197a07bc6574c9d83fa07cc64e4c81874a4f3263fcd0318fe32042718c7c9a07340c67a84e519f1340e27784e71a054fa661d84ef18714f669db8d12a6d715fc9b553b789fe4edc9ec93e78a5e14c44f9405b829a016a49bc503126d4f9627f89e90a56279a9f1d3e3178214c45e453e38a5614bc5e153e1809a012462753df81be44129eec5ff09fe14041c1848099a7344c683864719a54f6e1d9854ea7b313fc9ebc9fd0a5627d29ead3d509de13b468053d599ee13ac67a53d38a064f4610681d0a79f0834127427f84fe177248cc06f00f203c407b89188e8b1d1435c53cd89fe140423483848ffb1ff43ff8082a7971fe43fd8082a793341c67f84ef19094f1e1f093bf87520dba44ec03f11394ede27f93b593ee281429489fe92030ea407883e5087123f64f4852913d523e627f88fd11f214a4480533f81e24cfa9b0c0f108614c3e2a285d6a30317fc2fd83b123011b0636086a8a12f135c5cd493784160742474c14103e64d3a44ec103112b024487947f1876217543bcc0f7086d1af62d2862321c9015e02480571b49147635e8490889b0bac3bf849280af309c026804b1c1637643bc851b0a3a113402b865f0cc211c49b0405780ae012c6ec93531bd6309c0268e0b0ef21474226935d0a36386c1648dcd0fe23844323889d276a0a9c08e8d888fe3012c6ec8c27009a382c3bc851d089a4d74987444d809a382c0258dd90ef2146c70d851d00ae309c2fe861726a60b246f58dcd089a384498e84491c0e22546c44779809637640268e0b184e1de40f2802b036a1fc449b909702651fc60268e0b009637643bc81e500564c3c70890851b9a015c30b93531bd6113470d83a70a9d113630b93c90c8e381c44e844d054e36223bcc04b1bb242146e6804d1c16020403e87791c2211c41c2802d02651de60258dd9040a37ac1038e1b00fa015c24286470cce22741538d8900b7040408e4057809a382c61380570c3e11e49ae812f00963764613804d1c16187c02b8937036a11c403e88e903c9015e0258dd9009a382c02b87f102a2054c84b8deb1c22146c3238e1a80af0a8400380570fe2046c02d8d890ef21b3c08947f18fe2187c0258dd9009a382c61393c680b7)) (q (ReplayFast.packedGroup 6 0x54fea9f8772a54b416c35692a50605575e297918d8f5646340f155d58642486a96ec21725b9574e98094d707ed57461d88430ab9f169491c529983b64a62ae6c4d90ab94e56298939521c5572e85b856d254d572682e830aab8f4ca424155c5a1be09a2ae1c20703cd57060ed86c0ab7f14bc28855bd8c4644baaddc32f0f8d56e627f85491a25519604894648e17070495c870b055d56de19d90e4a5ff0cc42d9821b25fd56d6a60816aab6709b48e145938b261a12ad8c27d069d56be2b98250ab5b16c42c7948aaa475484a9184aeab57165c12851078b56441a33bc31f0432163c33b55a98a622f02ad3c3bb293956960e8824a9bef0cbc0618df68cf30c7433c55a38b1e541aa0cc203283156861979506971b039c0634ae9971a2eac20a8bcc95cb2ba4572559fa93a15c4ac2559d9fce3fb43238fb8ab3715e41df83c1280e00c257ac5712b292ba657a841515d102ee05d953d012a12caaccc63f0c0955a631f84d9293a12c42ba83c12ad1565e2619140ab2b136425a5593808200fc16355918b66486aac7c1db220d56362d990e4a12f135484b46798cf21f1aac5cdf102fa3c12ac4d4c12ad11a8631f84d90d41561e70881751d7d561626c9126ab07063c74f5581818637c2abfcdf91d4605d4785557d8b76147aabdc3bb07ed4aae27d92aaaaf343f42ba8604a1fb0a5c87e5577a96e1812abac39d0d754afe31a92be94b7296c2948a5eaae718e428f5571876e1e92ab7c05300aa1492ab6c579049d43e62d190f88f5b076c3d647658eca1092360c5a30a5e1894289455d8c7e11ea149c2d905b60a4c02586c103b90f5621080d90b9215741ea556b8a5e189432546f98b4e1712355c6f90d5546ee016802f237555a698d816aa0430dcc81055678b4e5582ab2c07f00fa154aab1c57f0a62170aab0c4150b854dc687193710b8549ce863879304ca17140eb9272a5d716ec31e85209e5b46ac9364e758f661c049754dc19e5a37040c78e74aabf010401e824aaabb075c2905099805200b40b54e698b2a4262481c641120536d66da8e69031e3c0aaadcdbd1ce2063c7934e9daab63a740be8d94aab705e40ba8deca507088c941555982fa3642aabc1db0f9143e629785c4a0eb41d487c831687bb0f741f6857a9d5f0dcc757536f8afe4dbaaaac0930171554e31489a0a6f34de40488252aaa303bc05e554f8ace15c41f8554d8b521712aa5c6390a4155262b884b497c714a45f155478eda1ecaaa2c52f17a9550e04f809107ed42d685a90bf09051f2631285a30a5e144c3e4864aaa830fbc1fb8043077954fe8ac9106aa7b024405d553b8f4e1ecaa9cc27d2a6f165c2ee553584360a440ed82d704ca54ce8638720a6e717e49b9522f844248baa98d1a10f26142411885c4aa5f0b7c325552d9bd64eac6d24099a3d2033404c8316aa5705bc6f85529a75604d40a682c2aa4f0eec2ca9152aa4b161c3078508a1fb0a6487e84b4aa470f040185521877e12baa8fc3bb21495476018805529ed1c5638a8dc6aa37165ca8cc223049919ce33986bc9157076c4559504aa2f084c2a951c38b4a15fc35e85312385545631b869eaa2714ac0f154f18faa157ca785511874e0e02a87cdc70e624adaa86cf370e624abaa4cc5b309ae030ca4c8692a5f3167495992f904a14e469c885c4a1a7162c309853126ce434c95c52e98a624ba2a08c57f0a525044a8252e9866e4d9c97486bcaa170c8410b826d1e6e24b437f87e0a437486c87255098b02184431186bd0a621fac3f487e723421e0c35685090c960a8c6e355079532455495855058a52078a9bdc28b06364dea9b3c2e10c52192a94cc5b52531001e0a080068eff052c3bf444d8296113298fc54526cd4bde27f931e80030124000508b89f6422a91cc5812471467e03d92f6828b05148cf543f871a50fa056c1ed0159077e0f981de8e9f01343a7535982864d62905c601241548163189204a0f3160c83c53a18c5e4e8236ec14b0db9522e311948a832b13540ca534f82764d3a942c101250915461d98550a6d318cc9b4449f80fe127a6a5c5a91a9553e614894f8a9ef16eca7b52298b4a48a2a68c39f29a1532e0a194caa17b081c85e543581ae50d2a4bc3bf292d225601e8894a83303a4a0c550382820442a80c155235d4d8e0fb9362a657084c9954aa189862a82a7fc4cf256d49962669264a9fb0834a6d535187624d42a5dc3a7297552e61d894b8a9f70464979543d841650f2a15c20d285551be103946ea5cf07b497349198ad22462871c57f21c5331e2b48cc68fa716b43e9530987464c22972c20925c91f3631587cca503160494047ab8cde1eaa4afc1c712bd50c6047943080af011c02b46a58c7a1a9283ec3a320f9426e1d0909a9fe301047f853a1865a4e8486854f984320cb418154f78c7a4e9291cd239245152de14c94b6a9eb0e7ca124679a2ba1f8433c54f38c6e44b2a78d07b060553be19e9130a9db13649c654eb8aaa156c97f54e9818616d419d84d70d261fac863875f29cf09a42b1840ca2df083c8b754e584120732a71c3b10baa53861088552a9bf03c405e54dd87460e1aa6dc3ad0a9d4bde2fc9441089e11bc9a046dd8c8e0baa000d2f70e9e000436e812ca9b3012409f86baa9af03ac8ed54d582961aeaa69c5970bb553460a58647092d533e01d87470d76) (q (ReplayFast.packedGroup 6 0x432b56c29b044e0c62b55c12b09b63a92a78ce9f02ea37c2a77cde502ea3a4a86bc5ad21ad53ae2dc94ee8e73024401845ed8bea17b4198873921b5486ea75921b29e2371a376c61f0dd95aa629290fb0a41072630f82952b260722737d1552ac536ee6dd818d1cdd42ae85581e6a113088c84454e78b6a030c26694e6ad0f37ac74b81751df545f6025917c860f0c7c183915523ad5846915968691f713e42c4961111f54e4e31383730b5a4e4a0e4c1c9250554b6061812b2a595a9e09596a0a1d3189c87455618b4e5582b52c5b727495a8e2d78510845f067c0d09426835707d411781ab03851a5631286948393072491951f981ee10c2379d1f90de55a860618da4a72714ac9c9569fa09e4432adbc5b32b6d55862989560a9d308ec06d82388a3f16dc481851f03ae53a2b4ec147034644cc173569b8d06267aa74c37129d15a6626792aead2f18b44f056958e621a42afec31f2bf95a4e1988690ad23085c829568f92de44344ce52f18d221a3c2af92f0ad1b153c2ef568b8fd64abab44c59729861772a9fd53f08cd5a1e2a4904aad0b16943485683842e529e13694a6ad03086418f8714acff04ac36f56258a5258929bcc62f2bf943ee1d3820d0aa50726187915326f2072487d567d8ba215ea90ed1e9243959ee31285810a5e487a9d4c5810d824ea433a47458c2e198a29dc7450a7559e62d284d50c5a1a2ab3bc3a5070959d61b0844eace709f4ad547078e0e13d2b38d2cb2631432e26b90caa8bb0ec4a2e566f9c3205d4763566d898e18b4897566b8d5a48dab34c6230d15599e24d847eaccb0eecaca5663840659860d981e0acbf1d7c206517d83da45f2b2ec135025e18ec9ae565b8756010c02780e922dd59660aa8f3a82271b4c0895191aa4a464491b543d8f261cd283fc0fd26991b760ff86dc8047008c83f44d18c5a1342883c62b220d4ae62c592b8a6570ecc99541b1836250f29dec60f277947fe30591fea9430154a50565185de59423cac58b257207043ca56578b2a1762b2ac52b17ad1cde93287610e6d594e10d8f2d256155f631e957caca3083415f55f18b1e57c2b27c31b14c559360958ea6a49301fc924564b84120d4a1eac0df07a9592627f85b70bb6024c13e93aeac8f0cac185564585220cac0b6830aac8712fcad356418a62589ab1fc077086158f620983d2ac77133490b56398f26589ab17c57f271f14c42cc938f2c4f169c20c85c2ac4b168c2e1561f8a6227eaae2c1db2b8a544ab08c3b70f5158362dd85212afa075c1b88269081658163b08708a3730a448dc556384360c0a895c5a70832558a826d12b2099576e8c88674ab930d6c1b75597a27a27e2870c41921c1459620c85c8a283107c2c185c88d07450489e832d0c5245943419141227a44e40b1948912e14e76b1494888d0744f48a089f90fd625c44e28683076e27528b2d60521c94506b17832d0c521824b129165273a251c2c684b92282132c4a4539d8c1218a41dd959709764e72acbc3bb2c4a18a425b95c9043624fa9cec32d2b2d4596304962f065a18a48b2939d2b9e12dc2679140ab9f16342c389bca73b12ec8b2c6092c5e0cb4314829122ca163425c91cd22821f54261904f20f643942af960d061545968b28629137a13e42c395db12c14596b0895cf0c1218a42ce83bb23a6572426182150ab6086c8b294070fd646844b6827d049a09440dd81cb016a25a43fd85092c3e14ac9ce561f8c3e1424285852706c2534c22b842b2c3d565eae484af0ab6565ab08d611063a25e41dd86292b92086c4ad55dbabb6589c3f555cf8c521824b17832d2b9e12e4b1b84b7137a0eecae4821b12d158de35e87e90f064dac2748598ac6b012c02482dcac67187c227845306da587ab18c39320d5566e1268251039200c4acd8091096558beb1586090c52259caed94890fd61f9c0b186ad227226ec2c691c7096e589c27c89e6ac5b06b49e855718b1a55c2341c4f90b121a0ab15d13d13dd58a60b19138ac4f086c34183b52b91589618f96108d0719bc2d9821b0f49187630e8682a6cf18349b3562383fa478a871d0e30b320d84242844e8b33182c2cc4b818832107c5c04ae3883e2b8a89ec4bd227957b630595ecac430eac22b561f8236020ab0ec36108ad586e30585890a114bee2cb827d0496530c12692fb2a71586624484f0ac2f0e7c35d561588fe190484d5613a1361152b08c6290c1257f2b07c52f0fa558360b184b089a316c42688692ac0b16ccb0255fd85220cb4a758dc72bfa486ab05c5b30329582603c807705f9581e11e82450af558162d88aa2ac070cfc1a55601a1760d4a1bec53f0c8216dc1be851ea91316cca4452c184da4b02affc64108fd4b0e17092c295eb2bd4ac2521ba9d6486aafec7d50abe41ec8684d4b8a5e076c6a5529589fe4a52afdc36107a557e68f48e1509523862afbc291061557d60848136abe7165c2ec55efabde0c0aaf8c31f24e257be8aa867ca6e314c49b8555d8b7618f4aae55ed8a6254c2af5ca3b1e6e2b6aaf3c5672bcd57a62c08674abcf4cd41fc83a9086d4a6619a84fb2531579610790b0abc701dc14255e1a4ae0d22aefc15b034957761909580abb70cdcac6552f8f0654ba953c59b254d57261968291095e12cc26181632b921a3a9d0c21927415766015816aa4430edc2e19221080d) (ReplayFast.packedGroup 6 0x321c12687948e33221449682df0aee180c27f826b06820c44497871917be2d2c5bd885b8c6616bc19495348e33083c5eb815f05fa180c2bb8341062209ac2fd85690d02109c16f856f0bae09f41418065075e45b448d893d10b65c3438c492f841e2f5c0af84270ade180c2b484ff0bf60bccac98bcb0bae0a0c1d7916d125e246a442c92d17ae057c213856f0c0615a42fd8a5b041e2ae417995931796175c14183af110a020a55cc20f17ae057c17e8ac30bf615a43408bd7084e15bc2eb828300ca0ebc442908094b724b42b484270ade1764561492d8b7e2ae45ec82f31606140c17c81d10bf615a4340892d0aee180c27f8a5b06820c44670831d2d9a2dda52dc5770ad2093452d8abf064232ca5edc1db19492afe1368a5a957313fc55f8ac30a522ae25ebc4270bf617fc32f84ff2dca344a5eaca6d19d1298e5318c7a97972f6427f8a052caa2f7a5e3cbc7073e0e7467a4bc7a5de3412584c39307223412583c501278d29b667d850f1951298e63a850f1905297e52f8d1294c313fc28193c494bf32c42878cf2925b13fc5ed49199a26339c2828c9a8f2b2f5c5308b08884f109c32e84ff0a06084c0f2879505e60bec9e9892d14c60ec48f98a5f123229b467249199572220c48c8c9a94db13fc1d891f30baa09746604a5f89fe140c10981e5196124b630184ff17962f1c5578b3d15f2076c6518c87065207045ba923f14b11e56213852705be15dc2b485fb05e60d049e98681049a24b452f8bc7167a2be45e88a590512184c190879494bf109c17993d306860bec32e84ff0a06084c0f28a5f279232c464d83b103b647cc55c88831231297e5a084270aee15a4179834127a62b5c1268c9b038228d2496c4ff17aa2c1c4968a5e8f87084c2ff84ff0bf647cc3e18cd494c7109c17993d30cba15dc30185690bf64f241a38681062209346708a6319352466536888503824a7c48c8a1a884f13fc2a482132dd2153c03f82fd27620ecc1d3838b0b7e5c2c28181e50ade15dc30185692a721774b57834706824f241888427119b256446689b4884f4ff463c8cdb19b232346508cd70292038402581ed00c6109c3b583ff0852305ca188c76919b0c7c50748a38dfe08ea38cc8a30e322332b8bd447016d5c561d99710ae27084cb74571184225a7ab87c5032ded323e6498bf1079a323a531ca2914c62c2a514ca292e1b0c8418f8ae0ae1713fc10994daa7734ee41b74cd58ade15a42ee4c7797f233541e68cd898e72fbc63b823318e55c2612881ce8de71bcc325570784be066262ecc43181a05d462e5705840e0792630cc5f18c208cc5f6570387665a7a79ac2031e695c0603d80792d3d42e62ff85fb0cc50ba685c82e8adff0f941b756fd99da13b4674438589fe14042388384994b321c2828ca4a34f191c8614be38642469a49cc48508a924be497852b12712f6e5f18bda94c72f6c0e08a62960713fc5815453841a514cb7dc3b307e52c0e5818529160d576eaed8506aceb12dcb3a5545993633041198c069d9b13fc5f0c07b1d992f6627f8bd894b713fc52d4bd997b214c42948be097b313fcaa28bd8adf3170466056f78412073a530c1c114c124b60e08c9a8e330a2c3098219038224b438c82aaadeb002ca8156f38a5656e2b78c66307664522a07c107281d5bbe2ff84ff0bf6152410396ed8cc60ecc2a656eb875e10dab74c3b12d3d5b9e25d9139077616541f883f9085a5242b72ca0d13f614ac50156e38ada15cc2ec517188fe12042618371220d452e1d79170a20f452c87a9106adc33cac81b84e7208d5b7e795904109de40dab6ec3210ff95b6e27684eb20615b6624d865e8a97152c3ce87d2a7131634304852f2712471ab6bc5450a8e020ab6ac16b004e548ab69ce0f2da3101480f567b8c1259eab67d039204e0ffc70c56c98c7e5b2228ac6250a2959a62d89668ac73161c8a585292c721faab66c529135955be2dd863d2add388e7118f30ad9714f4ab956918b1e5a42a29c04128a5565601683808d471a8caca56c980a2015424148e791ce23940185595ab2a133c26b8ba8ab2b2f3c889c4cd177142d630090b496d7078c4d646a38d46130c5b084d316d6434631f922b224e15c4aca909921a20e0c03f83a522251a8e19e86a2ad8f43cc95d46a3ad8e130c35156c7ad8e134c5b056c78d422daab62c333256a417486d54998676526205ec0b9017a165c049547980aa51e2b61d609069159fe19c833b14f51a1e2cd8686a7bf07ec9ef5533a28a54cc13455c7ab2a15c498154e9852259fa36fc0c30dbd434631f871bab8e5732157c413097240da11cc7e720b61fa438b87eb0dfa46842c5821905160c6c30981c12572434411c82ab29d20abc285839903fa1c6ab60d193092d46ae2d791aaad7f0c7c10c83312d7b16cc34656bb841e0a12b5cc58f2ba949a61959268a4eb031c8ed9274ad6f05bc6fd4351a5b20d42b40c5270fa555e62f48dc6aaef04ac8bd50d78c62435a880c61f0aea0f04abb46b58c3e136431f95792b2917ce2c796808be313e42c3910123ad17ae35a83088aaf17c42f285eb0be6155ab4fc4ff0a9d44ce89981a2a5fb5a7c3ea468d8d1a5adc2f492fcad6f43942f1868cad6b0cb491456b38b02371a1aec5250a420d74a8851ab865246e40ed91ab04c95ac62c09506ad5f08340e7410d8232))))) (q (q (q (ReplayFast.packedGroup 6 0xd494293dd211e2c24b2786b71c9a462c11680a928fa0214044888521e6046408181d318c12216281806b009e073cb2a452d98ea02c427f8f3525da014402a8c0f104a208c40d88852826117c29688f117f54bb679a8c750bf6339c3ec83a908a614041b780b11526010c2ff93e511e24f54af2866491e33cd45498c750292140467387d907520dbc1e185fb08a602c427f803501b24a149ee908f1612593c35b8e4d231608b4054947d2e1e0224b2a8a5b18da31bc27588f0997732f49768cbaa8a313fc07b842d197a32ec27588fca7cb140c0f591a52c66074262fc0351c9a1aec11682330d8a3fc4a2f8c5ea7ab301460092ed89d64fe28bac4ff009a011c84d8c18982300d435d8e4d0d8a08b4119947d1fe23042680cc0117ce2fcc275825f12cd31d62fd84531526340460e817518e934062fd84531526296c635816d18eb4a1462947d981622a4c2ba856907ee1f6463a8d0117fe0f3c5eb4c7595261f6467385010ad202c42ba83f706de0e2c9ea814918ea12448c986e701c2068a63aca930fb2339c2808569016215d41fb836f07420eb41c5808100fe4ee422c8c752782504a63ac5690aea0fdc2ff85fb18ea07fc0fc8ca722ea199466783cf17b2270a8bac4ff0a064fc40f291a4994f2fc49f88bf698eb116465393d50a0631d401a95db27e207445fb82a10c8e1dfa653d45127c131d60a480e127aa44dc3be849727aa4f923eccce70a0215a4058857507ee0dbc1d083ad07164ee454993d519ea2ff467d8ce9029200d406c804d18ea1f6428e4c7583fe07e466593f119251f6622c845f27823142058ca9319ce17ec66c80b1281a114c2ba8a5b096502c62fd84530162339c66c8a93228e1ce444e93f30786303c02a805309fe2094411881b25da2f54a09852b0a521f62478c4ff18d6317c621803903f2012428e845908be423c63340b199ce17fc1d68c75016201f40ab88f32d3d1c2e309870a8163339c27f909b016123861cd842522ea1242058ca9311c205242808ce7075a0dbc1e18cd927aa02c4674839b2de207ac103820d194e324402596f2816323842808ce7075a0dbc1e18c75152633649ea85ff01625be4b788c690e7222742408c5108be23c2b7cc391009a052403581eb041a227462f80390a3a116422f93c1188502c64708a9319ce31d466c93d501615bc627f969f0a9a19142df87d88163058c1c8804d152605242808ce7075a0dbc1e18cd9008613fc28196f92dfe5a7c2a686450b7e5bc40288101016244eab7fc1eb041a5bcc64956f98722013454981490a02339c1d6836f078613fcb7c85bf08521f643b386452326153ca7e849103d6116422f86bb278200e462356f9872201340a484ff0a9a15240f5820d0c8a125c3be9137260205bc01c8c1091c3339c63a8a9319b24f542ba88e1113a12cab79c03920d5238667a804f00aa307467583ff11c15bc63ec8c6902da3142b66cbe717d6296cb6656ef81be03645fa4b09961233ac1cf8cf0ad9b05b45f65655abb64f846118c1d183e30445f38c0b18320e7c0a484eb03f2036422f851cac9f01340258ca6ac7305240a38cccabb700e401a8bf0a81b0384a0654df806e00e461654139a0a504c67854d598b20e4c627544f93261a0c4d353f587d65152549ca931909454610990b09527339c9fa850122324544549836ea8975be46894a938aea15a407a8a9297bf2f7c4f654318bae4f629b8c57f26e14ff692793b6a7eb140488c84bb06dd4e5e0f7823504be4e5a201c58b063e100a9f1cc350ffd41fe09c907ea2a345440d24aed89fe2bb29e3c39129a92bb62ea914894472b64576831f14454ee628085fb06de0eac229531f8ade1a7a977cd132df233fa94fc4ff2135493e2b785690bad4546021850100fe01f4034807702ba0dbcb1985fb06da114c0aa944b0239339667f8cd98a020ea4b7f4cc18c1e161caed4ca5829e4b12651c50101220fac92794668e7301440838738990f03d463dc15d034931d628085fb075a4ee2624c0ed034931169428480982f05540d24c0f8bfe014402a848097c70564a274bdf89fe4f8a5ecc4ff27e92f5e27689ba97970bcc79d4b7d87ce537a52dc04f14b52dde07381a48e73140c280803d0e712d2e04480db014d2d1e37286cf29952d060fe944c9617084c32e96e89607012c0f986b695af180c2fd82c328052ae62ff85fb2dde198251ac52b0a52281245ecab902da05bc6054719899658e2213c71916162b5c2ff85fb084e198433183b3117a2d042bb86030ad213fc340835316a205745818a350a992c0e2b785690bba03d498f4ad796161c645a084270ade15dc30185690bf61a045a88b030bb21774b748a35841a09341608a3517c62b5a585c719117622f421385ff0c06140c2fd8b0b0cc2198c55f82110a8a09f41418083039e05641608c3515ad2c2e2fd85690d022d4421386030a063384581827d050228d40e7832105822b5a581c4ff168e2d04b798b4e957f17fc27f85fb2de2198255ccc450302303a52dc03f0a06140404b8103006128a610c95ee927b13fc2819704925f283c18e89b4925b28a45be964f16151c6638c8972910b312462c850f189d1e562b491508e331c640ed84ff14051c6627f850303d232c2213c4271a262984213856f0aee15a427f892d110a1c642ec8bcb17be2d2c17981db126e) (ReplayFast.packedGroup 6 0xfae9f5940c86ef339c001805d1526050428192e5088e30d40ecc11501631b3ca2c405d99ce000c223850325ca537c0778cd9087e0eac5498043187a30e427680e100ba01440a9838522de020c61b8c3303d601341c7814720d501765498ce70006111c66c8c3901c210fc61e84ed0a064b946168c2900ba30d46198f3503ee30bc168969c80bb2a4c6738003088e596c0ba8c088007339c0588b0700060eb4549819d279214042608527096e279c66089ee80070764001805d1a0a07cc5308caa80bb000c0ec83eb00b90bd62818c9d25ca469202ec00305ea07cc1bb81d919ce02c45838a93092232a4277805c892329840ec405f8aee15a428197091911017602f805d03d6140c5308c2f17e6469449b81cf054208b4a3842f586ee000c02f805d03d6076467380b1160e2a4c28193ef187e0bd449b81cf054208b42489471180912460ec800307d70bd428192e514c232721bbc00303b24fc417aca612349000e67380b10896000c61d8a932816076433f837719ce02c45838cf501c22f1c4788c6b05ea328c5ff42f580062a4c67380b1160e2f1ca058c3b19ea03840ec867f06ee00dc35b86cf269e540c62980fb23e9000e67380b1160e2a4c3bb8a93000613bc0ec8ce701622c1c5e3867f06ee052428082f5006e1adc03186cf0ea61e041f5836f00f61f64478849327fe1914248930717f912466749503269e04540088c5105420de49a98bd487d7339c0588b07152613bc681814907d614b45fe42f59526000c67380b1160e112c9f441338d6e462ca2f400383b2339c0588b07178e19fc17a8a9300060f0c3b3813306ee052416f849122f219149fe41338162339c5838bc703b219fc28080030786112c3b3836f00fe01ec1bb8a930292328ca2a80b9004a1dac01b88f10a3a319c22c845f0266310a3b5cc2b02de30223b3cce7160e2a4ca06945527f5000e67380b1160e2a4c3bb80b119ce2c1c5e381d905ea19fc00183771526052416f87670efa124460386b700c6462c3b5945f110a112c61b4885960e112c61c8c2b08520ffc2e08c0923ba30c23becce7160e112c1f58c39186e0ffca2a8c088ecf02c46738b07178e076433f83771526052401b86bb0dce068c5494491806e00e401a8ca717d10dde530964e80072a4c0a48ce7160e12443be87d9084a1d9c8c9849719e61d04a26800306ee14ac47a47d988b22a4c0a48ce7160e33a4026845f18a205449628c6911e2112c61c477d99ce2c1c5498777819e50349fd808f28cd12460a484910eee1d2c3be80e101be33a465c837b1e6a29b23bec4910efa23843a78ce88cff4a7c67342f599ce13fc84d8a930292339c0588b0727de0bd46028cfb01c22f1c678804d006a1adc36781d90896147461f84592826540c0a880fb02650bd6678804d1526339c0588b0719f603849f78149178e112c61f80370fb1076667380b1160e2f1c54985012c7219fc17a81d91a0a33ec60293ef01c2112c1f58c3f06de00dc1d08cf1009a1f6628e86b728261b3c39c943918dd076667380b10cfe0bd45499639160e2f1c280844b03b233346658bf7186613bc07083eb006e0dbc1d08cc9009a147435b845f0d9e312ca1c873918c5076667380b1160e112c0ec867f05ea17fc2fd8665152658e45e388850162339c2258b071526243c67a8c3b17fe038465187d90d6e4ffc3679438921f02c4673844b160e2a4c32389ed09de4fa45fe83eb194651549ff940d11e303fc9a641d98bfe17ec332856f0ad213fc01b94df18762b5c32385db03b1221667380b10cfe0bd42ff85fb0cca2c1c2b7856909fe011c4428647122624942eb8a34910b2ffc9fa8c1c8fb302c45498ce70d6e018c367878129a230ec5ff9439194631aa33fc5770ad213fc28181eb0cfe07fc0fc81f31916327c9e681ce8cff07ac27f850319a207c40f28cae85eb0bd454980d919ce02c45838bc70cfe112c0038c3e8cff0bd42ff85fb0cca4fe217aca932c72339c0588b07178e13fc68193ef05ea4fa433f8ccd03fe1f64675908f08ea4d3c62947d983fe2a4c06c80350a060134a2686b70d8a1b3ca8181152996002c1508c952902029a33fca9319ce02c458393ef05ea4fa46819639178e13bc66581ff0a5b12a45498ce701622c1c06c84ff27fe14b484d8ce88a5b03fc026934c85eb339c22580b083b3248451a890e816317ec67387d90752114c280836f01622a4c63a82f5127a14b40ec8c0109d6207c33f969f216242e233fcce707522a4c60084eb17e6012c5768bf503de5bbc0a4820d2bb641ac1c8929f17f5076654980b10fb2339c1d482f515da5bbc49e8c75006a149c549814919ce15a427f85fb0cfe426cb278885132a279c4e589ef13d218cc2d685870c1e141c3c7876d0a261f4c28881d907221472442c4eb1a1914b62168ecc85eb31d42808ce70fb20ea41b780b1152613fc28182f500f203dc075945103ca221468042f5952631d40a4850119ce1f641d4836f078617ec22980b10bfe13fc281852d2dde0bd40f28a6103d619949ea8cbb11e24f748478b0927c2317c52d8c1091e317ec17a84ff0a06079403e91fb08a50bd62968c750bf6339c3ec83a908a602c454985ff110a2fd468093d5009e02fc33296cd21620bd402d4885993a2a4c05896ef18ea05242808ce70fb20ea41b783c30bf6114c02184ff0a06)) (q (ReplayFast.packedGroup 6 0xd842fd8454822b15bc2b496d70bb102c602f8c84811f000c1b085fb089d017e06c805f01a62f9c8db93fa80bf017ca06808f0143033c063405f81a6309ca6b808f0aea5004259405d87622bb2003c35706e9000e6738a9300ba000cb778cd90141000e08a8a9319ce000c223843f09824ee4003837700ba0f0c27083850162301c3b5852d03d607f40fc805e870b13041bb8ce7000610fc22393b907862a4c1c2876b180632045fd43859526339c0018447087e13042b493b90aea0fdc3bb817519ce000c1d5867f19de0e1462b467f9902313ca198c6681632a4c00384e119ce000c223843f098202c49dc8377028200dc1e1804d0d6e0e4c603876b0a5b14b436286d12632344462d943318e114b65498ce7000610fc22393b907860ddc2b4857507ee301c3b5805d0a0651f4057822d0a5a5abcaa244c199ce000c21f8d0d19ce33640038a9309da33fa08acce7000610fc68640b199ce000c1bb8a930d9e50e4003843f088e4ee41e184c1263202c466c81150e7231442768c54822b001c6738003087e2a4c63484ed18d902c60038ce7000610fc5498c0117da2fac27094331805001e5498377028200dc02e8ce7000610fc22393b90786001c66c96ef022a19fc05886e50dce13045fa8b4117f502c65498ce7000e336402e96ef016104565498ce7000e336402e96ef06ee0504361876728b22a4c6738003088e10fc02e96ef06ee05049dc83c30d9e130408a8bf705420a9c9e98bf08ecf2a4c6738003088e10fc0038cd900ba5bbc1bb814127720f0c60284c128b11b0e00180071616344a260d18b0d9e5bd4054400799fe15a42b7805d000e176ca2589ea800f000c67380070cba5c2a003c0a119ce000c1d584ff0ece15242a6849b03d6083484784c115260ddc0a081a3000e1b941c786cf0d8513061bb8ccb19262d1c260476780ba3352361c3771922532c66444c181422a4c058c3770282068a050c05d1526038406f8cb880bb339c001843f088e4ee41d580430aea15a402e83f701ee2bb40588c3f0cfe30dc05081ff03e630cc8518c2e81432a4c0588ce70006111c2608c33028e01745f480d9006a0eac2b4843f277215d41fb8aed187e0284026963089832a4c02e8ce70006111c0588be901b200d41d58569087e4ee42ba83f715da30fc07b83c30086596c8b78c0900a2011402a947d185230dc362813b264902c60508ce700060eac2b4843f088e4ee42ba805d07ee2bb4549860309fe17ec05880d901a630145f3909b1e6a596c5fd8bf315ae0b145fb850f17e20a9c57940b181622a4c0a080a10d8502c6673805d09fe1d9c26080b121362fea058c767098202c4549814119ce000c1d58569087e111c9dc857500ba0fdc57683c300861daca3e80a9010a0014005934d0eee05e43be8051070a43cc0838c668efb13fc84d94d48eef000c67384ff0eee426ca6b8c668eef30646408c208ecf339c00183ab0ad210fc22393b90aea01741fb8aed07862a4c602876b28fa14b663794d7184513060268a93028200dc2b48ce7000610fc22393b90aea01741fb80f707860eac0218393016241fc35b934d0d9e002c08a80a905422faca01805117e245bca658bf6816315a46738003087e111c9dc857500ba0fdc07b83ab008607fc0f980b117ee428c5f940b199ce000c1d58569087e111c9dc857500ba0fdc57683c3152602bc116970f1e6a4692050c05d19ce000c21f844727720f0c54983770142300406c867f19da02c43b38c6c81632a4c6738003087e01740508c0101b20eac2b48447277215d41fb8aed1a160ddc0a0803707860e4c0588c1f28fa1b148c5944d160607fc6568a61199d02c66738003087e0eac2b48447277215d402e83f715da02846858c0106ee2a4c021804f1e6a503c65688e918a9028667380030ad210fc22393b90aea01741fb80a129ae339c00183ab0ad210fc22393b90aea01741fb8aed01423cd4b2d8ad7234a13fc84d964f06ee2a4c0a08ce700060eac2b4843f088e4ee42ba805d07ee2bb46898c0718e233cc06c80b081432a4c1bb805d19ce000c21f844727720f0c2968c81098202845f38c0d0ed703643b3d43907d74b2ca2f40a199ce15a4001843f088e4ee42ba805d07ee0eac5768a9322ea0ddc0a080f70786010c06983eb00a2054c050808301f607ac088934d0da61b1ca3e8c0507262fea296ca9309c23442260c37719ce000c1d58569087e111c9dc857500ba0fdc57680f71526010c640943307d62f9c6118c1918160e4c9a781ff03e630548518c1287d70ddc6738003075615a421f8447277215d402e83f715da0f0c54980d307d651f436286d12632316a1f5d3e1180a2fec5f5839320fe07cc79a8bf286ef339c0018447188102c61c988f080bb03bc28192e519ce336400183ab088e2a4c02186030bf60b1c02e83772cb645bca06805100aa0fac26080b1189e302c6238c4d07fe0aa444740b19526050405893188983130454943eb80aa014c0228051152650346738003087e5bf41f584c1983605d462843eb99ce000c21f8a9309da0e3c64b8c55195a07b483f4377952601740a08ce70006111c28192e529be10fc61a81150da60ddc1f584c109da139c64b8ccf1a1207dc6408ced009a0e3c89b44c199ca339a248c393226d0fae0778ce719b20fac549437799ce2a4c0778cd906ee) (ReplayFast.packedGroup 6 0xb8437f46778ce61a0c346833704b2166caaf940704d6088c3fc91c3118119ce12c86730cee166c61346778d1a16cc3d8862300e61e9c03a86450aa619dc03782850f2e1ddc45847fd807e00f411b82a91a551dde01e80410c1615fc2988f412722355c7ca82a30eed1e5e3d388b48cef1e9c45a826b2abe1a3413688428ce701cc3d380750c8a154c31187b10d1a00fc02087f90cee09ac136955f10962114420860b0a620cc43cb867305460a9471547f98f4e209a33bc7b1104201cc3d380750c8a154c311868d0b6600fc305857f0a62470c2e2939106621edc44487490cee14223d8c2590f4e1a342d9803f00824a9c60d82bf05be1ec431187f9116a22c4421860b0afe14c413693908ff31e9c34683370d06231442295b311811ec68d9882a8e3f1c7c01e80411a891e9e9d3825984b220ca3cbc28b25fd1ce60e0871f80823d2a37fc60b00822f5479e85050c951a3612c893d10fd19de15187388cdb55b41fa4403807a010411192b287930cc460f425984b20f243ea904f080621ac88688a8880712ec20143c9880612dc155d2371041096633b83c904b21f749318be9122109660378075055616fc1e18439007a19dc20f83c91af6010c80983c700823d5467e85a50d1a160433687930f4a170c2e48505122221cc12c86bc879319dc15585a50d1a59b401f8043283e0f22346c41f0b021fac3f387930d5a17245f4826b2abe21cc136884a8cef100c25b803f008619dc4f6941f0d1a1f9c356923711ed1a36477862d05561354897467790e2100c25b82ab0c1257a43ea904f221a22ba201c2ab0b7e01c4037807300ea100c1e184390d1a154c5a086fd0cee27b237ec4b9083e40da346c03f00861c7a201c03f00861c7c20188d1007e010c22884850556236431188d32c5e233a33bc53122fd100e0378075055616fc021803d15250f26437910d11590f163168c2085570aac413423b8642163427c81c1047641541e292790fba1bf433b87a4878b0f141e888a30ac908ee190858d0f1e1e5c3a487a70dfe1f6c11d83c924f10aae3fc87b10fe6100c15588931e6e1f54827910d11610aae038806f00e601d4b6e82170b660aac336807100de01cc03a91d70be21f748d0868d078e41543fe468da3ae1f54827910d0fba1bf415582170b1a08ec0e088868cef0f1c11d44038f62306c2018bf7107d100e3d882ab183616342d984031096230410b831f0d19100e60d84030c1e19dc40447b1807a01043dc45e18c5a131c2f042ab807a01041558c1318522bb4435888b108e30b419887b0985b234c2c3886b007a0104a8387b18f6222fa615c5b72d9530a660982ab11ae2264428859d1216161c6148879066e22d2614c8792a0e2314613c223280d304e15584031825307e10d96bc880700fc01e80410f720afc201884298270aac01f8041116a0afc201c2f318250aae155840310f2242c307867718362312346c3310d19100e60d840317ef21cc43388630c1e2fda201c22d183e100a611c31f0d19307e02196e68807234c20188be8557163c60f862f055621e444c83370b661844aea42ab80e600640f0867100820aac8e080650b2a21ac44588d323a22352155cc231852309c79b828905c20c843ed87d50e2e413c155910d038221ca614caed11b1307e60f8c271e6e1f548278aed11b221ac31195b6984f163c038806f00e601d442f889b111616cc53696dd2915308e30486111135307e60f88b49843131c3454c1f8ce201942ca88a8983b00fc02091b52305306e01f80410c3e41b260cd1c1120d304e30f803f007a0104609868320da21143dc88c4982700f40208a050f72214a608d12f181b1cc4af44c098b4a0ce491c4c03a0f6413c267833325e1300630f922697ef18bcafe4bf58b4a17125f9c1d723812fc6024907e97db18e45f5c53d0cbd2fa630791cc909b21448e0884c97ab00f402080431e8e35741198f88978f01248ef4b4796121cc49314b41807a010c6c1901b079a40ea585c1c123212c262659668960f12ec1f74b038a5e241a576c06f007a010c03a84bb0776506c1f74a93886e0fba536c4c323a51bce30482a9054e1bca49ec03f0086186c49e491380e200fc02180750bf2244a514c4890c4e193249ec4bd08ad24962fc84549243160433d49138c7e129422a490f8312060473948f59b7e06146c648e9807e01047128eed05523be2447c03f0086187c22b48858bf2115a3eccecb25a239aa3bec63f08fd1dde11b88408ed7161c2c7884a8ecf163c5144765a8fa0ffc3b243a187425722139c25f04e519fe22486048a5b5a6c50544c19362188c260868e870b26941c2852c847f08fc91843858ece26a433f89b50996187c4bb86070c4659a43f48783070a19323b3c52d135219fc4da84cb0b62181c311868b0fce186c35689ab1366473491b89a309d644e40b1949912bd1ce61538e408cff19fc4d789a90c2e26c4303861b135626cc2c385310e7259044d247398f6e1ed43c186ad21d247344d389a30d8713648e9467f9352187c4bb85f91c9244b44c683270986257c26c89a5134e14b4095863501860a2417082d90e421c8c3af86e124ca066cb1489a28a5b185c4d844c1867226321c2c2e113190dde1bb900f07fe40221bbc4050802401a058c3770162033c00183610bf631ec22a43778162033c60b43758006))) (q (q (ReplayFast.packedGroup 6 0x230400a825900e201bc01f803d00320104039807510e60f1c48d955f03c222c415f87b904d60ca416f82f32a2e242c97585a9037a241a1e3c3c71095100e8dc915520a10f1e1e3801500660c7c43988b1237245743f0867b07f712dc44743c78ed600ca064cc1b002900ce49e8832803746cc00a40178866386a00ac3c70cda032449e803f0082006c00b91670066100c00a887f10d621d42c083fb10fa189472d86f31ead0056019801900e619b400b916703ca10cc00a40338cda005c8b3803300e601d42a64433a00a098c7c244038cda005c8b3801b078e00cc339840307f6248c294891087f7005c336803307f5100e46a852911a5005600a806f018e032401f80411b96361c1548dee86b3030c1978dfc802f032420182890cda01c400b812f067a0c9c00d801500de031c019893d00ea10dc1ac887f10da21c443386110b02106418e8ebb242a0604707435980de01d401984370cda100c19e801b007a010c58383c7019224f446d8359117d100e336833d0036032449e88b910c61c7c452401b8066100c00d88b4880700cc201890b0cda149c3468615140a0f1c46b83fb80de00f402180752a2a10dc1fd401b806621e433684030a4e1a3448e81db0c6624f4498890b0b0e19ac00c8015002e006c47380c9064e0cf4462821b0d5e4ac2201c0331216006400a80170036239c43c85b500de01d421b8043007a0f1c01988d707de12dc49e89310cd621e4064919103822144201859d118a0fd418e821b076a17c21e3c7b1006623941e3841f11bd0f1e3d883c7109210cc135955e886701bc03a8033078610cc064803f0082010c39c8f511c960aa47ea47398f6224f447580c9006601bc03a83c308661ff43da86ad0e711ff63d8886d006623942d4893d11d616342e443c78f6221b401988e50b5224f4475858d01921844335806f00ea0f0c219803d008601cc1168217064209b41428d551f3632dc1e883c722051ec601987b110f210542d3893d10fe16341db806f00ea0f0c219866d0192006402080730ffa130c41087390fba1d7c3c984070b860dc429388092afa079443a850f1e71208602190128e7316343088dc70cea0f4439c48098a0a21ca3fec0330f6221e420a806f00ea0f0c219866d003648ac1c187fd2da240e23fec01500de031c70747f9818604ac6cd47b180661ec43fc841311fd1fe6019806f00ea0f0c2198015018e523a3d8c06f00ea00cc1e18433002a031c02084150f62030c6e447b1807e394c06482a91fc51ce601f803d008234bc1548d428cdb0324019893d04b201bc03a8883127624cc47685a90c2216044828437083219b446e91cd0fba1e4c39c85c88cdb24f412c893b0b02220c2d4803d0082010c1f784b72bd21f743c985c904d609b442c859d0cd91e9e2bc83f48f2f1844af4473984b2220c135826d2abe216238fc5812b410d662c0823b8652541a0dec6332a69032600a806f018e2244019889910be01d421b94951119019612c88830a4e14ac9758874806724f412c803d00821ee401980650ace165406488a1113e2104449888b1f26183c44388892be212e444840c9927a01942b3803d00821ee412c80c9037a24ec42b8f93063623220dec259183a0c844228f9310b1032649e80650b2a00f402087b9003201cc0f091c1019222e44318843116222a4459866b042e16bc11d40c980e600640f091c1007a01043dc893d019221fc42b8917239e24a2064c28900e600640f091c1127a01942b38043007a01043dc85bf04b219ac0de8859107e21344258f9303b6032479985051edd06f6039801903c224f4032856704b201c4037803d008201d439c891b183221cc7c981db1182351c79982330ced00ce01e80410f7224f40388017003201cc019889b10a624d419081e105fa22dc48881c1025e4712019c03d00821ee4038807300660bf44438841127a227c038806f00e601d4b6e80730032078403880171f723dcc168812f1d3d00ce01e80410f7224f40388017003201cc30681bd03c20bf448993b3006604bc46088c9108a229419081c1238906f601e80410f72096442c893d04b224ec190807100de0104039807511760bf41708f450382246a019c019007a01043dc8e49064e01c400b812f00e6078449e80331172218cad188428067005403780c7127a0b84314803310ae20fc18e94ef1ec63794474825f068a3e1a019c28b0cde0c9c01f803d00660104021831b26f647146ad8fb31c7a33147b18de51d261ccc0de82330f8a012c04380fd1f0e0d6435383450d9a540c77c46ff9ab208dc7a1468d803201cc0f092ea8cef086c8d546738c2a2c0a309c61325450dde1bb8e031c0a0ff470046158a6214ac48e425984b219dc30a8673105519de3f9868d0f4e1ec437f87970cee070438f4797913209b442046ff8f4e1ec40378073050a00f402086ff10821dde7a18d59046e3e5a37fc06f0f4e01cc142803f00823d0c71d82a91f2d19de0378073050a0104485884b112609b47a187fd1f2d19ce3d887a70d1a01c4037803d008201cc322867305fa19dc14286ff1216212c449826d05c23e1c79e82371a9d1bfe3d3868d0c161bfc3bb826d25d221023bbc07300e2191417e803d0082226442881c105c23d1411a8d408dff01bc3d38073050a1a3488687e90f0601c432282fd066e188c8e1889910a2) (ReplayFast.packedGroup 6 0xe3c1ff8d911bb6346c6e7827503e20bb4396867284ef01343228cb91f1a3a347ae8d551bbe4d940f8813d05a200d40688fa50722430a056d1c10a8a0e1c2df80ad08220ddc13b80d501b6348a1bbc1ef03f63d9a13bc5bf06ee35847db8ccb006a08d49b282771f861c3c1c894d886ef01342a286450b7e04f4176872b0e5a1c4413b822d2d5e00bc26d91d306de0ddc01d838d0d71104674a8d331d3631440fd803501b608d49b282771d66224c38740ad809a1914071838f07fe02b422684111b26345460582e926ca052c6ce444d83de07ec6e8441184ea013432282e917ce346468e936505a2349422f844c85d300d411a910484eb04fc09e8de9182a4d92056cd951bca347c6e981fb027a00d48c440aba626470446195010bbe15141c386fb194a19142df80ad05d209d407180ab19ae3a646b28f711f6a4d94024803505a204f48928fda84eb3f641748e091d5603546ba8fbd046a04f494b82768157470432285bf081e038c2ef8545070e09d40558e8304be071a055c2e9008e038c0558bfb1abe35349b2813d05a2097c39c886123c502ae11a80aa85d307bc0fd8f648157021c01a804701c609dc387870d231602aca1a8411000653648829365027a3efa13acdd71bce34846cc81ef05a208d417440ada382230c65295010bbe09d42a280ad070e035c6ee42758bbe3e7c2a28386815b4704322840f0bbe15141c38cb51f163d6c7458d5326ca07c402582d1027a00d48928fa0813f0d0c1a28015012e009c048809f0b2e22e49b986192a02187c330853d0052230ca358155003a5b5c067854703ca111c2218085194a0a8413a80ad117e22ec4a48d450dfd22fe81b8ebb1f8e404c6bd8fa9027a07ec1e8884491770e3c1ff8da51bd6378c6e68d291bb204f411a888e815b402c6bc8fa31ea63de480f83cd046a02b204fc027020622dc04f88b9aa025abc2ef409f802a027404f801d1186040c9b980650c32180c14a84430af65b542dc84da916f0944112822302d509d67cb88b71f7207ec32282a10b7e22e494294651d3e35a409e80db05da1cac388827504ee08cc37d8f4b1be2097c9898f7291733ee40fd86450c3e0a842df8e4324c20afc0a18601052e0bb4330872b041a1c440e7822d04ee519406d8d68916f00547dc8f970c3e0a842ca86fb1be222dc9308879057e180414b829902d64264330801d012238ccb5748b781aa07ec32285bf250a3a7c09e82ed0e561c4413a827704be08b47b994931fe222d66b482331e9522ceb0e80029163183c87848afa1ae43d426848ad83ce496410386668abf156c2af96950ce922ae2dd81e4915300541d7915e914b458c0c6817b1ced228e09f845f07fe2382450c32b29d1227e2d795c49137162caf643d58b060f5244cc33525351a360ae868c912701349e348918cd65a42447c03922f922362bf95609117182c9c9470b8b161c2a3d8c09d0f6101d620a80749113053c0d2435d8ae20d722f6c5b30bd9221e30493a8910704e4947487f81fe2bfa003c38d000d21f614a80648efb13643be48798c3e491a163c61f058d21d626c96c890e7187c9e8487184fa546a437c63d2c1921b630f93bc90d7187c8ff48678afe54c2431d4c1213d217e311963690b315c4af348578b4622aa429c61f2a51214622c93228587187c161484d8cd655c2425c60b272919e630886789093182c9b748478c1a4ba2422c03b287d210e00a83b30422461a002c3cd299e1b140548005001e0062420c61f059120fe41f8f0f1e5e064c6e1483f907e400c0bd8e18907f05fc0be8dfe90770c844c548338d5a416c1458a990ab60c0a415d2fd238d209e7618e1502ea3caa410c16f1b3d202624d82c08ffb136c8e9471382f60634736427383de1c4c13947f38292051c32647bd89d23c623d8c015044e52c2162c61f05891e76236925a8ed70544097813508ee4d7239cc38f073635da379c7610f7900ce2ca8c2b238213fc8de93c30066598c85485ee8a83150486446af802a4202355c01528b91a3688c84a483bb012c35581dc826700d4099436986ae0e341b44673806a037435c466da8ee5004228464fa0fa17ba30ac0d901c235ea2f8c63b234510ce14a93ba87f7189c2d383730a5e0f1e288879d080d0b0630b8452855715fc3138489271d096631384890b3106f62d387930ebe105491040c98f06465431482e126ce0b5c293955c80eb0edc2d3840680e703b403984a3034901ce30b80ed182e114a038ca0f097227c2037c63b0c2e5b62032c61f0581010e20f841516b9010600a808322de0844330403f802a03dc2b0916f0cc100f600a8051230900ce2ca85b7085614fc2eb401980760f341ca9206802b005400c82870c3e564a00cc03300de183c2c3803f00e20064431821b007a0cbcaf7403d84b2006445d803f00ea00cc18f803d1085006612c883b007e00cc020831f0031010603a87f3007b005430f95930c0200f4020955f06821a7c00dc5670ae6094a00cc03f00de00cc8eb87d520f6006c3ed878300ea0b7c039801903c2183c8dc862900ca192a00dc01b10fa46e445b403f80e200fc1558032807f005406488a50036231c314886704b2232c03a82df00e600640f0803300de183c30f803f00861f743ed91590f06544c4d692eb0a4e24e43274075802a00fc02082be80e30fec00a406f8192)) (q (ReplayFast.packedGroup 6 0x54c2524c97867e0d22482c2ef120932561ca83570d95324e2b4857507e932466488c9303fa07bc7b44c9399223d640f98f8e992307c40ff81fb1ebd322e7b581ef1f2132260d690ba98eb0a941914369a6660da2296c52d136531c60a988c498df07fcaba47c18c5a1f02618cc3113092e16502841f08322e12636ce5f1d9605d46d44c6b98d6061c0b881831b1931ae3ec816f02da365a487c8f5121e05b40b98da091eb31ac48788f498d7369c72e818f1d9d31a6b3880a698cf319c6348d7f079635ca634c3cd079e405a633d0131af60f4481b43ff9bc60ffc7d14c63ad9e10041fe8e0a916b07dc0fd8f42800b0e5400247778eee351445a4ba38d062822549c9cf03c6258a457d1f113390b5e14a82d7136612f430e42d7852a0b5c4d4485f86d600c216bc2951356257c14a898d152626d4a7f87e70d5a0a6491b8c6305ae02740b542d7852a31444c68a93136a18bc14b94ff0fd645643f4919505ae26b42c382990fce1ab491b88af18c612b45f489a3096e16cc3c9880b0c0217f45d185670b6e319c4d789a5128a217c20c96271362172429382f304d61994a6188bb04a2128c44b81cb016a020a16bc601050e17f40ed81e32a260b5c29391d91361319e2db89af21c226925d1d1590c061804734857b135e1674a828945174626b2631c4b92272268a549c295134a26a44c68297152648ac4d681e912be076c2668f8295270a5454984d9134d2a4e14a898d0532116409b812b052a26944d484c508b2318c4c68c51052e18041438ec70d36257c2b189ad29ee0dc454948af901622ba2b1c1db09a60dcc2b14c6392be0a544c68c51052e318c2dd89ad03d2499a631c6010d3d31860ed8dd498bf1edcb134c5b8c0217f491348af896e22ba62bc32b134131466288c53865e0cac4ae4c51852a263419a895e989f202c18f8836989b0c7c10c858f2af20c0a34ac52f0d29312e13a90a4988f056c07a86aa984708646114c438b1e5afa61fd27f22192a4e061812b0ac6075c9758a930a49158e06185b5228a54cc39085632cbd233e02788ce801b00340534c3d86ae515a61dc03727ed30e6a5a9382986f039ca108380986b03c41d49462986706b48508053075a3fc4b03827526ed081e9898207122d30c64cd82e11409243e0b7890e985f01f4af14c2d805600941154c1b804e306a615c1b503c930a608f879f02da05d46d54c2788262942610c4bd20de15ac2594c1f89de3b92526c41f1499307677d8fc909de3f1a60dc025053d306602982070105305621a968497ef0864afb4a9f8b52169c2d18a9e91ef39147e88f4d11ee2fda39fc73f20712ab655684151535304e20f841313a130364f589bb082a272a605c1ff028e44cc1764bfb866e257a526c41514992fde154894097cf08dc282894e97ab01ec0408284976b18ecb334b579ace35147d7404380862d5c5b8404380862d5420c8b52967b3b5c77285c11dd52c465888b0f1626152c5864b1b89ce13948184aaf96362dd459e8329155d2c6e58d8a83066e2c4a58dc331065a29da546c32f06762c6a537ca8d067229ba5d1c26d042e49ca5cfc62f05ad2dfe26790969697128c0414b41805200bc115470b8a4e1c2a583c41f25bd2c0e308831d26f12bfe14b81ce95db4b647534a93874e0e04014802d019a04dc6d2493d819a032c013893b80f20782463c1fb20d514461df88c688b7189c86e87832556144422d8648927316bcac7464b8c161d243c185090c9606ec16f8064926b0b84314864c9267078410282070cc124c631b8e4922ce5bb433042c5841a084c1624929981a59b2491d62108a5247624d89ec8b5716ac2d290589237083c105824a922f019414b81e087b703f457f409381e2090404983da922700d406d9136922313ec1b9907890670c74419490b93560c7c4fc46cba8c20f34365490786624b4a482c34b11ff082403248f79ad608dc7a648ef8296509a476c3b1087123ae136954c87730ee41af48e9867a472a473c33d250e3e4a472c581259e59b246fc6370cc5237669b8d7d08be35e246dc09102d51f0626a812b22161f0246cc26b21dd02b619b80ac8f8313543e048d78cba0d4a46ad263229a4992469c0db03de466c5a548d1854a4d6208ac1e703d202040178382802b005408a48cf802a452a3e1c0150f85232e00a96d68d6b005435a48c9802a5b1a463c0152201231600a947891830054b6a48bf802a58ca45dc0152b3522e600a9074915f0054a914739802a43f2388c0152a4d1c3e00a951c8e1b0054a5b46ff802a52ca35cc01522dd19ce00a94a08ac300542b0444d802a454a208c01522850ef600a916886ef00548b64277802a43fa13ac015077902ae00a9092806300540184083802a020a04fc0150b2e38ca039c61f068a0d0c039926110f20afc300829705321864330815d041a1514b578597013e511c0b5409f802a019c07690991c6501ce1a193b1064e06740b181031186329404f816b067a0c340329313238201cc26d91d304ee0ddc0558b1d16462cbc5968b2704ea2c921bbcb9b17462dfc5cf8b9d04ea2e8213bcaa3153e2a3c54e8a9b154a09d630790f6815704acb058bb5175a076c2648e8480e7040c04f816b06860c34032833d068a0a840559465097601ca056c1db115d02ae98986fb1186329432295010bbe02ac02680ad04ee) (q (ReplayFast.packedGroup 6 0xade1d584490c6e198417983ab255a317200dc3ab02b216fc00d865d088a1a6c15b85690aee3b3455f8ab928a6093a15bc3ab003616fc25084490c6e056430282b704964524ab78410856f0adc1069316888b006c32e84a1089218dc8b3869f0ace15cc4989149279d006e22486370cc2006c34f844527e234ca222c4490c0a06c41a0824a8037246c2b7801b0c0a0ae498b43ab99f24c041d544419aa6345a1d5cc5d09520eaa1f6c70d058d0eae67c85bf07560ebc99e43ab96360eec2208c6d268233e462e83ab0d321a6c6c894910b3a0fc422283ec8757110458d8c5d286622141d5933111492e066c98ca717022e1267ccc5d19f211046c3d34123b533e622085bf19f2361a6cdcca71e61361e2208b1b07764d0462e868d286616fcb758d870b7e4d04b758d47050a2f826ccc1751d712c6e220934118ba1a342df8d612866476c58d4d939e622e0478e4c939a7a3cac1e78f1c97c3324c6538ccf0b822e1257fc0d301b234a237ec2d11d61110630b8c5d088218dc2df86fd08820ebc2df8f49086d1bf634d833d095231b422b842f07c65622220cc5d095218dc37e865718ba31b498d844115fe1f8c18688da95ff128c624865d0699110637e86570cba0ecc31b8c5d0b7e364c34d8aff1b3211042548cab241645241a94aff9b261a6c25186fd0cae18dc62e85bf0952366457f8cab24162f826cccd9318ba12a437e8657067a42649c1845697c32f840d24d9398ba50cc6c986fd0cba128c0d280f30695365614d80308dfb18dc62e86170cc20bcc254845718da4c7498d86fd067a47aa37ecc5d0dfa50cc6c9d1e91149158e19a85629b23547ca484c6b981a33fa37ec63718ba057462486fd0ff21a7c25493348ff318dc30b83430cc11bf662e86370952185c33084570e5e1bec8f8943305e631ac60681c71c1e1fe406189b70dfa27526c7cefb1cee0b447794d8d8272050c74b4d539aa638dc1518e289ae32f8c22383ee98bb44e46b848bd917a31726c3c59d07ee360e21f83f4910b553c442869e9aff16741284d7d9d923a442e08eba9af317048024d7785a60b447dd42cd9d4e3a1c1668e969aeb0bcc0324d719aee35d42df8d61181a35c26bbc68d1aeb16fc251842f1aea30346bb90cd24b635ca6bbc3530cba496c6b54d758b7e10bc0d280e724b630346b947f99396259c4ca87f913b135ce7078ee503023aea6b8d25b197122ce30188b300ca04726b7d443056a19fa020c0ef008135ae6498b3d02da32e441085c11d91359e6b38ed11cee060c7874d679ace3b840bb8e649acf05c49074d6580da01a42524d61875e49242524d4f82de37fa66bccd71a9e36bc0ba8e649a9f05bc0b68da49a37346c0b7816d1b21346e6d981811ccd30a60748040963730345c2482196363b5a3cfcd4f185220843cf4c93a1223bda220cd1b088210fc64986049a3731b468d40b7823a510c01280b710bd357e91d8d189abb39c40c68dbc9aa33b8c0b68eb48e571cac6a88da28f4f15b43d34d5b8a4a53dc0da908c9aaf15a42ba83f090bf15a42ba83f8857f0afc16143ed9166115c1f6958884eb09d442f8d0495ff22cc68d42bf95fe0afa627cc4f0fe9355638682c29663189c31486251661354e68b82a9054a3cf26a8c1791c2d339e01d803519cd353e6148e60915706b44554d4d82be0bf26a3c081268935164bf89ef063a26a26a1ca0b13620c744c34d4191b612ca69cc24b1a5a041269ac147218134ce2b4857704a534be73a85c89a5b15a42bb8250820b056408293150cfd34ae00e816a9a4b521c05c4d238ad6497a690c5672b5d347e2df8d1e981b16fc6068c13083226da68fd3e7276934761d283869a374c741f74d1982b2479a1fbc59d07ed16662bf860b273e166268bcf3f1f0e0a9c71c4d1588322caa684cb3b08322cb2124c24928f531ae635836e962f2c5c5a68ad32b4229ea682c35f006123c60a088f09a071844b594d01806e00ec01a8d2c985708146154cfd82ee05d46fa4ae38b7e2b9420c8ae299f30ecc2a994c500fa33e2648c1eb03ce3242673cce71aa133e61d2918e99e711a42924c6d8bf622ca3eccc6d0fb133be67b84e119f131ae28091ba808f012402347139b361c4c75047d98fb231ac6d3818d1cb933ae0b6817702f23b7a673cd710b8235ba007c03b0d761b141e89445001e481a556c2a51559011e02580471b1d33966f18ed703023a42667cef71bc605d47484b1b9dee05b474848a5914a37fc78781751d4d1cfe58d873e994707fc6514b85999e3c725c0c5bf17022e144f646cb872a1b2a636cc6b18da05ec0bb8d8a99b3336481d8393203d33661ce838f205103860708ce519b1335666a8db899cb037406b8d1699b334e40688db881c3036407080d31a45335e7688dc3030239da66ac7131e0d33460ba81791bc1333e70781751d752e1629795a897032e142988b8083b305040ec4ccd9b66399c0c78ef499930ecc2524cc589da3ea265dc13d1c3d32e67728f1d02da3aea556c14326ae0bb2548c5bf25ea2ab45484cb785fe0c8a65accb509da13bc81f4cb5a06a13ac8174caf81fa04b2655d21908ad329e76481751c351cae0be81751d891bd60ba8d3489230134248400980760bb4393872b0dea002489b4ca58716509a651c39f280910e6078843892034cfc48083af08a9327e23a8136993b) (ReplayFast.packedGroup 6 0x474ca908a41147627b2460c61f08a6040c4604a5996fe2ef42698bac948315c42b58e2526ee4efc9874a3b944e29645138a411475024e25791d3012535763f487830fd646848714a558a6221aa526cd9f1aba55fa522ca45149a2952049c27d01252dd64f794a312992bde4bf83211299296652c8b7494830ccc6ea4a27944e3a0c1908a40944f2bdc56d831f144d3a0e52b831b16e537563118dd48bd7184414585ea9ceb090c55c4e7183fe5132736c9550912252a733cc51058539964af89731cc31a0c4ae4e539d9e060c7394e4d8662436a48dc27d0b2e1ee4128891b04420742725c9b313120c6c4ab4c13981a304a722c33906662632719cc531c653906a2789e09c67257c19d8e329c7f18b43178992860f0c1c5034e3d8b0216144ab4e39941e20ec4ac4e29877610ba6cec8db116d2e665f489c0970f2614503831d135d2dee5c38b98951b0cd45464ac396f62b0a1f4ce2907d213a42758f06996b32d478d8f2909d23c8a0dcc1b907e505de0bb817b1b39328e0a58ca29c6f2f549a14e33866a2682715c6190c0249821afc3a907460d7a6d9c58f1b6538a61f48ff509da3c22709c5d506a537f618f8ccc9bf30c7c19089769bbf136c26f4a219366377c50543e99ffa3fdc2778f0a857b182495e40bd863a0c7c51040938b2e15c41df83e91a4602f4049807729a64e0c22784510bf2187c15e811c89bb13746fe4de99bd2384a5e7cb87179d1ef63de96de89bf137c6fc4e258c2e113a70bd05b0d5a3132709cfe51e0213bc7f04dfd9c2637f427284e72055384e78f8f2709c63c5a270c8cb0cbd137626e84e09c1310b421580829c0b01fcb1f4e03835e5bda6f4cde909d613b47ef4e01844200c26fed03309de40f26fccf2b208213948234def89b612c26f3c1032b691ef6b6d8f2509d23c72270cdf90f7a3c8226fcde71bdd137626e84e109be3c526fcc4eb09da40b26f7cf2f09d6410a6f4ceff09d23bf26f3c4dd09c23c926f2c56b0ae217726f0cbdf2b712e8e50289af1746266a13ac0b304e9377eb4d8a0e9827304c4e04b39979e2dc43418b389773265434189a897332e642098bb896f70ccc5bd4ddd9b12097c71a4ddb9b965a326ebc00307a20f2c5fe4dd18b7254da5e8ceb11d92143c7434af9a04e412c2878f8294b32f4457c8dd114b128ee5b98a3b2b5a2d726eac68f0fce416c3568dd51bae20cc6268a269baf2bdc9bd8a569bab57ac5b94dd387660ebc2ed4dd18c12163c14582190bd5367e6cf817702ea37e26cfcea302f6367a6e7cda504be3a1a6e5c3b3075e177a6e4c00307320e346784dc18c461834a7f82e124dd36f626c94f29b734574a524db7a66a176a6dac33d0d41241e82e89069b67161c4a74d87804e57625bdc33b150d2b0e5bd832f1585242652f89089853013c6144b8f9e5e38640b78ee8970f361c5c78419170d0b3e1678e3e9b575b846d58f1d09c240e26d5c4df09da3cba67cd55b19f23b040ba8e129b47160487689209b2706246db4a6f86560cdc5374d9189fe16fc68f95b89b0f107c5c748e391c609741308dd89af335e46c38183030e36926c3cdaf031a39926bccdff1d4e06047704d6f93ae274c4d28683132135ae0da89329ac31d2c1bc4b1b921e2c6a6a9c9d7099e272a487c90f2cdd001606e80048ecb0e3c3b24caf9d3a36d214bd259052d23ae2c288ea987304e465748ab82aa312243ac20d18711ad643a86b484030804455486f8b6a21ba139c04b04e500fe1d7803e90db0cd4a99451f8c82147a2d6c62510d90f1e2d683c68033037400c413381b204ca3b2c0dd0ec934ae2d19388971f2eb420a8b8e9a2f3bcc74381751bb133e60bc817d1b3d33466bc8ffa999b25544a28683128506e610681b898c703d421b4c5d874a0e0a5facead1d8a143c74243eb81ba0faa5f0d039265e3eba14fd0e721d62fd214bd31303d20a5c03241b7a8920a7c0db824c97030c3419f4ab984120afe15f81d4888b0eac7688e77030a3cba1d5c44502da05cc763401b80360eac22181590962040c79d9291118334ac460493185e60d4a487c17d02f236922a8cc632da65b3a1d5c3ab0036474a1d5d25b075624c455c85bf121e006c866922b0aa22e0255cc93102ba4aa2498c01b24560eac2df855112620eac2df8d6115711cae3958dc0963739dc797818f1b852ae66b591e917c124c61d5868c921f0ebc9a148f581b603747d448b39526264237ec6fd1ef122566668cd12ab23a3a2cfc8f5121e111673281791dd10eae2508617003647542b7922b0c6e16fc1d5860518b659442a643ab80360eac31b861723aa15bc98d92930c0a0c348f543ab803655248ea401b8b7e31741d581590206110c00d8445023a111c2cf84470122110c9a08be3095a34922cfc63709424cf46ab923b11b5111600d83ab088635c41d584430036111c1f785bf09421de431b885f2a0205646b783528037006c62e8d8718ba0eac00d868d02b212949098cc90b7e3584a198b80803731741d584430206056431b801b0c2e04749f988952a7a12840208d6f020a21f41f48d40856f4dd443e401b8b7e006c62e83ab1166167c222869b02060adc27f88629167110c83342b78756317422282b7094216fc2a6820d0d36197400d84490886040c0ac859f1166218a442d4f11e09111615b865d094216fc8b391490695)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc301856909fe17ec1f3912910b622741d7880a913b0054042820f00060d842ba8569225219742b785d70509216e00a865d0ad20214a0185fb0d02000c1b08603068248fc6708919286d0f9e042820f002a057c16f826b0bfe15dc30184ff0bf612841f380f7101700fc1a083111016201c9e5885b104910e60018ce11a26301c5f38c9a87cf0214a0180150cba15a42b785d714c2344c67f80b715c622f205bcce118820aa464d408586a60bcc00a815f0872000c1b080851aae217c07885690bfe15dc49b824d016e31b4042c3530aee15a421c808507ce094400a865d113922f6001836109fe2bf45828ad117b629a23cac91913e910e63ca80150bfe17ec3308085075e15a42b785d90aee10e4128889d9ede0382042c015093613fc28080152cee1e542ff85fb010a19823cac8d7002908de001838d072a33a20dfc89d228d03862bb8569049e000c1b08f56810b005432e856f0ad2175c27f92ef13fa298452f4015a1720dd40ab8bcb228e0dd40ab8085230229849f885ff0bf6197c02e80e1037e13fc8f985690d0234cc2bb8603062e313c179801500b603ac45e423385e6289a0dfc0030076336c6328c7917f232346598ca1072e08cc02588d281c3500401282f323d902161ba879514b613fc28193c527da040c9f889ef01c24f24699800306c215d42b483f50a0614044dd89e7103e25346478c77006206fc11b808517de2ffc0a48cf493df22747b28c7f103d1e563ca93c90aee180c18b85690bf61a041ba93f11a66236600183610aea15a41fa89bb16ea31da3cac3752792451c2ff85fb0cbe3d7429393f102ae15dc30184ff096e1e544f789e7103e27a430784e113d6168c18b88d90aee15a41268f629edf140c10581ce99eb3dbc322800300761adc8bc918b19ea51845ff4c7998f2052466d4f5d8ade15a40778f5c9edf000c1ca839719e92dfe5bf84269ed3110c2574b7f96fe34427b3c20d00c93d96254808e9ec72dd46704f5f86ee2afa7aec5dd1d993d6e08388da9eb30e7ca6c4f57923255144a74f55a35e17727a6c56f0ad23d342ec4f5180da01acb4f4f4dae2617727a3d2d91af13d167fd84ef1ffd379e2e5967c9bab0a047044daf827a051c73b4c8b8ae615b46f34af79baa322a0bdcdeb04be3daa0b8caf702f605c46d74f419c3e05d46c44f3f81e60a1279eca7b14ea122453b4f3980fe0e0a5decbbd1dcd3cce2cb85b92aaa03c413f4d779eee35dc7534f2b9fd23f9c2748fe29e5301fc04082fc9e4f0f9c2174f238a8604ba790c3e726c13c7e89c924c9e3302443364f158b2a55ea785d65906a53c2622c84da9d1b040c46d4d8d81e6305a65dd0a707052f0e07695de95ff18fc98f959894bb188c9c3864c8a0b14145e145f1a83e0e842f84a3f8e7e3a322e0c5c1206128c66c68cba942f2bfc4398d3c8b83170482242678b66099a33bca31147e285c33b8a5c9e0f238c7cc8f6104c6378a780cd771eed15062a081e09dff15b48d64efd89c63eaa2a0c54103d13be6077823f2aa934662358d188e9b0d5c1c6874d06f123861e688e08fa311f423f86410fa13bd623e847f0c820e0a2fcc5f908fd11be2378604979f3bd45e7902f0732403277ac39b072a0e7480a4bcf872e0e7c808459ba82a166a2dec5170b792dee5bd8bce9ddb14bc2988ab09dd7584c2ae4ee587361472572cee515c909ce06a82728b37088c2cd8d211a4615ea772cae325413b8e1d48c62847f03bc11f83de9a1305548f34b499a122d2262fd0dd0ab2317a583c4c7160e59b275ad01d08be3ad276fc6b12c313b4624492049d8b3df4a6e8f789b730cc46dc9562926b183449a4c118c4618246084ec1890a199222dc52f08b53ae630495e89d5b52fc3334eab84f65b0a524ca490d0628b22ccc5310b312b7e30f8ade9d474f0422a4ea18c1219220a8c15126bd3a760dd94108f8b551c87c40c98512032222dd5c12a8e23aa165d56b0596116a27ec4fd08761f1274dd5470b853a66b3589e69d2b1804331445d9fce3a7c22e8fea837b160c0de43c786e60f1a749c6170cbd3a3e8eb8dc70b1e253a746cb3913d91e36307878d0d5a141cb3a867c9d1716dc3214e839a9a0d32483c63505221f123e3c331120e1f1a726d05d1c9902568e993070172025425a4d83a22a16546c14e6b8ad615c42eb4dbb8c021982668ccd11f3129066dd8a411e1939765d68ecb03223972729c087272d37ee01b924310fd37560f881fb1ec121ce57f80d11b8506be0d78872857709f4af941d5857e0aec0ea4da180fe01dc21b473f8e7e37ea60fcdd51b6e060c6d04bbd983e3b4239fc73f177937ee39f8f249bbf083415f4dd5830e36da6ddca411ca536de6fd8edf03023a926cfc5951b6d05de0bb8dba9a77173c014946c97172e2c0b896b697173b7c0bd8dac948329046758e6302fe397a476c5811715175607b85d511d9194e32c86530c09349e2b685730bb52ef679784e31e392eb60c2818b1cd52bde7688dc3030e3c3a520c17102da3a92049c08f0126136c8264093812609dc04984db20be2902574caf713dd29060b480cd163528ee111967290b309ec42c46f59a761bd469348c19bf63a940ba8f0c8127024c6f747398e720b0a049cddf09b6024c25791d3118238a452c8feb2072010c572831d15d1024e0b184db1bbe024c46084af14b2) (ReplayFast.packedGroup 6 0x13fe2948b3e82af000c0ab92090ca5139e001923b23cd13963448e328873168cadf4427a19a335a047ca41011e39746758e5e87eb188cb4b417f82fe39721f3c3e707ea062c0bf81931b4d0fd61f38b8b1d9e061c6df43e787ce0fd46c98eca87eb05cc0be8da887cf2e2c78643d18c2243ba1bacc5713690bd62d285b113a1091e2fe8e94846f091caa84171864e05c20dfd0bb0a8103be18e85ea81c316cc6dc40bb82c6307a05cd5f510a502de905957281630b7c518408f82e62eb2042c0a310e5017e148964680bb08f47014045852a2322020c4592a5900fe318953e8077035c45140158b1e308a001c041002a321c0014015802a00ec9274015807600549ec403b8082000c21c8c7a801f2ee44f64003802a13fc007805300aa3d440018a631049000e007801509fe000c411882f0a562092001c00f00a202c400a8f5100aa014c01f800306c23164678813b00760f0c42f82f5108900ee0078015007e023c6b2845900763d44033801d000602e460283d1101d00ee00a8f5100aa372402880b100a6011401f8003007631546568ced1a1604ec0f983570a1e3584354400f807e000c1b0800f10be017c01f8c6c801f00fc02e800f18da017c00180b707a2301a007c00f1a25017e01f81be801f003c21c95d0801f010402e800f1906010405d820d002a000c02e8c7d07965c542bb8569010a31cc1278946801f000c0078cfb07962f5a007c0bb03d6005427f83b3287600fc63681590872306402f8003010a03842768cef1952332c5fe8c810096051c11b800e81c3375c4dd4085802a13fc042854881770054b8140b797b200544e14085807e451c00183611aae15bc05d930701de10e4a69405d807e3432020c08f007f12f401f84b7002a13fc41b882f104620940208609246e189429584850ded010660780151ea2015402884ff103620bc41188250a56504a01fc041007e363405b8085007e017400a80e109ce0fd41ba40e18ade15a4070437599a61a044f640b7810a010402e80152e220e9c2ff847b0ade1a745bf4085888600fa020c501007e010421c8c168083176c01f805d002a15bc2b485d9190a110c6888d131a0e13945ef403f810a02dc01f8041068e0f9a05bc0410a064b9427380850ade15a42eb80b6810b00fc020801522325c42020c05d008200542ff856f0ad21a742ec84271a22344c2678bde808300fc00a808524ae5ba201fc0410c0617ec01f837504620f9e56b83e68d03344464284e51a0d180e02e80410bf615bc2b4860316fa03862eb80e08c07017402084e704fa03822fdc0152e2a0dd2273c0f109cd10e600a9700808301742b785690bf610e430185d9016e01044808d2c8c07005427f85492e26384a273c05d012910e62b785690bba038600a8de11a2233fc2738c84816f344c00a800306c2180c27f8919058e02dc57d405d81c21ae402e84390886005427f8cd313fe3cd44b78cb103b6267221cc05d0d02038435c93f108724fc400a800306c2364413e879488732df421c46b98d02038402e86030d721d9c1618ad7198e10e23b3c0e10d020dd4118c0f704611ae62fd8b7d04fa2402340c05d007d08c61d786b880bb038400a9711223213fc07080150ad217ec340805d2e2a15242bb8603279212a418b827d11b212ecaa840e184621d9c0aa91af101608c43b384430ad215bc2ec801525de281466993f111560382405c2310ece00540aa856f0ad213fc7aa85488f8726b44a8831f14011d9e28085db802a13fc2a48f4d06a508c61ba876702ba15bc2b482311ba61f0c8d785da8f87005492b969e84630dd43b3815d002a13fc2a482310082312469640418c06140c02081d28ecf1d9c2804231802a15dc3018569058e09349db8cbd19ba3264971823112811d9e1ba801509fe0ecc2bad43b06a5140600a856f0ad217649ec43f5a7e20f9a042c0150ade15a427f85dd0a9101067b782c2807f00542b78569286100560428015190e010400183611aae00fc033801d0aea349440f8815101e104c6eb8cf687070c7c3b34041810a00fc22186030082498401093e2810b17ec2ff8663008300fc034801f05e624dc3ff811d016d00fe01f8015190e42e400a803f01ea01041d786ae808300540ad803f01ea1aac6a4403f807e00542ff85fb008202144218660810b00fc00a804102ba17fc2b785690bf619842ee8ecd0349010600a83470cba15bc2b485d700060d8497789f505e624dc48c403f8bf617fc33185ff0bf6197c00a87c300f6577a00ac0850a0600fc301801500ca4b942bb8abf2ce65c3a00ac01500d2007c08e8085280600fc9f18015802a128c04285ff0bf600fc330801507663d7a01fc085002a17fc2fd815f0cba083c1c193f1008203dc530803f118a000c1b084ff12322422020c0150cba0fd40208c850ade15a42eb8d1319fe343427688f8808300540af85ff0bf6021432e838309424fc402083e687eb0054221838287cf34cc21c4383810a140c30183e7058e4b9427f93c50ad217ec00a820f0cba057c00183610bfe15d41c191290a020fd21c1c0850a0613fc9e2820f002a19740af85ff0bf60e0c07b8501807e231442d4383802a197427f8503278a202c28083830ade15a42eb84ff14be31ac4fe485b89fe297c412480b894200521f3c085041e00540af82df04d6000c1b085ff0aea)) (q (ReplayFast.packedGroup 6 0x19c035892b0e4b186c89f906505091c0e10d82910c66076c2d786c10e0a1c0c8ca905b05ba436c029804f2c8a06046d84513816e18dc10d87250c66076c2d786c10e0a437428985271cf11c96ab788248e4701441a2804f11091c8647991fd06ed1c3e4018a5e8c270c8430946c1869a0d4c19391be8d7b227409b468788121d7cb45461d80364a222fbc63b0c09168e061833518c115963118a550d7913ee29886232b960a54193886b0d790cde19b862f2b2112f691a8a49019910ee31d87e2840b081431e92550c36308425e908d2132361c45e861d18361c3a1a4c48903510816102830589b248b2102c205139e47c410289ff274e27f44ee89e9055627ca102d3a7060a266c102834904320c1427d866f0b46161421d81b51322314c96087032c86414c1db898e88770c144c883490b0a168c21d820504320c1427d866f1326583c3cd9053076e46c44c7443b860a22ba1a4c30520e2250a182c1b5060a081414893a723e20ca41a48a0512aa41949538607130e347c4fb81e324f650443cd82a322e50d2619481db043616bc14883492bae1b0429782698f464da4359818104d10d269d3907112a50c1631984fb040a19bc9d391f1043206d42d781db065246c418285910692352c21d8565076e274221dc32905221acc392915d04d20b740c087aa86930ca410c8a0504da215c4fb430583b627044e186c121be1eb2102d255135a49544c69255274e26bc1c29065128a47c44d8845b036907b610d863103b655da0eec527057506d605b897312be07b40ee893f063e06d20eec1ed12be07744ad831d20e225c20eec20512da02dc4b9895f060a0d2421d896f23e225c4af487d5209e077221dc0b71cc90d264b3861f096e1a1c4b884b912c244e40b1859d040a25b405b89730b4a071c4af87fb12ba1a0c3e7896f042a0bcc19f843b04a20d2405a8e8d18f6114a21dc27904f622fc2508b4a840b07b405b8973038e257c9d38971063e0c7449f895b04fa2574341896f05e6580a0f6c0b712e6257c5ff80b712e6257c18291f112e24de44ae41ddad6a25720dac97123e22ffa05bc967016e258c26681b512da106426c9198836b53b405bc95f18a625744b381c712ca132409580b712de12240da868d0036496c9a0896d2c9a3b1c34c89630196335c6c3909928b625a4b52888b12d506d64b38965016e25bc244895d035304ac75f885120be04c47928ee702de384205bc95d12ca04ac4af8c530c2e02dc4b581a90c6e18d44af829111be197c4b182df0a4e0b648ad87d2835306a482d896512ba257c05b896b025618d44b384c9090a006c4b685b912c647c41b9897108ca49c43b9893f22b25a0415d41a992ca257405b896b025618d44b384c90ede06a4242938108c906a64ae812b12be0a4431a8c530e3a0b6416f81658c2e237a05bc9650c2e18dc4ae812b0c6a259c264895f052219bc18285bb180a02dc292837102ca17dc3b7846682cb0c144af895d18a625944b384c90b7618d409589690c2e02dcaa591c112da006c2bf81b50a4e143414887f7087610f40b282d905be237a0b2c7210e3a468482d850903da06a40ee821f02ca017a0dac5270c2e18dc93487212342141c1b0845502ae237a05bc5bb0c6e04ac31a81d724d21c8c3ba908d036a02dc0f0946f06e208147608464980b13e44b44bff9cc225ba48bd313122d2ff61798bac97f70d1c4524abd8b1e371a55ac3f513ca189c5064ab3956628d455d853115792ace55a8eed156508961128e0087c7176c72543d787c60f5c2bd4bf98c12487a5f7c5271d412f9e8ee835297bf496c5e5cbcb0889290630795f082ff39141ba408f948205fc047447f88f652ac88b847e97b718a49614bd99d5a0d4a524c09b0af51bde37b89a2946f292451b4bd782562f425e5d1db16350f1e31883c6977342643014bad84fa0d4a5c9c02523e9127e083910923ea127a5c5c3b70eae47ba5bfd04f0bf717ecb3c899296fb0d0418840038006379a57ec0031e652bee0018c8a88df000c237423f800608fa571c0031df12b5e0018d1895a3000c68441518006054255fc0031abd075600181d48ca7000c3294a63800656d2530c0032aa9297e001935e8493000c12441058006041252dc0032b1128c6001909c944f000c62549ef800630ca3b5c0030ed5193e001864e87bb000c1ee49378006581a48cc0032b3119fe001867e9213000cb2e49018006530247cc0031cd12366001951e91af000ca5648d3800648ea464c003288522f6001931a8bdf000c2f748a380064aea44ec00326b90f7e00183de910f000c9b2487380064c72062c00301891f8e00187e290c7000c852485f800642ca42dc00310c515ee001857a8c0b000c30248458006436241bd2850be1207e4ac92791315206e061821b1141203e19a92669017076c68b47959c7e1a2a3b3c58117251bde4c7868313851ae61968bfa8d53188c317899c8d3b250c095894a8d0315b42b985d68c070efc25a45ff83b63a1a2fdc339245100fe2fa803e8bd7163c2c689468bb737e44a2831d128115de4d3831d12f915be82f88a48ad30a242b1450182360582210c6092bd21f6c3c187dd0f261604b3d88871a5643e4ab5804b03de108428045418256417c73945038c4a14bc3e296a285971824af487db0f0619ac2d1852f0596221a280c14b1dc9) (ReplayFast.packedGroup 6 0x2dc1a4816322720b2c4ea434984360a4486d8735218e49b44ea42cb843649b44e287090ec24992001c0030706567c00d834901720d141a0801d05964334101861f0b7e19c4110833d1636345c6c7968706ba0b444f68ebf0a02113c3238b7508220eb46534383868a0d041a490cd067a0e0c05c8b1b0952109a1c1c4d907be2c6a182d58b060a13647f54349800608441108341067a0d141c184b7069224843ea907b237206d21a4c581063a0d242df826b2b0a2bd426c90cd0b762c6c88493291b42573439f837113da299c2818af28707567c1658349803619c42bb8d4306923512165d59f0706109c0b18be705950e0eacf8137026a009403b80c70609000e19e847f250a000cacf813524b6417ca4b807f1e3d000e19e82110442000c23f84df096e0e0c20195f10c12261a201c33d0422088426f8383097613fc5028a6908062b9a27fc27d12810e0e25b811f0422088414883270c220e0c952871d17b6281413e895489bf19c45c3827d0bb511fe1a2847f219a2c6a23fc0030442084419e834509b2433423f8885063a2bc453496a715d511fe261827d19ae058c4428671063a0c7c12a8a23103628921efd28501720b0cac28af509b20a6485a85bb2212426479c4003868a433430f80030d3616ec34b8b1b250a02e411f8eea80070d141a090cd04060884108833d064e561405c8291016e086c00187ab02c6335a001c26b0e6a1ccc863919524da27244e8889904fa000c4e743059e0a54ac165cedd20be221212ac31d063e284211fc89d217d0886110821106820d141938255047e18dca79899b060a230c00d423f932a09549158345219a08fc165873f07be18fca768da108fd0f7e1a280b916350b2e11f825506820d14165801b2682266c8e9912d0f32180416184431b550b2e8668255068a0f7a11fd0cd04aa08841088341067a0d1419382cb047e0f7e57a9329163508fe866801b047e266a165d0cd245609ac26f873f096e1fc41ef899b04fa53b4165828b0c220c741c1959d0ced0b2e1658ad287bf103c25b8a9f1b460c744ba4255844219c41088341067a0d14193869909b2433412a899b0b02006c182899506ba2c5c165831d0e3e3cf47f342cb95960b2c73d435da19a136400e83450172136400d8cd709521ef407b932d117e10ba182c26b2512198c33386070a4e1fc41828a771646594c56643058f7a361425b831d21de16a453242cb94ca030c564425584220884866823f84fa25744a18991063e5602110c221274e267a110c21104d60c9c4cd822123e229f410d85a9165a030c93687090d661d843df8b3b1692133420485590b8e149c43784ff16890886110913d167508864cd821106820d1413583270442156c2be85550ab2160c2bf823f14fa2cb45a484cd018649b4b028408847f1a1425f8b1e844309ac110899b164a29e42da80c3083234ba110c99b04d6088453e8b4d043616a429885c50f661c049368b2c8443266c1108a7b0b5209ac11f8d150b9108fe53d821b04d61ecc380926d165508864cd853104422184432823f14ea3cf400d86271fce41147928fc90b3253840a381a1054607dc652423f8a6229cc26684d92c210886298826b0b5217143db87b30f061c041358259043649b41828b2084230cf44c68341067a0844110823f04aa0d7486683df11860b2a1efca87147a2b74aee8b60859718dc165435d842247c419e822104aa2de45458b7317aa43343bc949516c90956108801d068218dc12a42cb80361d1212ace790e8a0ecc4798410847f08441a08221067a4a24461823e84a748ac2dd8cf2847f006c4d74221803a08441a086370e4108461a0833d068a084413e8221135a08fca768002847f48acb0084d9005604dc6c38426800718f42dc92eb0a4a0d7429f83811682000a110c33d136208842869083042209f41a0833d068a08fc0ed85af1de63dac1708253042e1b0438290dd03c6191c7bf925b1a2e3a1c8ee851284a728e450f812b01723a1a11fca7f15062a04244888b15090886a768211847e0cf410889ad044209ac12990cd04aa133470c80c3016d094e5b889ed04a62a0a12aca7f16c62d84129c5810e05088634d9585067a08fc1a283410422420c1108bd5185e26b409a90cd0ef20952110c345067a0d0411f821121061a6c34c82212b0a43344d682550f3a04d482f813700fe00b486a838104a6408a12acd171b1e2e140ed8a8915062a1c54084ed0595094e7188e230a1e076c7e086471511088613d94b9236e08846d0812f070a2272110c9ad212a5a1c68b8d9b0a1e1bf2108c345067a0d0491590cd042255f497596010056327c6c38cd6842308445ea94e0842308441a2833d219a09ec110859d04aa559405594f7005604bc0218b8484431c8c1a294e304f618f42dd833d29ee1494110931304a653849098a6107be1ef44d44723874e5382101c203122d1c0e3e295c0847f0814381423795c608fc11b4703867a26ca289c16d1da9007619e834500a2013c029956f003a26b4434880b114d00761a0833d068a0c9c39188072ade09ac2898703063e02dc10d801d124e21545d68a0510ae245200ec72504fa0072392c053009e0144405884e803b01b486a821b00a6007448f890d03b614ac44f8ef102de463200ec01f003a013c68f816b1c451c0e033806b0ede1c0c39288808edf))) (q (q (ReplayFast.packedGroup 6 0xf240da45c7a2ee19ea2ccc4d9108915f641b8bb48ad740ac1608e252782486475a45558b4e459228cd33708a20e8423d45178c6624e2289c10b1b2a05aa287d58b1fd5140e143828915be181227dc63d1ab5137e30f870d0c09124686387ac88ff0b5c45144778b7223e2214c0932cb20b0220ac5a7076e1054204442589ae16c4061868688071f743ea87df0ebe413c358923c87ff347499c865e86f7287418f8ad486d30a4431796c486ab11f42fc9615089d0b560a380df118d0a9e66a8cfd0e2508fe77d8ed902e63f320eac3a32679060e7a28f0e82833c3c6a78ee08277039c60b4129957e311202ad1f1040a27c400791f1236226ec30d9065129a164410289f113da4e9c4ca89eb13ce015427d897e82430ce44ca411da48a4b64050c63f113902169158eea80db08fc239925a80d7126c00d40699cde371a033c2951ae901568f890d313d9014e0a78051a50a04bc14c82c280430da4088401f9be201a400f8051023a1ffc0108d8880a301a4036806b00ce0214b8b822d014237ac0298dd900a2369400f82a1100e0b4c6ff8341068600046e180df027601546c488830daa335c39e8cb711b50156150806900da01ac03380852e2e08b40508deb00aa382c0298dd9057204844478dcc810b01a400f8085023a36243ff8df100430aa40108dcc810b02846f582f3054201446d281291b8604ec694808500a637646f88807105e0b4c16a8dff068200040f782350fea092c0dd82b9104636244249311233904a60508deb00a60d1c1a1800111c61fea090c38d0722381c2238e108143014c028801d100d022e0f882d1178d00060458ef703aa3a440008ce51dae060c7cc83431f2204f40738049182e31ec98091b71f2e38ec7d58d591f5223d4152803719460e6c7d88dfb15ee22d40d6920c8003022c77b81d51d2202840458ef700021bec6f1400189523eb40a08fa301163bdc0008e3b115654046ac8fa9071e0f3ca3f87650d8a13a43a38fab187a0a9a000c08b1dee0754748818d210e3e4409e84a91f5a00040a08fa3021e0444369812128ca04a40768c7b07863ea47d584e9007504a60488c870cd90486363803701163bdc0ea8e91027a356404380d128fa31a4a2280af078608b43bb8f9d10ea3ec2000c1411f46022c77b81d51d22048407e8127025238ec60b9501019e039c7d48de307fe0e3c0c68001210e2bdc7c89313116905060458ef703aa3a4437d8de309520d54005801101fa38ec45595011ab23ea40a086cb1f390d560458ef703aa3a4437d8de3031a3e6402a8fad06aa356407688ab28ca02441a18c7b24ae38ec7c88fab1f2e0a9433688bf1f5213a44bf43559f5a022c77b81d51d221bec6f1818d010e03448438f91027a0dec71d8c172a0259647d4861f079e51fc36281411f3a0e54a6786cb116a0d54227919f0209050601a808b1dee07547488049031a421c7c8813d1f5203447d6947f0d8a31bc7d8844706b63eac0a0934715ed0dee7d6808b1dee07547488139022202a43698fa90d8e03d41d194c728f90b9628b9338854f111c7ce41f98292585a0eac14f03aa46bc7d441d5a93e3b5c9428e3b029e06747cb81f90f223e440a1887f0d9a1d2c09792d900561164153847508da3e8c7d5804d0722495c0d29119019e039c0ea8dfb06f651cc57b42a7829e527c76b8faf03122ddc6f141f986963e647cb949f1dae053c09792d902120c4c0fc860515fe1dac2398aaf1dfa3eba0fccf9906020e120eacde308020ffc7d7948308ea56520a0c0d1006a46a4a3f41018dce0b94b6040af83fe1242054d30d28fd02867d7818f030a378c37d8ed6812f25dc4c5948912e902366668958811706740808821199e0a9c74881791f5e535c7d481d5012e02840248141198632fc23b8fad198a41ac20181a303f2356437286e9079e462c3a880af015210942148585011a022c37c85a72a7511de0808e91033a20840bc84a91f5d109e01793d083f307e40f98f4326263d82201c101033a4c0466742a7806a4c046ac41d587360e3c1ca8fab1f463e742349218820304047d781731dae041c8fa819d06a504062138fab08063b5c08084eb09523eb2080c4271f5611fc22c84751f464a1471d803703aa0e440268141020214720eac0d901a60a9c6ac4101884e11fc23b84031dae4a1408081eb09be3e4457b81ff116a06b47d88841025e198c85e9661146215ac0ea9565049256aa26fc10123e9100e213847f08ea3e8c23b8459020247d426f84031f560e440268503034223c2281cfab072213fe07f942489bf3e440f58af703fe22d40d681e51f6214649d2447f826e04060838ed702de378c0808e3b01f600942138fab018e01dc0758fa909de0e6c09a84592849109e3ce81531f5e05cc8848ed6828304ec0a08e9108074a1471d42a7a602378a089c0fd26420a9c08943df897651921c1c12b05124da21aec19d170a13bcac343498b5214bc74d95c0860b18dc0018e4884432a9419a8b2e815b267c50789e313aa02b450042119d6e3f141688f7a803b37641688da480070884108801d06820d1419380030c6e230c30b88f323fa1c8409a88df1852104400d91f104d60d74213816306920c7c182434994a20d2450a435d84d62edc560834902c6109a1a4c21b1e5a1eaa165c63d0a49000e10282110442000cb15826b064e) (ReplayFast.packedGroup 6 0x12740da84392212571a21cc33d265226c435a95a1130d108631f84590a5e58ac40e89e9084210e425b83710e3612c2297c63f0b06156c24285770a5e189421c956706e21edc24187830c92181c48c889d216915de50086092c75156e1db85a70aba0dc421c8a0124c61f743af84cd080d10e6312843887f70f0c2df842f07920edc27d801b0ab648ac1fd884313b10fee26983fb205a12244f4455b878616fc21783c909f627844f684c5207100fe2b1812b09a60dcc01f44398b0614bc21c95472acd11ee23d876b0901096e12d81b48793156c4ea8577079115f613685c90f66413cadb45778aee275c27d89cd1c664daa2bbc55b040a27522adc57713a613ec4e5926309721f7c358857d098658642ad457d8aee274c27d89cb097234ac4e7857d2456275a2bec57713a6272c93187d5209e206a2bbc5c713ae15dc27d83c30b7e10bc4e5857d1392131c81c457d878615dc2be45c78b3227242bb84fb078616fc21789cb099240e22bbc577139612e41e185bf085e156c22c801b0c6e13ec30b856b0952237c3878cb902b62ddc6b945779e12156e26188131022272426c89cb13ae1e1482794ff132113ee1e18c0c823b187c08e43c9a3e2274a165cd371a5205d469e42bb8b720d241e482bb09f6189c304855b132a0a4419589e70b0e0b2c25b95ef043606d2165c34902560caca4b9511036a086c0f6917b13d2075c165455b8c12189c2dc82bb0a4e122432487cb20b61ab46e391d70ab6455c4cb44fb89f626743ea907b237202da1e4c3c912aa267427d87d520f649c227dd1d713ed0f263048e8f0faa41ec1e4899524e225321e4c7d520f61f6c3c186090b7212248748527036a46e44a1858f0792177cb2b840f131e12e426485c68793000c8b389990a56265a1a4c9a70792279427d89e30692277c4c986f313c218242bb880b0be6252a405c9e1132616e415d8527101625f49b387cb0d5a475c4ed480b8b720aec2939539101609f42cb89e1132618a4304922f13b6205c8eb83532a5e1f6a2bbc34913be0f244f286f30b7213ec4f189a70aee0c7c30f894b0b2e0aec13e880b2a7248bc40b835305e250ec3fb81350c7a296c66b48178c3e16e43b7933101ea495c60b854f0586448425d882e8de70f244f2834913be16e427d89e3134e472c00186f30aee0c7c4989289129631ec07a95388de7269c1e489e5036a086c27d89e30692277c4ed85870c1e472c193863713b2264c14885b92bde12e44dc85952272185c52d43498792279405b834913910f2640c881713be269c4f188490792390442a86f312f9215613e82f317fa0d2c03991388793252c4d389e3063e0f22424c9e3137206d44ed860f102e277c4d383311886252c2cb827d289e27848de89dd21ee2762379cb0313250d261a489e309f708144244349934e205c4f2801b0b02030c19789d90832133438f897d0c3e4a244f089a7043616d44c9834913ba16ec43784fb0a4e0dc42e186f30815072646c81c8808b446c022481793b21e5640b879520e2252a3cac8170f2a46c44dc47958f2a1fac3c985a52282214613681b4909f0ccc00a481793c6205c4dc86890ff921264f28819a89e47c44f04795899e16943ca4817899e205c40c8b7f0f0b12e4608841f0b0616943c287b309e213d42e485c3073e052406f81fd258d210e4ef8419099a40e2420d1f1130d004e00994088d7b1af492d9285266d20de14e8604905f18049d283a108aa0e9499848258a5e57044758a2c8a072de431b850316b21dce30b87732271140e0da88250a062c62412cdbd16f1140e5bc86371c920c9c5b6812b0c6a2d945b9926510461d7473c919505be140c16c447f88fe25da410c60909122082411c5270a7a152c4d64821898a485a40dc4cf2b791f1672687c4902b50f42aa480b85760ec4a9c48079c1e4b5409891e919711c76419871c90073bfc3b796e28fff183431196b88ff715cc2b687f781d603123fac2830e091f162d9969286ab4a141aa47bf8c76144e289806e804744e40b48023003d1ec630f8d5c8f4f0a44181479182ae0b023b9c5b90b2a392437c8a5a8a27185c46181571011007e00f851289bf007c26f4429803e10a2112c01f04491ce600f87388463007c118476f803e311a3b2c01f2bc909d600f827489c3007c2704093803e024a3a8c01f1c111d2e00f95408e4b007c6aa43ed803e0fb2391c01f1a091c8600f8a268e27007c3d84711803e22a204fc01f013d1c3600f88428d57007c3554709803e4542382c01f1195011600f80448a23007c28841c9803e0722381c01f117d1bfe00f88ba8dfb007c45c46f9803e1c42365c01f0e191b0600f86fe8d5f007ca164561803e158234bc01f2275113600f844c8823007c20843bd803e0ef21bbc01f06ed09de00f82768063007c0184083803e020a342c01f0d5d19fe33f86848d0f3afc73b84ef1d751a162dc85950bb217741d888e7067a459ca1d83b1052a0194106854e8cff000c2dc9131259a459c8e5801f013a48cc9d782950b2a2414141867f05e237542eb94db0f4d19fe14a82c3182e0d3233dc18d1cc519de33f82c28cdb3a1c7bc845f1efd18ce2bf962489ef13dc8349698886b10d4345408b827a022a2fcc52f002d176e25c8a4080d30a1c034417789d205da027c3332195007e40a81b5009e030c00f43c98b1e)) (q (ReplayFast.packedGroup 6 0xa44095821b0dbd013e0da80b3135227c402794891329013e05989a913e2003cb1589eb02c604544e589bb009e41843f384b71d3101564bf962b001e27ac05980551a8a340c3ea907b1352265492e80b782c6003c4f59139024d02ce00789eb2c562654059894d016e03044bf92790fba431c0e383352582272a060c0af018202dc4ca800f13d658ac604860f13cd030647389f0816f02cc4a680af00aa12dc05b863b0c2e10ec24d8809106e234c143810f23da25fc57486650e16279a05bc9d9001e27ac08a89bb015e008c05b87e30c6e27c205bc4b70166253400789eb2c561a24b3c87e70d5a3cdc4bf827702c60302059c0b32c56003c4f5812113e20774919897f0c2230244ca40b383ba003c919923f053a18049d680af096e02dc1de822325f202d4059827503aa19cca4340b7801e27ac05780b7137507764ca812113e218bc00789eb0b4a02bcb15832721ca1f9c35681dd12fe1e5c25b82ad0c721f8c5c082768567185c0118604855b003c4f5812113e207744bf81b50b4a2654317832721ca0a243f49195015e27a40ed889905ba276408f863b093645c20eec12113e2003c4f585a5132a18bc19390e50fce1ab43f58793234258ac2c089e70c1e48dc0ee89e911fa58949b685c50a120f2c13581bb211226ea0eec295015e18e43f140c1815e03044ca4121867a02bc31b89951f2641cc9d69253036a16ec49989cb23d2168c4f440af932a27b4314962b001e27ac2c080af129a048414a9241246606d44f8832713ce16a452a90e4824302bc4a6962b13da182400789eb132a25fc17081b52aae27a409089f10b760cf491f93ad053a1c84093c1151375048600789eb13da211c4f340af836a26544f6800f13d609b422d89e9015e0cd409089f12386279a090c63d11a502beb15800f13d625fca8589e6813738648f480cd013612d2007c0552c56003c4f88995015e26a419581b50436049c09089d91a8a18d409582bb079245ea090c61f001e27c44ca80af13520a442dc80552c56086c09089e9245618f4261812713b2272c2da80c3114221b40b181d70792148415d913916ea181497d9539056638148d78e12824f003ca7689f0824302bc4d4800f13e226542dc8055024256144ec412185220cac2dc812b03da4da40ee8b74815f003c4f8899527660cf4300863d0c7e27a44ec812b015e214c14b8e81036902be00789f1276618fc4ec863d13d226544bf81b50ad2272a007c3fb024227b400789a9015e25fc09390cb1395049eb1586090fd21f9c38b91950f061ab479b894d10e226540dd828905c22f6c9b38935055a049c09594f4815f003c4d481b5132a44343f386ad080e58ac4f686090d1202bc25b84bb238e26ea203c995221a0a544f6962b13d216b44f3400f85fe003c322833305fe1a24b15840713b21354316868f0fce416c3568833189a25fc4a682f304fa580a203c9ed0c76185c48e88c300de2fb417d852713d2242484543fb87f6130c26a884513b10fee4ca862f0c8a06d42d983c9256a0fec3f587e90bea0a1c14491590ee210ec3f1897f13b218e4179812b0f82119c4f4829710a639fc1c887cd0efd0fee19c862f07924ad43f49195228a2e7c93589d88793075c0ed91c113d10b6e2428618818327c40da910d0fda1b8435c8645054252244d482d70876276426a812b2936066c06980c113d218e446940c1a21a1fa48ca862f187e076c60582da815f2654317881d13da003c304843304ee06d435c89d902c616cc88684d5293604ac3f487ed033a1dc43c186e101261fcc0cd8485018229742328649034602bc37443558f061d2430f90e2822b44f4042811507f6283a0dec3550a31005630f82a10c824a54219847f18a200546664115879206f404280b7141a587c08a425b82d200c208ac085016e283430483c90b06559c3db87b50d5a471c25b87830e9228344d0862926ce262c30f90e313f502de042913d07920edc27d8115080e121424d80b70cd60edc2d3858313e201c44f284c5242e13c42f287890f4a1d7c3c9825a880f0454042913d079213ec1fd89f1099a27c430b840706e210244f2863b09024a2c03885831316016c3cb845517161f72203c3b70b4e101c3ad86ad082910264f88373140610243ee841597d227ea204c6390c2e169c2c187932446170a1fdc3c9037b0edc27d80b6822b13ec1e4913d010a283c1db80b7884a06d2042c0b700d60f2427d83c30b7e06f421786170c6e1d1432f922b2072149c08a8157010904561db8115098a210a0dec4c3016e01ac30b863707920edc2d384fb0b060f0c2df842f09b2197c29395670f661d6420480bf0c6e185c32f874502ae1c3c16084a91ae504564ec89e909a60f1a05bc3fb227a282c08a83c909f602dc0de84d913c106f633584c3076e169c2c181bd13fe24441b984070eba1d6486e87b321ae095c2e441bd8cd6130c1db85a70b0618f42dd81bd0fba27b425c91cd24ca1e5c30385e50eb6261c846905304360b5a1fdc0b7022a0f241fd88d509860f2406184150eb21ecc44689e687f7045426183c901861054b1587590f6644f41e4912b13f1045691583fb0872157489e84fb07920f0c2df842f084206d44ff811513d910e61fd863f227a13ec1e483c30b7e10bc21081b513fe27b450585830872120c08ac99d022a076c2668f7a8873) (q (ReplayFast.packedGroup 6 0xe440048e4301fa04e40a2935500420f0c29c95d11fd902261d481eb0202056c04140558076001c0028e9f25aa3c140558d84807700ec0038fe7000a3a7c0048e4301fa04e4a12811107360e5c1cf8391055a1b347f18fd71fda3f749a886d9297630e40938f7305a23ee43fb876f110900ee0038fe7000a3a7c0048e4301fa04e4024845908be3f7408886d30076505c02a403b800a3a7c0048e4301fa04e408886d70f02001c7f3845f1fba117422c8061092e022478280a91f7256740f8803a815307ac0548fed03fa0d1c7cb40a982b6001474f80091c8603f409c876f074e3f8c61b86af1be235a40c080a9027502260ce80051d3e22140b691e91db9001e04480df1fc6001474f80091c8603f409c813f000e057437d8c491be235a405480fe827f001474f8edd027e05b4782413f9dba001474f818125aa37c209dc3eb1fd103fe2548fe881bf037c76e80051d3e06041de40df990e0014a6b88848013001c00495011fc5018e7f6803b9eda3dca004c0df000e305c00380631fd2596430f82a10032001474f807b019e03cc07380ed000237c46b483cf0076111c7eb868d072a19141798fb9027a07ec004403b881e001474f8fe71e5600ec7ee916b070103ee076809480c7110c002806309521172031c00708963f5c4558d69079a006425d89b88033001c0aa80df00c60064b2c861f089e46bc7f183df1ad2001474f8fe7027e3f5c22c81a501ce37c407d84a91fd503ee06884e30802238206fc0fb1db900660318fd7011211a47ee83570892217c23580051d3e2b5c08282b51e963ee409e81f7000e001474f80492a0222ac7f180191ad1022600380df011237c206fcfeb000a560a031c44700c635a422c8fe7000a3a7c07f813b1dba060406f8df0827700d40028e9f027e001c02496592a023f8c6c680dd1dca000408081f505723d2a07fc0072a02112c79540fb800e001474f8181182e039c6f840df8276001a031c8ab000f001474f8f0500c6037c254800681bf3fa47828005001e13b47f191b7110902aea6b806382da3b7202ad2191fad01360028884800f001474f8f0502f23faa002c0071e0a00147f5958b02e63b748fb8be6800f4a1400392d908b23f9c0268fe3073600147f584e31c86527c27f8edc809b03d44444007829e46bc0028feb24b611c47ee8fe307fa0e3ca4f804d08e6116485f92850212390c01b80ab068a000407188731fae001c3a983431f7201540a1806281573fac76e818b1fa502260738c7a800b1e7400240559f7207c40fd81f71ee63e5c13a8f4a800b01540028d6901a203746f88059a36e3f8a002c0df000901567f380591ad24a140a48edd1c8603fc02a8fb9029602247ee804d07224d340fd81f71f2e39d47a5408982923b7407f800501da01547dc814b029e4c040c48057269a07ac0ff80ab1fd9016602a8fb91fce052c0a48edd000a053c02c8fdd08ea0624a4193c1005a03ec72193091fc607741e68fd706b604049a6405980aa3ee47f3814b072200d40268059226e1b4c0a48edd26164a14721405982923b7404480551f7200140a781fb03fe04047cb8fed00b215847f14149a93e001206fc0ed1111015602a8df1000a0d0c7e98187293e3b7202ccc951fad01560028b931719001602a905f1e0a00143ce8d851dba05bc1de400580aa4eac0a48fdd00aa3c141e58fb9028e071c7f3818905aa486469d930127823f5c7f18d6901be016400242d582923f740e38fe703123c1402a83cb00ae4f0406f41c782923f741d280552b2a50a20a4c79d00aa4f047f383911e0a013402a83cb2756037e72180df1fcd04067dc81f7038d037e7828037029241ac7dc8f050292068c08081d880ab3c141e5845908da11d47f38fdd029201341c892851c8600dc02a83fb1ad2037c9a4851c838f0b547a540df9fce0e440268f05029236142758fe901be46dc2038df107860f84a3e8fd70d8a1d1c0e340df9e0a3f9c6c28fb91c86052400080df03f6244ca6b86d326163b72203cfb91c8600dc7f385d51fda56740ff92c687f711b47f384751fba3c141e583fb1b0a13ac9808fe91be253240b78edc87f73f9c1c88f05029211643bd43eb89523b7202ac46d1e0a01546c291f71dba05bc8fa8df1004a173a02ac76b0c3e01521e5c0d901a635a49808df0877b46dc6f8418987360ab49848fe281bf37c47828fb9000205bc442850f1dba0ef47b9825f020e50a47f3803500ae07ec782814701be442464f807f00ee3f741c8818923c636141e4c5bf086d0ef608394291fce3c140008087014600d40fd80df193e3f7444986c5014e08b47f8877685ab3ee40f881fb03fe3dcc7cb82d51fd90d6e02692191fb90b56b1689ef0532046416142ad87220e5c7ee835b1fad09d6104854284a70b4447741dd87d64c2a0eac2ef2c9601920e3c357071a0d9a0d9c47311450626026839105a9049e1ad94bb26a251bc28d81b320fa15ea090caa116e103066db80b7816e06240c28d96816f36a40c78e5e816747d41a9400f816626a40da821b009e030402a861f2c56003c4f580b7132a017c8ae87e1024e27b430481212bd1049e05b80b3135206d410d804f00aa265402f873522b2030431f861f05e64a2433082070a4e094c0f189e8824312dcab440c1801e27ac08a89bb2c5227644e584d3016626a44ca8c53036a) (ReplayFast.packedGroup 6 0x53b407f85b9006614f4ab991c10bbe0e8c1c08431005e24ea010c12729da472c19385b9006647c40b081dd004216344a785972be646f429381e50972155c0f58aa70a962ac20f5c3b70cde086c93285b50f51079659a8bbb1556061c5e0402182c2049c33794ed23960c9c10c859103ca2cd45dd8aab253204ac0108bf31781079609391f102c207748e583270972155c0da83b724ca16d4448875a83bb2cfc5e28ab70e6e46e20b0c127006647c44988353022e253c18f831b1601049e47494ed0c6e44b407f84c323960c9c2dc803323e216fc0da8503027e049c2c68b1516de2da45af84b90256499406188230eba1d6c3b185df2be64dfc3aa86ad0dc646dc702894f20ee19f40cd8135046a346a093c13f11d247c4019812702c104fe47481b529da03fc8e5832700662c345aa8b531372077429e813f135a1e843d181db06e61d8435994e683bb2c344dc812b036a2d4c06185df236e381409a8da482c323a48f885bf0a0606d4a76863701fe472c19387e3050e071c8e089ad02c2316c0ee8adb16262d9c2b48b5c83bb12e445887dd0ebe49944d241618a4e2c4409f93690f4204ac3b08b6724ca2d6a09fc5270a7a2daa09cc5270a7a4ae44d6878f0eda078a093c93106a60f8c08bc2fb0b7200cc6e895f3030203c435540ff8c6e1dca07ec30322ae0a2c4ba4033860a03fc01980ab867e053a019c12703ba015414180ff04fa47c426d80cb006602ac52c80fd0cce1fd40b0905f15d23c0c6f6816f1db503f692d8ae9195d02ae5ef813e80ff03f4468403380660a0c093805509b6032c0ee813904fa47c49e08caf08861cfc574403380fe049c26d803302720f841ec842b0bde0e1c113822907721b0203fc283050203fc03f80aa818b17f46dd407f80fe0314093805505060a0407f813b283a05841b7802d026d031609c812705060a0407f93c10276199c2e887f50b96045c06281e50956298c226814e83cb015466b41dd81fe07741418281027638aa0eec2810506046c055c13b0155071e2fe8d6a833319bc483418986822fea0c3c33503d90516216814483030bcc48d41738c1614520a7c34b00aa0d320a5c2250dfd05262c3878c828b03b46c14143803a37aa09fcbd90e7d04e61418281027204ee25084a3010504e602a8127012503fe14186850a8a04e43408e6b05f60d0407f93ad06220c542fe86010216138444b825a81ff0bcc13e80fe82730a0c342854505f60bcc1a081270502015438885d30b9a0ea446b86170e5e3a8c4928f750fb1049e14188c30d0a151403740ffa3e2022206ec59507e10286050867102720c8418e8a2a814328cc58c831b15a901561a280dd22ce001402a80f3068e446492b8205133202844cf93ad01fe049c0da81e524ea26744ba8321128609f44cd90d50bf1028606e8345068e03cc0d2814f182e001402a820501420444733813e81bb44f409d8127068a4eb406e800500aa0d1c0a1907321765964719813f9f7604fc1528e46828704ec0a18127000a01540a2805512e905161908942828701544cf413b81ba01541a3834502760a84002820302fe04fe0798fbb1d4e3ddc09e81f105ce1c9c36783db182e391a09dc00500aa044209cc37b158d049e1a38345275a48cc14a96f700c9044e4c6899f063e250a088c98d12ea0c744cf40dfac3e283206ac0430d062dea055c7f50ccd01566c6805481430d148b3908280ab0d1c1a280df00aa4eb405090bb1aed0286a4f80a080ab02ac06f8347068a3eec00281b501be03541a3834500aa04441528adb054a044c57091672106499c4d64113854a067431794ff099e1fb437081131eee0b440cc80c315b1044e13581d7262642ec82b8f4f0056069c10b924526c63a9c98283da80ab03541528143036a037c07983450226049c02a931321763d3c01581a703ee491475383db0da61b54378872d26c60bb411686831259015615281431eee01540f8949f248a3b84012887f018e1b546ff872d05da1a0c0618aee824f459c84180550d424b62089c0df068e0d14088c20300a60152055d2570c3602aa07fd2530c6e03fc46f410194de0dd207fc70d0cc1037e19a81b481ab035406ec0f3111103561a28e471c3e0d1c16740d186760cd45a740aba0ca44fc79f405580aa3a9a054c5fd08a90286189829d248902261f1800480c743346bc4059859a0cd4780405585a23dda026ca211bfa233201dc1150ded008631a917a801304bc0508134800b00140038009004237c406b80d101aa3f8c6b48f97007630d4228403b846e17347934021a60200146b480dd00b100160028e9f0012390c07e81390222001c7f380051d3e013422f8fdd00423f8c1cd80091c8604e401b80490da644dc01d8fb9022607c40ff8f4b1ee63fb40d6946e8077001474f80490012390c01b8139000e3f9c0108fe307361b4c89b804d08be3f7422c803b1b0a0d1c00081fd03de018a026c0071fce00ec0108fe30736361402a8df1000a3a7c0048e4301fa04e4024934d009a1b3436b86d90f0230e4249818d05c64b5a026c0051d3e002498c8e4280430154002888500423f741d180f508620f0c02a8df1000e001474f80091c8603f409c811103021b4c76e86c728fa3c646b4402180aa001c7f380051d3e002472180fd027201241c8934d009a03d40448fd7000e3f9c0028e9f08be))))) (q (q (q (ReplayFast.packedGroup 6 0xce43d681b483cb16942c2860f246e219c2948999293606d4276857c83bb46c404e89fb1216008c093843b0fc638cc4cb85fb0c7206d43f5849113e506be4d8831f141505ae31187b12b79049e8d8809d000a05ac2c2913902c6474c26184bb0046234c31081af13f6283406f864b0f6e049a0d7c8d30c4200142c2800f0b4a44bc3f587e7218e1ab40d781dd036a38cc4cb826d0afa1eb4000840f13e601545ea8c2f285e1ef20eec5a50c421614307889b246e219c68f8641036a26743ca857d09da526a0d7ca0b0f6227e20b5c09d23a6130c04b8e390642169450595bd13f2226c3f540ef813a28248e984c305ea274407791b1140e163c42789af004610ec5029669291627d41908097002a16b44fe40ef8ffa027625d95a7001e06bc04b809d01de186c0b581dd0036277c00d81ef140d077625d95a7001e06bc04b809d01de181c30d816b03ba44e40f2816903d907be79b87db0f0628142448935133507761b0836d243248440ee87dd03de41543c7876d1e6e278c50089d51416583c50341ef93b627dc4e689f51da227ca0eec3612342456482a81dd13b507b689c83bb295201dc6d0948683cb05ac077861b0976569c04e81af012e003c89c8163070a0f8c1a4821905160c2439a91a122b2077422894a92cb207920eec36106da486482a9211139a27d468f87d313e505ae077861b0c0e06bc04b913902c65b9c23b836106d60854389838507c60a2c184873522ba46843f09055157a27e2077c4bb035e44e407796e7274e11dc1b5871307c62bec003845281df12ec0d7809d01de569c0b58453124632ac64e81dc82d703bcad39139255a016c227920324320772077d5a7001e44e42df801b08a6113c9018f3b2cb2486490895651b42347c65a409d835e025c00784bb2b4e44e40b193a30c2e18dc15988bd07c605ac04e847701de006c2298f3b15a207966d08de881df27d450389af0b16086407741afa272058c30f818703ca4e8c31b87e3117a0b5c62881af060e27d20f2c61f0976569c89c81e5089e115c9a094911ae1079625d95a7030e44e482f836d243207742dc867f035e30b447c41dd933627444ef89f52422531409589fd146a3aba0d7c5950b7219fc5314187a27212ecad3905f0c3e003c2df801b089e480c1b09219030e06bc4f09211298a274c4ce89ff1a3e04ac75741af8976569c30e4187803616fc3229211298a2cc454f8d1f030e276c4e689f3091240820c3c84b26e2122420c89c8824f23ac0da4119a6ce268207fc61f2496187c07f82250232114a07fc59d049a09440e580b50e05025e07f8979022a261404b93a7131103fe00780971312210404b8989097e25ec2c9812713162c243f58793130a44ac4c0409792f6025c0c3897d035e06d40078127131607744c38b090fce1ab43f487830fd61d7c86386090c46132c89c816301fe2604a4c8983246e13ac5f7851e83bb18ec30b84bb227210ec24d82b32496306c00f41af92f6049c4c58979001e260425c840317d1061e4bd81271316003c7fc87e70d5a061c4bc8be91301061e093816188b21ff204bc985022a25e44bd81271316003c04b89810e32260c09c8987027f18e41594139961243ac8954097930a049c08a8979036a44e40b18096824f04e44c281270036003c4bd81b50186261408a897912fa134c20c88071b4246dc8d78dc31c2213acafc91388273003c093897d12ea04ac0108987027225e424481a924b64d0489c81b512f6476cb504139824e25f410280211312261c007882112f5049e09394ed1309049e0da897b0186003c266841909b240e48db8e1881ff06d42d8816312ea1ae40ed94990fca03fc00784ed0abd045e4e28115140d03f629295110a4101ce179803306a6053c0398021067e21e414a8155062e46bc77f40bd806624c2050c4cd1aa500868f88637239623a41938021068602f4293853d0142045c07e81b513560e144c6894511be04e44bb82d70ced03f609381b51b6604fc18f8cdf001e07ac25c899101fa57c430789f2827f250c07e8950824f06d44cf80fd1401045e05083c3004202f48e583430066165c6e892fb15fa094407a81af18f6237a07fc0c3219d028609f802123960d0c31b85b90066028407f40fd8522086c07e40ff83ba0a440da821b23960c9c05e85270a7a26fc07ec5af03b6078c134918c817b00843fc91ca81431654b2b85dd0a8e23cc3a840218c6e03fca768161004226e407e80a114e22a5409583730c2e1c3c1ff8eb0814303f407f88e929da00844dc8161024e00cc8f8818712620d4c08b80a1017a0a442b18b96830f049c07f94ed004226e40b08637225a130c8e5832723e2061c01081dd81fe263a0c3c21b2372061c0958733172e2e449bf85870e2903f607f94ed004226e40b08127151e2c740ee8187170500860b0812729da00840ee80fd17362a6c5d38187164503f601081dd02c2049ca7691cb064e16e401981ed03ca57cc5fe8527036a086c07e873522b222ca0f6c02102c2049c8f881ef03da2a8c54e85db14e507be5d78b270bb62eca0f6c12700420774a7691f103da061c5d085db173907b6010899083cb284c5258a2f030e293a0eec12711d200cc8f8893106a6045c511831d0636294a010c12711d200cc8f8802109f21624002893106a6045c11981eb04aa286418d8a6a82c3) (ReplayFast.packedGroup 6 0x8a4941935b039d08a6a6b822789522c6a107c0550686200c85b41d5aa0246dc07880b9024e136c58d414d85e20bbc0414127852a0cf4a759277029e24147a4857905e2020c1af871281e3049c14a820f062e05344389673039603c43a89306824f0a540a6820f03aa03d407880eb01ee4ec418b9109163612a40078005104e049c0f741d5829a0a5411391af03a9089e0a68295041e0c5c884861f0366020c1d483a308fa12a4227420f829a0a542bc82290446089c11980f7041e020c0e7835f00ca0b1c0188341020649da119c2950ae615b40a6823704a608cc07a834301063d9cb714233852a187c6e286410ae615b412982330aea5b8a129c3b10bb108de0a691af069d0536178814f046e1fec18782f110f205340aa8cd6846f0a5411b931305e2019211bc295049a0c5c0d982f110f205547098353120617bc3278236849b0a5418b91f7029a21e211bc4ad08f908ce11982f710f2055405e423385e608cc0d987050ccd08ce07a80bc83670a541199261075e0a5411982c302be0b1c105808301ea233c30f84a510be06cc58d4233875e0a5430f8159046e08cc221824d0106233c07a80f117c6217c0d989192776007c89f93db001e32bc44a8cf90e5607bcb728235099e1bd2128c5790452089c391424d852a54040ea4237841e1c42119d5010179083e10788fe84570564049403b80762e8a0adc6890c8a08ac0ad805524a20d0c00092a72762572c0468851174508ae92b8645000a056c02a80010686003c34482fd0542187c0d28bc3099e139406780e7200635b46ff876b046a021c75380a70d9231a439e8e4706460ae417f824b0099089600a89c6841b04544e341579c8e0aa47a740a99e0e06d2037c63b00de185c21d849b0742055c05441718e0a177a0a0c1710281081621d8637012507be00a89570972251a0c9c4272705064602a8000831710041fe8df2816f02dc0c881930316362a09ec4a9058102c607d801f9a4612bc37e80470496007c18693170362578200fc1d1003e1bf411195ab049635fc25184a10936011c956843f1a020b240b390bf0c8a07bc17f822d110e1f8c97b865500020d4c63d94bd01ce033c02b82331a3a02c409e8cd90d46296499d91611c5e097c0a141d183a2088c12581b106220d0c12681f58e7e003a0e8c353003e088cad58d210496199c123820d062e011ca4f82c903a219a4017951122320fca023c01f1262007c17982950c3e011c33b8662808f007c831824b05e6072c11195ab1a4618e488c854d1ed2199a00fc24b03ea4c4c1028879044608ac3008317044a4a1469191e9008e072c15095ab05fe08dc1a9815500022bdc2578443089646bc88c801f0aa62f3c2e08ce71afa094c717413da21e36047638f831c32406401a813d04be09cc538836514f108de4cd86a3221d089610281f510f2092c111822b0c020c5cad58d7f05fe4c4c1a981550df646bc0008f6b1f9a3f1c6f5825f15221a8a0fac2230456180418b82051e16088c1158601062e08141a9824b05921bec0008233046e07bcad58d7f1a4208940fa927d0d1a2492112c2232b56166c112424d844656ac6bf842e846f088c115824b059256ac690820d285643ecb7d8924846700146b18f6b1ca637aa115c8d304560814111824b1e164d6c18b81d10bfa01f4273422b8496348411195ab040a21e416496a90a9208ac10a8fce8457081443c859b044656ac0f7824b05923484b548225812e08546188e33036a08944ce8a0d187e27fa112c2e1133e2684a848996842b347c9eb8a04840b092c11181b106220c5c1a191f723d22c6a0fad42b0742148a0f7cd21067a447c91f41ed80aa07949e081ed09b6000c45241ed850607949e080551795079624e849906ed0776140828305e21a5c2eb41878dee271a077c87901b70a9404b409d82063a3445b401f81c6036c6bd4015803e00544a9800f0976253c04e895901de1efc4a4813912a903be00f801512a6003c04e89590b4a46c44ab894f0c1e36cc89c894b125259b42f087eb0fd246848ac878304b22554077808903ca0bcc3f18b81029d03be00f894f2cda1fa43c1825912aa1fac3c9913902c60acc31c894312a2526c2768632813b007c8d884bb129e569c0c3894912960224155802312aa18dc3f14015a2721654b73836b002a16e423b89010e26361c1154015803e12ec4a496e706d60d844a791b112ae183c6d991d3098644e44ac84db0b621efc4aa96690fd64684283852b12a216dc00a88f90e26022200fc0ef097644e4b73800f003e02741f294930f79027625d8f15013a474c26d8595077644e4ae981dd02064a14a8088a510b61734093801883bb12ec78a842d013a474c26d801f0b2a0eec89c91b12dce0dac22993370c3e02240b387130bde23e42db8cbb09022224059401f8b2a474c1dd91390976574cb73836b013a50cc26d81dd0046007caa18c87067e22920eec46b10e5049e1658235000103be0778005013a46c489c816323a6130c25d81dd024e23341f1816b035e044c88887eb0fce46848ac905b03ca1f8c16b8c5117ed07968d883e305e618ec31c937306921f0c0dd85290fa654944ea412783ba02748d8800f2272058c8e984c30046049c21d87e30c4218e40f28a0f1c722684501860f1aea3a740da41e58f2a44bc3f587e7218e1ab40f2899f1402)) (q (ReplayFast.packedGroup 6 0x3034020809703aa0d2400d80b90256122475941b7899e304202fc4590256006c05c8e1c809f16fc08b404180be0c744d282a1068a017c18e81f3135a010417b804f027226aa020c385054216ec31e81151346167402093030c0a5994001810b036d01064d285bb0692263425e81b505c20102101c2ab1355017e0f985bf05820b14101832704960bdc16481b50192086c399805f02c644e408b424b8c8a0c42101c1f305820a841a28645068e0b1400785bb0d4a16fc26c811705720b1c00d859d091206d425e8df683e70a840f982a10c1a1f240da81db022107ce170811083230ab400791cd23a6270204ad0cd2602092a023c11513da03441358223138635fc980859d2a324c4c0dd80b5008e261c16a86110b0206d42d4899d03e612dc13b8167012a008c26189f7023250440c880b31b9e1fac09591a10ebe274c28580c308321d3420541f3933a0b546048a0d067a02a2023c99d04d6034402381b524660c9c9208a0d24521fac8ac89f72a0a27fc21984da808f011c058930106a64a0c8fb8b1a835f0cd409584c92e0e4512068c95510a203420c8d68f1419034611680d1032200040a785bf2d7603a4b04883f114a187c3b540d1832206bc19f800500020d0413a81af01a2161450681b5133a0b54414882d0b4a1aa4886829f042e0c843f58987218e1e4c10194a704ca17246c780bf01a607cc1ce8d352d0d09d69428879130e0c8416a40d1acfe034456241af84ea0bfc0da821704da27b42c2899d035e274c19488150f4d09d60da89ed06ee2d8c0f488d304e90dde13685850aaa1ed435682d513623cdc0f488d3130d09d64c389ed13a6085c13685850aaa030c3da87b30d5a1c0479b94a7066a09d21bac61f00d90d960f493b286bf27444fe89df007e06d21aac56f02810c4e7a3814085c7267400a89911042263a12dc34f0df63c1a0f4c2e3067a096c300833d0c7a18fc82f93ad029e02640f4818901510b8e19e939b095218041894155a39a3cdc1274119867a48fa086c119141904164d085a9136a086c50682a70b0e13e4335829106520d5439986bf21b60ed49c540f58532043201fc1db0b5e00fa021c0f5077604140218b5281eb16fc07a8b5c808716fc71483bb0086041417184b902aa2d6c00d84c92072129c815856b09122d8a0aac2e3097215c4981863f0b320c9c2888b6315b2498c6958b0f0fb603244d641058b7e03d60da8e290776010c1e080cd291d03ce60b807b02aa12942218c1701da03d422383ef089203cc1af8c671a7204143bb894686bf305c3288443088e18dc26d80f301ea177c07683ef01ce54848cf855104a9076615689c113be20844e8406180c20a94556848d03b10286050800e86b7056438843598766057c0414357a50a1e7a022c295008907be89e81ee811344f404441afa27a06ba1a5d13d1199013689e804c822744f40894111a27a044208bd13d022d02b689e80ac868f44f45104345a27a0f8a18dd13d0f850c6689e8e38862344f42964309a27a2dd2183d13d170d0c1689e8e3c860744f46a14071a27a01c217bd13d125d0bd689e883085df44f45e242e7a27a2d12171d13d16c90b5689e8a0a859f44f45e642cda27a255a164d13d133d0b1e89e89e2858b44f44d942c1a27a280215cd13d13a90ad689e89c4855b44f450342a9a27a20d2153d13d141d0a7689e8a7c850f44f45a84275a27a2d32139d13d175509a689e8bdc84cf44f452b425ba26a5ab42598319077e0f0414e8030811f0f9c047834f215e00948fa814e84b3055445592a92b5508ae0aa822a84ab26dc08a89d084a7131c1144251a18a099a127c015128d0936017802709bd08de09b8a0481f3291407c8a430832291a10ac15314bd062e3eb818b1bea10147f7416b90be114a034c71f012e160425c84b7065e263c00a8997042a183c034816a842b16fc25b82ff063e250ca4b898f20c216744cb816b0532298c46d8859029505ae8e984c30b3a187c2df8215134205ac4ce85f709b5085630283bb20c218dc84686991322574c10a854906b108ce45291e91acd08a619694f920ba1e2a0bbc2a707d205dc52642278c7a26b2107c163293504de08a89c280fb0154058402d826a04dc03e802d0056078407e41dd8a62265a0eac61f2ad106ce2c389f4818315cc1009419049d02ee05d80c10cf636b2093c15f0cba3322005c00b273102ce92280b281f3107c61340bd9826003a01dc03b041a2e8a057c4db0161020607880af0102017477f824d05e21402040c29501e201742ef8081015e02f407c829501e23bfc18b85df1bca165ca9b96891a4248bc2db94fd0122153ca7d83a70e4503e60788127052a01742ef80811dfe0c5c0d985b70a7e177404185952a7a47a407c41b381e202bc05e829500ba3bfc18b85df0c3e153c1d683a7089e4bcc94286050c8612a423e412781e2017477f833d216d02060408079024e0b12057c0f100ba02bc22180bd1bca12bc14a80f102b2177c30f885f1991049e04187091ecd02be02e8dcb017a0a5407885df05860b140af808326824eec6ed405d8366049c942829500ca0a0c05e80f100ba0c5c8ed81ed044e1ef405741b38506049c07882950eca2df41a0856d0ae61a0493b81dd074e040c1284127852a0b0c163805d16f903c609380f103660a5405c81d505860b1c177820f0126) (q (ReplayFast.packedGroup 6 0x1ab43f5879323422c0c04b85110c3e19bc2d28085101a26f427c860f246e13f40cc84b7087a12cc0b187cf043e087435386eb0e86026c14f81ab2a49026e299853506ce1ebc28540858b4a4df420f84b90a4e3b0421a405980d2010c5818097052e06d4179802708b202e419f805880d3003c04284c70c5a010c0da83310b6643943f3802708b20d1c19f8ba31066025c05c8ea7025626740348c10810b003c3168043036a0cc42d990e50fda1b843f491950fce017c01384590b7e09f40428833012e02e419f809b00be08b402184890916121c4ce882d10520a4409582d91d124f7c0d7409b808606d4198862d0b6643943f380851066003c26387ed0dc21fa43c187710436026c3e787c50bda267440088050bd2118c2308ea10c9a04941c981ff045e509c27b80d7032d026e0b1802708b2010c0da83310c5a16cc87287e7010a20cc04b833f0172003c26386ad01365aac4ce409ba4c644e40c34085804e0d1a03dca0d0c1217ca02fc0270086021407e805f054e2834304807a80bf03f4042809b001e010c0b9831f02d61824502805f11c905ce013834701fb021404d800f004e03f415382ad060a59b43f58793036a09b42aa82b881fb03f4042809b004e010c0b585f3134105ae18f8abd0faa413c00793792cda266a07ec085001e009c02180fd063e183c0b540fd8bd217942f186450086021410c809b001e009c33782f505520a9c1569597098e1694182966d04721fac3f487e70eae1e4c3d2919520b60b2419680fd002a0ad420f8b0726fa450421a863307aa14cc29a826d0256067c651829281fb12dc1da84b302c60ccc18540cd802a2702042c09b001e009c166895312b259b43f386ad0109026e04d80fd0369026e06685e70136003c0138459008605cc1a5804d02260d14263809d00660cb43c582f3000224c43008639046a498418d805301e61eec455837111b905ce013804302e601cc0444173933a094c506416b93f6094c4cb40cd8136003c0138043036a03f40b981f3019a163c506816b134105ce0da80fd004e010c026831f030103f604d802700860b344a18955040601cc1a240cd898e08a416481730e622af204dc00f004e010c3228347011a01343048abd0faa300c03dc02d2be2268202fc015045500b60388224805318e404e402788b2010c0138029005a18740da8097065e5ac4164402d801e00a416480270052010c0da8581133a01a4313848903ba2fe2014c027008600b40da871f012e017c013802d008606d4195807b001e06d42df84c90436274c014823680f7160422c861d2a0e025a02fc05f001d00b60218027036a003c264821b0b7e0ae408b8029818658a44504027804e010c0da821b059219bc15c84d30b6a030c45081632272565c15a88fb001d009e0da800f004e010c22c89d1044e16e415d8991063a0c7c4a4812b012e09f42cb80b9245e000425e81bf1b9d009e26480c30136010c061832f08b203f431b8021004e37fc34d899b02560d7c0168da4804f04c48f480cb019a4b546b3807b00f200a4013869b070207844cd852506bd03f602180c308b203f42448a050b720aec4ce831f060604ac4aa80b90b2e12f46d240fd88b2010c19780c304921a6c34c800303524d0407e80cb0b1a30940f541a988b2092434d8e110352032c8db899b04fe0b8a07ec4592682351c346925b0196369466b812b1b0e42644cd898f03c2595c07e93da84933ffc6ff9341019506ce2c081b2845712e44e142278c6e02720aac61102a9038614595070b0e573c4fd8a6d01c1080e8dc915d0fc21fbc8eb910d13f507ce15382cd059216cc9d0409d813a060601082a7059218bc0da8073012e0084019800f00860cfc26787c7068a0d3c0a78bc3030102760108043013a0d240da817f00e6025c33c84b70a250276010809d13f6161c4d08043036a05ae039823b012d02760078043098e05ac0b987e70d5a02744cb41738c5a0ccc347409d8b0e010c54c809c82d72c0c04ec073012d02164a78be9049d01ae22c812b15d9010e007809d136a05ac4d88043004226ba021c09d136a05ac4d88637070a16fc04289a3008600543f184bb00d644e42ce82d70216114c6c38d410e963684464416b934a0b140b589a311aa06d20b5c9a502d60d240b98203135d05ce0b58349091202744da83850b72165489c89ab14b6222c113416b877602744da84bb293902760b589b1058a02744d192630faa413c26784c102d72694162809d134605ac2d884cb0d161f9c3568be9135505ae0b583850c4218b43158349135a126c5f5416b935e04544d1809d802a02744d891d309761a243df84da813b0b140b587e70d5a02748eb89aa813b188c0b5822b02e6092404e9139021607ca04ec62302d608ac4d7817304fa1f9c356809d135509261c282c505ae26ac2d69295135908ae3f386ad058a1824b59804104560b5c04b416b9612269204ec59d070a0b1491b84b72272474c04e816a84570b140208581012e29544d541f3868a167404b8041135e09f46ce4173935e0b143048349077612243118689002a12ec4d581b50b660f143f487830c9a05cc16f89ad0b6e23e40f98097126a04420f9c2d700ca0b0c12481cb04561d449a541d5822a013c2df82550c120754af487dd0f26003c89589bc83ab04544c786450b7e00ec25b800f085e) (ReplayFast.packedGroup 6 0x30674b8efb2d0e05b48ee8ed8810b47746f5407582b2104200dcf411c4d005e8b391cb0c6e1a8400b807500362aa45df8b33024a203a03ac63700ea18643509293022608cc96a83132cb204f203ac0550d42039a00bc117010a06d48b388ad101e021400b83731321005e08b9167115a03040428075036a1a849498121002e3fcc7bc825d04c600048668e0a802f045c31b9167115a03040428075036a1a8434f857329ba508c99c83ff1e0e199c00b85fd00aa2df42948183164a0ca45af4121898610640918529132e076c76240c1822e18dc8b388ad010a06d435091cb0242049c1b98b2903b6185c0608744824318dc8b386a10241049e7bc81db13350496ae192591cf1045e3508637029e196c10a8009046502163508085022e049c0a741178d42021431b91672396006c5d88269090a01d40da9293098630045828611242e2e541348c01160a2f4c5a1858704760acc4d6406b80d6370a042c6370c2e197c2938745010a01d40da86a10d3e16848e591670c3204940a8811704ba00043f880550f7a1a1c25b82d316860b9c1e88ace824b1964060c151115a19b2042c075036a1a8431b869f0ae64a4c8b394dd28460e2499c83ff005e199c2fe93c51e0e01545be81830f7a00144d68301010901d6350863722ce04848b38075036a04940608ff2824b1a848b391cb00ea2f2400d8ba7036a030c0608fff1bfe117c0988ea681830cd459b4075836a18dc34f85a12526130c8e5916700ea0b3c1398373024a3fcc0a085270fa61e8486e87610f6e23ac13380c10b8a15642068263027503062b3825d04c23de4705930101810506814852905dd049635091cb059e006c8b3942307124ce40178667278a0bbc294801680eb1a8431b916700ea048699c812080eb01d425b812502ca18dc30b87910cbd049609281b50d4218dc8e5916700362ea41b98ff32052195c09383b311e6050409dd5c31ef104960da86a10c6e1a7c8e591670a4e04ec1b981211fe6049473c801b0c6e149c090865b02be1cbc0a08f79185608044398f530a0a402a0a0c25d04c600046148e0a824b149c31b8e9282431cbc1c34075836a1a848e5916700ea4004090852702760dcc81294230712347470a802f0cce098c9e28f808243412499c902506e6049203ac1b50d4218dc94984c32396459c25d88ed00ea185c1ff8121024b04943cd86ad246e2e92090c42f0c620dcc3e9901f0f361e8435687750cea179c308846105b62b9203ad1cb097623b435086372526130c293813b06e6048400d85290cbe2e24303876900e904868e586370d4204ec29381b525263a4c1b991671a3a3fcc197812082772ea42948ba4824b078c591412388320f1c62f87d2822f47847f94113a7560d42088c339066a286a047c08f23ba0d3a03cc93d00963e0a03bc07900ee3c8a080d48b133903b602a80e7a19a0d52071c8a528660502054c055011e477441f400981e60154003815d004e21e404b868d235e069488c9257019e039c076925b036a00240f095a5039a11043bb869d1b9d00260da80270c2e496c017829b110e181497b8c912882079c66c80011b9e2fc46ee4007990e001c346800902ba4aa400380f306860bcc17c813b01ce025c0548e332626035a004c00700360d0c8b3810102ba4aa42ef92d51a3a4b6492c899b1e0e2aec5eb8aa8800f0444179861f02ba4aa40808343000e002408980e322ce496496a8f0681c72a3407141138dda49dc92c825a81c7057495480010bbe3fec8028cd100da038c1ce81fd13363a9c02492a90002048c62482e91ad90026000861f0bbe00240898ffb200a334403680e3073a07f44cd887710f63a9c09191e28227187c0bf9277052a217c23786fb0aa229cc19c82208013187c0ae916700124b5455990051d92063470d411182ba4aa41a18c7b01ce582432d86550152071c2fb410184260d64073815d0cba049c386834302024cac17e8641015209340f0410184260d640ae865d0766049c3868343295e37940a286af1006000400295ab05fa42dc1a58309022604047fd8d6d046a25242098a36821b180432a8204820b417c76140fd91ae050206fc8d31d16072206bc157000902ae26c8af52456127a04dc879012d02162548bbc80d738442778e0e804f009c1a44059804e0d2402c849b2511017e2c0857f2b2d00a60148a0d00b30bcc0554029836a2684314864513f600140ea84bb0209009e013802908b2016455a8a0d00be2824007848900d606d4153858101be27ec5fc84b7020901ae042805f8052009c02181b5065e017c13e89a1067e01ac1a740858052009c504805901be009c01482a70086025ca4687db0f06043402cc027005226840138043065604ac02c80aa80d3010c04b871f0369016631a80430522009c01482a705be0bcc16c871d012d00a602c80430052045c0da939d059100a602c8069004e00a422c80ad03690166316802700860164042809702220a2c308817f24350216013816100d201644c78073022a266a02cc043065a18b402c808521ce1f9c82d913902c61eac0da408580d2010c581809700e6003c021832d0c5a131c34787e70d5a009c22c89f50c1e136c0c8405980d2010c581809705e60cb431680730ece016431c800f098e1a3c3f386ad010a2e644fa4085865a0a4431684c70d1e1fa48ca96350fce)))) (q (q (ReplayFast.packedGroup 6 0xe451f4049a3a617c201cd245021210ec5d140359b6a00ce26c90d0802f005c19e8637015613643be922b09062ee462e401180220d4a015c59d07ee3b8c1fc4025867a005a00dc0e3107d006655086fc801b0b1c09582c88017002c00182810506003401e814e801b003400180628023000c0a7400b801600cc0018f29029d0036001800d295e01541a6800b04fa025c0da8f75000a022418c93ad29ca0cec06b400d80aa009c1b2800d0022024c00184a901510046001800b00660a0402a8e82801b000c01383150ae615b402a80fc8017187c13e80330506000c02a814f00ba053400582310752009c22a94af0086009c02680188017015402e800b03ca009a005c00300aa017413e8033001e009c0218d850d420132001d0cd004a002c0018341001a0cfc00d806d265208f496d400d80aa0014042800b00060d040069285067e03bc713400d800a0214006810f054a000c1a0809b067d00360058011001a4a1472a4011810a002c0128c8903e24a1471a400d802205f40b780d3010a051c005802500ae0d040068e211cb2041c060887920be327c22c8e51072200d40d1906b092a1ba4015874f05c2030c42e403589d612a472b402b8dce1ba4394941705d61b7472786451cb64e1413e942a8037054c85f805100350046012800b002208241a09285057d006e01594e48023021402a8dc3028e015c005802504120014116827b0486285c69493131bb207c40088e0b18e238449428d89054a018461d4011810a00949898dd903e2090c6948055142e09f41168dc3028e00140068d89054a4c44393805718760bb41c9838d0c8a386ca158e06801b4a14005c02504120214002834100aa00e4116827b0486012c0088175219a002c50b82cb1b364c4c0ff8035009236bc68b814300fe006c0068e0b00d638441cf91a680d70564462400d806a39c40ef86c50019002e025801102ea015401c827b17960094121827d045a02146d7800500060d048668a1719ae0b2c9898d17028607c403f801b00ea033c7088e0b03e200d4024839108be022c35d800a8023015401c827b1796012c012824304fa08b40428daf041200140018341018e34f48668035142e335c6e18087014e1b143a086d10db60f6c713806b1e6201d47928083025a00440678f130722224c1bc81f10a1a421477940cf8b7a040c122885a8107116490083a705ca42a449b4075876601d2035c04903fe31bc7ac8f1d06b63c92025c0551cee009401c82431a6e036401a827d045a02146d780050006433402b8da5010e029c36286c923161cf437281a3009606b474381f100d5012e02a80250072091413d8bcb219a335c11e8a3100aa02146d78e77004a00e41218d3701b208b48668da5010e029c8c586e503461b2439e86c500ae00d413e80050006012c035c6bb0716104419f82ff18ea387c0ac877906b9012e0ff81f11d9242847434039a19a021403580cf1d0e07c402580551cee00e469b80d9006a36bc6d280830d6e41ac8c5947d0786036ca5f8e3723f23b242df83af07463afc5e886470a75036e66b8b1b1cee2e1427684a91d85020e001833f00aa335c58d806b1cee00e469b80d9010a36bc012820906820c3c074918b0dca068c08980db170a020c27684230506039a06dc20901ee52fc14280db1d9217341eb83991d51044e75f811306b903a602a806b1b4a00e469b802504120d04a3e83c301d2020c06d8ebb1d7e044ea5f839f1d9103a602a8b1b1b4a03dc1418b8528fe1074073caa11d85036e10480830f323aea067d313004901ae0129313010a01ac0f88055219a345a035c0db00aa02140128ff100d60b440b68d1723ba3b52035c085004a453c15083411572036c104817500d6039c142406b80aa033c07480f72d3a2e1403584ed08863852073c0db009200e402a80851b5e001403f80e7142e044cb4e81750596006c01a81ed284e3844035839f297e366a089c0db000a000c193826b12860c8414e828702ea05e4957821704a1039e14180ca81b700e402a80851b5e00941a080c7219a0154012808501b607c49898ef281b7015469e8035142e036c78e8049004a0214002807f1c4e039c798811307360e5479284471e21044e01a942705424e12073c0551e3a34f46e18a17006a02141a08527073a31bc86186c523ca51f42218c9281b701240128209010a00141a0805501ee52fc1428f3103fe01fc71381ed1e4a47941cf90c281070e2c1cd839d01063afc6cd81591bbd00e602a93010071031e6448d8e804b031c0428055004a3bbc00282a3012d00960428005004a0a8c04b80c78682019414a80c08073533466b40258072000c19f8025219a3734073805501020214002928501b5009661781131b9a03a48ee80c71da600940b6812f1cf9044e0ba8e7d221205bc7694039810a00141a08055045a09e413e80c105fe21f404a80570226045c0a380d30072048406dc0db1c59048694280e782ea39f201cc00500720a8c0fb83230e761ca437786bb05da039c0e292e70716191429b81a70aa658047c24117800a373415183230e761bbc07392e7034e58046ec4113800a3bbc15183230e761bbc07392e7034e580477940e7854607dc0e140c180060cfa042c34100aa3bec00780c1010a1e7460e8fc909d63f2c8db8deb02de12a476c40859df63f3411f817d0109) (ReplayFast.packedGroup 6 0xdd400b404783ea00f669f803c80831bf400b403d877638148d7859f0ae204d489380a1171d007e05b80ba803301dc01e84c30006007c98080470446004400c80410b3d006600c80470022582401e84c323ee2f2a03bc047007a130c00c90731d56476c41f4047807a130c03e403d801e006404b8039036a00f402396091e520f2406594951322275c4e988471399011e01c81b5001e006404b814f0022000c04a911901aa0004a4a804713220ae44eb8dc105c206dc2748fc6807b06d400c80970446027c0559313260200f402fc00b000a000400880e91bba0a940bd403d844602ac980809f2626002c0da800f00325824794820b1786353401e80011a2e335c12f8dc32bf213ac708405997c22cf40c28d7c808b16942c081008033088c85b92830006059c02280b30032017c03b8641012a016468f8d9a80ef4a0c11190b70006059c059805f00ee00e426d407797962c6c072801e80bf006411190b7000600e41938295068621e44558d7f00bd00669418167008a088c85b80030072018c00c80e3013e01340408641039644642a7405f822a017c09b89bd0aca271a034c09104460904746801721320fb2029c0c30b62135c001832700021a4470c8d0f1f9a3cbc0fd87eb260246dc8f480cb00f218540a383ab1b0240e477480771f06095c426945f0266462c20b9458806b000c0da8035000209b44a48223012a020c0588b1b23ee010699391f4806b26444eb8003036a00d404b829500e6038c040809913a601340ad80530162081c4a480050002373c07d8143046a063c6c04035836a275c4c882b900061844020808312920c8401a404193220a244eb8003036a0c9c06487eb0fd245648ca804100d103264c889d701424472041c0b1002101a64eb862f064e0b7c1a182d9023e2c6a020c1b50b664c048db80bd009a0104293806d1525010615c89490ffe274a010c4db28ea008200bc017004e037c0218097002e010418e81b5151a0382020c0270082020c04e83468083027401384d9068d005e0138097008601a407782a709b218fc00b82d5036a1834020832f0b5256ec39a873322b21e0c34a82c101920b22077c0970086003c267828b01de058c3e281b481df44e4027409d804e18ec04e40ed836a09b416640df80d6561204ad2d5013202540d88010804b16fc01240178b7e005a015c5bf0055006606f801881bb037400c407380e6006204ec09d0031008e011801881d3096400c40e790060062071c0f100310206040801881b705c400c403b8b7e00ea010c0210031002e005801881b316fc15b40d79e2a006206ac5bf18c5034ea428018819f367c00c40cd9a4e0062063c5bf037103066f28018817b28ec00c40abace60062054d5b10031029e3a88018813f21c400c409b813e0062049c37d0031023eb248018811723e400c40898df20062043d4d30031021688a801881074e3400c407f8f72006203ad1c1003101b629e801880d716e400c40678b6e0062031c597003101862ca801880bb10b400c40598b7e1522028c42b003101362ef801880971824308898680730d94012c025036900de0f7800e804b36d4012833d0232459c83990ad029e417c8f4818904b500966da8019022a0094000826d049d009619e80ec8047002c8de4013806e004a00ec81f054d006600e80270032474c00e84db0032005401181188033003c00c8a05003a076200cc039003a009402580191bdd012e0268639007205a44cd801d20be009402582ff0d46014400180590012446492b83432cb2507421481e70cce51a425d8aa103260744a5e8b5701f2084202cc051000600e402686010c7227f40b3801d0096185c17f86a300ae2a841a9865523da194c92c8455211e2be202bc10d06a5014601c804d1336007482f802505fe1a8c0288057154204340a74057811e230419c8a0880a301343008039247e012c9d681d3004a0bfc351801d133601540049659292610a45508b57022223da026c0390fc60c344cd801d20be009417f86a3009a2a8450483391d4a04ac4ef404d80720acc4cd801d20be0ab44ef800f138204ac25c8ec2809700744ef803911a607a450481b50072234c31c85ab0c420bfc351899b06721a4c3f491950fd6456409581e913fa019c989801d20c64f0417982a10c8a076c0f1851711323a1473f83930bea2a843e687c11bde3b0c3bf84eb041d012626484db200500e600e8026806b163c19b401d933600d415680390986012402583c322720eec011816302ce10ec5028be50c122824066800f13a206cc19c92c9247e218c97087e9013206d400194c30f06030ca4c80b326260074275864c809700d40258a05055a2704504800f168e2742025c03900962a84404404b8c2e18ec24d803902520e845508e248093266c024804b00b20c1a025c04b006a2822025c049093618ec30b865f0a4e00d4561803909860ab43c587e7029227d2024c035174500e68e98035085e00e424d804905fe1a8c05e9038809328142178b390092035481c4049899e444a01cd1d3085e00d40de84b700722ed4aff847d140a27f41b88049177228fc88c8ef4809310bc15682ff0d4640e45bd8339057a441c2c681db152d00e68e981bd096e10bc01a82ad250a0124502803905fe1a8c81c8b7b06720af480188ed2502000c058873e80734a1402491d3085e)) (q (ReplayFast.packedGroup 6 0x17ac00184cf256e1f9c3568339057a498c01b89bf25ba26da00dc003099e4adc3f386ad02a9004e00184cf256e1f9c35687e9232a0ce4000800b00c6006411180bd013e01cc0119301262606d404b805f0c220a2416f82f905f647345cf81db137e02d405380da800f000c000868905fe1a0c04e8007030e2fa44fb4007800606d4b148368800700040188003007600040018073012e26844f280070a4e01b45018e33070606d2003c9e500261f8c000800b009a27944d08073001e001c33380090021001e17c82fb2756195405391af00361a141d4892500423dd4003401b899203ac010890f0a82001a009c001013a268414d80c505f207840da807513ae00fc50140038006003c25b8001001620f441c8a0d0c1212ec4e392630fb61f7c3c186b10026009c4f2848921d228a4264852703fe13c4279840f0836033400d82df09920a8414a80b910f208bc18b8443025612a475e40138006004c00b801f004a007404640258a4e000400596e50c824eec033809301a60a64043837f1e42026a00fca0d0026000c00784bb138e498c3ee87572342163425b8001003a02344fd961b037601fc051907713ad0076009804300f62682009ca0d0006003c25d89c724c61f6c2c684b70032256400989fb1616025c14a88d30c42192a009c003001e283400e848f0032256425d89c724c61f6c38b87dd0eae163430484b7107a191c4fd96e50866275c04b831920ee58f430981c1056202941b1828f051a004a00eca0d0006003c25d89c724c61f6c3c1858d096e00744d08935012e10ccb72401daaa62fe200dc047012d000e00187bf13ae003c0008a0d0c12006c89184b1095e271c2bc857100e216348e384130fba1d5c1e98361003a007c242963a803f137401c94a8803b275c007819d0142007200dca0d0c12275c00780010016130c00d819d003a271c1dd8015010a006463d80ff002d007603891c708261c1a00dc4c3141a18244eb800f00360eec25689c700e216348e384132c761f743ef84850eae1ac41e984f506c2113c228861f00b60d5c8db8d508037275c0078001001612cc00e801b055e271c00a80d701ba01a405a8d3107ba019ca7e401d941a18244eb800f081e00744e38e0500e216348e3963b0fba12143ab95fb29510076000800b002a014402e8019002e053464b401b8966275c00780010016006c00e8413138e018400a80cf01ba550c00c8e8d016a0db41b58017029a1c9200ecf17003a01c44e3401b8966283430489d7001e0004005883d1072067c0d0801b003a271c038963b11aa3e9c81a848d2c450076000800b00c2005406795d300323d6c04796e5003d006e4eb800f0002002c2768413138e018406780dd13f6023c1b096e51981000e00180710ffa271a001c9e51342009c095810504ed00060148027001e00742d287952cda1fac3f390c70f261ab40168019060a009401584b7006e3cdc04b80b909ca06d413696830002172405f800300aa103c00d8176804b00a4013801d001e1e54012803305920ce402440338052009c016801900060102016c01d001e00a43ca966d0fd61e4c26785a5004e009417f802d05520bd416483390092000c0da800104de09c41368005064a1cec01984b709760ad420f8b0726fa07e460a4033800637bc0b1830d032a1f8c0ce8056805b00a4013801d001e1e54b3687ed0dc21fa48ca862d099e1694012802d096e00cc09583390092000c0da800104ee058c0ca819b033a097c94e80108067003c01684b90052009c01287fd131d00b60148027003a003c3ca966d0fce1ab43cb809705e6418c00880f322324a3406c86668057007400784c70052009c00c8c1101a100760148027004a26844f282a7001e04ac0198617003a12dc25c802d0d7a271c111859d027e06d485585ff140500760198029004e00944f289a10256003c00e82231c660124015800906864b6403e82471d8612a418b402b8052009c01289e5001e26847198049000600cc15389310022025c16f8797051247243ed401d806600a4013802513ca003c4d0812b002a271c20f802b0f0e1ab400e82f320c602e4008811b235e3aea015c00f0052009c01282a713ca00544e3841f12b200cc26484f5033a0014015883a806700a40138025054e279400784c90032283401680151d72271c3ef841f1dbd00ae17980108053003c014802b054e00ec16a82b90272565a015c6c3009d00a601d802b008a005c0198028808b009400c8015041900ee3df863b0c2e230c24d84bb00de11ea015c581001e133c0158017012e012c00c803b12aa0c84a878044807716942c08c1129160c8401b402b801e133c354912f0fd61f9c8ac87930d5a00ac00c8433002a06d40689263104a26fa015c6890b4a010c427808d001e133c354912f0fd6139430f85810cd606d419f821b2006338c0a787a50ed60bc41da803b046612ec624802a808f24d44d0404181da000201ecb1b23d2111201cc08b1c0900c6018863f03d2009a018c0310072005a018c8d300d65614013401f9c1a366478d4007896a011c003803d078244645c686fd002e144400f87d1023a11e431d817f067e062c6b7401f8dfa005c1e08b8d2232015401e860307024b6436585710af2007c07a8343006203040328059035a031a003c0410962110c02380070e71011e02384450dfa) (q (ReplayFast.packedGroup 4 0xb0403380888017000c00482a72b2e00ec16384d50c5a00141668001001601cc04b82c9001a0a2415c84d10fd61fa48d0919525720b7416c852703ae0b7c02680750cce005401082c124b634745fa401186720b22004c001006100160028007800202740018031068d00160008063000600640188023036a00ec0564003801e001c01380030d1200040058011015e000c0028001001201cc04b81b50c220c8401b89431056093a004c0112232495c0038009033a0004002802700061a241fa8013002e187c43e81b5039e00bc9ad93ad002a0dbc0b1844f293212a401a4017800e000c1fa84cf012e012c19080371cda4892009c00b01ce0d0caef90b72c11004600280130002002c0018007004e0204008834f012e0b7c1938321036a250c4a596990512465c95f40138006001c0138689000202a426d81b5006a00f49d58052800f003c00184cf0002002c34480070026005c04e80431c8a187c354899d0d1e1f9c3568e1724c602340c380630776265c91b84b70966525c07f91230296042c42f40138026250c01d80188027000c2678013012e54340da401385fe000c000861f00e60b5c27286a9133a4a540da958d133216b44cb40078006133c00092b70fce1ab400380430026006c04b8073036a0054219801d12aa27fc96e89d2803b) (ReplayFast.packedGroup 2 0x18009054e0044000800b0012003c00182a705aa188c15c84d70b621a4c3f5875f036a499489c82b48003003c0008003057248740da400180060024153800b05aa188c15c84d70b621a4c3f5875f000e00141668001036a0b2493292dd056a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33271 : (runProg 6 (evenMask 217) (s33271,get4 s33271 0) p33271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h91 h94 h96 h103 h106 h109 h112 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s33271 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3989 u14 14) u78 78) u91 91),(R (R Z7793 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R (R Z4896 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,Z6014,Z1986,Z1986⟩,⟨(R u121 Z2938 121),Z7009,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4248 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R Z5226 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2239 u105 105),Z6338,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z7218,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4660 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1450,(R Z5406 u114 114),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6674,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,(R Z7449 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1813 u103 103),(R (R Z5657 u103 103) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2755 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3732,(R (R Z7629 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4026 u14 14) u78 78) u114 114),Z7825,(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5076,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2046,Z6090,Z2046,Z2046⟩,⟨Z2999,(R (R Z7067 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z225,Z4310,Z225,Z225⟩,⟨Z1288,(R (R Z5264 u87 87) u103 103),Z1288,Z1288⟩,⟨(R u106 Z2282 106),(R Z6410 u94 94),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7259,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z494 15),Z4697,(R u15 Z494 15),(R u15 Z494 15)⟩,⟨Z1518,(R (R Z5455 u91 91) u103 103),Z1518,Z1518⟩,⟨Z2661,Z6724,Z2661,Z2661⟩,⟨Z3577,Z7480,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1848 68),(R Z5723 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z6914,Z2806,Z2806⟩,⟨Z3791,Z7668,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4126,(R (R Z7845 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,Z5114,Z1108,Z1108⟩,⟨(R u106 Z2174 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3039 121),(R Z7135 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4398 u114 114),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1336 u94 94),(R Z5308 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2391 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,Z7287,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4752 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1637 96),(R (R Z5498 u91 91) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2699,Z6795,Z2699,Z2699⟩,⟨Z3620,Z7510,Z3620,Z3620⟩⟩,⟨⟨Z882,(R (R Z4845 u14 14) u78 78),Z882,Z882⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5838 u112 112) u114 114),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2878,Z6944,Z2878,Z2878⟩,⟨Z3833,(R (R Z7717 u64 64) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4193 u87 87) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,Z5189,Z1137,Z1137⟩,⟨Z2210,Z6246,Z2210,Z2210⟩,⟨(R Z3100 u128 128),Z7184,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4528 u103 103) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1398,Z5339,Z1398,Z1398⟩,⟨Z2458,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2458,Z2458⟩,⟨Z3465,(R (R Z7369 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z595,(R (R (R Z4772 u14 14) u78 78) u87 87),Z595,Z595⟩,⟨Z1712,(R Z5538 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2732 53),Z6833,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,(R (R Z7577 u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z4873 u14 14) u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1961,Z5867,Z1961,Z1961⟩,⟨(R Z2911 u128 128),Z6979,(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z3879,(R Z7755 u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3994 u14 14) u78 78),Z7800,(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R Z4900 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,Z6030,Z2001,Z2001⟩,⟨(R u57 Z2947 57),Z7016,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4258,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R Z5232 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨Z3211,Z7229,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R Z4676 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,Z5414,Z1472,Z1472⟩,⟨Z2582,Z6690,Z2582,Z2582⟩,⟨Z3542,Z7456,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4797 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1817 u103 103),(R (R Z5687 u112 112) u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2759 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3761,Z7635,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4037 u14 14) u78 78),(R (R Z7832 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5087,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,Z6102,Z2056,Z2056⟩,⟨(R u57 Z3003 57),Z7083,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4322 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1305,(R Z5281 u87 87),Z1305,Z1305⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z7271 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z506 15),Z4702,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1564,(R (R Z5460 u91 91) u103 103),Z1564,Z1564⟩,⟨Z2667,(R (R Z6730 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3583,Z7484,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R (R Z5734 u103 103) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),Z6923,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3803,(R (R Z7677 u64 64) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4146 u103 103),(R (R Z7851 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,Z5135,Z1121,Z1121⟩,⟨(R u106 Z2178 106),Z6182,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3073 u64 64),Z7145,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4414,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R Z1340 u94 94),(R (R Z5316 u91 91) u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2408 15),Z6506,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3378,(R (R Z7292 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4757 u14 14) u78 78) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5504 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2713 u114 114),Z6809,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3641,(R Z7528 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z895,(R (R (R Z4850 u14 14) u78 78) u103 103),Z895,Z895⟩,⟨Z1933,(R Z5843 u112 112),Z1933,Z1933⟩,⟨(R Z2883 u64 64),Z6953,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3858,(R (R Z7726 u64 64) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4200 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,(R Z5204 u87 87),Z1155,Z1155⟩,⟨Z2220,Z6270,Z2220,Z2220⟩,⟨(R Z3104 u128 128),(R Z7192 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4543 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1416 u32 32),(R (R Z5366 u103 103) u112 112),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2465,Z6630,Z2465,Z2465⟩,⟨Z3472,(R (R Z7396 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u109 Z645 109),(R (R (R (R Z4778 u14 14) u78 78) u87 87) u114 114),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1736 u42 42),(R Z5553 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2738 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,Z7586,Z3692,Z3692⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4884 u14 14) u78 78) u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R u57 Z2918 57),Z6987,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3883,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4005 u14 14) u78 78) u103 103),Z7806,(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5057 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2031,Z6046,Z2031,Z2031⟩,⟨(R u57 Z2953 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4286 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R (R Z5251 u87 87) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u42 42),Z6374,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3235 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4682 u114 114),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5422 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2634,(R (R Z6706 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3548,(R (R Z7467 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R (R Z4802 u14 14) u78 78) u91 91) u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1827 4),(R Z5693 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),Z6905,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3776,(R (R Z7642 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4041 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1087,(R Z5099 u91 91),Z1087,Z1087⟩,⟨(R (R Z2078 u103 103) u112 112),Z6122,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3013 57),Z7098,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z258,(R (R Z4346 u91 91) u114 114),Z258,Z258⟩,⟨Z1314,(R (R Z5298 u87 87) u114 114),Z1314,Z1314⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R Z6446 u64 64) u128 128),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3337,(R (R Z7277 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z541 u79 79),Z4714,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1568,(R Z5476 u91 91),Z1568,Z1568⟩,⟨Z2677,Z6751,Z2677,Z2677⟩,⟨Z3591,(R (R Z7488 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4823 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z5743 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z6933,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3823,(R (R Z7687 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4174,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5144 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6210,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3086,(R (R Z7157 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z335 4),(R Z4486 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,(R Z5323 u91 91),Z1349,Z1349⟩,⟨Z2418,Z6526,Z2418,Z2418⟩,⟨Z3415,(R (R Z7306 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4763 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5508 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2717,Z6821,Z2717,Z2717⟩,⟨Z3647,Z7540,Z3647,Z3647⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4855 u14 14) u78 78) u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1942,(R Z5852 u112 112),Z1942,Z1942⟩,⟨Z2898,Z6960,Z2898,Z2898⟩,⟨Z3866,(R Z7738 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4226 u87 87) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1192,(R (R Z5210 u87 87) u91 91),Z1192,Z1192⟩,⟨Z2224,(R (R Z6290 u64 64) u128 128),Z2224,Z2224⟩,⟨Z3158,Z7198,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z373 68),(R Z4596 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1432 96),Z5386,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2475 u64 64),Z6646,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3493,Z7421,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1765,(R Z5568 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2744 117),Z6861,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,(R Z7590 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R u57 Z2926 57),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3963,Z7779,Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4015 u14 14) u78 78),(R (R Z7816 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z5071 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,Z6074,Z2038,Z2038⟩,⟨(R u121 Z2976 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4298,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R (R Z5259 u87 87) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2270 106),Z6394,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3256,(R Z7250 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u106 Z476 106),(R Z4690 u114 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1499 u125 125),(R Z5429 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2646,Z6718,Z2646,Z2646⟩,⟨Z3568,Z7476,Z3568,Z3568⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1834 4),Z5704,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3784,(R (R Z7659 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4045 u14 14) u78 78),(R (R Z7841 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z5106,Z1098,Z1098⟩,⟨(R Z2082 u112 112),Z6146,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3027 121),(R Z7108 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4362 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1328,(R (R Z5302 u87 87) u114 114),Z1328,Z1328⟩,⟨Z2362,Z6470,Z2362,Z2362⟩,⟨Z3352,Z7281,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z548 4),Z4728,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1572 15),(R (R Z5490 u91 91) u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2681,Z6787,Z2681,Z2681⟩,⟨Z3596,Z7495,Z3596,Z3596⟩⟩,⟨⟨Z859,(R (R Z4840 u14 14) u78 78),Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z5749 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2834 117),Z6940,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3829,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4186,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1131,(R Z5177 u112 112),Z1131,Z1131⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨Z3093,(R (R Z7171 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z345 4),Z4502,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1364,(R Z5329 u103 103),Z1364,Z1364⟩,⟨(R u109 Z2439 109),(R Z6546 u94 94),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3422,(R (R Z7352 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4767 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1668 1),Z5530,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2724 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,Z7567,Z3680,Z3680⟩⟩,⟨⟨Z926,(R (R (R Z4869 u14 14) u78 78) u112 112),Z926,Z926⟩,⟨Z1952,(R Z5861 u114 114),Z1952,Z1952⟩,⟨(R Z2907 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3875,(R Z7748 u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4238 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2235,(R Z6310 u94 94),Z2235,Z2235⟩,⟨(R Z3181 u64 64),Z7202,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z384,(R (R Z4652 u112 112) u114 114),Z384,Z384⟩,⟨(R u96 Z1438 96),(R Z5402 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6662,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R Z7434 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4787 u14 14) u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,(R (R Z7617 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,(R Z5990 u94 94),Z1975,Z1975⟩,⟨(R u121 Z2930 121),Z7005,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R (R Z3982 u14 14) u78 78) u87 87),Z7784,(R (R (R Z3982 u14 14) u78 78) u87 87),(R (R (R Z3982 u14 14) u78 78) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3990 u14 14) u78 78) u91 91),(R (R Z7795 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R (R Z4897 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,Z6018,Z1990,Z1990⟩,⟨(R u121 Z2943 121),Z7010,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4250 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R (R Z5228 u87 87) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2241 u105 105),Z6342,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),Z7220,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4666 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,(R Z5407 u114 114),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6678,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R Z7450 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4794 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1814 u103 103),(R Z5658 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2756 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3756,(R (R Z7631 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4028 u14 14) u78 78) u114 114),(R (R Z7826 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5077 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2047,Z6094,Z2047,Z2047⟩,⟨(R u57 Z3000 57),Z7069,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z228,Z4312,Z228,Z228⟩,⟨Z1299,(R (R Z5266 u87 87) u103 103),Z1299,Z1299⟩,⟨(R u106 Z2284 106),Z6414,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7261,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z499 15),Z4698,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5457 u91 91) u103 103) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2662,Z6725,Z2662,Z2662⟩,⟨Z3578,Z7481,Z3578,Z3578⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4814 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1851 68),(R Z5724 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z6915,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3792,(R (R Z7672 u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4130 u91 91),(R (R Z7847 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5127 u103 103),Z1114,Z1114⟩,⟨(R u106 Z2175 106),Z6170,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3050 u91 91),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z301 15),Z4402,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1337 u94 94),(R Z5309 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,(R (R Z6491 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3373,(R (R Z7289 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1638 96),(R Z5499 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2701,Z6800,Z2701,Z2701⟩,⟨Z3632,(R (R Z7511 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z885,(R (R Z4846 u14 14) u78 78),Z885,Z885⟩,⟨Z1924,(R (R Z5839 u112 112) u114 114),Z1924,Z1924⟩,⟨(R Z2880 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3835,Z7718,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4194 u87 87) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,Z5192,Z1146,Z1146⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨(R Z3101 u128 128),Z7185,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4530 u103 103) u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1403,(R Z5352 u103 103),Z1403,Z1403⟩,⟨Z2459,(R (R Z6597 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3467,Z7384,Z3467,Z3467⟩⟩,⟨⟨Z599,(R (R (R (R Z4773 u14 14) u78 78) u87 87) u103 103),Z599,Z599⟩,⟨Z1718,(R Z5539 u103 103),Z1718,Z1718⟩,⟨(R u53 Z2735 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3688,(R Z7578 u94 94),Z3688,Z3688⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4874 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1962,Z5868,Z1962,Z1962⟩,⟨(R u57 Z2914 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3880,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3996 u14 14) u78 78),(R (R Z7802 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z4901 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2002,Z6034,Z2002,Z2002⟩,⟨(R u57 Z2948 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4266,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),(R Z5233 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z6358,Z2249,Z2249⟩,⟨(R Z3232 u64 64),Z7231,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4678 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z5417,Z1473,Z1473⟩,⟨Z2585,Z6694,Z2585,Z2585⟩,⟨Z3543,Z7457,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4798 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1818,(R Z5689 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z6901,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3762,Z7636,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4038 u14 14) u78 78),Z7833,(R u65 Z31 65)⟩,⟨(R Z1070 u87 87),(R Z5088 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2068,Z6106,Z2068,Z2068⟩,⟨(R u57 Z3010 57),Z7093,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z251,(R (R Z4326 u91 91) u103 103),Z251,Z251⟩,⟨Z1310,(R (R (R Z5292 u87 87) u112 112) u114 114),Z1310,Z1310⟩,⟨(R u109 Z2330 109),Z6430,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3325,Z7272,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z512 15),Z4704,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u15 Z1565 15),(R (R Z5461 u91 91) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2668,Z6736,Z2668,Z2668⟩,⟨Z3585,(R (R Z7485 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),(R (R Z5736 u103 103) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z6928,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3805,(R (R Z7681 u64 64) u128 128),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4166 u114 114),(R (R Z7852 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1123 u94 94),(R Z5139 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2180 106),Z6190,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3074 u64 64),Z7146,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4418,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1343,(R Z5318 u91 91),Z1343,Z1343⟩,⟨Z2409,Z6510,Z2409,Z2409⟩,⟨Z3380,Z7298,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4759 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5505 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2714 u114 114),Z6810,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3642,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z901,(R (R (R (R Z4852 u14 14) u78 78) u103 103) u112 112),Z901,Z901⟩,⟨Z1935,(R Z5846 u112 112),Z1935,Z1935⟩,⟨Z2892,Z6957,Z2892,Z2892⟩,⟨Z3859,(R (R Z7729 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4206 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z5206 u87 87),Z1182,Z1182⟩,⟨Z2221,Z6274,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7193,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4546 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1419 u32 32),(R Z5369 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2467,Z6634,Z2467,Z2467⟩,⟨Z3488,(R (R Z7397 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4779 u14 14) u78 78) u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u106 Z1743 106),Z5555,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2740 117),Z6853,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3696,(R (R Z7587 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z970,(R (R (R Z4885 u14 14) u78 78) u112 112),Z970,Z970⟩,⟨Z1968,Z5962,Z1968,Z1968⟩,⟨(R u57 Z2920 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3884,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4007 u14 14) u78 78) u103 103),(R (R Z7807 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z5062 u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,Z6050,Z2032,Z2032⟩,⟨(R u57 Z2955 57),Z7031,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4290 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1250 57),(R (R Z5252 u87 87) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2266 u42 42),Z6378,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3237,(R Z7238 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z464 u42 42),(R Z4683 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5424 u91 91) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2635,(R (R Z6710 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3550,(R (R Z7473 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1828 4),(R Z5694 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2781 117),Z6906,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3778,(R Z7649 u94 94),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4042 u14 14) u78 78),Z7837,Z35⟩,⟨Z1088,(R Z5100 u91 91),Z1088,Z1088⟩,⟨(R Z2079 u103 103),Z6126,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3014 57),Z7099,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z264,(R Z4350 u91 91),Z264,Z264⟩,⟨Z1316,(R (R Z5299 u87 87) u114 114),Z1316,Z1316⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6454 u94 94),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3339,Z7278,Z3339,Z3339⟩⟩,⟨⟨(R Z543 u91 91),Z4718,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u15 Z1569 15),(R Z5477 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2678,Z6758,Z2678,Z2678⟩,⟨Z3593,(R Z7491 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4824 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R Z5745 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3826,(R Z7689 u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4178,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5146 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6214,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3087,(R (R Z7162 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z339 4),(R Z4490 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1358,(R Z5324 u91 91),Z1358,Z1358⟩,⟨(R u15 Z2419 15),(R (R Z6530 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3417,(R (R Z7319 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4764 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5521 u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2718 u114 114),Z6822,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3651,(R (R Z7551 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4856 u14 14) u78 78) u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1945,(R Z5853 u114 114),Z1945,Z1945⟩,⟨Z2901,(R Z6961 u94 94),Z2901,Z2901⟩,⟨Z3868,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4230 u87 87) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5211 u87 87) u91 91) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,Z6294,Z2225,Z2225⟩,⟨Z3177,Z7199,Z3177,Z3177⟩⟩,⟨⟨(R u68 Z377 68),Z4602,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1433 96),(R Z5398 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2477 u64 64),(R (R Z6650 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3495,(R (R Z7422 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1782,(R Z5570 u112 112),Z1782,Z1782⟩,⟨(R u117 Z2745 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R u57 Z2927 57),Z7002,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z3978 u14 14) u78 78),(R (R Z7781 u64 64) u128 128),(R (R Z3978 u14 14) u78 78),(R (R Z3978 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4016 u14 14) u78 78),(R (R Z7817 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z5072 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4302,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5261 u87 87) u103 103) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2271 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3257,(R Z7251 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R u106 Z482 106),(R Z4692 u114 114),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1505,(R Z5430 u91 91),Z1505,Z1505⟩,⟨Z2649,Z6719,Z2649,Z2649⟩,⟨Z3570,Z7477,Z3570,Z3570⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1836 4),(R (R Z5718 u103 103) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3786,Z7661,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4046 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z5108 u112 112),Z1101,Z1101⟩,⟨(R u57 Z2097 57),Z6150,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3028 121),(R (R Z7117 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4366 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1329,(R Z5303 u87 87),Z1329,Z1329⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6478,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3353,(R (R Z7282 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z551 4),Z4730,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1573 15),(R (R Z5492 u91 91) u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2691,Z6790,Z2691,Z2691⟩,⟨Z3601,(R (R Z7500 u64 64) u128 128),Z3601,Z3601⟩⟩,⟨⟨Z864,(R (R (R Z4842 u14 14) u78 78) u112 112),Z864,Z864⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5796 u112 112) u114 114),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2843 117),Z6941,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3830,(R (R Z7704 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4188,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1132,(R Z5182 u114 114),Z1132,Z1132⟩,⟨Z2191,(R (R Z6230 u64 64) u128 128),Z2191,Z2191⟩,⟨Z3094,(R (R Z7172 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z346 4),Z4506,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1366,(R Z5333 u112 112),Z1366,Z1366⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6550 u94 94),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3425,(R Z7359 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),(R Z5533 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R Z6829 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3682,Z7571,Z3682,Z3682⟩⟩,⟨⟨Z935,(R (R (R Z4870 u14 14) u78 78) u114 114),Z935,Z935⟩,⟨Z1954,(R Z5862 u114 114),Z1954,Z1954⟩,⟨Z2908,Z6971,Z2908,Z2908⟩,⟨Z3876,(R Z7749 u94 94),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4239 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),(R (R Z5219 u87 87) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2236 u105 105),Z6322,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3182 u64 64),(R Z7205 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z387,(R Z4654 u112 112),Z387,Z387⟩,⟨(R u96 Z1439 96),(R Z5403 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,(R (R Z7443 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1790,Z5583,Z1790,Z1790⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6873 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3727,Z7620,Z3727,Z3727⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,Z6002,Z1976,Z1976⟩,⟨(R u121 Z2932 121),Z7006,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R (R Z3984 u14 14) u78 78) u87 87),(R (R Z7786 u64 64) u128 128),(R (R (R Z3984 u14 14) u78 78) u87 87),(R (R (R Z3984 u14 14) u78 78) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3991 u14 14) u78 78) u91 91),(R (R Z7796 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z4898 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,Z6022,Z1995,Z1995⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7013,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z175,(R Z4252 u87 87),Z175,Z175⟩,⟨(R Z1231 u87 87),(R (R Z5229 u87 87) u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2242,(R (R Z6346 u64 64) u128 128),Z2242,Z2242⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),Z7224,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4670 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,Z5408,Z1470,Z1470⟩,⟨Z2576,Z6682,Z2576,Z2576⟩,⟨Z3539,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4795 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1815,(R Z5660 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2757 53),Z6888,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3758,(R (R Z7632 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4032 u14 14) u78 78),(R (R Z7829 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),Z5079,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2052,(R (R Z6097 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u57 Z3001 57),Z7071,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z238,(R Z4314 u91 91),Z238,Z238⟩,⟨Z1300,(R (R Z5267 u87 87) u103 103),Z1300,Z1300⟩,⟨(R Z2293 u112 112),Z6418,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3263 u125 125),Z7262,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z500 15),Z4699,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z5458 u91 91) u103 103) u114 114),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2665,Z6726,Z2665,Z2665⟩,⟨Z3579,(R (R Z7482 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z4815 u14 14) u78 78) u103 103),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u68 Z1853 68),(R (R (R Z5732 u103 103) u112 112) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3799,Z7673,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,Z4134,(R (R Z7848 u64 64) u128 128),Z88⟩,⟨Z1115,(R Z5131 u112 112),Z1115,Z1115⟩,⟨(R u106 Z2176 106),Z6174,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,Z7142,Z3052,Z3052⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4406,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1338,(R Z5311 u87 87),Z1338,Z1338⟩,⟨Z2406,(R Z6493 u94 94),Z2406,Z2406⟩,⟨Z3375,Z7290,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4754 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1640 96),(R Z5501 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2709,(R (R Z6805 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3633,(R Z7512 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z890,(R (R Z4847 u14 14) u78 78),Z890,Z890⟩,⟨Z1929,(R (R Z5841 u112 112) u114 114),Z1929,Z1929⟩,⟨(R Z2881 u64 64),Z6946,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3837,Z7720,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4195 u87 87) u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1151,(R (R Z5193 u87 87) u91 91),Z1151,Z1151⟩,⟨Z2214,(R Z6254 u94 94),Z2214,Z2214⟩,⟨Z3102,(R (R Z7187 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z361 68),(R Z4538 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1409,(R Z5356 u112 112),Z1409,Z1409⟩,⟨Z2461,(R (R Z6598 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3470,(R (R Z7387 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1724,(R Z5540 u103 103),Z1724,Z1724⟩,⟨(R u53 Z2736 53),(R Z6841 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,Z7581,Z3690,Z3690⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4875 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,Z5870,Z1963,Z1963⟩,⟨(R u57 Z2916 57),(R Z6982 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3881,(R Z7759 u94 94),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4001 u14 14) u78 78),Z7803,(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z4902 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2003,Z6038,Z2003,Z2003⟩,⟨(R u57 Z2950 57),Z7025,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4270 u103 103),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1244 57),(R Z5234 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,(R Z6362 u94 94),Z2259,Z2259⟩,⟨(R Z3233 u64 64),Z7232,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4680 u114 114),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1485,(R Z5419 u91 91),Z1485,Z1485⟩,⟨Z2613,(R (R Z6698 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3546,Z7458,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1822 4),(R Z5691 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z6902,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,Z7637,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4039 u14 14) u78 78),Z7834,(R u65 Z32 65)⟩,⟨Z1076,(R Z5090 u91 91),Z1076,Z1076⟩,⟨Z2072,Z6114,Z2072,Z2072⟩,⟨(R u57 Z3011 57),(R (R Z7094 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4334 u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1312,(R (R Z5294 u87 87) u112 112),Z1312,Z1312⟩,⟨(R u109 Z2336 109),Z6434,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3331,Z7275,Z3331,Z3331⟩⟩,⟨⟨Z517,Z4706,Z517,Z517⟩,⟨Z1566,(R (R Z5462 u91 91) u103 103),Z1566,Z1566⟩,⟨Z2670,Z6740,Z2670,Z2670⟩,⟨Z3586,Z7486,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4821 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R (R Z5737 u103 103) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z6929,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3806,(R (R Z7684 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4170,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1124 u94 94),(R (R Z5141 u103 103) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2182 106),(R Z6194 u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3075 u64 64),Z7150,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4420,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1346,(R (R Z5320 u91 91) u112 112),Z1346,Z1346⟩,⟨(R u15 Z2410 15),Z6514,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5506 u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2715 u114 114),Z6811,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3644,Z7536,Z3644,Z3644⟩⟩,⟨⟨Z911,(R (R (R (R Z4853 u14 14) u78 78) u103 103) u114 114),Z911,Z911⟩,⟨Z1937,(R Z5848 u112 112),Z1937,Z1937⟩,⟨Z2895,(R (R Z6958 u64 64) u128 128),Z2895,Z2895⟩,⟨Z3860,(R (R Z7731 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4210 u87 87) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1186,(R Z5207 u87 87),Z1186,Z1186⟩,⟨Z2222,Z6278,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7196,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4550 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),(R Z5371 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2469,Z6638,Z2469,Z2469⟩,⟨Z3489,Z7400,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4780 u14 14) u78 78) u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u106 Z1749 106),Z5557,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2741 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3716,(R Z7588 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4886 u14 14) u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z5966,Z1969,Z1969⟩,⟨(R u57 Z2921 57),(R Z6998 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3885,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4008 u14 14) u78 78) u103 103),Z7810,(R u65 Z20 65)⟩,⟨Z1023,(R Z5069 u87 87),Z1023,Z1023⟩,⟨Z2033,Z6058,Z2033,Z2033⟩,⟨(R u121 Z2973 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4291 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R Z5253 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z6382,Z2267,Z2267⟩,⟨Z3254,Z7242,Z3254,Z3254⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4684 u114 114),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5425 u91 91) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2639,Z6714,Z2639,Z2639⟩,⟨Z3563,Z7474,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1831 4),Z5698,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2782 117),(R Z6907 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3780,(R Z7650 u94 94),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4043 u14 14) u78 78),Z7838,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z5101 u91 91),Z1090,Z1090⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6130 u94 94),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3015 57),(R (R Z7106 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z270,(R Z4354 u91 91),Z270,Z270⟩,⟨Z1317,(R (R Z5300 u87 87) u114 114),Z1317,Z1317⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6466,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3341,Z7279,Z3341,Z3341⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4722,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1570 15),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2679,Z6761,Z2679,Z2679⟩,⟨Z3594,Z7492,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4825 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5746 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z6936 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3827,(R Z7690 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4180,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5174 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6218,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3088,(R (R Z7166 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z340 4),Z4494,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1361,(R Z5325 u91 91),Z1361,Z1361⟩,⟨(R u15 Z2420 15),(R Z6538 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3418,(R (R Z7331 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4765 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,(R Z5525 u112 112),Z1659,Z1659⟩,⟨(R u53 Z2721 53),Z6823,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,(R (R Z7556 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨(R Z916 u114 114),(R (R (R Z4857 u14 14) u78 78) u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1948,(R Z5856 u114 114),Z1948,Z1948⟩,⟨Z2904,Z6962,Z2904,Z2904⟩,⟨Z3873,(R Z7742 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4234 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),(R (R Z5213 u87 87) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2233,Z6298,Z2233,Z2233⟩,⟨(R Z3179 u64 64),Z7200,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4649 u112 112) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1435,(R Z5399 u112 112),Z1435,Z1435⟩,⟨(R Z2478 u64 64),Z6654,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3498,Z7431,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1787,(R Z5571 u112 112),Z1787,Z1787⟩,⟨(R u117 Z2747 117),Z6863,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3722,Z7597,Z3722,Z3722⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4890 u14 14) u78 78) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨(R u57 Z2928 57),Z7003,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z3980 u14 14) u78 78),Z7782,(R (R Z3980 u14 14) u78 78),(R (R Z3980 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4021 u14 14) u78 78) u112 112),Z7819,(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R Z5073 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2042,Z6082,Z2042,Z2042⟩,⟨(R u121 Z2979 121),Z7040,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4303,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5262 u87 87) u103 103) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2272 106),Z6402,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7254 u94 94),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4694,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1507,(R (R Z5443 u91 91) u103 103),Z1507,Z1507⟩,⟨Z2659,Z6720,Z2659,Z2659⟩,⟨Z3574,(R (R Z7478 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R (R Z4810 u14 14) u78 78) u91 91),Z758,Z758⟩,⟨(R u4 Z1837 4),(R (R Z5719 u103 103) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2789 117),Z6912,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3787,(R (R Z7666 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4047 u14 14) u78 78),Z7843,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,Z5111,Z1103,Z1103⟩,⟨(R u57 Z2099 57),Z6154,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3036 121),(R Z7118 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4368 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1334,(R Z5304 u87 87),Z1334,Z1334⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6486,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3355,Z7284,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z554 4),Z4732,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1583 96),(R (R Z5493 u91 91) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2697,(R (R Z6792 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3603,Z7501,Z3603,Z3603⟩⟩,⟨⟨Z869,(R (R (R Z4843 u14 14) u78 78) u114 114),Z869,Z869⟩,⟨(R u117 Z1907 117),(R Z5801 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6942,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3831,Z7712,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4189 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,Z5184,Z1134,Z1134⟩,⟨Z2196,Z6234,Z2196,Z2196⟩,⟨Z3098,Z7173,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z347 4),Z4510,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1367,Z5336,Z1367,Z1367⟩,⟨Z2455,(R Z6562 u94 94),Z2455,Z2455⟩,⟨Z3427,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1698 65),(R (R Z5535 u103 103) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),Z6831,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,Z7572,Z3683,Z3683⟩⟩,⟨⟨Z940,(R (R Z4871 u14 14) u78 78),Z940,Z940⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R Z2909 u128 128),Z6975,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z3877,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4242 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1223 96),(R (R Z5220 u87 87) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2237 u105 105),Z6326,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3183,(R (R Z7214 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z389 1),(R Z4656 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1444 u91 91),(R Z5404 u114 114),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3531,(R Z7447 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4790 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1799,Z5586,Z1799,Z1799⟩,⟨Z2753,(R (R Z6877 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3729,(R (R Z7622 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4894 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,Z6006,Z1982,Z1982⟩,⟨(R u121 Z2934 121),Z7007,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z3986 u14 14) u78 78),Z7787,(R (R Z3986 u14 14) u78 78),(R (R Z3986 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3992 u14 14) u78 78) u91 91),Z7797,(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z4899 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1998,(R (R Z6026 u64 64) u128 128),Z1998,Z1998⟩,⟨Z2946,(R (R Z7015 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z176 1),(R Z4254 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R Z5231 u87 87),Z1235,Z1235⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7226 u64 64) u128 128),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4674 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨Z2581,(R (R Z6686 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3540,Z7455,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4796 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1816 u103 103),(R Z5662 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2758 53),Z6899,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3759,(R Z7633 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4034 u14 14) u78 78),(R (R Z7831 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5081 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2055,(R (R Z6098 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u57 Z3002 57),(R (R Z7081 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4316 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1302,(R (R Z5279 u87 87) u114 114),Z1302,Z1302⟩,⟨(R u109 Z2323 109),Z6422,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R Z7264 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z505 15),Z4700,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1553,(R (R Z5459 u91 91) u103 103),Z1553,Z1553⟩,⟨Z2666,Z6728,Z2666,Z2666⟩,⟨Z3582,Z7483,Z3582,Z3582⟩⟩,⟨⟨Z811,(R (R Z4817 u14 14) u78 78),Z811,Z811⟩,⟨(R u68 Z1854 68),(R (R Z5733 u103 103) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z6917,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3801,Z7674,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4142,(R (R Z7850 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,Z5134,Z1118,Z1118⟩,⟨(R u106 Z2177 106),Z6178,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3072,(R (R Z7144 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4410,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1339 u94 94),(R Z5313 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2407,(R Z6494 u94 94),Z2407,Z2407⟩,⟨Z3376,(R (R Z7291 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4756 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1649 96),(R Z5502 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2710,(R Z6808 u94 94),Z2710,Z2710⟩,⟨Z3635,Z7514,Z3635,Z3635⟩⟩,⟨⟨Z891,(R (R Z4848 u14 14) u78 78),Z891,Z891⟩,⟨Z1931,(R (R Z5842 u112 112) u114 114),Z1931,Z1931⟩,⟨Z2882,(R Z6949 u94 94),Z2882,Z2882⟩,⟨Z3854,(R (R Z7722 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4198 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R (R Z5201 u87 87) u112 112),Z1153,Z1153⟩,⟨Z2215,Z6266,Z2215,Z2215⟩,⟨(R Z3103 u128 128),Z7190,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4540 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1415 u32 32),Z5359,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2463,(R (R Z6626 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3471,(R (R Z7391 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1734 u42 42),(R Z5552 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),(R Z6845 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7582,Z3691,Z3691⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨(R u57 Z2917 57),Z6985,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3882,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4004 u14 14) u78 78),Z7805,(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4903 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z6042,Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4272 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1245 57),(R (R Z5247 u87 87) u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2261,Z6370,Z2261,Z2261⟩,⟨(R Z3234 u64 64),Z7235,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z440,(R Z4681 u114 114),Z440,Z440⟩,⟨Z1487,(R (R Z5420 u91 91) u103 103),Z1487,Z1487⟩,⟨Z2623,(R (R Z6705 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3547,(R (R Z7460 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1825 4),(R Z5692 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),Z6904,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,Z7641,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u14 14) u78 78),Z7835,(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5091 u91 91) u103 103),Z1077,Z1077⟩,⟨(R (R Z2077 u103 103) u112 112),Z6118,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3012 57),Z7096,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4342 u91 91) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1313,(R (R Z5297 u87 87) u112 112),Z1313,Z1313⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6442,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3335,Z7276,Z3335,Z3335⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4708,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u15 Z1567 15),(R (R Z5463 u91 91) u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2671,Z6742,Z2671,Z2671⟩,⟨Z3589,(R (R Z7487 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4822 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),(R (R Z5738 u103 103) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3809,(R (R Z7686 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4172,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R Z5143 u103 103),Z1125,Z1125⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6206,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3076,(R (R Z7151 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z334,(R Z4470 u103 103),Z334,Z334⟩,⟨Z1347,(R Z5322 u91 91),Z1347,Z1347⟩,⟨(R u15 Z2411 15),Z6518,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3413,Z7304,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5507 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2716 u114 114),Z6818,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3645,(R (R Z7538 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4854 u14 14) u78 78) u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1939,(R Z5849 u112 112),Z1939,Z1939⟩,⟨Z2897,Z6959,Z2897,Z2897⟩,⟨Z3861,(R (R Z7732 u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4218 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1189,(R (R Z5208 u87 87) u91 91),Z1189,Z1189⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7197,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4594 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),(R Z5372 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2472,Z6642,Z2472,Z2472⟩,⟨Z3491,(R (R Z7410 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4781 u14 14) u78 78) u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1761 u114 114),(R (R Z5566 u112 112) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2742 117),Z6857,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,(R Z7589 u94 94),Z3718,Z3718⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,Z5970,Z1970,Z1970⟩,⟨(R u57 Z2922 57),(R Z6999 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3886,Z7776,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4013 u14 14) u78 78),(R (R Z7814 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z5070 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2035,(R Z6062 u94 94),Z2035,Z2035⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7034,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4294,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R Z5254 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),Z6386,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3255,(R (R Z7247 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u106 Z470 106),(R Z4686 u114 114),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5428 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3566,Z7475,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1833 4),Z5700,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2783 117),Z6908,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3783,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4044 u14 14) u78 78),(R (R Z7839 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,Z5103,Z1093,Z1093⟩,⟨(R (R Z2081 u103 103) u112 112),Z6142,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z3026 121),Z7107,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4358 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1322,(R (R Z5301 u87 87) u114 114),Z1322,Z1322⟩,⟨Z2348,Z6469,Z2348,Z2348⟩,⟨Z3351,Z7280,Z3351,Z3351⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4727,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1571,(R (R Z5489 u91 91) u112 112),Z1571,Z1571⟩,⟨Z2680,(R (R Z6763 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3595,Z7494,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4838 u14 14) u78 78) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),(R Z5748 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2833 117),Z6937,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3828,(R Z7691 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4182,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1130,(R Z5176 u112 112),Z1130,Z1130⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6222,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3092,(R (R Z7169 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z341 4),Z4498,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1363,(R Z5326 u91 91),Z1363,Z1363⟩,⟨(R u15 Z2421 15),(R Z6542 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3420,(R (R Z7342 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4766 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),Z5528,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),Z6827,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,(R (R Z7566 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z917,(R (R (R Z4858 u14 14) u78 78) u103 103),Z917,Z917⟩,⟨Z1951,(R Z5859 u114 114),Z1951,Z1951⟩,⟨(R Z2906 u128 128),Z6964,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3874,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4237 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z5215 u87 87) u91 91) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2234,Z6302,Z2234,Z2234⟩,⟨(R Z3180 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4650 u112 112) u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,(R Z5401 u112 112),Z1436,Z1436⟩,⟨(R Z2479 u64 64),Z6658,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3500,(R (R Z7433 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4785 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1788,(R Z5576 u114 114),Z1788,Z1788⟩,⟨(R u117 Z2748 117),Z6864,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3725,(R (R Z7604 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,Z5986,Z1974,Z1974⟩,⟨(R u57 Z2929 57),Z7004,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R (R Z3981 u14 14) u78 78) u87 87),Z7783,(R (R (R Z3981 u14 14) u78 78) u87 87),(R (R (R Z3981 u14 14) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R (R Z7822 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z5074,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2044,Z6086,Z2044,Z2044⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4306,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),(R (R Z5263 u87 87) u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2278,Z6406,Z2278,Z2278⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨Z1509,(R (R Z5448 u91 91) u114 114),Z1509,Z1509⟩,⟨Z2660,(R Z6721 u94 94),Z2660,Z2660⟩,⟨Z3575,Z7479,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1838 4),(R Z5720 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2805 u114 114),Z6913,(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3789,Z7667,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4122 u87 87),Z7844,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,Z5112,Z1105,Z1105⟩,⟨(R u106 Z2173 106),Z6162,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3037 121),(R (R Z7127 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨(R Z1335 u94 94),(R Z5306 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u109 Z2382 109),(R (R Z6489 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3357,(R (R Z7286 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5497 u91 91) u114 114),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2698,Z6793,Z2698,Z2698⟩,⟨Z3613,(R Z7502 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z877,(R (R Z4844 u14 14) u78 78),Z877,Z877⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5807,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2859,Z6943,Z2859,Z2859⟩,⟨Z3832,Z7713,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4190 u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,Z5186,Z1135,Z1135⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨(R Z3099 u128 128),Z7179,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4526 u103 103) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨Z2456,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2456,Z2456⟩,⟨Z3462,Z7367,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4770 u14 14) u78 78) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1706 u105 105),(R (R Z5536 u103 103) u114 114),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2729 53),Z6832,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,Z7576,Z3684,Z3684⟩⟩,⟨⟨Z941,(R (R Z4872 u14 14) u78 78),Z941,Z941⟩,⟨Z1959,Z5865,Z1959,Z1959⟩,⟨(R Z2910 u128 128),Z6976,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z3878,(R Z7754 u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4246 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1224,(R (R Z5224 u87 87) u103 103),Z1224,Z1224⟩,⟨(R Z2238 u105 105),Z6330,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7216,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4658 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5405 u114 114),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R Z7448 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1805,(R Z5654 u103 103),Z1805,Z1805⟩,⟨(R u53 Z2754 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3730,(R (R Z7626 u64 64) u128 128),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4895 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z6010,Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z3988 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),(R (R Z3988 u14 14) u78 78),(R (R Z3988 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33271 ok33271)
