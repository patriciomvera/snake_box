import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 139646432968734) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022424880303865918) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 1153035864151556122) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 3539327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1135024762163740724) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491847) (lf 7010591487311040937996) (lf 131406606491847) (lf 131406606491847)) (node (lf 974899) (lf 8117540266714912718896) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 15301640222) (lf 1543675923) (lf 1543675923)) (node (lf 104465551376534) (lf 1022418279878557708) (lf 104465551376534) (lf 104465551376534)) (node (lf 999917328870719638) (lf 1153029266276384782) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544902529118) (lf 1153042464845299792) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596047) (lf 136353267253326) (lf 6375596047) (lf 6375596047)) (node (lf 12819325103) (lf 1022435873004388378) (lf 12819325103) (lf 12819325103)) (node (lf 1585318752055656528) (lf 8117306065240637866006) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 1035953265466703902) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1022438074980466758) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7674692301558441803812) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 737287) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 112157702848576) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 5534689832924518449166) (lf 7583965257) (lf 7583965257)) (node (lf 8523817079) (lf 1153025970560024632) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836929063844724740) (lf 139649520484396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576050203) (lf 1022413881966198798) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 7305604288900155785236) (lf 51133398212635) (lf 51133398212635)) (lf 17249059068)) (node (node (lf 12013838499) (lf 15301738596) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1022439172210409508) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 1153022669743390742) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 9297996777246626889772) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960662733) (lf 1022439175968505948) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413527748780) (lf 1153035864956862502) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 81604190059559036492267526) (lf 17046683655) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318457409680) (lf 138546787516480) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 6493947546356924235790) (lf 14430134419) (lf 14430134419)) (node (lf 136904835801273) (lf 7674728343549600366652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 204821) (lf 12482773050) (lf 204821) (lf 204821)) (node (lf 9224218816401005428890) (lf 1022413882368851988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 8191147083631627206676) (lf 8523604059) (lf 8523604059)) (lf 3326217)) (node (node (lf 1026915284316102788) (lf 963864884028997662) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 56630151012419) (lf 1022420481317765168) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755045) (lf 8191291199919214952470) (lf 66527500755045) (lf 66527500755045)) (lf 3473723))) (node (node (node (lf 598033) (lf 3506553) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 1135002771931004974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 8191020978444014092300) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 7674701315354766327856) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 1035953267681312868) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 1144031961552732246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 7010555459613533536270) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 8560289153779092930622) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426501148690) (lf 16912449600) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 138551150198956) (lf 1022424877619511318) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364353055) (lf 8191327227616722354196) (lf 69825364353055) (lf 69825364353055)) (lf 3293461)) (node (node (lf 3825541159) (lf 138546787024926) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022431476971077688) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129425608) (lf 8560081968405024210970) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3342681) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 1117004865827602462) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1044959920871243838) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 8560289133987883630618) (lf 1941707) (lf 1941707))) (node (node (lf 2885787659) (lf 1105950) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221903) (lf 1135033558256894004) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 1153022669072302092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 8560280138883256778800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 16912449566) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1022425976460066828) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973401625) (lf 1153035863346249742) (lf 5973401625) (lf 5973401625)) (node (lf 115457101795695841518534718) (lf 8191345279398627213400) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636696838159) (lf 126458199326806) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044462) (lf 140752723329050) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 7305658333195195957270) (lf 1876195) (lf 1876195)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1144040757645852702) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1022435876628267088) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 8191210142822503530532) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 15301927012) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446957) (lf 1144027563506122816) (lf 62126769446957) (lf 62126769446957)) (node (lf 941365585509941392) (lf 5682272792713718054926) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 8191291218610912624696) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 12482723892) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1022425976594284558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357895706) (lf 6493992585651732906004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195139)) (node (node (lf 55528894308389) (lf 15435956326) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1022418281623388198) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1153024868766679062) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 581639) (lf 3506545) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 9371873825534146887724) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1044959923018727518) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 7674674293757002055728) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387275) (lf 1116988373152940039) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959857203) (lf 8412643151291691417676) (lf 3959857203) (lf 3959857203)) (node (lf 14832787605) (lf 8117261024846317568014) (lf 14832787605) (lf 14832787605)) (node (lf 136904768684216) (lf 8560226102284798001212) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 5973155865) (lf 12483166266) (lf 5973155865) (lf 5973155865)) (node (lf 35738222026797) (lf 1022424877485293588) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376054815) (lf 8117396136133673811988) (lf 6376054815) (lf 6376054815)) (lf 3260685)) (node (node (lf 10847144904496058220550) (lf 95661806960670) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 1022435874480783408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1153042460952985622) (lf 66528037642341) (lf 66528037642341)) (lf 3277117))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 963865985285799982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 6789077436038792790028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 8560145030894435418160) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1144040758115811430) (lf 5435957261) (lf 5435957261)) (node (lf 12416606359) (lf 9298276031209849946212) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038939215151126) (lf 7674674275065304383502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224653533) (lf 1153035866970128452) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12483518610) (lf 13690945612) (lf 12483518610) (lf 12483518610)) (node (lf 1564735) (lf 1022438071759241238) (lf 1564735) (lf 1564735)) (node (lf 17047478486) (lf 1153049057888632852) (lf 17047478486) (lf 17047478486)) (lf 3227927)) (node (node (lf 7046766629) (lf 963872580610506782) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1044959920468590648) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129196200) (lf 8191183115727181119514) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3473755) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 1135020364117164062) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 1022431477776384068) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 6936768495413189017636) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 12483338298) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1135009369000771642) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 1153029266142167052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1728691) (lf 7674692312553558081592) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 11543248940) (lf 10403111059) (lf 10403111059)) (node (lf 94300641436780481642561560) (lf 1022439170599796748) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16711885015) (lf 1153043559927758862) (lf 16711885015) (lf 16711885015)) (node (lf 140203773386943) (lf 1153049062720471132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4362330129) (lf 139652339056726) (lf 4362330129) (lf 4362330129)) (node (lf 4362592305) (lf 1022418281489170468) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 7231916392896497319958) (lf 1876069) (lf 1876069)) (lf 3227943))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 7527055302971760164908) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1044959922079203408) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 8191345250811324891172) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 917511) (lf 112711552835723) (lf 112711552835723)) (node (lf 91880723694654925561987088) (lf 125351037190208) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 6789077437138304417806) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 1153040264211398712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256777031044749778950) (lf 14362001460) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105016045559963) (lf 1022439170734014478) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369947) (lf 8117306064141126238228) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 16643981424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 1022425978204897318) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608413863) (lf 1153025968278323222) (lf 128108608413863) (lf 128108608413863)) (lf 3211577))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9298194935630231552044) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 140754334580840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 8560118009296671146032) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 136347495333895) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466515) (lf 1026932872743518284) (lf 1466515) (lf 1466515)) (node (lf 14832672917) (lf 6493992582353198022670) (lf 14832672917) (lf 14832672917)) (node (lf 1007707) (lf 1153043563014766652) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 13690830912) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 1022438071625023508) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 8117414150532183326740) (lf 52232909938767) (lf 52232909938767)) (lf 3211535)) (node (node (lf 11745419427) (lf 95663551791134) (lf 11745419427) (lf 11745419427)) (node (lf 127008023109831) (lf 140749300326448) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 6936714446720102334490) (lf 66528037642313) (lf 66528037642313)) (lf 3375425))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 102262098051124) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 8191093036038052151308) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488242360368) (lf 8560172052492199690288) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956877) (lf 11677319198) (lf 9731956877) (lf 9731956877)) (node (lf 12819259559) (lf 127558583541864) (lf 12819259559) (lf 12819259559)) (node (lf 122610110881943) (lf 1153022669206519822) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606910172) (lf 1153035867104346182) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2080595991) (lf 136353133035596) (lf 2080595991) (lf 2080595991)) (node (lf 35738356146207) (lf 1022407285701640218) (lf 35738356146207) (lf 35738356146207)) (node (lf 6376104017) (lf 7010456384819777716246) (lf 6376104017) (lf 6376104017)) (lf 3162395)) (node (node (lf 11342766245) (lf 1135009369000722462) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1022424880169648188) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 7674701303260138422298) (lf 893003) (lf 893003)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1144031961552699422) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 1044959921273897028) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 1153018272636338212) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 524295) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 927843785336537146) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1153040261258608652) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 7674701319752812838968) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 126455380754476) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1022399588314824718) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 7305586274501646270484) (lf 16711884953) (lf 16711884953)) (lf 9445881521099197104318)) (node (node (lf 1297071879068254224) (lf 16643981402) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 11806208975238779568176) (lf 1022425978070679588) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678076773038304280612) (lf 7674674279463350894614) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 9297942734051098345516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 1022438076188426328) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 7674674288259443916838) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 16912449543) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 1117018059967332416) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761491) (lf 8117243010447808053262) (lf 1761491) (lf 1761491)) (node (lf 13872496542763149099064) (lf 8560289150480558047288) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1253401) (lf 917556) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1022399588717477908) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913244364) (lf 7010555462912068419604) (lf 16913244364) (lf 16913244364)) (lf 3211529)) (node (node (lf 774711505958748292) (lf 139654620758136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412634141899923931268) (lf 1022439172344627238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 7674737329858134196246) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3326265))) (node (node (node (lf 335879) (lf 3408249) (lf 335879) (lf 335879)) (node (lf 130304812884133) (lf 837765195719196718) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 7969840213335401267248) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 139646432968709) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 9371909873022863589454) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960373522580) (lf 7305658328797149446158) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056379) (lf 1153035866567475262) (lf 2056379) (lf 2056379))) (node (node (lf 50031738740763) (lf 15301640256) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 1022401787874983958) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909873183) (lf 8117504222524730900500) (lf 52232909873183) (lf 52232909873183)) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 4295393310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 1022420481854636088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659625) (lf 6789194537325686030362) (lf 128108608659625) (lf 128108608659625)) (lf 3195205))) (node (node (node (lf 1646737) (lf 3408255) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 113257214492724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 7231916387398939181068) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 8117504237917893689392) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 13690830878) (lf 14026940557) (lf 14026940557)) (node (lf 104465954128038) (lf 1022401787203895308) (lf 104465954128038) (lf 104465954128038)) (node (lf 122609976533143) (lf 1153024868229808142) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548160517701820) (lf 8191327260602071187536) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2080563215) (lf 13825163342) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705583) (lf 1022421579353014298) (lf 69823216705583) (lf 69823216705583)) (node (lf 778321) (lf 8191048005539336503318) (lf 778321) (lf 778321)) (lf 3490079)) (node (node (lf 11879653541) (lf 125351036977182) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1022438074309378108) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1153030366593335322) (lf 909355) (lf 909355)) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 927853678659469342) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1022431477373730878) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1153040262198132762) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 245765) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 138546787336244) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 7674674273965792755724) (lf 122609439662223) (lf 122609439662223)) (node (lf 811091) (lf 8191327243009885143088) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 15435874334) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1022420478901846028) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1153030365788028942) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 8560289163674697580624) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 139651802185806) (lf 6375858207) (lf 6375858207)) (node (lf 17114325179) (lf 1022438072027676698) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 8560027923010472411158) (lf 1859683) (lf 1859683)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1117018059967332382) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 1022439174492110918) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 8117414159328276348964) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 1106010) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 1135019264605519936) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 5682263785514463297550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 7674728341350577111096) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243022085866012676) (lf 11677466670) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 94905178124558541550665770) (lf 1022418280012775438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 7674539170375017906196) (lf 52232909840411) (lf 52232909840411)) (lf 17249059064)) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1044959919126413348) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 7674692293861860409366) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244337))) (node (node (node (lf 122887) (lf 3441009) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 94564040310828) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1044959922884509788) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1153043561538371622) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 102258473943045) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318457376912) (lf 139646433361984) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832836819) (lf 7010456380421731205134) (lf 14832836819) (lf 14832836819)) (node (lf 140754200363224) (lf 7674737350748855124028) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 3825410069) (lf 112162668904506) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1022418280415428628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087583) (lf 8560081965106489327636) (lf 6376087583) (lf 6376087583)) (lf 3178765)) (node (node (lf 1368103) (lf 1135001672419213342) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1022421580829409328) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 8560226081394077073430) (lf 66528037642343) (lf 66528037642343)) (lf 3506491))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 1144009971319963694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 1153002877862707212) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 7969849220534656024624) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 1117018059967332357) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 9150621013826612281444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 7674638246268285353998) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020088513050675216444) (lf 1153043563148984382) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10404369013426501148682) (lf 17046683712) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16912982202) (lf 1022425977131155478) (lf 16912982202) (lf 16912982202)) (node (lf 140202699579599) (lf 8191345242015231868948) (lf 140202699579599) (lf 140202699579599)) (lf 3326229)) (node (node (lf 7046766631) (lf 102258876825630) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1022435875017654328) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129425576) (lf 1153018271965249562) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 3020251171) (lf 1135019264605519902) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 140752723623998) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 1153043560733065242) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 11678048302) (lf 1812062219) (lf 1812062219)) (node (lf 96218744414351) (lf 1144040757645852724) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 7674692288364302270476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056419) (lf 1153042462697816112) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 17046683678) (lf 10403094675) (lf 10403094675)) (node (lf 11511056563710483300376) (lf 1022431474018287628) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8120901705) (lf 1153040261392826382) (lf 8120901705) (lf 8120901705)) (node (lf 141304358887647) (lf 1153043564893814872) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52228882882575) (lf 14362214486) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592317) (lf 140754333941786) (lf 4362592317) (lf 4362592317)) (node (lf 1892579) (lf 1153012774138593302) (lf 1892579) (lf 1892579)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 138546787516446) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 990906273875329104) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 8191291207615796346916) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 15436128358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 1026938369496236096) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912791199888) (lf 6051207674188580175886) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 8560226100085774745656) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256524826167014998022) (lf 524340) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124557991190806554) (lf 1022431474152505358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 6789140490831622602772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227907)) (node (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 1022420480646676518) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 7674701301061115166742) (lf 57731273252903) (lf 57731273252903)) (lf 3424565))) (node (node (node (lf 1171591) (lf 3359091) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 9371972904725949218860) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 140752723886174) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 7969822198936891752496) (lf 7584210991) (lf 7584210991))) (node (node (lf 113809185431691) (lf 113258757996596) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187619) (lf 9150512914241415659596) (lf 3557187619) (lf 3557187619)) (node (lf 14832836805) (lf 8191048001141289992206) (lf 14832836805) (lf 14832836805)) (node (lf 1153058409375531192) (lf 1153035866433257532) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10268893333) (lf 136351925076026) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311931) (lf 1022425976996937748) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523604047) (lf 8560117993903508357140) (lf 8523604047) (lf 8523604047)) (lf 3293453)) (node (node (lf 10847144907794660253702) (lf 918829986595848222) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118211393151171) (lf 1022438073504071728) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 8560289131788860375062) (lf 62129454227529) (lf 62129454227529)) (lf 3309885))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1135002771931398190) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 7305586270103599759372) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992432) (lf 1153025970023153712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 401425) (lf 1144040758250029158) (lf 401425) (lf 401425)) (node (lf 12819308711) (lf 9372063007504822370404) (lf 12819308711) (lf 12819308711)) (node (lf 122610110882003) (lf 7969822180245194080270) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304224653501) (lf 1153042464039993412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12483518602) (lf 125358016593996) (lf 12483518602) (lf 12483518602)) (node (lf 35738356244527) (lf 1022439171270885398) (lf 35738356244527) (lf 35738356244527)) (node (lf 17047478478) (lf 6493947550754970746902) (lf 17047478478) (lf 17047478478)) (lf 3277079)) (node (node (lf 3825606697) (lf 102260621656094) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 140752723574840) (lf 5973352521) (lf 5973352521)) (node (lf 1117020815994978472) (lf 1153022670011826202) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 117653784674334) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 1022435875822960708) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 7010555471708161441828) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 12483354682) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1144016568389730362) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 1153030365653811212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 137454121795762) (lf 8117414170323392626744) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12013723795) (lf 112161729380396) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 1044959917515800588) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1153049057485979662) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118554334) (lf 1153049062854688862) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 532511) (lf 15301640282) (lf 532511) (lf 532511)) (node (lf 4362575929) (lf 1022420480512458788) (lf 4362575929) (lf 4362575929)) (node (lf 57731139018789) (lf 7674638250666331865110) (lf 57731139018789) (lf 57731139018789)) (lf 3260711))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 7895990184446622285868) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301387) (lf 140751447810128) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 6789194543922755797030) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 16643981319) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 7516930112) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 6936651389728249266190) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 8191345261806441168952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777031044682629126) (lf 737332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916399648939) (lf 1044959917650018318) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 8560027921910960783380) (lf 68725718605901) (lf 68725718605901)) (lf 3547567)) (node (node (lf 95119098552483) (lf 16912449648) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758931139) (lf 1022431475763118118) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 7305793441184017317910) (lf 131407143297191) (lf 131407143297191)) (lf 3227961))) (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 130304812916909) (lf 9371981911925203976236) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 6493893502061884063756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1153022671488221232) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 125353251864640) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 9150611993433217990732) (lf 12550824099) (lf 12550824099)) (node (lf 120960776290500) (lf 6789140487533087719438) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007675) (lf 7969930293024530235454) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 13825065024) (lf 14563877013) (lf 14563877013)) (node (lf 35738221977645) (lf 1022439171136667668) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451415) (lf 8560136008302017871892) (lf 69825364451415) (lf 69825364451415)) (lf 3244303)) (node (node (lf 127005338427555) (lf 95665028186142) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 140752723509296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 7674584209669826576410) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408193))) (node (node (node (lf 1384581) (lf 3539325) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 139646432968756) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1153011673955860492) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 1153029268558086192) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 426014) (lf 11879456911) (lf 11879456911)) (node (lf 12819259543) (lf 1022395190134030348) (lf 12819259543) (lf 12819259543)) (node (lf 119311441649815) (lf 7674692289463813898254) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910140) (lf 1153043563685855302) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2080595983) (lf 138552156323916) (lf 2080595983) (lf 2080595983)) (node (lf 69823350956079) (lf 1022408385213284378) (lf 69823350956079) (lf 69823350956079)) (node (lf 778333) (lf 7305604289999667413014) (lf 778333) (lf 778333)) (lf 3195163)) (node (node (lf 11879653543) (lf 112155286831134) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1022425979681292348) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 8191210137324945391642) (lf 892971) (lf 892971)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 125351037190174) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 140752723673156) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 6936804524210208047140) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 1105984) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 963872582355566650) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 1153042460281896972) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566565) (lf 7969849224932702535736) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 11543642156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399019) (lf 1022401787338113038) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117012018962432152) (lf 7674521155976508391444) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555359906676926)) (node (node (lf 2617548835) (lf 16912449626) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1022431475628900388) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 8117396137233185439766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522861))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 837764092583641132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 1022439175700070488) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 8560118003799113007142) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 16912539772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 1144039658134208576) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728707) (lf 8191029986742780477454) (lf 1728707) (lf 1728707)) (node (lf 141303956185305) (lf 1153043562746331192) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1677910037) (lf 16643981364) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1022401787740766228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 7231916391796985692180) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 139654889193596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1153030366324899862) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359035))) (node (node (node (lf 598023) (lf 3424633) (lf 598023) (lf 598023)) (node (lf 130303739076749) (lf 9371783754641110941742) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 6051198665889813790732) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 8117414165925346115632) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 139646903238720) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1144027563506221134) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1153012773601722382) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 8117540274411494113342) (lf 2072701) (lf 2072701))) (node (node (lf 50031738707987) (lf 15435874368) (lf 50031738707987) (lf 50031738707987)) (node (lf 11658900736126696718380) (lf 1022408384944848918) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 69825364451359) (lf 8191291198819703324692) (lf 69825364451359) (lf 69825364451359)) (lf 3195157)) (node (node (lf 1384489) (lf 113254932578334) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022421581366280248) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 6936768489915630878746) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))) (node (node (node (lf 1384601) (lf 3441023) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1135020364117164084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439695047) (lf 7674638245168773726220) (lf 122609439695047) (lf 122609439695047)) (node (lf 958515) (lf 8191291214212866113584) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 13825064990) (lf 14027202705) (lf 14027202705)) (node (lf 104465954128022) (lf 1022407284762116108) (lf 104465954128022) (lf 104465954128022)) (node (lf 999917878962176198) (lf 8117423154432903200782) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2089087) (lf 1153040265822011472) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 125358150811726) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705567) (lf 1022424877887946778) (lf 69823216705567) (lf 69823216705567)) (node (lf 761945) (lf 8559982887014198624278) (lf 761945) (lf 761945)) (lf 3178785)) (node (node (lf 12416524453) (lf 7516717086) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1022439173821022268) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 8117504225823265783834) (lf 811083) (lf 811083)) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 1035940071326973982) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 1022435875420307518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 8191345245313766752282) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 1089566) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 1135032458745249844) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 8117396131735627300876) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 1153040263674527792) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 917534) (lf 1812127763) (lf 1812127763)) (node (lf 35737953542185) (lf 1022421578413490188) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 8117504219226196017166) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902398014) (lf 1153043564356943952) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 17044242358287) (lf 14362034262) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866543) (lf 1022439171539320858) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 1153011674626949142) (lf 827491) (lf 827491)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1135032458745249822) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1044959921408114758) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 8560136017098110894116) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 15301640197) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 1026933971449659456) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 6493920524759159963662) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 7969930289725995352120) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022086067363844) (lf 112161863598126) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 94905178124558541550665754) (lf 1022421578547707918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 8191048004439824875540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249042680)) (node (node (lf 8338730055520019054755) (lf 138553766936676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 140752723410980) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 8117414151631694954518) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260721))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1135001672419377196) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 140752723869788) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 6936804530807277813808) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 94561490010119) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318323159184) (lf 1144050653250650176) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564352197) (lf 7305604285601620901902) (lf 14564352197) (lf 14564352197)) (node (lf 140754200363192) (lf 7969930291925018607676) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 466969) (lf 125356808634426) (lf 466969) (lf 466969)) (node (lf 1548349) (lf 1022420479438716948) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 1153018271562596372) (lf 6376054863) (lf 6376054863)) (lf 3195149)) (node (node (lf 10846892702916925472774) (lf 1144008871808172062) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 1022424879364341808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1153035863883120662) (lf 62129454243913) (lf 62129454243913)) (lf 3522875))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 7600977388355065577518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 6051207673089068548108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913457) (lf 8117423173124600873008) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139277) (lf 1117018059967332359) (lf 139277) (lf 139277)) (node (lf 12819308723) (lf 9298194966416557129828) (lf 12819308723) (lf 12819308723)) (node (lf 52232641372183) (lf 8191147080333092323342) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050138345532) (lf 1153049060707205182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 102264984453258) (lf 113263388508236) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 1022431474689376278) (lf 138551150198956) (lf 138551150198956)) (node (lf 139652943757518) (lf 1153042460818767892) (lf 139652943757518) (lf 139652943757518)) (lf 3162391)) (node (node (lf 3288670245) (lf 918836583665713182) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1022438074040942648) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 7010591495007622332442) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 113255738097694) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 140754334236734) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 1153049058291286042) (lf 1958115) (lf 1958115))) (node (node (lf 2885902347) (lf 425991) (lf 2885902347) (lf 2885902347)) (node (lf 105015105904783) (lf 1144050653250650164) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 1153024868095590412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 1153043562209460272) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 11543150636) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 1022435872064864268) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 1153042460416114702) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358887615) (lf 8560289170271767347292) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86441664369572064459407374) (lf 136353804124246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 1022408385884373028) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859779) (lf 6936768487716607623190) (lf 1859779) (lf 1859779)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 33538124898317) (lf 139646433361950) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827885064449117683724) (lf 1022438075651555408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 8560226089090658467876) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483268) (lf 15435874311) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446953) (lf 117655261069376) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912791167120) (lf 6124994650483552600078) (lf 114912791167120) (lf 114912791167120)) (node (lf 2039929) (lf 1153035866164822072) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 13690830900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559987) (lf 1022435872199081998) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 7231862348601457147924) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 88253503491431971867082756) (lf 138553901154406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1022421580158320678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 8117423158830949711894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1035922479812231212) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 140754334498910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 8117396151526836600880) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 125351036878855) (lf 113811198713999) (lf 113811198713999)) (node (lf 1532083) (lf 9371873843126332932172) (lf 1532083) (lf 1532083)) (node (lf 14832836757) (lf 8559982882616152113166) (lf 14832836757) (lf 14832836757)) (node (lf 1024123) (lf 1153040264479834172) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 138550948364346) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 1022431474555158548) (lf 33539064504365) (lf 33539064504365)) (node (lf 6375989279) (lf 1153022669609173012) (lf 6375989279) (lf 6375989279)) (lf 3326221)) (node (node (lf 11745435815) (lf 927837185984806942) (lf 11745435815) (lf 11745435815)) (node (lf 127007486173379) (lf 1022439173015715888) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 1153043560464629782) (lf 62129454227497) (lf 62129454227497)) (lf 3309887))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 102258876825652) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945547) (lf 1153003977374351372) (lf 122609573945547) (lf 122609573945547)) (node (lf 111225344864161882050265136) (lf 7674728336952530599984) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 663569) (lf 1144050653250650119) (lf 663569) (lf 663569)) (node (lf 12819308695) (lf 9298276032309361573990) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 8191183109130111352846) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224522429) (lf 1153043563551637572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 102264984453258) (lf 126457528238156) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738356244511) (lf 1044959918186889238) (lf 35738356244511) (lf 35738356244511)) (node (lf 139652943757518) (lf 6789095455934860443670) (lf 139652943757518) (lf 139652943757518)) (lf 3293463)) (node (node (lf 7046832169) (lf 1026922976333217822) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 140754334187576) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 7674692296060883664922) (lf 909421) (lf 909421)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3539291) (lf 548899) (lf 548899)) (node (lf 3959775243) (lf 1026938369496236062) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1022438074846249028) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 7674638258362913259556) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 524293) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 7600977394952135344186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 8560226075896518934540) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 8560136028093227171896) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 11543461932) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 140752723214348) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 5682272796012252938260) (lf 136903762043033) (lf 136903762043033)) (lf 1153061709118554302)) (node (node (lf 532505) (lf 15435874394) (lf 532505) (lf 532505)) (node (lf 4362575921) (lf 1022421580024102948) (lf 4362575921) (lf 4362575921)) (node (lf 64328208785445) (lf 8191147084731138834454) (lf 64328208785445) (lf 64328208785445)) (lf 3309863))) (node (node (node (lf 303109) (lf 3342697) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 783720899202629676) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 140752723771472) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 8560081975002093977638) (lf 16980484325) (lf 16980484325))) (node (node (lf 774698310208405636) (lf 16644104312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645491159056) (lf 139646433181760) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107586627) (lf 7010438366023221690382) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 8560280143281303289912) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14429642899) (lf 15301640244) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 140752723230734) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369933) (lf 6789194534027151147028) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 125905692565667) (lf 17046683760) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 1022435873809694758) (lf 15369543875) (lf 15369543875)) (node (lf 1071984270166999238) (lf 7674728322658879438870) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3277113))) (node (node (node (lf 139271) (lf 3252619) (lf 139271) (lf 139271)) (node (lf 130304007577741) (lf 1135001672419770412) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 7674485122781442850828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 7010609521500759752752) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 125353386082368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 120960776290452) (lf 8560027918612425900046) (lf 120960776290452) (lf 120960776290452)) (node (lf 2072827) (lf 8117504245614475083838) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 14362001472) (lf 14564139161) (lf 14564139161)) (node (lf 68723839311925) (lf 1044959918052671508) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909938719) (lf 1153024868632461332) (lf 52232909938719) (lf 52232909938719)) (lf 3260687)) (node (node (lf 15503515811) (lf 1135002771930857502) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 140749300523056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 8191093043734633545754) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522881))) (node (node (node (lf 1253521) (lf 3359103) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 927853678659469364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 6789194529629104635916) (lf 131406606508239) (lf 131406606508239)) (node (lf 974965) (lf 7674737344151785357360) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 12482723870) (lf 14026940559) (lf 14026940559)) (node (lf 12013854871) (lf 1022398488668962828) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631447) (lf 8117414147233648443406) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606779068) (lf 1153049061244076102) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4228112411) (lf 139651667968076) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 1022418280818081818) (lf 69823350956063) (lf 69823350956063)) (node (lf 6376071249) (lf 7674539171474529533974) (lf 6376071249) (lf 6376071249)) (lf 3244315)) (node (node (lf 12416524455) (lf 117653516058654) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1022431477239513148) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 8560145018799807512602) (lf 909411) (lf 909411)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 138546787336222) (lf 11611234443) (lf 11611234443)) (node (lf 927853687049044106) (lf 1022431477910601798) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1663147) (lf 7674674287159932289060) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 13690830855) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9298185936127558189114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965263) (lf 1153043559793541132) (lf 7583965263) (lf 7583965263)) (node (lf 8389566517) (lf 8117423177522647384120) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 136350985551916) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 1022407284896333838) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189211) (lf 1153003977911222292) (lf 52233044189211) (lf 52233044189211)) (lf 141304359002361)) (node (node (lf 11208532131) (lf 17046683738) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1022435873675477028) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 8191183113528157863958) (lf 130307766132933) (lf 130307766132933)) (lf 3359023))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 94562295382060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1044959922616074328) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 1153022670817132582) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 17046683653) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 1117019159478976576) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728659) (lf 8559964868217642598414) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 7674701321951836094524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 204823) (lf 16912449588) (lf 204823) (lf 204823)) (node (lf 9224227824150620029082) (lf 1022407285298987028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 7674638249566820237332) (lf 6376087639) (lf 6376087639)) (lf 3260681)) (node (node (lf 1026913085091496068) (lf 837764092583575582) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 47834058006599) (lf 140752723427366) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7969930271034297679894) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 204817) (lf 3449251) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 95663551938606) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 6493920523659648335884) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 8191201142220318539824) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 139646432968711) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1035941171509903438) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 6789194530728616263694) (lf 52232775721031) (lf 52232775721031)) (node (lf 68727329366109) (lf 8560280146579838173246) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404224882845061103626) (lf 917568) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100906021037) (lf 1022418280549646358) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 8560226080294565445652) (lf 69825364418639) (lf 69825364418639)) (lf 3227925)) (node (node (lf 2751782949) (lf 6040223774) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022424879901212728) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 7010555466210603302938) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))) (node (node (node (lf 1646745) (lf 3473791) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 1144027563506122804) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813078204559) (lf 8117360102938608271372) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 8560226095687728234544) (lf 974947) (lf 974947))) (node (node (lf 936845489248256140) (lf 14362001438) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101167016493206) (lf 1022408384273760268) (lf 101167016493206) (lf 101167016493206)) (node (lf 999917878962176150) (lf 8191210130727875624974) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826975096895) (lf 8191345275000580702288) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375596055) (lf 126457662455886) (lf 6375596055) (lf 6375596055)) (node (lf 69823216607263) (lf 1022425977399590938) (lf 69823216607263) (lf 69823216607263)) (node (lf 761937) (lf 1153006177068728342) (lf 761937) (lf 761937)) (lf 3211553)) (node (node (lf 15637749925) (lf 136347495432222) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1044959920737026108) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 8191291202118238208026) (lf 811051) (lf 811051)) (lf 3211601))))) (node (node (node (node (node (lf 286727) (lf 3277145) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 112157702848542) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1022439173955239998) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 1153042461221421082) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 245767) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 1144039658134208564) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 8191183108030599725068) (lf 131406606491791) (lf 131406606491791)) (node (lf 679987) (lf 8191345257408394657840) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 16643981342) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023605) (lf 1022424876948422668) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 8191291195521168441358) (lf 8120901719) (lf 8120901719)) (node (lf 14093884496544365527102) (lf 1153049061915164752) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 52231030431771) (lf 125358687682646) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 1044959918455324698) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 6789149499130388987926) (lf 843875) (lf 843875)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 1117019159478976542) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 140752723689542) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 1153024869706203172) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 15301640199) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446959) (lf 113257214492736) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912791199944) (lf 1153002877996924942) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 8117504242315940200504) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 11677859886) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 1022424877082640398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1153006176934510612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1022413883576811558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 8191201127926667378710) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309873))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1144008871808335916) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 140754334482524) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 7010591507102250238000) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723245044590043142) (lf 1035923580867362862) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 1144052852273938496) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 7674539167076483022862) (lf 14564352149) (lf 14564352149)) (node (lf 140754200232120) (lf 8191291220809935880252) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 729113) (lf 126456320278586) (lf 729113) (lf 729113)) (node (lf 35738222026805) (lf 1022421578950361108) (lf 35738222026805) (lf 35738222026805)) (node (lf 8523604055) (lf 7674674278363839266836) (lf 8523604055) (lf 8523604055)) (lf 3244301)) (node (node (lf 88859811084653856798556166) (lf 837765192095219742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1022431476434206768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 8191345243114743496726) (lf 62129454243881) (lf 62129454243881)) (lf 3195197))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 7896134300734210031662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 6493929530858903093260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 8191210149419573297200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1117019159478976517) (lf 3288473613) (lf 3288473613)) (node (lf 12416606375) (lf 9371981942711529554020) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038939215151174) (lf 1153018271159943182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 1153030369411907652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403070090) (lf 117661435084876) (lf 10403070090) (lf 10403070090)) (node (lf 16912982188) (lf 1022435872735952918) (lf 16912982188) (lf 16912982188)) (node (lf 14967029966) (lf 1153043560330412052) (lf 14967029966) (lf 14967029966)) (lf 3211543)) (node (node (lf 3825541157) (lf 927843783054671902) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1022439173552586808) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 7674674281662374150170) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3440987) (lf 548875) (lf 548875)) (node (lf 3020251147) (lf 113257214492702) (lf 3020251147) (lf 3020251147)) (node (lf 6107521091) (lf 1022425980218163268) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 6789194542823244169252) (lf 2056431) (lf 2056431))) (node (node (lf 5033385995) (lf 1105972) (lf 5033385995) (lf 5033385995)) (node (lf 105015105872015) (lf 102262098100282) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 1153025967607234572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859763) (lf 1153049059767681072) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242289688) (lf 1022438071088152588) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14564384969) (lf 8560289127390813863950) (lf 14564384969) (lf 14564384969)) (node (lf 141304358756543) (lf 1153043565162250332) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 253977) (lf 138552827412566) (lf 253977) (lf 253977)) (node (lf 4362592313) (lf 1022413883442593828) (lf 4362592313) (lf 4362592313)) (node (lf 1859747) (lf 7010555464011580047382) (lf 1859747) (lf 1859747)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1144050653250650142) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1022439175163199568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 1153035864822644772) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743115) (lf 15436144742) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446929) (lf 1144031961552699456) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912656949392) (lf 6493929531958414721038) (lf 114912656949392) (lf 114912656949392)) (node (lf 66527500640313) (lf 8191327247407931654200) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10256777027746147745798) (lf 13825065012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559979) (lf 1022438071222370318) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869901) (lf 7674584206371291693076) (lf 6241869901) (lf 6241869901)) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 139653412798566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 1022424878693253158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 8560145016600784257046) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 9150620983040286703660) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 140753059471464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 8191183127821809025072) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198697611) (lf 126452897726516) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466531) (lf 8486529206778466173004) (lf 1466531) (lf 1466531)) (node (lf 14564237461) (lf 1153006176531857422) (lf 14564237461) (lf 14564237461)) (node (lf 1040507) (lf 8191345264005464424508) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 139650460008506) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 1022435872601735188) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523603999) (lf 7674692292762348781588) (lf 8523603999) (lf 8523603999)) (lf 3162383)) (node (node (lf 15503532199) (lf 963865983540641822) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 1044959919931719728) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 1153049058022850582) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 1026922976333217844) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 1153006176397639692) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 8117450194722365145136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 11543085086) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 9372063008604333998182) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881991) (lf 8560117990604973473806) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104127525053) (lf 1153049061109858372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102264984453258) (lf 13691125836) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823350956091) (lf 140752723296278) (lf 69823350956091) (lf 69823350956091)) (node (lf 6376104025) (lf 6936669408524805292054) (lf 6376104025) (lf 6376104025)) (lf 3326231)) (node (node (lf 7046897705) (lf 102262098051102) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1022421581634715708) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1153024869035114522) (lf 893027) (lf 893027)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1135024762163740702) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1022439174357893188) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 8560081973902582349860) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 1089600) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 918836586081779770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 1153035863212032012) (lf 5436465229) (lf 5436465229)) (node (lf 8121131109) (lf 1153024871048380472) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 125355869110316) (lf 12013756563) (lf 12013756563)) (node (lf 136351858360472) (lf 1022398488803180558) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711885001) (lf 6789077440436839301140) (lf 16711885001) (lf 16711885001)) (lf 1153061709118423230)) (node (node (lf 532497) (lf 917594) (lf 532497) (lf 532497)) (node (lf 4362543153) (lf 1022424878559035428) (lf 4362543153) (lf 4362543153)) (node (lf 107598678076773038304280644) (lf 1153018271696814102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (node (lf 59927477723149) (lf 9150368781461153497132) (lf 59927477723149) (lf 59927477723149)) (node (lf 112713566560397) (lf 140751448006736) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1153018272770555942) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 16912449541) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494649641645356941328) (lf 1035953265466703936) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6107586579) (lf 7674521152677973508110) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543862660726840) (lf 1153042463234687032) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 963853893275631750) (lf 15435874356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399583387) (lf 140754333843470) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 6936768486617095995412) (lf 16980353229) (lf 16980353229)) (lf 3178761)) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369609413) (lf 1022438072832983078) (lf 15369609413) (lf 15369609413)) (node (lf 1071984270166999206) (lf 1153029266813255702) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3309881))) (node (node (node (lf 204807) (lf 3375481) (lf 204807) (lf 204807)) (node (lf 103915460010125) (lf 837765192497971246) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1152999579327774732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 7674692308155511570480) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190414786694) (lf 7516717061) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 963883575995449422) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761350267028) (lf 1153011674090078222) (lf 118761350267028) (lf 118761350267028)) (node (lf 2089211) (lf 8191291221909447508030) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 737344) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 140752723279892) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451407) (lf 7674701299961603538964) (lf 69825364451407) (lf 69825364451407)) (lf 3326223)) (node (node (lf 15503581351) (lf 102258474123294) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 140754334122032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 1153011674895384602) (lf 136904835916005) (lf 136904835916005)) (lf 3547567))) (node (node (node (lf 1384593) (lf 3383707) (lf 1384593) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 112157702848564) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609573945487) (lf 7010555458514021908492) (lf 122609573945487) (lf 122609573945487)) (node (lf 958563) (lf 1153030368069730352) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 524318) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 1022399588180606988) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 8191201123528620867598) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 8117540284307098763344) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6375596059) (lf 117661569302606) (lf 6375596059) (lf 6375596059)) (node (lf 34638576082975) (lf 1022420479841370138) (lf 34638576082975) (lf 34638576082975)) (node (lf 778329) (lf 8117261029244364079126) (lf 778329) (lf 778329)) (lf 3277083)) (node (node (lf 15637749927) (lf 6040322078) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1022435875286089788) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1153025968546758682) (lf 909387) (lf 909387)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 139646433181726) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1022435875957178438) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 8560118002699601379364) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 737285) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 927853678659469376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 1153049057351761932) (lf 7583965261) (lf 7583965261)) (node (lf 7852564533) (lf 8560145035292481929272) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243006692703223812) (lf 138550008840236) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638576115739) (lf 1022408384407977998) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 6493947549655459119124) (lf 51133398278171) (lf 51133398278171)) (lf 141304291885304)) (node (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1022438072698765348) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 8560117995003019984918) (lf 128108474179749) (lf 128108474179749)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3375473) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 837764092986343468) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 140752723837016) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 8191291208715307974694) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 17046741118) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318457409704) (lf 1144040757645852736) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134467) (lf 1153003977508569102) (lf 14430134467) (lf 14430134467)) (node (lf 141303956054201) (lf 1153025970828460092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3825410071) (lf 17046683700) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 1022408384810631188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 8117360107336654782484) (lf 6376087631) (lf 6376087631)) (lf 3293449)) (node (node (lf 1026915284114751620) (lf 94562295316510) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 1022418282294476848) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 8117504223624242528278) (lf 62129454243941) (lf 62129454243941)) (lf 3440955))) (node (node (node (lf 335889) (lf 3473785) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 95665028333614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 7674512144379207122956) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 1153024870511509552) (lf 17114718415) (lf 17114718415))) (node (node (lf 139279) (lf 1035953267547095140) (lf 139279) (lf 139279)) (node (lf 93091568025198314593337380) (lf 9371981930616901648462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 6936768483318561112078) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347548) (lf 1153042463637340222) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10404368998033136959498) (lf 16643981376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685099180) (lf 1022421579084578838) (lf 12685099180) (lf 12685099180)) (node (lf 69825364418591) (lf 1153035863748902932) (lf 69825364418591) (lf 69825364418591)) (lf 3277077)) (node (node (lf 3288670247) (lf 125351036878878) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022425979412856888) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 8191147086930162090010) (lf 136904835899561) (lf 136904835899561)) (lf 3342661))) (node (node (node (lf 1646761) (lf 3506559) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 117655261069364) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 1153018271025725452) (lf 122609439694991) (lf 122609439694991)) (node (lf 974931) (lf 1153035865627951152) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 737310) (lf 1204243) (lf 1204243)) (node (lf 104465954029718) (lf 1022413881831981068) (lf 104465954029718) (lf 104465954029718)) (node (lf 972895731106496662) (lf 1153025967741452302) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826438225983) (lf 8560280156475442823248) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112399) (lf 13825343566) (lf 4228112399) (lf 4228112399)) (node (lf 11732417495893935505438) (lf 1022431474957811738) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 729169) (lf 6789140491931134230550) (lf 729169) (lf 729169)) (lf 3244321)) (node (node (lf 12416589993) (lf 138546787123230) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 140752723607612) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 8560226083593100328986) (lf 614443) (lf 614443)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p31592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ce119822f18e51c9e39380169583034404d8a6b813a187a530cd1302e6383252ace8f1d0a1abc7294a3994aa28e453082a5148928e615382a9147129565608a6b0546295282bc3d70b1a0e8c34944c18d26046c78c44bf897e13040174ecd9d9615fc7664f198c2e18540518fa49d2f3a5c1cb8e5e8b5f19342d747fb8d9e194c23387091e321fea82ac09d01a5414e025804f0531414631681ab0471413e2c78617037a098a826c409092e119a825c3971d75410e18a9042a093144436350478972135a822c413091d410e1898080804301b401081bca083007400f81669fc325840c9890890d33f8443447bb8d9a1eea81fc1431efd1ea62c288230f52166416f85bd06061b1281ec69b0c561b8636686e08f5b1eb43ccc8470f3135567138d5505b63a5a371c6cd0dc53ca61088f28a077090430f4f818966154c29347bb8dc23e043dd47f9908e1fe281cc5530e0140de4398733073140d616482de90530b7c41488470f591e5e413885d0f2d40ae151902aa0671e7c3e050318b26313a817c1dd1775406e80d8066a05b019c80d80ac8fa33cf43e8502b841209d2416c82d10ba1fda814c2cd05f1409e4238828a04b1b5c36c82850711408e32685ac8e77215439d8066a007019c80181aca0433ddc17e501f904e2174436501d850207623b2c8630ec92136435884d0d1128fe5368a3f069e28f2536c35106b229b23adc8650eb5406e8068738a03305147bf5017820204b256cc53d0a7e150456c4adb95c2151456d4ad78a8e152c56b47458a3202020b1c1630e8940561df8f7ea02701340278300a0231a7c427c85d109e1a22402c8551009403e3bd874f90c61d3a806c8650e89402e026804f05f940261ff86c294df0d541a58a6ea00f1d144328766a00b019c0d790038f0a1ce2800cf6d09ad1e1e42a87869fff03d40404f1d9e3a0e627fec155010105ae28884fc82d305ac01181688f8b0c9c3e2852a9ff70c0417c8111029a04da7fcc3a3073a134a7fbc63106ae1b9216ac2d505a63eba7dbc6d70cc23eda3e2c7c50fae20527fac6d70cb21c52401c85d10053fce41087fa9fe303ec0404fef8fae1f12417c847105d21d615182788f7721d43dd87038d9e1c0c34083229fdb107c20484a708ce05fc76a4feb9e7a219a7f4c66b05420a5a7f3c4b30a7a14927f2c6d302b2150c2944fe380fe0b127f0c86b10353f7e43387f390ee1fca7eec6a70c9a1c027edc0f301a53f661e185ac9faf07fc18b4fd587fa02023b8c8630ee13f4e3c0873d8e7a019a3d9c8550f653f460fe85e88f6f205c3db44e9896613a241dc6470e01180641d86008e5f1cbc4344fcf893219ba7e6cfaf0c3d3f2e1db844c9f9312e427e4fc78db20e14330871a901721dc40547078d9e1c1a7e2c3d11e2d3cee32987068fa721a443587d2903f3cec3f947318e62207a793c6d91e4d3df60338f7d06211e7625d84bd005d0b067c0879c857f0b0403b82be9f871b641c1871a9f8320fc3374fbf883610640174fbd8d9e1a9c32687029f77162c32d83d10b753ee62098f9a9f6f0e1438a4fb5870e1c527d9c1f703e2168a41bc58b0b1e076239ac735106e1802409c73110251f5631785330aae1b3c7d986df10ce1cd440588750fa93ece2ab840d0ca61b3c33a86790e0212ac2924fb190d620327d7c417082a00ba255c4ab10193eb60158166874b02841d28119005d3eae14082c29f5316fc2d74f8d9f1a21ea7d3c67f0e013e962c6858f005d3e8e354855d0e011fc642387f09f4319ac7cfc86910d621027cecf1b107d3e6e31f8f5e9f33191c7cbc6cf0e053e562c486350b453e4e110829a9f23162431c8f5e9f1f3e0443a4f8d90ba20b27c5c21104e920e641c86009f1303dc1614f878be617fc337826d08cd1c0636787009f0b055418b4f8390163e0643b88668f3f211c3cf4f7f861e019c7bec7b50e7b20f439e4f7b85a21a4c08a82fa9ef30e741ea4f77807a07c40ce81bc816b00e412880b49eeb1d6c0b1c8650ef905860b1800b02c13dce0728198821f043c08686929ee300ec16881269edf13ac3494f6d807605440404f6b8b1616cc30f4f69833a06e27b3c19d03753d962c4858d07713d8e0f981f104c13d8623d83a107a53d7e36c821b0c3d3d76209861e9eb7013c0fa80809eb3042c0a881269eaf0fcc23884ac9eab09441624f538232059a7a8c58b1e9f1b5c3494f4d8216049a7a5c4010d7a17a27a4c03901691e1643287848003003400081ad0c5a06c27a3c00f0006000403383c50e6e1f8643187e09e8b086c13382610682024c07b80b69e871b5431a86f29e83100404045ef8bde1b9c43387350f76212c19185fd0d1117be2f785f30d120c8c427885d0f7d3cfe33184929e7b21dc3dd4f359e6a160279dc877103112ae3978878894f129c03c84aa8b37161434f862d0b3516862c485a08fab1b3c329840d0e0219fc29247338e661f5279cc15906553cde16686929e6b3c6c40c4f338b120edc2d34f318d3a18c41ac86e09e5f1b64166833a9e5b1bb43904f2b90f21ef643587bc9e530b241914f27859a088419d459b8356166a792c3fd0bd120e643588389e47141c3528f218d320c1c35a4f1f8da205641934f1d8fa23c6e43b88749e331cc443f4f178b1619740eb85ba9e2b151420483c308c9178e03a807b058917862f0807f0bc5) (ReplayFast.packedGroup 6 0x8841a1511f8e7a201c286511d8c7a0d74379511b83ae0c0288cc111026d445e33f85f70a492a5e54c8497152d445632f911387061c52888c6130685443e1088f1ea21b18f43795105902a204c7f7887f2209442e32d83d10b69442620185eaa20f06ac34f8598a20b0dec38387050bf21a041955103869e2152880c6550e0d43fe2de859890b7198442d50fd859e076287dc3770422219287cc21704c943de10b829aa1eb085c30f50f382b20ca2878c4b90d2529de53b849714f111a6206865708d143be19a8692a1db064c4ae50eb88163f92874c413216b196c85a50e78bf61492872c6310dbd3e0632b8f80a1c71a7437150e1817e195c13c50df8e7e219a7e9cfd30331437639d8752a1b702fc32b904ca1b31a5483150d78c3a099286ac40d017e195c23350d38826159a868c5bd0b45433e03c83b8a19b12e427d50cb89721352864c3b309a5431e198816884b3096430f50c58eb61cda861c6390b4d4306331861ea17f086c19d50bd8c561a6c36f50bb8136036285cc225044e1e7285bc0951e9142d61e88488a167175c82f50b18cb21c4a857c63106ae1b82856c81b10321cbc78d86df0bda1c02855c5bd077616d2854cf8f0dc1429e32e85b4a14b06840dc50a381ea0a6a850c39d07a5407629a9063092e4074438509f82f2343284ec65907ea100c2da509b8cb216ec2da909983ee17aa84bc4b909a542560b88db08193088c064829aa1273ec4292509187561f3c033508f8c6a1bc2846c3f507ee1b0a845cac1091920063978800a11318d42d0508781320342842c5170d8d420e3978858a103080c2f2507f840617a283ec7390f2a071283dc151024d41e604c80d8a0ef043c09350758e721e9c15a50738fb20eaa394c7290ea141c6097906f8eca1cb27e5c6371f9541b631d86f0a0d702647ed50698132034a833c52f08162112832c6610e25404e2979012a0c714d4830c62f0dbd417e31b83b70b4141767c186e290c7125c431505b8c5e14cc80b90599f061b7a827c0f501ad40b631d85370de1408e277851aa03b1cc42c05017896614cc809c40b0a493fee0bd8cbe9fef08042f24fed881a149215bc7390f4e0ada7f3c21106553f6610085e89f6b197c38947f78fee200c2734f8781e6035a7c0c2090c01122e308848a9ed30e741eb4f5588b23fb23d4c69f0f513d16018902c8f8b1b4c3e24f398cae3e1a794c6d91e8917be36685ee9583012c5604f158b12413a536d0131ff521de01e8f6890d71aac7ec48658da63ce2431c64f1e2916be2c385ae90bb0d5c536485b8dae3ed242ac6d31e51214e022901690a3161c811484b809e4072423c6cf1f0121163688fe6907b1b347fb482b81263d4a412c0f71ea90c9e36983268b2f16142cb45ad8b0e16b20d7c035035d06c601a81b0835b00d40d643ad806e0eb21d5c03707550ebe01b83ae815700c405540a78062029a054c031015102b601880ac825f0114097412d808a04b2099c045026504c6022813082570114095412180660482060c0430181031602180c48187010c06140c78086031a0e3c047038d072602381c8838b011c0e24125806604921d8c0370761072e02381ca824700cc091411f8066047a1e3c049078d0f2602483c8878b01241e247058d9e1c123f7c86b0fdd208643588248e7f21dc39f47ff90ee20aa3f3c8770ffd005e41e80168f2720f43c94789907a1e223a4c83d0e911e9641e87a48eab20f43aa47e5907a1f9a395c8550e551f6e42a87da8f2321543c8476990aa1da23aec8550eb91f5e42a87e48f371f5c3cd477990421de2300c8470c0120d64238844904f217442d47ab90ba1eaa3efc85d104d1f3e3e787de90671f3c41a48098f9e20223f5c7cf0fd5205e40b88328f9b205c3e647cb902e1f2a3d3c8170f4d1e5640b87948f17205c3c5472990ca1ca23ecc8650fb11f1e43287c68ee721943b9472790c61c9a3c6c8630f191a2642986888e832144344473f90961a22033c74100cd1ce639f80668e6f1ce4033472d8e6e019a00bc72d002d1cae39580168e531ca400b4fa98c8a161c7d4480d8ab60dec0ac83250d0e1b3c19385ff0d0217e4384887910d620342954f3b8d9e3cea191c6d306450cae369832a864b1b4c19243298da60ca236fc6cd0dbd1b9e36686e68dcb1b3437247098d9e1c22294c6d10a5114ae368852a8a4b1b4429245278da2149a2ccc5850b31415602590549fb7012c7ed40b581ee02d27d9c5891f653de60288f789f47194c7d14f6180a23d827b3c1f11ecd3d6601d8f589e9b00ec7a64f4b84063d2a0ecc04f03b10f5e02883d687ab01441ea43d380a20f4a1ecc05107b11c5e36b87168e2b1b5c38a47198dae1c62389c6d70e251c6e36b871a837700f40dd43438db20d0a37ac6d50de902e601c80b8816f00e405b41a58b1e06921d3c58d074d049e01d812681ab012c06a40d9809603622ddc58b0b7504de026813681af012c06b40d180960342069c04b01a502ee01c80ba8b4716242d145a58b1216922dcc58b0b7116de2c585b68b6b162c2da41b9807a06e20e0c03d038106f601e81bc837f00f40df43b9807e0ee219dc6d906750cf636c833c867f1b6419f43418db20d02798c6cd1e61169e2c485a68df31b5437c46f78daa1bda379c6d50de51bc636a86f0804300f40104837809e20da7b2c03f1ec9)) (q (ReplayFast.packedGroup 6 0x475e7ce8700a3ab162434951d3876e13628e8cf9d0cd1473e25384af01ea124a8e6c0df072605cc0cc51cb8d820bbc2db51c9822a044c34951c7812203c47a480b722ce03448e2c4130cc646a23abc7eb0ead470e32e8296a383053c2798136a36f180c308845088af16ec2f2444f88ae182422751b3889610e430f51af824246b618591a78f6e1d823b1c3dd0736047c3b183aa838f16ac0e351a18c72168a8cec0e500620504092875f0e921cf400180a89e171e340e2826b01a13aee0728031008a0404721c7370eb6047a61bc60b0c3a114a3b7c401095d12463f5876e8917122c2484a678cb21c6a055c7390f4e0aca044c089032602ac5338e8c8e9b15fc78540ab815601fc03c871990b60b0a055c089015642c43a68c371e0a15fc78585c70a363c4c8d3807b00ea055474682c3058a3aec33081ef0e320a047214c378112468474680fb2359299e153885b11e11d360448193015642c47da906507b23bcc3a6919b1d1a0a9c478474d832e3c1424f857f094215f47858f0f14ce3a3415f8229099646dc7768c9d073602b41d587cf0e99299e8d386c12095171e2f481a980f6146a044c0ab01120a9c42d8fb514ce15345338545139d0226044849d0352216c8e041a98112116405590b107b206a425680fb01ea39dc2318ce68353022424e8459015639fc77881970aee15cc2318d0901e646cc06a82c3057e46bc04181db040207e40f98229192e029c7838e2f1c821e1c3a34089815642c48ce841f093e189c42d91c1238639fc6198c37032a065c2bb8573057e3bec8d78f010452325c01884cd09963ed46af8ee90e260f6421086431de219bc024839b07ba210c42087df1072022405387470fae1d743ed873b078e04941d785c70d3e06a42cc51c39f6a129a8e0c07900fe0b0c73f857707fe3a128dfc0fb095d46ee03a851aa33b02ac8ce85790aee15cc42d91afa35e46ec03c807f07fe0b0c73f51bba37601ec03a82c31d1639fc8dec443095d46be7428efb187e46ba8ddc51b1f6a46dc73f91b981f212b28dbc0f7058608040ff86c4a35f03dc36b82bf0586466c121807f0cbe10d621a84aea33b065c8ce91aea24701ec89151b5825600440e251b190b60afa8ced19d032615e42bb91b522e634248d88d0aa36b325c64c91b181f60ffc8d6519d8dae03cc8d982bf058607fc8d88c89162a0e4c2bc8c8d192e094c120919b08de197c30f47878f0e1e440cd919ca36303cc8d982c303fe080403f80ab216206542bc85771f6a1b148d851b38cc20a1438c51b19fb212b41ec8efb1e0e3bc428d804907c605542f18ead045207bc7a251af98fe064c2bc85771cfe3a141ff917319ce03d48d6cfb50959299e533854913991b2e16181ff04021b2a822c65f208946ae301861108a546a631f90f48ec71f3c3b151a79e0a46963338f12a00b00d42e285bf2009468e03f8077095902ae05591a183260a9c83288f0a33f16fc1d640aba0ca3ed426d80ab094e466c20f8e8d0aee3a141ff84ad01b603d407c8ce718fe064c0ca808501521d1c3a187690e9e030c2318e7709e604c46cb40aba0ca3ed485880aaa33b06bc2df81c89f4318947d040ab81563a34765c5791cfd02ae0cb819503260afc11480ab058601fc0ed81ff040207e40f98e430af23ab47838e2f1c820e4c01a80471d9609448ce8c9701aa009c04183d5014e3bc43a38ed187c61cea721c229032e06547828ebb1c86127c2508393008e3d147688251193902ae07b80f3233a3c1464e8d11093a127c04280ab0185467626d85790ae615dc64b8d091e023bec04280a70e8e1d0c3b4874f0186118c77884f31b8a214c2668d5ea33703ec256807f05854666312869d06aa1b828cbc65d03ae16da8cac6090c3a09828c9c63d0df110d621a84450c3d46460f38035008a04fc39e518f8406100c36085eaa31b1314349518b88e603528c4c11701260cd40b65187822e1a4a8c2c101023d460e0d081bc8f17167c2f5406580c6018403281ad0f161d843a59181824245fe00580a6a2f7018c030800d002245ea174c2e90d2545f617a8692a2f7029c894811ea2f3040c08f40aba2e202aa8bbc47109f20f4a8bac093016d45ce04280c3015245c68068750a2df048489c812ca2db0b44017516ba01a02a2062c085018945a6082815f025a1da43ba41cb8f2a072a8b3c09101e2034a8b2c68f05f91c0e36991630c021f0443e8702a2c719f434291619f2e457e7958322a2bb07e40de4fa19f421b7a89bcfbf226d456e0fd81baa2b305e409e914f020a1d4c3b4812c9fab00fc7ea44e78d4a141c29e84e6a2af407c2cb51558d020c8a8a9c105025545460a88316a29f022c061514d806600dc01a8d2ca297077c0e54f8d87d630c240bc0f3050a409456045d58e72205c2ea48518d4e3ef47c68850a293084413c4f6987e23da28a3c82710f545160cd81aca28709340dd4a3f96aa0b745d14a3b94760d1c1a689109477243c1a9894090bb28fc42e834b06aa28ea8a0c357125544fe1aa89109e6f1b6479b513d84360cfa890c2cd224144ee32d81d50b7544e63ad8766a26f196c30f51358126059a899c09902cd44c616682faa25f07a439e512d8d2a1b8a888c2cd07064444889512b859a0e0c19e51298e921d7a893c2c9068e0c92892c34512920c941648938a24701d416151218702) (ReplayFast.packedGroup 6 0x185c2c4858b0bca3fdc8de925783fa098a800c68d0d82400400f806b024e135a800c2030d821a34800508d88ee459a469d24b100a1bb400a85890d8a234c03f81fb0f9e40165d28c1b189e164c4ac48d58a7a12cc29348d3a49600541d688050dda16242c781bd0d86145c36285890f9e2e9460d8c4f0b2623544699042875b201437680790f9e0eb460d47cfa05a3d921d6c8050dda16242c78077037a18f445f8ba5002a492c92784cd16ae24ac4ac82db0b262fac3608c4e80e71624495895905b6164c5f086c11861005692588050dda16242c7863d045201cc03c807701b622440de86c3099a22fc265914d032a2e946278c1b0b12162c1f4859303d226844cf88a700ce40143e78c35002a0eb245fc07100ee03e407d8f1480e718f41ae88050dda492c039889111573404201924e912316242c590811fee2392039c5890b1e1b0c2668197032a01cc03f83db211a34041fd81bd229a16246278c27183630d45d28049073607a42c9873713421f641d6c49f075901ce0c981970d86162c2c68073184e0f5492a8459189615e461a84af237a11cc20f8b1522e62cd2039c6c50d8605542c580731156183462785ab177a0bac7ad8715181622441b788be80e7185c2c5806d00e607d40ff9085237a313c5de8c3517a616ac33389a8a4ab162c2c684ef07ad494e13880aaa4a3403405348ab915622bc040524b900a1bb4925524f987e15fc61a524d88760fe41dc524b8b12162c2f09243189d402e347900a906700ec4194805900a4742924cba316aa0b6c5f451d1a3a2257a921c5890b16268c4d885bf135547460c989069f3b0ffc8dd84ac900b18f4378871d23a23e740ca81970326162c2c68229100a1afc35d85170a2214649198be518860f5c128824b03de49146108b0f173e0b6c02483e300622d4439e81270ed603fc084812b16d120160ca81970d1a162c2c684d309aa30e42bf8c2d07f248fc7b28b0f083e02b43a388052486310c36483ef20f6143408484db16d20f5c2708c20a48716242c586bd1fee48ca7cec63d0de21c748e88f9d248544960e682048763019c3e783b09f3b1b3c31e86f106ba160c2c4858b032615ec2b9857d1f3a26a44a4893913421a9c7ee836f05921a7c43d8879109e1ef4892851f132d3e7692492470c8e30f435f8be9071e0e5c3838f9d0ce1492634685890b161af435d8be309a60e5c1fe8ff71791491e2c4858b120616fc48052458b12162c49c89370b7e24d2921c5890b1626bc49f89a7136a191434f85bf0c461854346857d0cd2210c3ef85970752134c35f86bb0a2e48ec618825108aa46fa91fc3f901f210fc25751d192c616242c5895b12ba25642df862323a2310c35d923ea3a319342b9857d23a1490643c87bd064948fe3238c390aee15fc8e8d1d11fb948f62c4858b00de01b42f2523b97d20e5c5e752399722164c5ee523397ca0e5c5e551cb81f246f2842c155010240260ff81fb04c5342e07c84a89a0310048044cdb83f606f266bc14103c63aea653c69f0b260b7a59bc5890b164202472cbeb072e2f4a468c5890b161792466cc23187613845b548c983ee1792419c10b01263e923dcc5890b1616ce03e807b0bc916a640a8fef0649164607d84ac89ef191c3508f9680b7011402d8cbe839f180c305829a80b701240238d0319b613dc2d885b300b61b0c8e586c480b72cd459b804719b6012468184f70b62233402d8d0b05ea073c8c685a10b4a18e443b405b919a16440238cdb05de33c40248d0309ee16c468985a900ae016c02c86af0ba620cc3dc82f7061e33fc7fa88c8919b011c66d82ef19e22cd459b80491a0613dc8e485b11a263ddc66b88cd1a161abc468923305b6049c65348cd808e336c7bb8cd7166a2cdc0248d0309ee16c468982f50d2646342638d01119a329a27bc04719b60124681804d166e2cd417a82ef09ee01246818f6919e2011c66d8b3720ae01fc1fa83f7210a342c47292379eee21dc91ac6390b4123966898d0119ae169447248ed8212049a472c6af0b262392466c2db0b262332464c04719b6012468185b103ae344c35788ed06e6232227bc4f70d2548ce0a5814d194e0b6c678523181ee3d222dcc1f3040216e2273c4b309cd48be0de8f7703fa16da19dc2d3044a0cea916c5a703fa1682532c49f093a2992915c63f04cd48a60a98f4ca3bf1a5c8ef522781ee03ec22852258a221b0a911c7550eed42a6854870090d7161c4354f838dbe3e0c7f65221a15e3e7c8ff521f8d4a14c428390838dbe420c358521d87060d0a90dc5ad0d620eec28184faa433197c38d521790de20d433450398d5240e290ac40908c9484e2e486b0a42318ec907c5370df1483625c8f36a41721ec41386b0a41316fc32291fe8f431d1c05342b383da039c05387a10565481e07382b1014e1e8680687a0a3bb477435852059f2e17e419152038d6648064138842a06b0c1c81a51ff8c520aa433551fd8c021d028fdd07b0d8d47e61fe83b8a3ef175c36451f587863e8c2ae887d0ff211928f9c5311fda47c640988710dc947be491819311e11f463e88398a3db0aa41cc51eb8c8e189c24f8668a3d3083419151e78b7a0a8433551e58b7a417a8edd1db10f920864108840a3c717242cc91dd0d65478625c851aa3bf17242cb51dd904221628edc8350cd5476634e834f0dc1))) (q (q (ReplayFast.packedGroup 6 0x15fc5bf43138c2e4aca057c63d002a1bcc1ad871d0c2e4b1c189826504c24a0c7d28091015e49bc92c863d0c2e005413292830de60d6c37c871d258e183430a868f0b16163411486db0d92145c2888519099a020425783d703b63d8c24682fd2516159493d92c30e8a2b74922474597fa30c493a87ca86271d1403d8313040207e40938b4524e749149398be88e8b185c96392c9250603dc96585170e894b2e34684d720f61b243dc8126a593185c9578266a58b0a1414182f8a557012c034829f05852d165a28b9117b20b745a14adda5560b6456e8bf4a5872f842bc8be6a573037c59552b587b6472c81752b384ce4abc13252a58d1a0ea426b52a1884a03a4056529f85b2050c090529b827648e6080812aa39b170c55b4ad58b7e2b52817d2a118320f946185009a54a40bc5d147c985ba45123e3c14702822d3a202c5891eed0d6e00a82290db610143e7929b257240249598145256a0e4c94f8bcf170e07ac075923916da49d41ad87c90f8e1e943be82b1239a09ac59992c181e24afe04880d0a4eb0b644768b54a4730514082817121db49d40cc50098d1e005420292b9049a185c94d83410b1a162431e86f925864ab43e790ed20122ff45d18393257d43b62c48bd917d248e4876929f068e251295cc7cf080a18f400a861704ce09940fc92c0a537005430b863d25724a6c13381f904c94a6e31e8015257201dc94d86f8a573162431e80150c2e163c95c92c901ee4b12964c63d002a1be494d863d002a162430b858f25894b1e01e803904cd4b160de8266a573185c95c52c380fe1f3c20292c1a58240045f452c1802a1f3c80085890b1e2ff41c981bd17464afe16b892aa57b039495dc087014d4ae62c4858f256f06f413052b597fa2f041cb929ea5672f645df8be9072a4a7a958cbe30afe2f82957c5890b1e4572907c63d002a483a956c53707712d169568b4505ae2cf2956c2d905b62e4a955cbab05b22cfa202c5890b16178420252a997ea15fc5fb52a7888602da876c5890b1643b449d52a583d2078c5c652a3806e00d45cb52a187da0fa460850038336400a94fc5890b164a764af89590b82256a94dc53722e9498e9318736a53303940768b0aa52f1cec39b874723031d6c8c052638eb604924b6c96d0b8225aa202c63d002a1be429b863d002a1be430b926f04ce498c13081ff0de64a5c26880f7058618349419175016e3db404884cd0e4610141c384a7053e11641779001184a2db45c38b3301be45642708c3ca52f16242c69279062e0554947844707714a5691f91cb07fe135a949c0df0e761d4c061817302f205fc6b8528d806600dc5a447cb828200cc0768c25251a0f7c3e5873895bb162c5fe8bc117f62fcc3338adca507007403480b6a4f7183430a848925062d4a931c63d002a1be4931927aa52330c42bf8c3ca4c7014430b858b0b1a0fcc1eb91cb04ce099401e81fb01f642149318080a51f1a3426b528b808e010c58f527ba51649ec2bc92552002312293dd28b0afe49ea929c66724a52e9e5d38bcf03be2eea5d3c1ed03c62e9a946cbcf17fa0e541ad525587ea4952945d00118614a269448c290aee30ba944c57f0af230ea943cb4f0afe2d32942c76b02594a0e2c58b55169a2d0459f866716962b7622e85ab15b94a0630087c1065149fe8008c4ea4fb01dc03a8316a4f7400461e527980fa01fc18b5243985a199c5e550018b12162c80051bd827a05045b388ed169d2af62df8abca003490c80091bca4ef3d340358832a013402492148ed829623b293ac77b0eca04aa939c5890b1624ac49c8937126a24fc1cb838f0c8a3ef431191daa4df16242c78cdaa4db1ab43e7526997c22f742128b00a4971a342694f65889a008c05b4b7596ea2dc416d8b3a802b005435685890b1617847b2519d88e60f52876c9370b8224d2804c58b237a49142e1830712b53d96925900907fe005435685890b16163c2c6926f1eca133c20f843f24d2146c1eb926d00f605540de90ed16aa2e8c9248b13184a2fa40f3919d077e24da936c6ad0b12162c28d8931130e25544c48155060e17045f45269a01249a492583ff0c7a1bc445f926d002949c67bb9164a4df18f493486f1249640241ff88bf002a1ab434684d902a6146c936c6ad21da12b43918c430ac649ae2b98c48a4d3492c80483ff0c7a22fc92f42b781d60ada930c049008a2d8a804d24b002a402403f840107f249aa804c63d249622fc00a86ad0d1a1f3c93492610d5e49b480484d324bf14dc25750098c2e18f47b28537087e402492f526da4c21abc356868d24d63d9429b84d522a2497a935c6ad0d1a134c26b86ed22a2496a934c0150d5a1f3c8768c3ca4cf02dc932c023024d498693086ed189d498e0a6925ca4c315ec621525f8af62f9292ec68d0b16163427f84fd08e20f5292dcc4f187e1abc5f5524b802a492c356858b0b1217848768c4ea497005435686ed0f9e30e4876d0ed237b16242c589a90b822682876c5890b1640062e185c9133d30e662188d38afa30c2455d0ed12092016347858b0b1e07641c382fa8f9f16242c585e0875b1c3c391407380e615fc2be8c3880e730b42bd8c28802b2014376924b11a622ac40286ed0f9e234c92c863d24960eb400a90010d8e13348de895d18362e948168951093e01cc5a652598b12163c0fe81bca37b) (ReplayFast.packedGroup 6 0x4f2610082c49c970e3c7254ae78b862b9a9e3c0a10126114a9e2c11902cd392e1c88e4aa78703ec16253c1852e3f6c14f42d385a600a41a153bfa45a17a42d041b9a76a01fc1fe81b90b454ef679786130e354eee314823aa773113c229803f1f5d3ece7d98f258b463c942d353b781e60b129dac5a7245a06e29d9c3750ab61c1a849d0390966154c8498878a763024c05c53af829a04da8f3c65d052e479c2db53ad843e07440d253ab8c561a6c2cc533f8c964cfa9d4c1d503494e9e31f8454a5031b4c94051db8c8e188c27b85c923b54e961a982a3274708248284fe98cba465c0eb85bd1fd14e8610d8f2ea73f156c0ac87070e0a17e42fb867f0f894db61fb83d28ca319442df933ea4070b341a0515d8c7e48ac8ae8264805300940148166a3b3480c335479b86b208241528f3120a21e6c4395103a3b23fac88151e985920d348f45315827a4c5221ac0f9086944de2c59136a61f0f74987473983c61ce2955c06d25551e1e0f78786a3e714fc8f951af828646ba82bc05120ad4da6312936ca67f18949b45319906e4cfa854c6a121514ade0729318a2b318fc8ac51f58c0a4ada75dc13d1d75458e32991f48b8f100c2e345f58bea458a78ac6051e294e0e0a19382a5c3050c97052a781c64a9a1e3c3e9078d1f260ee87c8a37b051c8de52478606491a9cec141023d45ce06e9172838f078c0e3513f86b244fa86dc54d21b5093607b824ca09f11dc82745b187ee16c22cfc1fd0b3d4d6620b9358a647052c991478b83fa1e2a981c3fd260545160ee9144917f181445f51df8c46477a189c605062521ae327886aa2ef0fcc8bb40c581ba03128a1c1f9228516be35385ae90a704ec429484b83e6212a412c1ff10494bbe04892eea59b03cc966405b8086016a850c3f121413de61f88f789ecf00f47b35399868e0a9c9cc4ced82f205f4676503786aa0a9c81b9198a7370e0c79750358d3240d29ccc36b0fa24b9a86ac55921a94e5e7f788730dc545862f685f322c13ff60ff8ffc849b07e412682c4a72b08042f5539381f202ea9c8c3f308e20f629c7c07f00f20b0a9c6c5a1037506be0f18593033606ba9c5c0f301aa4b34535429184460a4453545b18b620f52834c0f508ee41a23edc6630919167e2cf81bc875700dc3ed873b00120eaa9c4c0f726b94e1e0799086a2ff047c114917ea70b11c42b3517ba2f601929c1c2db02494e0607c844322e94dfe84d85e0a6fb05cc965537b8c06184c13053798f4a1e027a0c2011e81027e050809f0c3d4dde2778566a6eb11dc07a84a8a6e70a249b8c0f315814dbe204842aa6db0aa4857936b9f3e19ba9b4c2a70cd546ee1f983d4853b01e48dd4295853a184c14a53678c9609e29b2c5d7232d4d8e31a86f8a6c3182c37c535f91021c1a9abd35708994d760498f48a6b718948ec50a98d2a42a29acc0b1043a028a9abc63f1e92113a9aac1ab1c2148e60809238a30b04ec8c241cb83961fa29a9c229037d4d46168811aa69f0f4c98483d6a69702149a5534d8bc23cce31b8f32a69703740545349833607129a3c03707ca1cf297fc3f501014a9e04592fea30f0fcc23983d284d303e495341198232461a12fc25f0c1609a29a2c0491c854d0e26d812ea68312441e4533f85a21a4a99ec15526394cee201851aa67306e491a81bca66f111c05b533582423dd40cc5333810e02a2998c56324314cbe1ef83c4a59f080c040523982764b3c91c532d8c12124a3b1c4250ec54cae04280dd01854ca60aa8f5a85e70bcc349532787ea0f4a992c09101e202da991c109026d4c861728692a63340343ec9318a63f131c174531d84060c5a98dc3ff0a354c6621483ab001e02a2768c0491da1006e00d801f0101006600c801d010146068069180a34f469c0925317885202a28f0c07500f2478298ac04502e23f4a989d1c925b90e7e1cf83b8a623002c054530f80920e6c848530d8bc6085c891530b8406179a984c65b0b6d45e60a09178a60f025404b861ea60b13c497953038b3e0ee243bc1f110ed4c063bf8198a5ff117c06152fd830a453a97dc07b25f3472409b4e438066390a97bc945126a0d3c4d243c7873616ac1e352f584a60afa979c14f22314bc647d88ff0aae242a977c0f11e914bb625c850088df11bc23c861ea5d70ffc25752e987ba0e6c1e283ab0fc71f643f152bf8916104c24491ab0cc64afa973c34706d62152972c5631f694b8e23e84850c3d0a2613f82890c3d4b8608182db02414b7e0f0830a8f170ff43c552dd829e13c409b4739808e0f8c2d5873903931e540e452db89ea045409b52d988fe415296bc1dd033606c296ac20303f6168a969c48320d14b4625c851109ad4b3e89c811ea59b026c13f80d49e8303ec7a052cb81160302923d275071e2fba907c8ab0326491a057c26104ce03dc05b40158c7a00540578023241e4ade30b85890b1e0c4c05b807701ee4ada964c39107162f02959d2b317820e5c5ec52c781ca02b2961cb0b0afe2c32959c393072a2efa93ac39307162f6a057c63d002a1be429b80aea2b3185c9638589062600840588fa486b730f42bb8c48815f18f400a86f306b61c7430b92c70df2183430a85890b1a02bc95683fb07fa0fe41f8806f1f4a45641338091091a15ac9445159a4de1b227b1c0991f492b762df895a8f97037c8ac47459702)) (q (ReplayFast.packedGroup 6 0x3966049802e95b72b6456d472b9cb21bb474040578eba1cac02b8120a98f1c9485854c599e205e46d05003808e400aa61c19312ad43ce0ac90f30d0e149aa60c4b302b214aa90dc3f707a93e2e351921a8583192c7c58043058108f611e80e7047152fe07580e50475451e1e58488a2771a844239147242544061b99100a16b0f44a2a90b5227604d47df51558e0e1c142fc9154a97b0844a044a278b7e289aa5dc6470e0d0b06108834b054e40f41608278a40f173490351498b7e51c27c5c2a70c961b34311858506960dac108903d10de219c439879f106a180479e87331f164524a0d942327fa0e640f180e308b6172c8a7814521b94cd60a09334a1071a8c31285c3210552e639e87b5061552de32985570e0152d64378835267d52ce7cf903c95d3170c2df8ae8a963197c24454af87ea0f5aa56c2a71f9d52ae1d484d2a0b318bc297867f0cea416480954a9a25246122b0c3750ac23cea967c401259d529e68881791b99529618386990d65528e354883a8dbf1274312858110d21b7aa50c55120b5527e29890bca93b46ac26591b6a9370d14908416b897205aaa4cc5690911525e1ba894ea007077480151b58ed21e448da5495810a0302a49c2512711524607982c2a91f0fec01f804b01e63ff2a46c35d23253a861c88ea0a91703dc162548983e60a7a3bbc02300ea049a00bc0170eee0572860c2212181521e25985511fd9521640e8580a907406c95e54818202390aa3fcf9510ee16da406c37b101951062c49440a8571b44a1542d3844a0b4a9f2c34b27c943d636a90f4a7530b3c9d451078c5a441a66dc1a119b54a4e0219292a8fb102c297842e905318b488381ab105151ee0a08e42a8f3180c389547789423f4a900c5c924264804a39547590361602a39c649093a19a2a38c6450cd151be1d485bd21112b0e55d85c9158545be080916ea8db08441914fcf8c4e3f3a9fbc649093a4fda80fd01f0dbd51ae1a3893ca8d30e741dc54678d06404aa32c49d0cdd518e24f86270cdd518632386689b4f194c6d35215892e48529bcd3790331517e369865504221802909c6972425514641385fc9593127424f8ac894eb127c53a544b8daa512a344d4510aae1a22a2ec66321ed4e7e2838580901b2034795939ea8b717dc29554599ef2135aa2bc541202551561e88500a8a7152c24e8580a8a3194c2ab8708a89f085c14c544d8cba16da127c23f049e187a234c0bf08d1512e33190f4a8933cf442a4feb86463fac37348218b922082a23c2190b3d4f469e885baa1cf180c87351df8c4a1b7a873d1ab08aa0fe425650df8b0a437c85e50ab881219a48558464909f21b4433884f1016439a0e9c21f03a512a620084a8a3bb17248ee91de9b4f10246d345ad8b8616b2423c6a1107512ae42384ab2071511604f816ca8873ddc17f54418b161784627543f8c460a9488387978f2e41429f9cf3d10450cae0ac86d321f60cac3df93f30a5550262069408a87b1c5438b865f0acd50ee3098264a06b161c81a5397869e4e5aa1cc6230c0150de1bb9102a21f0ddc887543583421a4a8b6c2cf22d950ce7258e9aa8630dcc9024ce19b1e05e4670542f8e461bd22fac6cf0be9481632a8f968d1312ac7f645fd8f7e17f22fac5f50d12213c7f785fd90f648122fac5fd0be950b632390a8a72f4e5c42a542b8b0e103481a5417a82e0d0a19bc3370c3d4f5624e864927a950a62098ac1092505be04f816ea84f0b341c1835d217d16661838598a84b19642da50f58c7a005487a5423854e3692762cec50dda3bdaa10c8351039507e31a85a6a8370a9ca0d541d860e4e62a0dc64b0cdd16661a98598a8331fc4215541784360d9aa0ac5fd0d0a0c8aa09c1591339479e3338ee083a7074c8f3541186ce0cfaa07ce651c99503631b845094a7406c9a54a4b949616fc529540b8c6e168aa04c6570c0150068a781452801501e330871aa80b013c02885baa3db18741314793838a1e4c3b550af854e192c9fe8173229139961c78e648fa742bc3e991eca80718dc2d0521d84360b3490e53d7859a4f5a8f6c35723d94ef61c193bca737086c9cd540187da43729f8c58727e14eb616793aca7ff12649b753fd86d6084419353fb8b0e193c30050358c9e1cd23d6c20d068e08e43d69034a7eb19249fa53f9868e40d28f1c2eb0535166631481ab0b92478c2cc868110514fde31185c90cd14fd624c86689043477c41086688fa30d243e891e8a7e717ec4274e5586d639529f8c6ab109d4fbe10882a70fa20c8a407c6590b6d0cae369880f102a213c7f785fd06554fb624793eb8c12187413353e994ce17829f3c661070e1c6a9f2c349123d4f8e0c08ce0a7c3104c229516ba2d61cda0b7c11902dd270e4f883491385369e31986009b3b28ac15389d499670e4c67b8da7030232ca67bc17d02f233da676cced1b3a06046584fcf8c923f3a9efc181195d4f761c293db84420cfa9ecc65f1f852bb62e48aeca7af0e0c1a186131f85112621b84490c3d4f5641a866ea3c7188c8f153d381ee02ea9b0d36106813696325866a99eb33d40bc8da49e4f0e047934fad804e3eb29e8c051079e00ba9aac35326a94f3e0fa81d8a6bb03e49ae53cd9ece0a5c14f81f9276d482631185bf2412208488347ff8ffe20fa845c6130c2e187484553cb829e04da8e1c1d72385) (q (ReplayFast.packedGroup 6 0x94415f5511812248c2a87c39301be03945f88b272a162c1aa86c303038604a48b2550b812202d29bcc1bb0452029a93ac14501d64de4158524797d22e8c16b8bfc9643037c0758b2097b349d49238bd8aa1317042df89b0aa0f05c40b98b18a9fb16242c594fd0d89541601d858f0b1a0264085802ea827504c48553c995ce4f22a7ccb5b16da16ac5b154a18d365282a1fcb5316223aec5b5521ba43630729f9c4591ef13e367c683ef07da30a27c6cf8d18794f0e1f183e1187949362c4858d2499486e61885ab17652ef65de8c4ea0670fa41f78c12a03f2e5c96b8bae9733303c2c98b98977b2ef42d58c26a02b20cc1a04fa183fe4f0a605c59317392f6e6278c1b0b262e925c6c5890b1610048404b59a20e4fcc8f4401981ee00647a44b4788062bbe10087ba837716242c781ba95d72e6c57d8425172d2b1e80692c6957f1afc26945e78b12162c10185e695772c0c5f8842517e9179e1fe85e6956b2d640bc8b1a940350fc5004aaf97962e7c1188b0e9553079c0f58b8e95172e545ed82db168d29ce2069032949710fc1dc4a498d1a1362523cc210afa3072516c58b0b1a13cc1eb48eb971a164c5d748e9a87e258a46ec68f0b16163c17d884b22c9224680f85968fbf23b427e478781e2020216fc2c9069e0b7a0e6c1cd136a16243c387210e46005493786bd287e2aec5248a470fbe29ca3c3c1cd0b12162c3c385e121021b04200924e8fbf06ac5d14787839a26d46278a2d0d8626d45758a2d24de2e9430a85890c0a162c2c685bf0b2623ac4748a8b183606ac1fd84cb0772292c82188bf0166114a0e6c6170b1218142c587870bc22abc0e686c7080617940fe88910fbe23748e58263148e27165d28bd304622c5246ec6050de22b1c622853115691f7e3ef88d9986a15f462247df899a29cc155cba517d60b6c5ab41cd8b1616243c385e10d762abc35685bd136a163c3908015299e073455d8abf11ba23645238a730c4619140d5910717222e3c5ce87df02920aac0f588431efe0fac33441cd8e4207343768aaf256507363c38aaf0b1616242f08721002a073435d89b515520aa44e24ae78b12162c56fc07929f127160c989c495532f2446dc57b179507363c385890b16178435d868d09a626d42c48abb0b161e1c2f08721002a291c46d86bb155e16f4805868d0d1e0ff426a85e503ee0bf40848fa5039a210c3ef910714e507362c58abf0c8a162455d86230cd651cc1528aa914c6033c0e64ac38b16163490d4aaf8b1616243c385e104023fdc03c8403058a1b1c00a872094fb191434d8fa08f0f26d43c38ac2945b162c51647878f0e1c8a525c5890b16292a524c5890b162aec2df8abe8f0f54243c386c90d5a1a3c345858b0a2e144482b8aeb15ce2fa45d18c25006a079c5248aef179e01245f4858b247605140758abf202a2aba524c963136a1e1c364868f0a221a2c2c5851720ae2bac5738a490c1a185453e84ad0ad2124a53ec0fb247529265998c250c1a18542c5848d1862117c56f8aa91492482453e4aefa58a0afa575c589134d2b9e4da85bf0b1626ba561c58b0d8a313c516ca2d0b9216fc5774a2d8b12162c5738aea9453199c5e94787802a541400a89b50e3e541c472858b002a1c7c4da8c4f2a12541c516950b201628a401d81091f4a020c5f58ba504522b0c1288191071e2c5460580a705ee1d1c3c38bbcaa171a3c2c5858f05f6459442588e4945b16242c58c4f174a2fac5ab82db145954264da85890b1e4abc0df80152a0a1c7c47295078e3e16242c58abb157e16fca2055058e421b12962c68f2589490e2c4858f049606ee0fc81ba958b490c6214ac38d8a16246278bff17d60e4c5618ac4aa072e7c2c98c14aa030fec26a5483960e2dec0728141290553fe005939ca9fb1b1c2018ff69ec704447b154fb88061792a7cc0770bc907363068617039a0a62a7bc3ff095950fe0c9890a951b16249064a87841250fa517c4010f7528b65468a870b822a2a514ca2f145a170c51454f581ca3ffe0a0819894bb0ffc7ff4a4394ba0a9452154179e0215e47874edf9d160e4476f433da82e0cf2a79c2a71d15485e28884b902a2053496884ff255a0f2c7bc486ba2da1a4a416c863105a21aa830c62f0d2a170c90b9060a65b180c99654f19a12118c77850838d2a420aa77cf051de6117c68854ed8cbe104c24954eb8a7e125ca3ac53128ea404e7d8872f202619e4a6b51638812458aa74c6592809539e1fa83ff091121d61048874a9cb01340288500a9c70b3c34954e18a221c9211bc237014d3afe1ca83911d7d4bfe02892fea9bf43bc90854dd8e461bc2a6dc4970a6a3c02a6cc14d223119ee1a8820d06f2195433d54d78a664182a6ac69d20b533f60b98cfca9a725c424f89b0a8730fcc1eb515f85921a747f547098d52157c38450e18d4e1c227e7c2a51f9d40ce2ac85289e3f1614a1c4685842243848198f1e8bdf1a0c33b867d0d0a17ba3b7c0f90edd1eee2c585890bcd19ee3dd94d30cf6457aa69cf970cea1eea370c6250dc12056409887f102a3fbc9b6c36f22a916de2dd85b707424db2a68c5890dae182c10b82230f3a1a4c9da83b522d9440e3129102a99f07f40dd54cda60e02d2a65ccb30e1e36a40bc8cf8a9930ed426c545b8e4640b281ccf1b101612cc2a9945b2071434637590d10cd5) (ReplayFast.packedGroup 6 0x199c4d8426f80660194608818900e22f740a1873d00862c9c0248c0f0b1616341ea8a2d0906304c2ba8c1683130f6c1f583df0f1a304a032c06516f6040c0388bdd024606241378bc5072e46ba137c06516f6040c0388bdd02860624090875f0f124abc5cb82b505622c9c045826e856b01c40328b7b02062f740c48123235d0ac62c5858f071e30044258285057e2ebc114914484df01945bd810300e22f740a1818902421d643a780df26fa05cc13580c308b2466a0e2c08701ce029a0c4c06516f601c45ee812302860474019868d0d1e1a2c2c4858b0b1e163416d82d9172e2fc401e92af037a496401081bf1eee095c5e2807f183208a45d78b0701ce011c95d87470e763b443d78c0f233a1302063c235121901960388bdd0286047403280eb01ca037c5e28b07164e4abc01c9493009641a47b18b45182e2d84a8e817d22dd01960388bdd028600cc2c5858f018e0e4c1c7839717e230045e292432926212c5cb8b07175e0b6c0cd806304d60afc11480652005031e0388bdd024616242c780c705b60b645cb8bf1007a00840df8f7704ae08a45d78b070312029c0418fa5022254345b041898e8e1d2c3d381c4824716242c581db03de306420085e4818f01c45ee8143024606640638c010066162c2c7858d03121d1c3d1826f172e0ac44258baf00c609ac9c38b27030205e460b8b61260a45dc6098c0f07c2400c11482be856301c408e8b9717ba050c5e282b1056a4d7458342b5806608c40539181118a0034032873685631a3430b860504c64e0426c426f8b12163c9578bc5037e3ddc11488bf175e0ac41358271210e2c9a0c4c07103122f72091c07117ba1dfc3c087a502462e5c0e2c07117ba4abc5e281eb028600cc2c4858b0b1e163492c81bf1eee06f460c8229175e01fc76882b1181e09c41ea8473164d06263d98143061504be42c86b082471dfc3d9814303ce0b6c18540c7830605fc60b9069164d01c608e868d09b2048c5e280eb0282031c038812f0c2e18149c08b070b9e46049378b9704c60b745f883670dda306a09cc085014d048e0388b8d1832031c2c4858f02462c1c8a19493172e2fc416e924482470394097900d0246029c00581391fae062435f8c1a831304749474139825e1d6c09c811e824701c41148fa0818f2dec09780ab8eb645e2038c12f0f0a00cc6088189018e2ebc02383bf02462f140ef814104de3004055826b04e22c9c9608071018e2ebc0918bc503be011c0c48033160e173ca41407182462f140638baf0066011c0978785077e077c0a08c11031209bc60080ab04e22c9c025826b0eb6163c2c69087013201c401780ff273902ae60881c503121cec3d187530c2a181415a80ab072a08a42e78c1b17e22c1c9778b2726fa2dec9d88331089a1bb41b2426f83be011c137839120ea07160e28c1a8b9f16242c782290462456c5cb41238b9e2c9c0918b07010a04bc3c280c7175e0efc023818918224034019814126f22e5c9a581dd0e761d4c517817f0f1e3002517c49701851e3ea8d82ed16c1048e2e78b2703fe04bc3c280c7175e0efc0238189006616242c7914301ee2e5c0ee812304a2524c15e8b7b04d6022c0a081730e761d4c06041238b1e16248a18b97018e2ebc09787850eb62fc416e87c9045248c40498b7b0206048a2e7c12f0eb6012c9378b970282173c01c80911f4a03fca858bf105ba04822e7c0c7175e04bc3c283bf24de06240a0875b201a2c1c8bf8b9703ba03cc0ff82bd04d6173a1dfcc110b12163c07780e301d22f145938b072a16450ca888bf1172e08a43e440c7831230440fa8837018e03bc0718bc505062c9a0c4c3db0f1d031e06382ef16c204ec1758c012a1e00cc39e876b145d031e0fa883704d60bac60082ef16c216242c7901f0ed61d541df8bc505062c9c0c49495018e2c1c22c845f2286303c5cb8ac303d230621dfc1e5077d04be3b3812f203f0bbc1758b61180228be0bd929a8407080c3608a2e8f1f16242c58c1107d640bc60986c1261507162c4858b0cce407c60c412f975e1e3c09782ed20fa30640f192d322960712969cc0104d609cc1378b27178a07fca48514b83360efe9378b96825f2ebc023878f0ece00cc347868b0b162d84180813b02024a6c09784db2a362f140ef951d182e4b4c03c80db2a2a415c39b8b27181e09c41df914aa5a74b4c0bc8b26aa2b1a3c345858b00f2036c07a90572a2e1cda969c0eb02e21cdc5bd906918224b4ca8a551d89b6162c2c684df09ca304ca578c0eaa3705e459380f3050a421c0b88b7aaa33011c0f18736aa1f011c0228baf05de2d8283ec5890b16306c80fc6bd0bc1018e0a283030386018c8b245cf808e41f2031c0630b9e00ec0f08047009a04247d28083203e543c83ecb972546066c83e550f8b12163c8a18b070062406c9bc501f83861a3c181950f05f1018e0f085890b160f6c7fb901f16c2018c03083db183240bc1f180fb181e12b47ab845908e6305c593818b018e46d43a945cfa55e173aa8bcc112a2b0f7c607550f81be03945938b07050a024406d80d0a067170460c501f8b12162c1ed87af1fee30623d7c3db20660f8c3c6ca2d181d173e5a48143251a07840e18047172e066c16d81c50f1e1e343c287af203e0c2c186950f24da1cb42e78c1895df0f6c577902eaa1f03aca878bc4aa27))))) (q (q (q (ReplayFast.packedGroup 6 0x441fc8abf0d1a13542c4858d0772107c5258b0d01ca2d843a387b300e600441fc85cf17922d245da81df106e252c1874b4987f21624464c58b11912afe346801100e60fe426a85890b1a0ee420f8a4b161a03945b0900d169200c461e8abf14522ed48de951896c302a49a58087165a03bc5c04abf80e6292c5868b49145230f460f804901ca00c42c4858d00220fe41dc841f0d1a13545b08b2d01de0ac45c08bc9010e07b44768abe96c30394018858b0b1e4d2c3a387430e9e2d840ec826b292a05fc0bc8c0505ee2d9a5b0c1db03ea252c7684b498b12163400883f90772107c2c58f79112211c422c8b2d18762cde0c09172964f183430b858b0b1e07d40ec8f5b05d603ec851477f8efe25c2583cafb24de2c023c6c04d0f19292e00887a300e524760b992a6906f0ff459b430f8b12162c41b8be3072e0c3c35685e0906f162c7a58c3e8193162c00883f924ba3da451489a524c21e8c52580110f46247406f85890b1a0fe41dc841f007e18342c7808526961d1c3a1873b0e9e076c8048837009e09ac0178081018203ec064817915520bac5ae49a38b1600441fc925d1ed228a493085890b1a0ee420f868d09aa1e8c01f858f24de24744d1804b01ea00bc7b6808303b607fc55f8ac381d6039457f4abf934a1cdc80680a914972c34517c57b161d28a69e18c1f07de30924d2c147027a2d9a4d1cb2d132715ec597496d8092011c5d84969884e4d2a4a5c147028a2f8a48ec03500622bea41bc1db106e402248ac0ed257123360198035167923165b683e316c522fe37687248bcf1af42f348b5888e4c92451c04b007e18542c486050b1a0fec265815507721e1c229489188e63de2410c6231041117e618845f1849201e09d916e8f6b04eca4046e786a21b9a3d7c68d0b121634a8083b88f4f313c5148c348f4b493401f860d0c2a1a34347858b00a23de47b48f19091e134427c811a8f4716242c683f914951e3e6208c2109ca2da226fc69b0c56224226ec8cd0f1e137426f8b628f1f307c2728b668bcb16242c68093088e433c99b43bf809a04441df45cf8b12162c7fb430d8d76178215ac6ed0a7106268b880a682470fd451640e9809a014427f406584c60d9a031c1532635004660d8063056a16242c58011182a14c42bd8c1300ca1c7435d89a5135a0c344d940658f4616242c589ab134654242e7401181d21794032853908862c1c072803100222d242668c13028e1e8c0c4812318321b243c7926f03d22e5a091c063183606243878c010bca1e8c35e8bdd071e048a3c7cc1300222d242c58c190d920fbca87873d100e143426d9391181e13844768b6081d303a4032cc1b0f46018c38e80648bcb179460887a300c61854302878f18361c74032844d29a51e8e2c4858b0d5a1784356900118311e3e15a80111692185430284cd182a11343a5478d82123e923bfc5890b1625b23a5c5310a5e25ca0a4c44d264a1232032c0150dda2fc40088b490c2e1a3c45a895f123a0d24032894b202a2c1a031c0630e46306a031cc1b039a1c840c4853b0b12162c031895b12b225743268fdd0c4616fc43e8c19106a1aec334857f1825018e00a858b0b1e05245e282bf04d61d2c5ee838f00c630044258bae8e97005435f8fa10bcb304c2bf8c1082931a341ca839717e22f743768abe824705243dc8ae7247a06240088b49007616242c584011eae3d0409184ad0bca303c5e2847703fa01241f08b27254603847bf45cf8bc23062186c5bf18310ad618682b5133616244c9862b0d36162c4ca90bd10de409c2cb85bf132d15d62219392861b14b430a8605056a0c34052845507b7266c29a8968861b0ad44cd853512d2228c0088b4900762c1c4198b7b0b1e163418680b1005e04245b0817111fd0c3658380111692228c4198b7b25de2c9c0b988fe856b005448a85891326163c49981bf03562e5a137ca2d09a506260c48c150ae6305a0d8c0f9088602ec00a8538831300445a484cd182e15dc60940ef80965412074c725183501c62c5858d2871019611a8233172e06ec5e24011802201c45ee81eb03ce2f149578b9680230194608807117ba050c0088b61020203a458381b10242062407788dd178906c60388bdd0b12163c16d82d9172e2fc40d6c257037d03a60088b6102020194608807117ba050c2c480e90312048416d9271172d06260808045182201c45ee81430066162c2c687590ebe1d9439e83db07be303c9a183d680230194608807117ba050c019858b031209bc3da875f01da06b459380430e6e1e1415a8b9705b6048400881b1126e0c349369032877f163c2c680391cb10ad60328c1101da06240d68b2700e24abc5e2804317ba050c01985890b1e3ddc92c81bf175e30641149252835b019460880ed04de1d7c0c4804d00e22f740a180330b12163c15a8bc5035a2e5c01e8f6316f6040c09082d91eee49640df8bf1175e306411482572a322c1c80681c4835b09bc3af82b5178a019460880ed031201340388bdd028600cc16d92e102422dec00280111ec61cdc01c8785160e08c40d642b580e22f749578b9725c22dec962938684df0194608878904de03bc07183bf178a2c9c5d782b183e60a0c41b426f80ca30440c4807117ba050c019873d0092011c0218c0f175e2c9c137807f07ea0fdc41b8c1318321b2414186af178a) (ReplayFast.packedGroup 6 0x2cac5b282dd02f245bc46783c3119507760088073099615f41ef8b9f16d22edc0ee87b4818b02ac0a0801100e6133c2c78589228623342658b45024a1d7c3b087b7061e03142be8579173e2f9462081e724aa308402488a587be1cf2062c0ab0282163c2c49143002201cc2678b45024a1d843db87a317c22e6c06281e706151f1e1f1873c861f00443d1805f01da065c1858be0818b2f841c98bf48157004403984cf0f46132c041cb510afa2d32039c01101060ff42c585891fee004404183fd0b12162c84080ab002201cc92685890b1a020c1fe83b9088e4a6420f84d10c1a185c2c580c518522d3c5868be3176a2f2401981eb008e4a243e383df183e3de42418b2d05322afa062c01100e6493404185bd0a5a031426f830f114903160088073249a0314452c57f178d0c3e0088073249a16242c6808307fa0ee42239299083e162c45388a5251215fc5f08b0b03d61f1c1f08505183a261c7bc848309f22cac5b28179120103160088073249a16242c6808307fa0ee42239299083e4ab42c588b9116e4a242bf8be1161607ac3e383e10a0a30744c78f79090613e45958b6502f22422055c0110b12020c1fe88c88107020c055830f24de0312187c0ab01060044039924d061e07a493788378afe2e6a286d26f171d0c3e0088073249a4a42062cc3d03d22e72055c0ab002201cc9268f8d0b164a240628b0d061e3da427c84d116ce3aec943430f81060c0c062850d01562c340088073249a30a40768f8d062a307c187841f0f8f0044039924d09a21f1c94388098e6e4034054800b1c850c3e0088073249a30a407685890b1a0ee4268807d0f8e4a1c39b80671d761ce480687eb1c862d9c3a2800b0026446405484db092e4cba062c01100e649340558c2901da020c7c685890b1a134422387c7250e0ee403c83f1062a1ce48ba874481570044039924d018a15fc041801100e649347c680ab062a051c2c4858d101200cc39b8067201a1d6c3f58837077201e418787390e8a22cc8ba8b0a916730749ce8ebb00262d941e482ef243520de0088073249a15fc20f84470bca2c2a404c01100e6493426892868f4b1cdc80693328bcb53fc054450d806a00c4583431592da0bbc930430f89b6051c008924d183a01242708b65029a44645bf873909a22d32062c0db122a4a640489336815701cc00885890b1a0fc41dc844709a24934944857f250e0c545854083802201cc9269291002201cc92692b1002201cc92684d101060c3c062894b1f1a02ac021850d0afe2c2c45a8b2a815701cc00884d1249a1e946148b4f161a03b42f2873701561d123d2c07300221344926857f250e2c2c22385e5264a1d1448a87398206390a041c6c90b12162c0198b4f0d5e020a286cb0d116a2cb2187c30f03da07bc0f48bbf255e2e42187cbe903d6079c5e792af174503164a5801100e649347c6858b25124a440629287061e2f8c0f7850d183e3da427c8ebb16cd14360f780e5006216242c780491da21cdc3a3875b273a4e0c0058b9d26a6029a187c01100e6493494880c5250e4a24072803112963e3401f857f17c21abc0f7830f062a3074024873700ce1d6c404860d0c2a46142868b6509b601347b1848d0acd0c56008858b1ed213e475d8b64861f0044039924d25120394052858b0e8a032460e8f7909061e92064c1032689031600884d100e5020e473950911c501ce187868d002201cc1fc84d5149600fc347858b0b1e03140648315145e039404188db109607cc7b6808102960bea18ac0fb11b5020e0088073106e0c54064830f028e292c2c58a2f00621ce444888b10106264c80d473994960c3c41b80c9145e00c418a8147145225b4459873b0e8e020a064c83700e6013400f806b2016268c93780c8810720dc18781470b121634008807307f20ee420f8a4b007e162c517873901523da4041925d026a3e9218ac5890b1e0c5239cc03101524d2c0068b33163e1ce459448b3906e0c3c0a385890b1a004403983f90772107c34684d51496163c07a8a2f01ca22cc18ac1db037a4022062c837061e051c2c4858d002201cc1fc83b9083e1a3426a8a4b0b1603ac52980c501ea2244514831512da28bc459c0ef00621cec39687470152020c00680871e162dca18ac8370b16004403980c5112228a434683f909aa03bc52980eb061e051c2c4858d0772107c525803f062a28bc59b8049114e22b445985c118492cde01885891e8a1cec11482310e8e3d9c9998b70818b004403983f9106e294c075830f028e16242c683b9083e292c06288b1145e264c59b43158d920c5459348b18b12162c02188a7115a2ccc2df88b093270fbc4c98b32966f00c42c4873b1e8a1d1c114823126963d9c58e4a5383da07940f58ba324de2fa24c9c5890b1a00441fc83b9083e162c51483ef1ef211c422c8b371891031607582a1106e0c3c0a385890b1a004403983f90772107c5258ba7251628bc01880c517762c7c1f78a52818b292c03985890b1a00441fc83b9061e20dc517928b05422e9c0758147083e264c018858b269609c43a387430e761d3c51493f3018920de187801100e62d2441b801107f2173c5b088da906f2d2434684d50d1e162c448883705fa0be499184fb08ee413c1c3856a96c32d842bd8bb696c3185c306801107f2173c14c8993157f09c48f7430f80e6)) (q (ReplayFast.packedGroup 6 0x20c00880730996133c3d7841f018a22c45889255161103160088073099e132c05e85e50ece18143d7861508a6020c20f858b018a1d84080918502f21d7c099874909b64d2c7b48b088ec3004403983fb0ec2308c5168b6a8ec349545b1930516f91d462b9801100e6133c26580bd0bca1ebc04181410066107c02483bb0e6e0f8c0d688b106161d1c3ae91850bce0c345c38c49260a23122f3cc4b16de4c145c4430b802201cc26584cf0f5e107c04186050c2a114c0d688b10ae601042c4858f26964b1c114830b061a533c4e2430d8b12162c186430b970e2ccc8348c48835b16242c58b15061a2c4a05ec08302820104008807309960fec3d1830b029e28b41df8a470f2201242f291790f621d7c2f3857d0ae62f1c6178c3509e202f428d8be10d5a0e5c0f581ad0621179e008807301061e8c18583bf0f2245e43af85e50ea2132c1fd8a2d148e01240a7804d028200cc01f8c2d07be247439e8b2f03b61e1a185c0110f46020c0a08033008201cc26588910ebe0c2c6168bcb16d215e40228c41188a495452383df0e7a07b40f58c430bce2f92185c0110f4622443b087b70ebe020c0a0804100e6132c2be8573178e2d946178c35008a495452380bd17c20e5c0f581ad061502f60418141006600442f38c31017a1f1a0d6c5890b1e0b6416d8bf5035a2e6a448c083112215f48c28b649123020c0088073099646145b447bb8efa1796008807301061d6c8bc84cb099e1ebc20f81dd230a17943d18791077e2d942be8b688f23004403984cb16fe15f45c145e5802201cc2658b0f15f22bdc2b9930516210c3e57f839716010776806875b0bc9047e0ed801100e60fec0f581df17d22ea457387bb009e14647ea40bd808201cc008860d0c2e162c2c781db174e228c8f181d88157010407680eb178d020e00880730106132c2678b5124aa15cc5a94083802201cc26584cf1696020c0088073099e02f45aa801100e6133c26587a315ea080c5a1814500822d041cb80ab162e2b9c5a883fb0ae62d4c064c477095902ae020801100e6133c5a080eb09962d443d7841f269640343be81990ae605e40b980ab16a502f60088073099e1e8c57a8031099601240208b4101d61ebc20f83fb007e07b41f180c91686055459380bd167e03d458b934b04e21d1c3a1873b0e9e063ca4a40c98082004403984cf168207b43d18af50062132c0758b510f5e107c0a28ed10e8e15cc9a5933316a62c5c8348b3a817b01040088073099e2d043d18af507f600fc30b86050b1605547ad8b3f0b5602f458b804b14ba42140fd8b3d0462246205ec01100e6133c1fd8155007e3d6c59f85ab15ea132c0208b410f5e107c30686170b1602f49a5827105321d1c46387910102071c0fd819b1679031603980110b16032444880c516f903265949255166103162c5889120d2308a020c041002201cc26584cf0f5e107c06280c9161e03941878c21023e07745c1430f802201cc2658041161e181426787af0c2a114c20f83fb0b163de44489255145a11645978c4116d2062c8b9411f802201cc265804101922c3c07283fb099e1ebc2e78c43018a0504019841f07c6047c597934b0e8e40343ae8ed12a3246140f78bb716d20bbc5f2411f802201cc26583fb0082173c0648c43161e031401f804b05623d8c5db8cd716d10326008807307f6181426584cf0f5e185402084530b9e00fc2c58573023e012c44882b1255e402406490691ec6312461183e3287d0326008807307f6181426584cf0f5e185402084530b9e047c15892af2012162c4488573018a050407d84ad08ee31245c28b11184603941f180c8823f0314020801100e6132c26787af083e229c92a830f023e2bcc58d88b181ca07768bc91292665047e008860500e6132c26787af0c2a010422983fb0b9e22c4062814101f6107c01f80df03ba01340a78f19010203fc0ed811f1c861d7c3a4934b16260f8c58448a78ae60314302801100e6132c26787af0c2a010422980fb083e0fec3068b3116224d2c256874709261d74516918516d50c3e062801100e60fec30284cb099e1ebc30a804108a6173c07d803f24aa4c140ee8af316662ca458c83e31d7607bc0f18b2326522c7a0eec0c5002201cc1fd86050996133c3d786150082114c07d841f03ba0c3c8b9845909590c3e91c8af683bb037c0a08033002201cc1fd84cb099e1ebc02085cf083e162c2c7817902fe2bdc4628b6d16be4d2c425900d2a322d6a062c605002201cc26584cf0f5e1854020845301f6107c1fd8b5115ea15cc5a984ad08b211dc58b917302f205cc055cb39260a2cea020c01100e6132c26787a301060104a4980110f4601cc26580ab018a15f42bc8b2f170631048bc92550eb2291c3a7891c818b00443d180ab122a050402094930b1e16248a1807309960fec6168b9b16562dfc2b98043185e49542e78a47186207a41f1873881570504020949301ee00443d1807309960fec267803f0d1a1a3c025809105623e9407f811b029e28b4040896d148e076c10080ab1c860f7c1f18c30815705040088073009600fc0488fa501fe047c3b087b7291e163c2c491430f4603b41878b9b05b62f82020c0f70b1e16248a180110f4601cc1fd803f01560314a478ffd0c2a1834028848d009e010402689150282004403984cb0b16291c0ee8b9b17ea) (ReplayFast.packedGroup 6 0x39fa02ac695243d014e04280dd03125252004d107069a1e5a003c3f128d100160298009000e0014001805505ba015c3d0408d80e6298c1b68a5a80e70dec1ba8a5680c305c409e90ec80bf131c349404185b6354a01fc8f50326250201ec0110752292201dc0110752492a01cd2a50021000603080db0022039406f803f00024a6457980ab05622c4c57e807316120e6c2d5803915ee00ec57c810502e200f41e48491026500f60398b0909ca13845888b0d08ee53da01dc01100e62c241cd80ef20d22bd4588817d09ca4d04429403981ca000401f929901562c4c06f8af305622bf40398b090b5600ec0258f63007100ee00885890b1600f402f88de80730004072803f01be2bcc1588afd253202ac5898073161216ac02580110d1a185c34785890b162be401c803b029601045818341128e0c7458282852646413c27d8b1114ba05dc0fc8a2100bf164c57d40418002039401f80df15e60ac457e929901562c4c0398b090b5600442c4858b24862bec2c98a2103222ada01cc0e500022be401f80df15e64a6401c92430002039401f80df15e60ac457e8afb00224a640558b130b2601cc58485ab0b12162c0208b0502ea2882020c01101562c4c57d859315ea1624142904f05da2c44580817705b6277a01ccaf90c2e1a3c581834100722c14142904f05da2c449578b4502ee23ca01cc31d02ea23d2000c03f01da036c30b868f0b12163c01c914300022454a858b9b009602441588bf5176601040468b7f0682017c3c680bd169a300c16e831d02ea275a046c58f0b12450c5cd8833169a1f24114938880bf000401f89150562036c3478301012202f2020c0ed0002163c01f858922862e6c48a82b11766066c048878300be036c78540018b1e00fc2c4914301be00442c580ab00022ccc58e85930082023459680c510962c9406483bf05de2c6c3648b2302ea1abc51140c9964a2cb4594868d0b122c6427f84e102f62852062c0df000202340208b29002200fc0558b330b1e16248a18b1d0b26018402f80db163e16ac06280c90ba620c43c28fa1045206ba064c1ff0c1a185c3568b351f420b0c00a829f070e1c7a062cb2d166616242c586c916461abc571408d81be00040208b29002200fc0558b330b1e16248a18b1d0b2600e406d858b07fe03240628b1f0b56238404640c987fe004406f800100822ca41cd803f01562ccc2c7858922862c742c9803900c2036c026814f010207cc58f85ab01921f741d740c98336017c0e440c5809e0232020c03f01b601c41f9804108e2472c028801107521a3413780390d1a13f4046cffd11b901ce2398040800300049c080110752012c4198a4880bb00441d48b990b5623aa000c091007e00047ed40418b1616348dd40018082012c01c80911f4a03fc01f82b10156163c2c4914300aa0174030805f01b6004401b860d0b06116423b847300e603146128b6d17762e1c5d18af107361e3405e817703362d5438d8c09039a1bf437f80c902421d643af87e10ee21c9c3c483c5011e023400092d709c6154c300859502c20c7c3a040c996aa163c2c4914317460b74924882517f903162c7803f0b12450c055809108b211dc239807301b603240bb80c481930ac4008860d0c2e1a3c2c58b7316e22df41e3819b017a16ac3f4871b06862de44a38795039a0de40e340c58b1e00fc2c491430156024422c847708e601cc158805f01b600441d4860d017a1c6c0e680d104d603144758b99078e16ac0e540c58b12150450d40bd850a0342039c03f0562036c00885890b162ee45d08b851846312403985930b562882055c4010b9d01ce0ba80d1050a301a020c04102e205f48b384771709010601f8091009600e47d2858f0b12450c07f826900e60ac402e806101b6004405580d508b211dc23980bd17722ec41cd84e5008204b205ec0ff00ba04ac01f80610ed61f9405e8573184502f6094801107360f141e384e509ba31241ff85ce816b0e6c1e240ab8b1e00fc2c491430122012c01c8fa50562017c13580b50eda02ac3ca8b7326922dc205ac0ff00ba04aa055c03f050a09ac04880b50562163c2c4914300be1db43e68795017a02ac5ca9349175902f65d59349172502ae1c5831d06fd01ce01f82b100ba017c06d8b9f176e2e0c0cd817100e6035413580838f2604aa039c12900ba0184008845908ee11cc3c78c21025a0e6c020c76b0fca0f1201fc0eb01da2c845618bc7012200fc1348bca807f03ac590852d01da2f1c00883a90d1a134c01f8573179900fe1ff80db019100460088041007e2b0c3d180aa807f020c0a080330082004403984cb099e1ebc1fd803f0c2a18143dd80bd08a617943b381ad0406310c0628199246631140aa8b270d7e146c5db84db2a32214c1f18b69145a3082062c1ad002201cc26584cf0f5e107c04180bd161e22c45c1803f018a2da402693051ec631040c08b2e818b004403984cb035a080c621811f017a2c3c0418ebb02fa0f8c0624203835a004403984cb061a311208fc01100e6132c02081ad1796181426787af0c2a02f4229850d023e080c62141ad802201cc26784cb017a1ebc04181410082107c2c4858f0ae603143a881db035a22c4286830b0e8e1d7409291850bce06f4186900924920bbc5b6450d83da07bc0f4850d177d06b6039804115fe07b40d640c5817a))) (q (q (ReplayFast.packedGroup 6 0x6840df43f385920d341f9474d8e9a3c124bfc49f092e25fa56bc235152f164c48b4a95893a24ba50fca97093e127454a4a199bc638043338e0c9427284c2a785490a862b82509c547143e14f450c45478a8e15045094ac38af215dc77d40c989660322556cad9155928362a0854f14192afe6bc817919952ab656b8ada8bab164c1f485d48dbb17c433c86dd0a492a6e1c1871686470b241a3832295331a4c26983a90021064632e82210702075c89081912782026414f4a7f8d36416a53cc627093e51c2536c62f23e2419a534c7210d8529661b78f971e56449a524c231257926a6043815c9167040494f48658d42150438047338e3a4b92382c649093a09d2329d331026d17be082818502bd04763538902810715042f787050e0e204c88b400d823a1352005c1df236a1d4c060800b001a020a2f7c54110fe1c142a0887f0e0e1aa42a0887f297617bc4d486530e6625fc7e2898a8e67150443f85ef297626a432986550bf21aa4340858b0f8629a44e98865241a1cca40ac815068a150443f94bb0bde1f0c4d48f3b0e0a1c1c8aa86a90caa1ccc4bf819123dd2056296854110fe52ec2f789a91e761c1438386a90caa29242a085ef297626a479d87050e0e19fc35485f70caa14942c588150e663c9c9068a68902b150440a83470f9222ca524caa7155a3f1452f48b393a629fc7e28a788e67296454c8fc5153517be32690e088b712e40ea40e386d614c41a580e2873314e461541d5a2163eec0fb81d507a2196ca028a4909f6515409a814f130e296c24942758b02508433440e38bde084436686250c960a9c372886f10ce21cc3cf88350c023cf4399936704ea506ca1193fd11660e64071845b03c65002531c2a51b4929763ce83a68fef00c401a8037006634c462d84471a5915461b593ee885b00c401b84090c4e126421641c5a1b23f7c86d40e781ce077c80d81c487871aac1e1864f0aa2103425987f708c904860908b268f1b04843c64a5b8242297252bc12129a1292e09092fe90d704844354a49824242d2517c12127a128b6090916c945304847fe49df82423d024e1c121210926f609090b89347048489b44bf824212fa4c9c1211e29130609084c0874b04841d2498f8242410a16ac12105a9261e0908fbe923304847d7479d82421e7248ac1211eb523ae0908f28805f0484017408182420202473c6d902d10c76473831d1cf21094737431d88520c72473cc7d18f6108c63c48e383be07ac71c48df991a08c471348db853a4baa0ecc6610cb20762468c12107fe3fc2467c17f1ff50b061b582c0831701240c54741828a1d020eec0e503b901860828060919b0d3c8af468586ee1a12465c0352005229e36894bc91471a6c453461b8c36228a194c49906510b7e29782de91931b64860407386fa01ca463c40111a11b9e31886e68b6f18442db48c58b1e538a45cc103253d1e1e07a8786816b0f7405a40cf8836033a0c8c3810321001611a8004916f037c9be48b581ba52523dbc4b90f6d22ce1bb90ae86570ddc19548a78d9a437a452c61121cd213e368884e9147182c84548978d9e369a448c69723b9221634e939690631b44a0445998d321662414c3971cc91fa601b930e8bcb013c95543ab8c4e4ffa001c42507561d1c0548003001e17920c5c0ed114904ee0c5813b020213941e292848fcb1f944e189fe8fcb1f941a5835713791f964f18351137d1f863f08ee302fe34423f0c183030233fa08ac30105f204549d7405f9ee2017a3eec17319711f360b88dc88f9305648828fe48f8f12e428884d48f77180c304848c8f6f0144026851109fd1ed6243847f0c3d1ec604580df02ee1d643a78771229e14fc0af47af829a4b6c17447a99f0e121c9b847a59fe621223d1c1211ef63f323d0c45508a60fe43cbc0f509591e5609092ce8f2700c43d2479182e204b23c7d13f228224321e2c7550fca030c00783c4875f0e6c1ee83ae8f130f9401b80ed028a1cda3c3c47301a51e16a1e85688f071bbc3748ecc80f301e403b85e88edb0bfc87e82fa8ec30ffc8df462d81ca4cca2cdc6230d4a141c900438d8c9220d43fc849921550ca6204864908c90b8e29a89ba85bf127c833853d101620649cf42398c5208241528238847b0d3410682c903561a7c316886f10da219c81387990f563cf42cd8239047a0b7c171832907d207ac0a1873880131a7c1a6820d001220a41c68b588ea30e5c7504741872e05cc7b9472781ea462a38fc035225d033e11180cf01451bfe31e819f84be09940cf81bc8dfb04840408ffd04021b122f3c12101f63d047fe86c48bcb00dc21283e52121174e301861304cd173ea5a91988b57180c38a45a985d6203a2cac61d08a1160e15293a28aa71a748ef44e387060d8a26ec625286d12461c1902887e747a40d58f3d0f510f1e72f8c7f046a38621bfc6f1063f18f41af404180823a5416e8d4a863b109c736404185ae0102185c535093e3c02137c83b1f1e477a101c87d106a51820e5cf1d0e0d072611083812385071e02287b4835f1a6c83141ad86de47a20cdc04520e1064689082cd1f8a075c53641898cfe20ea05ec0bd08a9052e2c290108267159c9f3412182422212095c6250dc904860c98896823f3f942ff90f281df1a4426c40d5869651aa064c5a90a4d031638e885a817b104c2564057893e) (ReplayFast.packedGroup 6 0x30b42b98c2e9af304f40a28d98957b172455e4ccd97e233326b8d3e72581358e8bc91851ae9354e6a9817102ee37026adc9870c3d273643b92351eed272e47b82a7139a12644e54809808a2022654c181195132166428e91072a39222f4c5e90bc207f4a0f4cd3990a3a8c6698e489aaf197c247848b08320f5a6a9cdfd02fa35d24b4c04512d1352e9a7848b0839350e0b88dfe98e703ac6394d4180da28b269fc289057d346e6b581771b2932360a08c8c84bb0ea4008825704ba09242d1839f0c3d341636b832d0d2533be998851a99ab07b40f281eb1762387a633c2a9054e014a5d4c08502f23dcc5d6877d054a4942007c0370e761d1c2149317001e42421f6c3ed1a35000e24a83ed1752071c0018c6699572ec46554003838e000c6c84cd3a5660aa41ca8693122e3a5456c85931c350ec61f48037008a4c541d88dd099632b640df8cad8b1e1a4a5d8c1db246e2ec21f6c3e507da39c2655c1e703de385a650c22f122d0c460f382db062132161c983971cad0e861d083d298d30e1c17f43b1806a164c1f483b098cb1b5c30f827d05fd25a602480471b112026023804319591c7e95781f9286a4ce2213c04f03e6020202cc4a1084e0164404871f1b3e07a46bf471fa30a1d7c4b48cef0e3e334a4b4c1791a0a15f4642480983ce07bc6c18ca119a9109e01981c7084e0b6c6cd8cb118d225a4021901a884f071c0198c65195636042138043101134ee70f82d91c4932ce6598cec9a63339c6f181851b2d34b667381791b2d33fe0b88d96994305e491c4ac38af215fc74148cf919e33fc0bc8db08e9b2b0c3a64c1199423042692c03324c531f65eb8bd30d2531c6638870f18f934860768e7e8273325c09c8d089603012c5804c5d81b631540258080975334f46a18c5d1a6a2ea469d4d1b9cfa0fa4736478983de1e22650c17302e2328268bc6bb0e492ea60a281ef07d2000a138c271175205fc0bd8ca89a2b348c0c58d209a23344478383e31de134461f683df1de9341e6018be09a0b1d643af874f0e924cac24c934a9a0703940768c7a99e3127c24e8a0298ab039407680df18a91ece1c787b299d339241c78e6099af1e7426c811b168133266be8dc5197e24746dd4cc182f205f46724cbba5d6292ca7684ac996b39441c78e68994734240bc8dc4992334142b98d06991b051409e8d16990f320c74385791cf1320e2be85731cf503c602580f1010131f65cc8b1e98f334fc69e85711a8131ce06f80ed19c5314e07280df18a531c61388b1e98c327f42e489f88ce735146cb8c7f014e02146734671906a17b633985ed0ce130f67458a438afa39fa51aca4305520a9c51a4c3b87fa0e7400385d707a902f605e84ae9857181c30c8452984740f434d9156983f033407e4bf59a8e320c6748bf51b31306e6a68da119122fd46784c178542305a60cc1eb0621305e1ca8e96982b38040b88dc498270e5c75643118286469c1884c11994605e468a4c0f9a4605d46ab4a6b844629ac14c4c0782f235d2602ceff0ae63c0a54bc231152d300e35f8724834b06943ce43a3a1420f4c1d184d89803373c0bc8d1297eb02140534bf1830205e46e54be39ad22eec6e74be1807a1c9439086c90a321f1c5eec6d725f11ece0a292df0f6605d49804bc981f212ba5e3c75b0f1104960a191ad02492f160be8bbb8a36136c5dcc853227246125dbc3f509e6053c28d4bb58eca4a6a5d9c6050c2a11425d8cbb1176607b40ef8e3a97672ec471981e31ca12ec60f081ef03d638d25d7ce3d03be394a5d6c199201e03025acc14f14952b2e4d8849f093a2b2a4d1c65b0db250144d14a3b8b922d62494ca3b125224341a4892a975335c40bc8cc284e305d40b981711969002e138800a973713b41794b9982e605c40bb8cba972f250447b815912ad2e5614690ba971b241404488f6970b24ac0c988f29703077c0f58d86814f52a40534b7b830a48e206ec46301b92de65bc8b7b1936108c6484b7b884a109c7754b799dd2325c2148f0096e70e9c5164461814628b222ed4ef08c211746814b7180ee1db246fc3e500050f1e1e38c7311bd2dae31382110c960a9c52d4b618cbe158c8a34b5f8a5e43aa5a9c95116a325548338956969f0e541cb8e90969b261ca254b4992a214bc4ab4b41876600ba59fc63104121b342068657167e1804408886f1fda19e48724b3f8d0619dc7c143f78bc20fdc7bc93be967b25742efc95f12aa255c16f89508bbb1b142ee85df0101213e259884e8f93150c297840b0f912cee31388350fe210aca378668967324647cd4b37896615542934b35842e2cc62c486390c3d2cb62c4801112b20ea485e852d089909e611d917304f119ee318867a94b71b4424f840b0cde21047d89467107104ee0258a5a81bb037409d4b2ba7ce1c8a593c6150c1a1232592c033252d2c8e07d84a896430a0c9c54b1f998205e46b54b1d8cc6526258dcb1926ea05c46fd4b1982e205e46644b178c0a1bc2586cd931b7236d468d80eb00920f7439c4b099c560b6c7544b079bd2349416d8dd4960b15fc7004b0181e6020257ecd2700c2347257cc51925f12bde758857f1d592bd65798af515ee0b6c6ad84271ac52bde75984271d512bd671584271c612bce6308c8705b631c2578c04d009e0bfa571c04f03ee0202570c4cd23f52b6e43e94ba95b3)) (q (ReplayFast.packedGroup 6 0x1afc7bb94430d7e044a06ec3ed1cf634f46718c7b1cea03746c94e259c4a0e8438e86bf06c63ddc2484e25874200f438e83631e6e1c6c30186131262098c348882b068537a60a28f7c9263159c4984437a0ee1a3c12acf4d1555069601e80f70486095498384270bca187c057843701de069426c4d8185aa0d8a555c33d06c524c61d085190a2e389449884cf1556133c2c886d70b6e093422789651b012aae2c88e3501ee2aac30a92651bd138d655582678c0a185c1334aab8dae41da498c3a10d7e146401e8aab17ba1c3428b8e250e3a1aec36b893101ee090c12a9307084e187c05b843701de0bf2718cae9170924c628b83a3284a16442818931150307e48c1902092634fac35c896515d22a044968935126624bca50893095570e8438d86bb0a2e0e8ca128e250a321afc7188aab01ee38ce21382fe955719845554e31807a14645ee4e258742146435f86d71c4a23b446e90769c5b0e84386871d1c573f0c1b14e2782320cc4a224e258742388635d871d0d7e2f8470fcc7906c50e861d08e1da3261c9270dcdb90a360fec91a4e178b1216da70ac6050c2e0992708d2110e49382648185c3120d37a69ab80b682271c3408981369bc3182486b4ddba0820202548c603287521363ce8a90825f1a64426812e959f17242e18ace9ba300543924d9f860e2fd21d0c5670741361e36b816e92cb25fc24e89649aa718e465ac5a704c646341da89e7843a28b21ecc3f507b1096612282589387463422743a18dae1c9400a85b70742095c392829d0c7a0054a4686d713861c3498380b71e66279c84e83a32135279e14e94f71ba9270e14e94f714ce05a44f385c71f2a459c6cf43a18e4a005436b83a10b6f054c83b43a1a7ce1c9400a863d053a32d46e885b71a9e53dc68180d71bb609146c3909d29d20e844e1878b089e2e1464389cb1aa633b456583071679361e14e80151a9e035ca7b8d030dae171c57f908920be13149908c71190e272e47b89cb1b0d376e00a863d0e1a1b5c131821d0432376c84e94e907461e742dd82f10d25376e14e94f70b8e3e5457f45b79ba21c34392829d29ee18f400a86d7049609046c8861f05020ae42db8f251bab171c57fcd2b15fd37463928a670b8e32d414e94f7002a353c9f380d704e2372e4838aff0b86240a6cfcd9f15fd3646891938f0a35353e0a78bdc996b1c94a46816891970b6c46549e7853a053c28d89e707f61c6c3088f65026d2b962f08ae5196a2e5a69dcd91196934de124844904b90e8636b880f284a0e847b54d33872e0e4474c46b98c7e114a35bc6b70cea1ae23d1c2cf0f4533ce106928095630bfc43b8ab099bf162c03b81f701a6035c32e8a6a95cb37846ee8ab91bb12ac6578912501012a7655e93e8952353240174a4185f628b41d980ee90bb2b94a12434d90ba0d3454e8a4126aa2a42522cab119150d3642e8347069a2912645ce111c8a0b6c69b4041808234ec6994c79870644c25bdc65f091a123c003870f01de0bea572c4ef14cd2ade66f8d8d1bb62dec69b4aab8eda0bfc0f981f104bd29ee30491ec8ae331e4555857110ba0b6424e8a7a8ae3396c2b88e5c9047353c7618ec91b463b1c6798c8b07c6037234fc41d097613622cbc69f0b2e51244114ab18cce2b92555ce4f0ae23932552cab715562a941e18ab09b831b5c1d484c500220ba252eca5d005d044e08982f896eb0a9c1a38e5495172dd40ba8a8a9b731aec99d4d159a2a3a641c58e909b6b503c3338d9095730e3c55c4d7f8d7635fa6a3c22b04da014a697cfff1eea45e2574cae91a8e353c16d8e2095db3aac71682db1ab9049657481248287050c7214ae99a8e0b6416b8d2e824b3a446a78e211d9207bc68a82db02492b960208e24954734f472482db1c292a265748aed15c92a0e24f8aa2950329ec5448a8307862a0239cc1410e7136ce34e86e09a8f38746a382dd1d2133660248047008633626d8c24b214a1a4a6d3c13d0fd1363e12582be9aff100c7e84d79a112100c2f44d73a77e06d426c94e90f3932b699c91831959358e1d480110dae092c0fc90a5231934ae55c8193144534561c783931d79317e277829d1ead292646d8563094d1e066bc80350efa1e04806875b1ac634ac68a8c5f149234ba68cc3df07ca36ca635cc8d006a06643c08d8f18d607ac0f28d7e98d7323401a818b093e35cc68c88b118d5363e64681990efa1d6c022918528ee34ae0f581e51a5535ae6b5817502e2363a6b5cddd02f635aa6d2c049008a36e26cfc271144529d624e8a749b230e441cb8e9e957b100c2f5937f00f6289255ccabd239a2ae22f1c5e31b21293e2e48a4e9b370f5ca584cab99aa32aa6ccc28511ba4dc2681c0eb1a05316e1ff84d923c202f201ac033006a00c462d4d91853a3f8c28d4aff95fe30126c4c3971d51361e1cb82a917e933be0ee877c999b272415289be992332440b881771b9532466bd817d1c1131c65cc8c71199a2e3e3338d5295ff15e42be8f0c953f0ffc05e4a3789160fd46ab4a338022097c57f8bc1179e2b5c5c74a31946a0a9c1548a3114660b7c51b4a27893a127c54f4a23944e288c2e18a20944b0fd48114a1b944a288c50d8a210a62420a513c5c9144d28466488179030237024f3c3ff01f233bc25649db8af212742be8ecf1422279c1a789da9b0714bc29a8a1c9b03) (q (ReplayFast.packedGroup 6 0x162c30a83d70291069601a81130cbe1b5c01e8b71053a0694209863f238a539c22a861f0a3613141db83b3043a086403d806b0bd600bc98c880f1ed250a20d2cb711c3a2dc446d803d006a044c11486d724321c9412e8d4f034a100c99d807b00d617ac12d83b51b220a1462a8b3d05022e141838ced00b22fd21dac03d0c7a32d2140c9711332263449d853d15e9069601a811324322dc4392863d11b60ed40d28d9105020a149848a36834b197c57f8a7b04c6539c0a4821d0432069257fcf7726122bfa1dac113007a2dc4392865f0dae386c91a8f9500d60ed48c68259083628b25b8c03d006a044c32f86d70d761c745b884130c7e1ae42528fb9238a417c22a861f0766463410e836317ba35041614bdd88261b5c32f863f0c3e086422a91c50d72097c5ee922f1ed12f76252865f0dae2b04a764b718a32145c35d803d006a044c32f86d716e22f74602876118ba001c0779057261207cc7bb8b0127d93176a58848b27d607e45804c058dae097c6f08149000e03bc82b8f772611052632f814897bb197c38d85190a2e1aec36b9235234206dc1da918d17ba1d841278b0108360bc46a54bdd8dae1aec91a918d076a197c38d85171bc20bc49a7814896eb13649d4879c96e300d438e81130cbe38aa0a4d1cf2961045e48488f7120623cc48085bf0b9d00d6089865f006a045c5b886050c2a004492a803d0752018c0a44b71853a197c36b8add8e4a18f437c930704923d7405b4aab82ea05ec6bd423f80b208fa08bc03502261c3c36b8725002a18f4989825d0b6e045c20986b9238a11541ff8c5f076e146c9bf942500f61db212ec15524f2146a08bc03502261c9436b8015262652340b4863d0df21c3c08b840326762a74035825b04ba09043da8a8184e220ae48388f90f5323fc16f88fc84bb00546a9425b8c7a1be400a865f0dae1e2c12c841b1ae5045e01a88db02261c9436b8015262652340b4863d0df21c3c114811704821ed462a8271120e2cf447980591b3d045e01a88db02261c9436b8015262618f414e870f022e510c53d82632896087410c861b034b0144003879d09b1045e08986d7002a18f437c80350e1e197c70d85a300d606d412c8f7b130d00d6089870f0cbe1b5c35d86bf0e3a045c01a81a504b64c8c2db868f05f5096e01e8be1238a3ee48e3816917b9069601a81170e3a146435f85170d76044c36b8bc9264a0694126d0770367495459341a58e1e197c36b81b304b609340d2425b8dae197c38781b317c24c945e4825b232a123400384d9105609c447b80591a29096e992870f0cbe43dc36b8be1007a2f2412d8b7b260e11ec05b942516e106ce12e824901de1364415834306c500d60898035099e06cc21bc413274d06ce21b8113006a06cc28c85170dae1d843d4826720ed1ea62db81f924aa2c045934437806a4c8c38e86bf1c3d016624f88f8806b06cc08b871d0d7e1aec089870f0cbe1b5c01e8be100b2104c31f91c51f72093c3d48d87006a0b0613882c080b3044c36b865f0e1e145c35f871d022e06cc21b86bb17c2146429d876114222a0402c80f31c6501666468c551fc234545c2857d00b20d546a84437807a094c120861f0836104c1cf80ef09b23d4c55541b3822e1c7435f86bb02261c3c29d865f0dae10dc0d9825f1c2a2f8456e847721ee2dd431f8fb91b0e2f761388883058323c448488f712020b0447a4b75892a140c975823f00ee09c401481bc95bb378435c8a7f9422276e4ed8d14942325644ab895512c229fc4a844378e3a146438786d7086e388211fc8ff11f251d448441178d7618e42d181b7036a162436b9235231a146408992f920be1c7435f85170e1e14ec32f8a11047e2c0412785e5130e045c7f08b8504e21a7447f88fd20b623e2508c6390b4606dc2c4865f0dae140c508813b08da43dc5988f91048a361c13888f111ee23cc5ba88f4942314ec70f8a11154b3454541c95712c251d44a84a118742276e2be8db487432a0c4ab8955125653544a8411393b60e8435d8113246a131435d905f094e1c7435f85031422259464289ca9423162422449db87421aec089905f094e48d48d0871d0d7e140c6b189651396276c3878d1493b7140c1d0871d0d76044c82f9235099e46841268d631396259425381b70a2e146462e8b012142162435f822917ba2fd41c98822939725544a989611256254429a85450dbf1a7436f41138ace044a498c0b101664d5a34fcd1515d224aa224c71d1e6e0d8a0cfce1f260a2aaa089c3a10a32145c36b8113099e067c25391b90c7e115430a907687db146483b41b39c2a16da0cfc3a10a32044c47684cf12621afc35d86d720ee181430a844d033e459c941883318e223dc907923a833f185c302927104c5044e49883a10a2e0fb408991a3094e46e431f819e8227140c1d086bb0d7e24c428b83a3284a146401e811317ba0fb44e5871d0d3e02cc31f80b122ce1c3401e86d713b6091c010861f0892020420a84d9036612f401749db8c7e1c3401e86d7232a3e6c0b78b8515d231c44ed469f8a060e8435d86bf1262145c1d1942502260fb44e5870d0dae284401e825b048e187c983839f0d3d28465c2896515d1272e6f086b912ca30146438b4f15ba2a921f6ce2d02250376681844f083a259404e8a1113960372089c3a10e3624c4712937b0a32) (ReplayFast.packedGroup 6 0xafc1428fc7196623e447e890911fe1f946c18a6c88bf1b5c38d860d0b6d0a0600986bf0e3a172c3878281094e117a1edc74b07b50a0636b83650b6e185c14094108ca3244415289228b971c7429c85cb09c61124253871d0d7e145c35d80130a0600f41d18d4f12ca187464282bf1f8e0a144118cb30fc9187654189550a7a255a2e9c2a7054a24422e5c4e3094e1c7435f845f8a06117a271c71d00260d9a22fc9651a2a272a224c0130d7e1c7438783670a76129c28189651549101664582dd05b2383a1fac941124624ac4428960877f382469d88f6867705f468742c1a7ce1db2123cb191aed090e6488b8f034508161c88e9c8347346c0be81711bbd068654f844e833f094c81d40b79956335470781e91ca1025e4148db51d4d00d62e285cb1441004e01a80130ba6004c6e881a1006a004c14e80b7012e08740cf81a90996130c36b85390dd2187c33086591b22264c6bc8cad04c1067e01a88bf002700d426684c303424a5426586bb0a2e1afc28c819f034608140498add083e02cc121858d0b16004494692b5034a0efc1e98ddb191a498400081db0e6e42443f4875b00262d2c5ef929f17e5090e36b93c4840b068c0cf86bb006a132c38e86bf0a2e133426181a1252a14e4102858d0b164ad40d283d322ce090c5a29245125e117c5994243800210149578bb122b24a2c93d80ff28f5081601a81a10dae130c35d871d034614e405985190d7e145c26692950d260b043868d4f2366091c1218d7105e208140408c7111110b0636b803509861a4c0d084cb0e3a068c29c843901621464533921907b2459c1d392f904e2222451641a3833e1c740d080350dae1c3c38581a30a7218fc21c82c10d1e42fc0b442c19ebe05ba0d1c70f0a76067c38e86bf006a133426181a1252a14b489e8add0c7e10e40d1858b17b224ac4b0894112aa255c4ad8b2d0d3a0b24355884e834700d40d08add0872067c387913d0e161aec26592350e3a146426686d7236646a412392c1229a4be4160419f8e3a138c01a81a109861afc38e819f0e361834224419f84921b5c387870b03461a3c0cf428186c64c1463c41a3a3660ad20d0c0350346174c0d0424f91e223d44798885121106861408035034242740d1824f14ce146c0a7815511b61c943748b3d0676448c1428cb310550cee32c858b1bc2321487a8f5f093e24b44b88943283a2492127c281006a068484e81a30a36055432c858b0dae1c3c1fa824f11b6187408c85390dd2361c9868b3d0676268c4b28d148c3b068c01a81a107ea1944127c70f213a146c0aa84c31ea219642c584cb0dae18fc30e824f08a2430c62f909a8c3b18fc32c94e90b161b5c30e87a28ca31c3c1fa8035034242740d1851b029e196429c912321ea3d842dd82831501174e29b872487eb1c3c1408035034242740d1851b029e055414e86590b16378439286e90a6e43d47af8d8711b61b5c59e8d15158209c402c41a3806a130c0d0909d09961b5c35d8519101e174c0d184270e3e4fac1fa863f244d068e2e98035098606847a886bb101e068c26592350cb248bc12f45d3806a06842c584c3089106862e980350e4a0a040d481a10996264c91a86ff27ce36422e9c6510e3a1afc0d080350996264c14084c30a5a1b5c189871f0ba64fac38d83691a9e2b7431f91a9244e3e6c9158207043a03445c28fe10c4a23344a08cb311e9194638e81a1006a132c4c99235050214b436b8e151bc22a4438d836915ba18fc8d48f9b04ca081c5c28fe10c4a154c466886f128e25048f78945106a194257ac11711e12b761fa8034834306844c9c6bb0b8d06860d0870b050200d426584c3132618fc36b83130e3e1a4c9f5922b08a246a4913821d27220b0c1d38d409327068414080350e16132c26186d70e3e4fac1fa872521ea36421fac71d0a71068614080350996130c36b825f1afe48d40d08cad035301fc0d441a18e3a1b5c01a84c305023854349825f099635fc91a81a11bc200841fa863f08a245749c88931843a2dca1fac53900690a0601a84cb0dda0fd414087250a2e0ad4271871b243216448db443f80222d2c5a181450fd10a0614080350c7e1bb42658d1718060d8c10d8263139a124221bc71b2432468c8db43f5806a1bb41fa85170e490fd6385870f006a1bb426586d70ace14e4209863f08a212941fa82410bca28a4392861f0a321a3c21382f887eb159c01a86ed0a72132c387870b0c7e345c601836304363ee4131868f139a0be21f6c36313263e6a140c2b5006906962c686151b35044e31c93be815f080458040358226197c01a81a5015e0a040a980630a360fd4a73848b08264c92140c0af0dae044c32f829d034a00f456e40af834a00d408986d70a2e02bc2678281082624c41f680711ae253b21dac1950fd102be01a81130cbe146428b81a50dae00f405780b1082618fc059861f04320ed4262879d126201b40258cba876b136421f8d71208902be01a81130cbe00f46a786bf0a2e1aec0d286d717924a0c992848f1aae182430e841b261202dc07b83b5015e06744c3811918e2321c47b8059169d0ed60d281130a2e2f2432f8035264a123c20d86bb1aae1874941803d0dae095c69b8b74834b044c32f8035034a054c1da851b29ce18541ebc6d70b6d0ed608981a5099e10dc01a851705031b5c2db825b8b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd941b48929049e32c41fa83b1158232ca11ec0130382345c0e88025000614e426585951766353c11e41d1804a197c00187250e36145c6018d1700262f840e881c1047a03d423984af284a417c9f3836506d224a41b08af50e3e037211ed3e704863f84441888711ea23dc47f80e311e1074668b8c0317c2000c00981c127ce0d944948ab7086e073e2308ccc8383009400193d8824b14c453641178a6223fa001c003022e1c740b492f304ba31e208bc00302d24bcc6018c78819b37ec0b88dbe80132aac6fa81711b5d000e01280130006125423884770012033439285371491033626584c30a5a1c3c29d86d70a061aec35f871d06ce509429c9403019a09c49898bd919622a2c49540cd9212240c48086250c8a16fc13a400980060ffc012847708e211b4387865f00261b5c01e80090e4a0a742f18a490a3618ec0a781550c3e42dc62d80cd076e2af2066c271284a0efa004c03d00060ffc012847708e21c3c29d865f00261b5c28186bb0a321afc38e92f9284a09c400491bf20be010648088f711e623bc9048902801309c4004829b052a088c0278a41047d002611f88f120be045a001c01300121c9414e81a90082130c26588bf0dd214dc05d8b3d00062af42e380958b4e42947a840038026178c68181a90e4a1c3c844825d038202dc34f92b31a76353c3338c8d00050106004825d004a0024392803d1a9e004c2f1829d0e1e197c36b8041157a171c31a8097019a025424187b5051616ea066cac104e22cf402c86fe812f104c7e54041804a0024392803d1a9e004c2f1829d0e1e197c02080950906509404b921126c60a0204bc47f007a1c9437588c906bd02560e78f9306be1be2020c7250e1e197c36b804109062b04a12861b0c6a18ec375833f167a28c46958ae4808309c447b86ff0afa025a004c0250e1e004c36b86bb0a2e146435f871d06ce049404a852d0986132c29c905f008200249778b0105062ecc97d82fe80134f7436b81b31a9e1a4c13882c7120223dc4778909110e23d45c290bd047a0022020d3dd004a1c3c32f8013019a4bbc1a693cd008103369ee870f00260a547b38040812b1b5c009870f0d7e1c7435d8025024a146428b865f007a2f840668095019e31a457881d11ef60a0c5208987109a2dea04ad1c72462025400c40cd8e3a1aec35f802517c200f436b80130e1e049428c851718d2075c57881d105f63dec558898701de03347b487da824b1b5c38786bf0e3a1aec1b38651099614e482f812526262ecc3a5d2c10365049615f8c7905f62b64020cb8500820492328c2bf0e1e1afc38e86bb06ce2f8432889db11ed194615f8d6b0326194238fca390a6228d22cad2ef0cbe123c822841b01710d861b2892907ea3a4c1cb8e5a8677104c31d8452827f2fc419d8cbc801704fc005434d8c161652020c361069a199c02046ff9a6633a2051c41701450d361a68c8a87f715c402f432f88c223da103cd7f269900962b38025040e3e74009829d01763d2401393271c22004c14e80bb1e92105c45f81a91f964424a128dd4851f2b8c14780fc858304f40074281967a34ac69d4025840e097401288ed040e06a436b85b7034320148b24025840e009400986d7050214dc908863b053a0d7c0d094f707f6114c28d806b05aa117a140c2070e49037672e817d1b190096103825d004a081c46d80130bc60a02012c2b5007a081c2b381a911b6004c36b87250bc609741af86eb1a9e0b04386832f065a34141c2861f231a12ec993841d01ba00949da9108858300f41038d4f0352299c1604449921223ec48388f90d2a4072140c965190a2cf2103c6d70a2e14641408207099e133422491b90c2341dc2b8c6050c2a1132224c207099a133c14085190dae10e62199076886f2e6467b8d6e8867181430a845487b32d145c24207840e05a42b380130e3a0d9c9de43a38f1e247c1a9893c840f081c00986ff0d760a0482f85190d7e145c36b83a3098610e42258cb10e3e0f6497c892907610f6636b8013196246e41ec8019057e07cc3308c651c622d1454a43d98dae32c45c2844915d10e8e009856709c6159c009820725de0f6428b91b90dfe1c7c1d143d98e3a1aec68343a38d761c7435f8c7111ee32142308570840f004c35d86bf0e3a0a042b386ff0e3e0f64386836920be146436b83a30986132c65889290762353c271820687632d149228bfc840f1124494852d083e0ec4a7b91a302761104219806909822e14163868f1fc2187c312869d040e3fac01f43b1991a32c405b8d0319a63b246d183b11d810e8e00986bb0d7e0a042b386ff0e3e146428b86d7007a0e8c6a79425086e138e9f382be886f24a482f8503086e12548d1813b078607045c28cb31916118615488ee886f417c281844f09c632141e143d98e36299c1ec860d0c22184c28c86d70e96130c2658693086e0e9c8db94f7027601a4230474b8c1a18443098603114a11543d08069076611848c6471f8dfe159c9de46ff8ace1c7400993d706c90f0e4ad895712a60f0c4aa465992322d0452e461d98f205a22e5c49d12a5138e262844888bf00f44e14095812a5222224ccb11252291454a42818d76004c14080b900464f4c97793b1094e1c7428c86bf089204dc638896511ee0d9c64242818b960a0447684a70e3a1afc009850308be138c4b2861d190a) (ReplayFast.packedGroup 6 0x38040c28dc4844f34ac530401b844e08fc46d801b000614e44158f430de6443455e86050bc6353c20d433f850a3e1a188d4c50726532a185cc171d2e0e4c72942278036000c11386c1061608fc26684c30dae14e47a186f30c7a0afc7db8cb1125235545c2430b844e08fc360801b000650f429c83691e861bcc31e8621225624a45c28e9712b225041f98910848f096c60b8310847f000c00d86f50a76140c1239323047d091e001801b0dea14ec281803d1a9e08fa113c0030d8a089c2d48ff4844f000c362801b0dae089c26185390de650f43029320844f091c00186c5003650f417685190dea145c36281ff160246fc113828192120c2c47c424780061b1428b86d7048e1334261833f26ea129ca1e828126410cfe001801b048e130c26586c50dae1e9c6a78693067e336c29c86f30ace18f420d83a1264a02e43dd8027295d106e50c8171182a096c3338dce87430f1c477433fa46a16940fd90a4848f000c3628517003614ec28186f5287a0bb419f9375048d0cfe37a841a851b31fc64f8667192d03260648df702f635f2064c1752129006e064801b03520a7419f406f80de01ac28d401b874203240d4829d11b6000c36b834d0b2a1bbc2b3865f00361ed4560828d2879006e064829d000606a446d801b053220aa30dc90100b2241c2e48f068b8f34ac783446188c235122cac539074303240d4829d067e0e82199c3db06650e8600183a10192236c8478abd086e2cf40c984e391fe14bc47c44619ad2199c6af423f87b6092411f43a180060e8220dc3db086d032606484cd0835117e09e8c9b1752343222bc259214910e60f58fd28837032400186d7083510de7808e8b0cce3c4220dc15320ee0fee30283f58de20efe1ed8c44876309449e942998532333c0bc8d7c874344441b14361854e4d9a1a6c58b0b1253ec3d3401b80064b740a78d4f0036100c3d3433f80061c6219dc39729890cce4b28f0080af015c4584311991a340c199833b11c60cfc6918de70622374a19fc17116190cee57e833b1bd60c446eb433b92d205c40818da1170234640a14333833231ac3c0431d999e31bc5d48d7c853305cc0b88cbe85172c7c0b98171195d0a0e07986fc85031a3c34681b3095e2f2457380690d8a0bb42604149865a0d7a064c0030192052213ac2bf1f6e0d9212ec3971a99096e67f8de2849f19cc1cb8c1a849b263c51686c515c60bf2124c7cd1c0d03260648d4f002a14e401e40c98ace000c36b824d002a18f437884c309961a4c064804b08fe120c49887b481931b5c00185170a3207043888567049a447400a863d0de2130c265824f0d260b1c2968369068a14ec124825d042e43d4829829908da096c12b82e5170a2a8c609895712822e5c064895484bb0054349911d26424d4417882cf0d8a14ec12e8259218609d460a84af08e216ec56f427591fe23dc47888f516d623e212ec46d130e3054444424f8482092c30f90c30832106c23d869326420bc451686c500da115a124c0590d5a0054114932126a20bc41678249101203b460880331a62306c0f58397049d096e10b8c1f04c624542ee8f76849318f400a92830492356a127c4a1207d09362b381c10e22145c29d85030a72093423b83db049e36fc58d823e849f07040018539007a093c1ed825b1f6e0d8a12dc00323de14e4a7983a0849f094c40b424d8a72091e11f822787b608961238b190fb9074619683628383000ca1e4149a2220d7a04ad41106c901c670281711b8d015622f84c309962ecc3494013802623bc3188908804b17244834013920e23fc47e80551211000e0019323012a018c35f861d0dae000c04a806302a60ffc01284cd099e4c8c0098071029212940d0c12720ee008c7a4843282931b5c12d907680e31c7435f83ff02a6197c281853b0e1e11dc138823f094a38cc36b807104e21f941b283ff029242dc21a829b256633345e041498dae133426781530871025600192290dae00940a4865f0006054c04a851b29ce1854304829d0352292c24593e71581025600180250292054c26385171ee202520a4c003264605240d481a0834b18142db41a18dae16dc8a881a082931b5c0018153099a133c1fd80130e3a1b5c001870f00e20d9435f8e170a76009432080d108fe052469f8bd91421052600986d70006133438781531b72385c38e807106ca1afc29d8a7e81a3054c1264071a822185c2db400380e2000c012865f1f8605a204ac6d70d263d440d24071804a197c00986d700e21c7404a83ff11b6146c20992110c7614dc035814f007a187c1af8333044e089466b4095802601c438e81a9000600940a480d10806171c2f586350382130c265809483834d8c9ec835e8293197c6a78bb70c2a1222068c1d106d2004c00180710e3a178c0e080d1099642240a440d180260094001859500e20cec01e81d100260094001859500e21c742f186d701a2203c59e93e705e228c48c6831d032623e2068c03d004a000c038871d053a4f9c0684149848608f2068c65f0dae28dc56080d10c12009ca7394af029101c6001801309c601c211ec8f5120e23bc4798a3b120107460128003243101c600180250e4a14640e88539047a129412781371a9e008c03893e701a253b2127c0130382074411e80250006130c29c84a50882345c82f852d0cbe1c6c60186d727ce)) (q (ReplayFast.packedGroup 6 0x240c70486a31d1222441cb89010d723ad2478c495094e23ec82f864910422402348c4b9092a1c8c36b8f4f0b6e03bc1d4890709c6417c48088210c8a192c481919711e1045634881149263087c52b41f383e63eaa315c62b184511a62ac8468925f18a4531410d821a41ea3c8c13d0f21123e3129472836706cc247492589765322491c6c12679247e20c8b608bcf0ffc2f3407d80fa485a48ac6d929bd1e4e0728792823f150c08f490f8c8a418236fc90b11f6152c36f41879cd6378c0c38e8c91c72e2c0bb8c4c91bf3c3c0bb8e0691b700c439d874701524d2c0438f47198922ee47f8541121522c6670817f02f632ba36fc8fb12121b7c479445f9b92427c22f4371855239fa046c80102d101ce046807306ee0dc454948a5a7c6399a44dc36d292d224e67683970515223e2b9876c911749f4256445f898e326c7458d0d18ce117a3eecef525d23bba24dd23f09b10fb66398eb71d160e5c3ee877b0e9e016c7808d651d6e3a2c1f6888b006607ac24d8fd29117381c8a78d0c8c1f15cc6c48c82834b1b540d246078c1e186424944558c0e186422a439fa11e1bc426c839f0c06001c2444163910a205c3e681630f02093c278904a910b31fc6a288b11bc5213e6ac8bbb1b7d06de0db835e8e83401c3164163898e381c6868eb71d16326c99981630e81213677e8e870cce3c32415cd2b17c5026e3a8809b1cd5208e2888722902f03d4a7b448f8c2a183424740b7976202da402c5110e461c9436b870d0dd6389a400c6d921dd1f9676887528fbb3ffc0cc81451a911f363e68a0d13051f3629f854b13391eee4b1854b12a51ed651382a714c91e8e2b98f04830b3bbc0c28e728bdf022c2f747a1994a337416d8cd08f1728648bc84608f03255c2988960849f131c154824e8edb3c148d28e8c8e971aec884471f81ca237a38cceb9071e3b82388cc2f179a199c62446b982aa18d496a831680372b3c00d469fa2ce4b0499292ef0826512a339ced723ce399a305c6030c160a5a328ca2d05f1190607680eb1cf5188631f844f186e1e2c131461d92ea191c4b9897512e21894854461191e2178e2f188f6874303f41d042b985760ae404045e3920e23cca0e88f48bbb242448589070c4a50b2226c5710b6e181c30c844c836f06dc8d045dba3ae19ba28dc6230c52245a1e1c49f12a101c6038817702fa35da1d3c3c302e205dc6e640038a36000a00dcad515a5000e001801b074d174620193bf0bc1172e2018fd888bb06040be8cbe847f1174a7894ee801708fc00545c58ba217144d545978fc2288a28dc00300363ed228bc37f06c5139e7778425193d137608180892669131e0758c52898333049ef8d9488bf117c6e44435828204f468e440587d20f8c77343ed828205146a643d997320f0e6be817d1c150e9e28190b101120f0a1d0d25701010cce2538332869b245c2df8a50834b0694378406f80de322a19cd1890d250c76201937e85af365c0bd8e6a858b3004696866719450a765a2892a848f10a463f41c1867205a200dc1c100360e0c0b441858cce3ba208dc25104e903469f2890f06ae253204dc38f1ca501be2028d3505ae34a200dc01b0ace1b5c04d806f00c6133c26680d10ae2471c227406f813601bc14e801b0ace104c32f86d7048e0ffc62f851b029e0614221923f088a00f407783a1097a046a126c31d02e222c46364013a3ca004a0c2c24707fe159c23b809b0dae01bc28d814f030a06a6347868d0981061604d801b0ace1b5c126809b048e0ffc28d8155029e006c2b384770352104c32f8003205a0b141a68c11030a531416c8b84869b23cc47b890906aa3a5a162c3ed06cd091e04d81a90382000c12382c50dae471c960828506990b1604d81a9053a006c2b384130cbe12345ac83bb000640b414c890711ee23cc47f88fd1212466440084e6849b36448e285e2848f026c0d4829d0036159c2098003205a107c36b805501961a3c1628d4f048e2af41db940c848f106c50c828d1162357c6a286670025026e00d85670826026c26784c7048e11c425283a704990e8621a9307216e086452e424da646146428b8003024e007c011824c8623541c55a4247899a133c28c86d70c21074644d81931111026e00d8567013611dc23881c1094a000c888885b0a2e40b40e8898f11262224447888b09ba22ea0e8c003205a44441b1885b0a32145c36b86c50b7a2b8c0e8824715f249641ec4247a05a44441b182fd05a20b3c123865926b224a40c242478622226a04dc09b0a2e070400d85670826197c001902d0dae216c96081b3091a0e8412386c126420bac25d934e848f1b142de81d191e623dc48485cf11e1026e00d85670826032c36b81c100aa1a3c6a781d10a32145c001885b057e026a065c63f0d72132c228409b85ca1b142de82f1059e0b44888885b0d1e1ab41b484130cbe40b436b85cb0096120c32c85bb0136032c30f80810bba188431f81fd15ea24a41238e970752248c49589410b2e25622e5c48d01fa0a6402880810bba176c57a41d18382006c2b38003205a1b5c0e880550826197c1b183671f6e18fc3a58f5e8b53327c6b488b11c1916566e78d970cce37121e1c5cb0785002e73f8e411d5a371468480e100150fce1f98173180d0fce6638171196d0e8600181b31a9e0a620c2ccf91b5206146f7423f9a12) (ReplayFast.packedGroup 6 0x1dec95e82a903310f5e316900d0efa1d0c3a78747006206646e78d9703da3b441538dbb116a32fc1b8c473102d063e26d80a31432063c2ca813d020a04b43b38765201a1dec95e83710331063e2ca813d020a04b424f874080d304143c84025804a01a4288818e866700441d491b90866129a0c7cb17002216242c58bd3188a51040f6800114462a242b9818f0a6a312c3f484ef184d0c76201851308bd0b1623588ba805b2edc278850f068a140c26d802d23722f2422c910b083e417c162831d11c6471c113432f9a56314218eca1b14463c4c77a8e0d1e224ba428e862b143909262da8d2a836f1174a5340cd9ace2eec6e6402d8972423c816802d000e069426c409788ee205a012c2490a22143c012816906620cd4546892321320be2012c249012e144401284f1019a01a40db8245211e0a061ed88df050106de0128249012e14440668069066613c42de8bb70a061b54847831d17361f342a781b684930094066832e812f144401284f1019a13b40348249065e0f5c04b824487af459c5db823f11da248c8e98c3d12a623ec18e846b20950cbe034843709e2223a162c111226909262278c2b231a0b3428b40cd8a2200945db84f109da033425392eb01ea181c124807922fa3eea124c511004a2edc27880cd094e4bac07a8069005a442c1ed8f111a1a3c3c0c08e0884872e6c3f040cd8a2201a40128bb7029e0ffc02680cd01f248fc8dc8081040e093c0fe8f32840f116420f84db20be442c69587dc819b107c034802509e214445db802d09da23b40b191d3049e03320b1c4ed011903362d48d2b221642c40b1402da05a129c10392ea80571f2c6734025804a0fdc01280690a220334015802d099e0d1414083a7053214ec1eb932516f21872016c0250daa16da015c025019a133c2264025819a00940158069050200b41ed81691e020cc476f83c2805b0f6c124402b804a03342888069211e143c25c86f109b2180c31e83b9000e009c015802d0172340c121843708c21654688857d008a0404a3d8e7f03da3c1a121d1090bc207dc51740258972474c289850f0a2201a40668243048a11842ca910b177634ac012817b02d20cc47724245a21209142f042438972474c289850f0a2201a4066902d083e090c473816906620b148c79130858b10dc2308595230a2eec3c0875f058a05ec16b82a90e92471c9638c8e848701a481680252212463c0fb83670c42459c14c800b0afa0fb2012c41b004903362888069019a090c19783db188e16da197c243065e0fde47385b6865f090c28883ff02a6133c03483f7094a0cbc222845508bf17445718fba88ab116426d85a1221634ac6288dcf1c1a471c20ec7cb1a250cbe267832e87ef090c1ff84cf23720cbe22a85b68487144425c8069019a0fdc8e9824f065e144c1ff824302d210744678024883b205c23c8fb906cd0096480802517c50fde1ff8bc925d603d41ed845e865f144425c91d3049e01a406690c70485093e2f09109234609160fb8fba848712e424d84b923a6107c1ff88850b5234ac88584ad102e49f422f824f0f01058e1ff888b02c5081e37880f52659033636a85b7211e0ffc25c8513205a129c97584d900ee03d41dc85eb1f5a442c6958a6117c5028e50c841b02ee13c43b6406980d214443928015007a028c91486170d1e0d0c1af40a380d200f428785110e4a0054391858b0b12178430686150e1e431c06680a3027e12242798242827f1c3c01e851306be23b4093838525da0c44011872681471a342c585890bc2185c2c683d50a021e34051854d0e21028e40b91b90146129a066c58b0b121784511832f179d01c636b8b9a80d3208c36b813f00d2144425c85b7048a01c49988a9d0a9a24948e9808d09b22594981859d019a13c46e08a670c82081a066c7250d721bfc5a480cc80e3091441186d70b6e12e409f80690a221c3c386880529ca1c945cd86eb25da01c41fb94550bc201e420e92e312622b0220ec57d07e50fde26c839d0a9a0fdc20e8b99157d10765ca8cdf0c3e1d2c04e91d3083909164118069027e199442e933109721b5c28885b7011a13647bc85c509e2153412245c59ad6002407581ed0cce17146078da5038e1ce46ba46658dae1c3c4028b9b048515362a1854d12f1153e4b28dfd02ea3b5a103c5e1040e3ecc4b28e3f181e37f47548ed716121eca235c5430a9e2672122c84d0ce605d42be8dfc827f144c25c88230dae04fc20180690a2216dc26c83a9048a23ec998856317365154103828b89c60164427424591ee1c9447f89070c92127429f882112021ae48e986ff09c61c3c77e41b7920e23fc48588f30c8e1a844328699241504fe41186d7097201a42888f4f0b6e03bc1d4813f11f6158c8858dca827f23dc47f89070e4a192424e853f1042240435c905f0dfe138c387884c80d301a428881b709721c8c36b85b7027e158c0ea41b787fe01e410384ae827f468c25391d30e9501a625c86910a221c8c39286d70b6e3d3c04686eb09b201a499885630cbe34145cd910b25da32442358d2b0c3e3e540db8245214901a691f83a90e461b5c25c849529ee205c253806924fa417c1d9813f04e213c438d886b0c26028a09fc6d70e1e2e6c1458893027e257c4ac866510411a4628886910972140c39187250dae3d3c2db80ef0752241c47b88f12216))) (q (q (ReplayFast.packedGroup 6 0x172c82f90c71a56032a066d05f036e288c86380cb9b9e1074706407388e64bb202bc285204a11e497a9370806b18949b5812a804b002c1ff91bf0b22104c22c841f01f6136c02684ed09e2053c2798a2911a2277c21381db0b7207e401286d50c763e5402b93310d260b34039824104a211bc2db8cd9011a0b145c28b0715e62e5c0728719032a064c01a88da80e70afc69f8f3e80af015c016c2bf06ba019c1c440258016053c02688d103f213cc2dc89df07fe46fc20f859100e64cc439080cb004a14440168f3302c60612065c00b07fe16449988721029e013427980fb13be28a48df843b0d8a081a059ca2917da303462886fd0b462ae2039c4f309e2002c1ff91bf0b22104c02b82bf00ce0e2436c8b9a80cf1b5c972870d033d015e1428f3e804b16dc288905f065d002e012800b0a2222fa015c3ff0a2a0484362400b804a002c01587a707fe13348e5801100ae313c58a850d07d22dbc75d8b5680af002c01587a7004a0ffc00880370996183430a84db09e2048c26691cf083e2f4c6278b57184e03ac28684050282019a02ac5890b1634aca20402b804a002c26586050b1614442e8400b8016089c01280570a22132c0158403019500ae01280570a2612e40058403100200ac29c86d50dde04640b7816d0c26196c00e8099094e0e841af402b804a14dc1b1400b87ee00ac005932501fa009402b85110056002c26584b90806472c02a80730daa1bbc2d3818f0d2501ce29c802480ab463c122837080170094265851300ae100c01591cb0a22133429684db0a6e112c066805506ce08a412b80b301623ccc3fb8ae308be034c2f5918f00162024639829903b601cc64684a107b21cb43b283d710a6097207ec243053103c69788c4c80e7016c6398c8d03b607f40fb87f728ee002a02ac4f1176e43a48b38243047e23ea015c51100ae144c98e802500ae144420184cb019601cc01280570a2200ac20184cd00aa144c25c80f1048a3eec32d94550bb22b8c07e847f027503c6289840309b6093460a83a704b60a6451384ef0f6a1d44149828f0b7501ce01280570a2200ac20184cd00aa132c5db8073019717a42f0811306cd01ce27884b903aa03c4278837111c61a4c5cd82cd030e3c5c3da80731db101562658537236e0334a028367019618646c08054849b259419c40cd8bc218dc2e8402b8972144402b8403004a093c066802b095e129c03b80790cb65154236813b8a72132c36a86ef1ede115c2d3402b804a144c26684db083e04ec98e84c7110a32340158c1106760932015cc8d0055033628880570972009420184f1019a12bc25381d500f10336078824f0996144c266841f0c6e04ec06684a5063910d621a874f0eca33240968853020a349a09dc4cb049e1104916813a886f03d497543ed9bf24ccc64943d99a3a36846db8d851b160f94465418f83fa095c852402b831e365c63f8de301ca00aa0c7c0eb07b2063c0cc8397191200ac6f543d981d634746be8da118da4ccc1cb843687af214c09681051a3d063e3bd876510a604b40c7810518b10dc64b28e7f182623da19ccd03192e371473f83ed1c01033627984f101990a365cc8abf02fa32a2113c09311ce4f12066c24325e23bb477983dd019903c62788370819b359c7468c9d1de6382c024844481471f340664057897200941fb851100ae0ffc8e580a325d6129c06d80f508b2442c078828d011a089a146c0250996144c2668a2309b6111c2798be281e3132c8448538814712e404680250a5a144402b83ff239613341fb84b9083e417c29b84cb014603c41468bb704860ce21b8c0710e2d090e27888e304850ce682f841f0a060614a1286de851b015c1ff80250a22472c26683f70972107c82f84cb014603c426384db06e20f64277856b2136061669585a881e3442c695808d0b51028e40b8473040d015e01284cd0972061407884f107ee1db402b93250146239c19c40a388c22864051878b02061ec402c8d0880af0fdc1468025099a118407884b9030a1444681808d028200cc5db8a190146016402b83d71e0d0616012851101e22edc26684f109da0fdc04680a3030903c6012844d09d60fdc2878513099a0234078444d87ee1444012876d0b2a143c28984cd178a11821fbc511117e00921e2c853078a1daa033c0490e6e019c3ec87eb07ed111e64f8ef51dde344c05a80850eae030a222c1410f2618b41568437a01a1df4a7a43f78736467c1e443d79a2207b43338ef100923f4c1c88c1305da3b620c2c461028200cc3b6841f07ae111c0c28ecb0eda03ac1fb841f03da199c9878ef087af3444230814100660a3468183f707ae3b2a1fbc5791e0d0f5e0f686671de201247e982a91e890dc61b883d7027a00ac0c7819907ee378a0c7c77b0efa1d948069311025903c623080f101d63482078c59509b6028c42987650ef61dac3aa813d008a2864012818f03320a3421b932501e2111c0ed8185038e4d1c1f48f06886f10dc73f8ce7093a453a21bc2ad054e071c45b84a11a1100ae1f6802a87af35f421a83d686e331b463f8c6f027a04143c8876b0eca1d543bd8199055a0a9c6318c9f038e22dc1f18c5706e2324a015c1050f221d9c806862d083e4bac25380f508b200aa1fbc2ad054e0aa47068d27038e014c1f18ccf06e237e21f6c13d020a1e443b38765201a) (ReplayFast.packedGroup 6 0x3f9a065c9650195061e2de8248830b080ca5d416382f636f207ec1630af603f20b7cf2723dd05b65da877a82c703f42be8ed281fb3b6c2bf8ed481df03bc07e41498c8e12aa09fd10516bd04ee4f8834713c104e63c7896081a303444a0891106a2258207ec0fd0aee15e477b40ef8ae603ba08dc1e90ba9044e10c802e81fb3bf42bf8f0881e30ba436440ef8af615f477c40cd8af63a12058c0b10cb1032e4bf896e817b00442148423161502ce350836f0592514479040af82aa3f5a056c829040a503a051c57d0c1d01ce039817b02f233ea039cdad02fe32e2038c01107d20f746124057860e1f448f482310f7e1eac9fc401d803e0074025804d02ce0c4444440519fde4d7a016c6e50dba1b8a015c1eb2031002e5038497141d002600580090b1600ac28885cb005a014402b86ed0b12162c6958c3880af00548d840518e4a0152016c72320025102015c00900220ea42c486050b16002c1ff80fb0156164401592e52662158c01680150e661bb405e9493027e288c9358c42805b002c1ff859100565384972402b80160ffc8df80092486015c055801107521c845ed8055015616242c5802b01960144012cbbd11c100260058025005a1b54039850f0a2212e428980a300e2423c37880af048a180c304863d09e213bc885848d057e16dc0468d2b10560a14004407180e6028c005802d0a2612e4288850f0daa00943758723123e197c9988f4f0b6e533440280ef27c20ee435c80711b3203c414540a3801600b425c85110a1e01cc36a80250dde1bb429b84cd09960ec405190892216023405640afa05a12e428781a5073d02b62888d2b0b52139c2e34073805a1b54012800b015a13ac2788073015e143c28885130b6e13647b7808d0166259406686eb0e1603f41f980f320aa4dca07ec4e3109d03364b2908f272a0ee430d80271fb60fca059c6d50c7640b407e870f299a30dc22985e5082e0b547ed835f04e20ae430840af815a01cc27784f109d600b436a802500161bbc376808d0a1e144429b84cb01464224a1289651a56186c6a18dc280e702b4277853b005a00940058503015e143c2888723211e1bc481693950c0601cc2da85c6815f02b427784f109d614ec01686d5004a002c28186ef0dda16dc28785110a2614dc26583b10146422403980af04963f5c7178ead1a22357c64b8dc503ce3aea057c503015a14ec288802d0a6e002c36a850f09d61bbc26580a3211201cc37684ef004a0afc85385c680e72b2c039913b159102b608980af0016033401686d5015a16dc05984b91e9e03bc2898511004a092c7eb91a1000e5094695896515da2e12089c0ad00160afc08d9406815f00b425c80ad1e9e002c28885cb14ce0cb405981130daa144c28780af019a5394012880512ca046c15c8b9b07e6184208dc0ad097205247a74113a8f21bc2066c02d0daa02b42db80b309723d3c07794e5001600941d9863b01fa53342298417145902b60168511004a1c8c8168965015902ce01685130972144428786d5004a002c37785370dda133426583b10146422405990650e2e3d3c6c78fd7038242c44b28d2b1e0632545768dff1aba153407284dc816700b4265800b0daa143c28884b90dde028c84485370dda009415080ad144e2b2c0398ac90c8e1a842e491db0d2e0e3c31191d8815b1f3478240a384024e546d885a6812b4154144406780960a0a016c00b005a143c28885130e4a02b4051804b015e442c04a848708fe04e403340958016144c28780a30096025409c9386812b00b400585130a1e028c057910b01e6012c05685110e4a0094059847d090a019c13f80948167144439280b3257e0a02059c5110e4a132c1038538814702b401685110e4a4b941a280a30a7613c446785dc815b00b4288872525ca12e400580ad050a3cdc1c440ad805a144439292e5068a028c29d84f1218e0a642ee40a3805a144439292e5004a0d1424584f3036e0b142ee406781e6012c8918d8f271e0afc05782530166067a016c00b0a1e144c051802d09e2002c2888725004a019c467853b0e4a140c224856b0e2a046ca4e4067a18e00b4278853b0a221c94281829908921444392802d09e2002c277802509b6107c2b586d704ea046c2db822900cd00b6289850f001600b4051c04b067e4b348358112805b14443928345005a431c051402d8a221c941a2802d01471c5c3f092f10bb900b62888725004a00b429c8280805b002c28887250a26143c01284db005a03dc12892312916544c213802704024194a2683d5015a08fc066402da93a1c4c01685130a22143c26680ad036e028a09cc2b906cd044e7c380958572025207ec6612a2646aa078c70f00e20a32056c56b1736090c07840678532315421a874300ce0fb2039c49f093a2b32033c139015a0f7c24e8c6318da0f1462b402da82e15f43d1402580160ffc2c891bf0826009431d802d2662015e411902c805b1b54016827d050e187a012c02500160ffc2c8834500ae4cc439080670a76025c46785110bb9019e00583ff0b22015c012834500e60ffc2c893310e4246fc20984950542140c46780670a22172c82f8597143617b4a598fe0819714542f3406787a2196c249405780160ffc8df85910826015c390856300ce0afc7e3836480af002c1ff859101f607cc7dd802508b246fc26d80570a22)) (q (ReplayFast.packedGroup 6 0x1814026801107520ee2027c04d00220ea42b8801f0c0a1aec1fa404d803e13342968345003e013402e84950a22013c05586c50dda1c840d480e682c3019c7e9404f809e1bb400f805d0a221254296834501ce05840d4c003131614f44cb4161868a14b424a85110dda284c073c5030b12039c0e68003134226cc2c088692079039e2c48f350b163f744cf8989135a1604354869b2159013e02686c524b2013402740678282019a02ec01f0a22017400188aa80bb013402e8f2d0d89019e0a28b4280bb007c30686bb01ce017403390c70e29019e00f84030d760584288851900ce06cc2b280d082c3007c02686bb024f013c073c5890b1607f202ec04d003e1aec02e858b0b1a1444a578083002230d45d28b5717122fac0f38bc725c1034661a857918950176026801f0d76013e47286ad0d1a1a3c63e8b5717d60aac60c404d803e16242c5858d0d7e055436081fb009e01741ff81210a224024a578071009a4e0436081fb0d7e02e630b860504c600441d4858906e10176027801f0d8207ec35f8011075218542c486050b16163c2c68511295e01744cf89a1177a1e9c9e782b129261f6c2288ac9186901760089031174901362f3804d115e22a400094f900ba071c5aa404f803e1afc360804f0a220ffc2c5858d295e01c418a81fb02aa0484804800116ae1ce45c4404f8b16163400f8511295e1b0435f81fb00220ea42c48065104a013c5de8bdb133d019600f86c10d7e1e9c455401f8072019400f83b30d91019634582410072019400f86c9118e07dc47691648107010c158896c80cb007c032803900db23b446e406580ca4aa430b868f068224a400f80650d92185c302925904c1019600f86c90d8e185c30292590dda01b405583a100c901b600f86c70dda00e4364861501064f24100806c8107000401c801f0d9249641c792890b7a252c36388ed0352004401b874501064c545b2857f16cd020e29d86ed068a004401b86170d1e162c0c9836306320d0c1b4870f039a020c0b087750e76012442888ac810714b4008858b0106205429c88791026107c39787e9005a21444d6401f807205447a6868b048202e401c926f0b1206c400f826701a21af47d08a33080a0e5435e926f0b12162c4ac895b122225742df822f1745034601c815101723404090926f0d8602ac0d8801f01ce181437982670c2e1a3c068401f83620544347801f0dda0fb412a80fb03fe1c841c382c2803f0544093801f0d862b9c3ca40e7802200dc5fb8b7707a22c0c5c98bc117560f9c118804701cd02e601c8f590d16090405c803924de00442c4924f0d7a4b0c1c692a904ce4a4456b841c871b06a49378151002200dc347858b0b1e23b4376825506ce0fb400089a5109608a4804838d07b102e63458241249e1af401c86170d1e0e7c1a08423002a02e2211d26f002216249549291083a164c97b441d906e2e721cfc039249e1bb41cf928883f700441d4868d0d1616240fd8cac880b00442c48b0317262a5c5fe43f7a5920e545f743ed8c2e1814937806487b31cdc806801125764a845bf43d780220ea4302858f03f64e32068c34101a10f5613380110752185430284510b122aec5c9896b125a06ac48943d1828e2fda1c7c38f155207945c840438092010c59441a980220f941f38c28809f1a2c02782b105de06a21b9c37306fa23da1e2c7370fb20eba1dfcc410af230b21dcc6f10ae20efa0fec1fd29f50ece3dc8f4c874f051c88f43a188861dba1cfc1510d1e09543878f2c871f2aa45df438d808e01145ad438b89924c821b8cbdb138a245a1b2c0110752185430284510a710d8609e814516b90be67b382f885171a5414542fb88ee129a036c5390c7e01b205cd211017107860f08bae82f705ec0ba8d6c84fb09f417d40a18142059a1a8c4b91e9d0cee76e8edb0d5e3a7219ccb051c050cde2218d0a80f701dc03d9266865f0024001425f84be511c132432d87a213fa18ec3b709ad08fe11f8c9885b734e472382db1c2502be35f80ae853312e414c431789fe001c2694301897213620b5c8ed02d50b8636c83368403094441282012915066e09e819a85ab001c27f42b98972516427d429991da133427e429394ea29da036c4d108a101ae036806b062e2bc2147cec51df50a3610686d320690a2e2e191df1f3e123a028c37900a251b201ac2a500690a262e18a7884df1a8434a826e8177069ca0540b981721ddc05d428784220de4381428584220dac1b042838d2a1ac2097c2c9025d0a060ab833c84ff18dc13f400d89620034170427f876e4ed213ed3cf060109d6313838c84bb145c37a424f888614e2121c36f24821c1a0dbc2430c2e090c3478342834b06942b781b6849b00cc86288b883c307840f58e368493289c55384971541090e79b82cd0485091600883a91765090e4de834284831a3c3468a988403080436441d593fe27d44fb89f329aa276209dc1d502760d2c1aa89d6801733c4005423f8afe325a113c3492575086610c8391071e376210ccddd072e37920dbc1b71d0d081ea198e4b072e398a102c787004e461a101c20302ea33f2101cdf302fe332a0fcc14d25f107ce75f8e5f071639aa0b8c1f302ea05c46d541f39be205ec6ba41e98bde488c97e41d593b227fc1a789e283831e74864802e836f15ec74141a59d0e15dc740418f86f2) (q (ReplayFast.packedGroup 6 0xffc514802a803701940518083001e00441d485890b16009400a81bb024209140738b4500ce24ec49a8937125a17049348aeb03ce006a073c1bb001e07fc93e82bd1e4e039a090c015023748449e9402580ca028c04185890b1e00948a18364804b00441d4902f001e16242c5811b168a223449d8935126e1704000806716aa2e8c0128be882370184055c0af0071013e0078055009d019605b808301560054302811b0de615d4007868f0b120eb4032926f05f101962c48a3300ca101402e8910815702ac05b80830236133430286f3001e0eb400785890b16019494e92908237003c376927e81cf24a41ea40bd801e16242c589172a12293c52640ab816e028c00a800f0b12162c2f080ab017316242c781be816f020c03080b1801e1c92055c00f0c2e18141309001179e2ff45d18a3f045e2432051c08300c2003c45f4083801e1f3a032d2c907ee2f0a00dc01118621c7c5894019848a003c00883a90b12162c55d801917fa006c5684061801e49fa026d25b136100865fd80110b1231245888ad71741007e30b85890c0a098c5578916803300445c9859317f9003e00788ed0032008446e400f807a013400c801f00424abc0078b450d76018438e927280c3008400c92af001e14b45a282a10b12162c49a8937127a491453e8938809b006401094fc80572d144958bff07262faa012c1e71a49008600c801f0d7e055436081ff24de00841ff80fb0242179c5258011075216242c58bdb00490086010801f0d7e2362010c01f099a006401092af001e007c35f802b1255010e008858917fe313c58a8ad7174900ae5ff8b5705ba2e92010c019003e1afc3608155004200ac026801107524abc00785890086179c5ed88a88087181437985890b160f54027804306a628fc3c7834c8057007c01080190d821afc007802a80430064007860500220ea430a802108a20c4c7d040218032007c957800f0d7e07fc3608f891e4e0082026c1ff291500ae95786050d1e23ac010c6050de600441d4858917fe2d5c5d28bdb14de0b745424019801e01349598011075200640108433083e007c2c5858d00ca1aec05b802b24ee23b4288800106c21fa4a578b7d00c22d8a032c00f009a4acc00c8011075200842b8843301f2007c30286170d161b1492c8261053a054c0d0404d803e055400c8011075200842b8843301f2003c30286170d1649bc13081a1005700f4010c01f099a00640108443001e185c3028265003e013435d858f0b1206fc00883a9005602dc000841f0b1616345a2806725a21fa4a57924518490136007802b0c2e181400c80210886099400f85890b1e1b14a6784cd0c0a4acc30b8265168a0f1c51e402b801e185c30280190042110c132801f0d7e1b0402640218032107c007801f00220ea42c4858b0b1e16340008245099a4b44a57802b00ca4acc05186bb016e020c5a281bf00422734058896d01fe51ec21f40a3801e007c266806525660a742c4858b03fa1b12041c6ad002200dc922888d1bd22fa2027c011075216245ed89a08033013c01e800f0b12163c041801f009e003c00c86bb0146003c30286f907b5028e30b860504c200441d4858917f22f2c6218b9f2a063282041c1bf037a01ec70a404f803e003c02783ff0b12163c04181bf23963852041c01f00321afc00784cd25660a72027c01f099a007c00c86bb00220ea4000800f0d7e4acc2c4858b0b1e163405b92d10a3252bc02781bf037a07c470a807712da45d400883a9205e47d499280230106004401b8160810704dc188404f803e006435d86bf001e2d14021c92d1272491424f8c3080330fec00c84cd003d006600c801f0d8a010c1ff8605001e185c5e4804e80bb08bc1198afa809f0994026c3d70171010e00c80650d89006600f86c1024d003e00f801107521444026800f0156054c021857108660ffc128801903fe4c8c46e40438b16163400f8511295e003c0419243009a004430a83b100861afc35d876100e2013c02e80150e3a0afc58e8aad0aca30bc5888be718924adc3c4405d803e0134007804324860ec435d876107b6013e0088589185a2e7c6218b0f0b2610944b54043809a0fea015c01107ba0f9460e400f815600441d4804d001e013c00f83ff066612942888153014600ac3458043002a0682021c721000626cc2988996801f007c288804f07fe162c2c694af01461aec03886bf005600441d485890c0a163c9758bc9086e01dc06d804300ba00549c6838f001e25444ac895b12ba10a42df8b12801f00440ca800f061d028e015801f009e0ffc026858b0b1a1444a578011006e0ea42c486050de2028c3628155024207ec5d383db083e0004613930f032a4012051c01f0a221b04051841f0b161634a579259071e309c008803700024c3c0a28bea8147013430286f100bb0f6c015c04d0b16163400f8511295e1ab4008803718422f2c000804907ba028c35f923300562f92027c04d00220ea42b8805d169201740278011075240bc000804d0b16163400f8511295e1ab401b85890b1e30845e58ac5188601240f680a30d7e2f940a2811b056e4d4c5cf40a3809a311202ec04f000201342c5858d003e1444a57805d0d7e48cc91d80a3017a143400883b5148d028e00f805d0d7e01349198011075215c4288932507b606cc38e8565014502ae026803c80bb) (ReplayFast.packedGroup 6 0xf84024812301b2378c4768d450afe39fc8348ce702fe39ac17690c71ca6397c16c80bd1a4903b607680e501be39fc63f908d19cd036602d84f517ae05d40158e6a817b0bdc0f0405b81b239fc02d84770462413a02dc0471d0a036473f80ff264602f409b814d1ca63514019812300b6339c06f817302fe378c73582f703c2064ca5c82d9218e397a07fc3e707c239cc73b839d22ed0366023857f1d0902f65eb80bc808f05040a282271cd6394c98292dd09e2378c01180ff02120bdc0b98d451c6e07846738047045e050c06c823190b615b20a1c477090639fc73b83df028508be06d80ed01a611dc73f4227828239ac0a78bd71d1a05dc6f1911909da00aa0a2c14105da39aa0a0c1750306378c9828e8c82472f5c0a38145027a05047428e531b2e048c6a2422581a2339a10ecbd701a1080e112833119e9035610180d512c1080e1a5834f1255080611389a883ff02e457041df89d6000a0cdcf3d1e360d2c2ab936c8033193c2c3840d0da618c41068cf3051a47f4433851f0dcd003600c850305920d1c2fe87ab0d320c1c00685f4823f14c408f418d8e3a447204ed0bb013a03620acc559081a195c05f910f04220ddc0ac86850f821f0c3e280eb0f3e1fe43bc84b704f611a486a818d03be0f7c0cd403b804e027c1e9803b09f209c2027c6a3009d07f625c85110f8e07ee47684fe83f314c41a5905d0a4907de25c92110a6e0cbc3ef84d483e31c74a1e41e783ce0e5c63b41eb8a5e26720f3cc75072232020f2c997136a241440689488227087408941cd887a10c405941c7a826253a0b3c09f01e6059a0dec37928be19f47cc40358c9600d204ec09d016500060008350837700041c541b380020b8202fc00100bd06c600081f8811b000404641a9800220020cfc001033d06960008258834300046c34161800216da0a9c001167105460008a6a82730004590412f80022322093c00105d1048e000931e8243000448a411b800221aa08cc0011f71027e000809e821f00048e2410b80020a4207dc001260d03e6000907681e7000408c40f180024c82073c00121e1034600091c6818f00048d440bd8002472205cc001021d02de0008f9a8167000430f40b180021a4a055c62528c1028e000920c812b06448f7408387360f2203fc409075612643f687f308cd01ee481855b132901de33a91de80e3299c99882b880db01b44aa88fd0ac225da036c55f1f4623ea030c0610a8d019e14c904680cb042c89940638002054483b40618ab6157c4c2405d9f6e47ba02ac00101e60252029c6450b5901461f9833f02e1013e2c385c3025d01361d18138808723cc484835511ed00f600080f0807700ec0c182028077080c0bb8181198500e601b889b06f6250201bc8f706de23d2015c00105e500960008f36804300043d7401f8caa0a1a00ec65500a1006e28181a4801f0e5c0074019868e02ca00ac62714b5004606f8bac801f07ac93a400595e21942000c01d001e4004000800500220ea400a8571086603e400c83ff083e006c007801f02a6018c04081db0ae6020c624925509e230946d38b6c803f001401e4015802a003c800401580360064002803d003e0084000800f00c6004400a8b13085222742b98c490ec249542788bcf00e22db452982c0802b00549c940218032001400d830d162e0f6a00fc01b0106234a00ac01507b5006e00c8005001e004401b83a9000200f40a9808318860fa400d841f0ae210cc1ff806301f220cc26d80811706076c00f8b69008a04f48378068803f136c002801109e2048c3c68c41184202449748463165d006e0028019007a054c00d83ff0ec20084002801b0032020c621801f004a01dc97540258b12163c0de402181f201ec040401f800a00441d49503003d006e00c8005185a020c621800f002216242c583bf24aa006c24b8425161e4c94593897d130217044bd401b800a310c007877e803300ec002c01d0032001401280150036003c59582be800b009400d86ed002a00ac2ba80050106006400883a90c0a163c010938d00fe01dc92f402b800a00649444005899a0012010c6170c0a09942c48a330042101402e891700220d6c2bb8c0a804b02c400dc005003213346258577187d0016002801b004a028c05b8015037600e45a2800f005500e630280ab0de5006e00285890b1e450c0518025001e00441d4858b00724e242ba8aef00862d1449a8937127622342e0801a8087185c3478341001e07fc7c28929255100e600c8015049e003c39280d0804b003c5a38038800b185c2c486050106028c0128265000202e4519840500ba02f402e8ba316aa2c4c51f81e5000a05048bd8b24804b009400780431ba202e2021c0a30106006400786170c0a09842ba9001189215e461840258106018200dcbfd17d22e8c5aa8b870002019c0f3824c8033028c0418065001e006400d8015037615d47d0900117fa2e8c92380c71625006e00d8083004a003c2668725001e015402640258106003c392926f009d006600d806500da028c30280b70de6019400a808303fe046c0dd800f20024edc15f83ad00322e8c5898c09166609ac11a817f00a5006e051808300ca003c00d8025002a06ec2ba8fa1168a00ae800890d17fa2e8c11a8b12804b003c392801b00ca028c0418025255e0c4c021402581f616242c791430072))))) (q (q (q (ReplayFast.packedGroup 6 0x1b54035800105a212e4462870b0dd60d142b180a309b6425c865810d00ca23b484b84b909fe0bfc7fc8f7907e2075c516809d007601a64fd89d306d627ba032c9b101fa129c8d183f903820edc0e68591044617ac19d8065154e2acc4fd8a8f11ae056452f40658af6081a02dc5ab0de1012e25c8316808f05ac3e340458e3a1c5a019c157036d00c6288800280473fa40eb8f170cba074c11183cf145e28b409a911a8023008c6f180110a5a011a008ce8b00223a142668d45006239fc0198c7f01ca132c73983e5084a07742bc87fd1d1a01942b3856908b2000c25140318046378c0088e8517ae00c46cb92f309da0114025802b0135012e0088e850062365c0118de325e613b45eb8126808b0044742805b009613346a2803318fe03940228cef1ffd00c60088e85009613346a2803318fe0394022814500b60044742804b099a35140198c7f024601140348e5f00623a3404084db09ca151473b917302a90206080812d100e1d9c1a98ac680630044742804507fe012c2668d4500b600cc63f80e5019a00c4673406980223a140118de30096130c046405b80223a1420f805b086e339a02dc04b006631fc0118de300223a14022805b1b2e4c14979811123823a3426d8e7708c64cac3a987d7016a03fa02dc03318fe02140088e85009613346a2852d092a03940228bd517a2132c8c28bb9014e39cc3ac863308421d3c06188b50a8a3e04a424031810a02a401887468097008c04c40338046378c5eb80f3226900c63b4929a80472f5c01180e501be01a2011c0111d0a008c01984cf1ce63a2c02285731486012c74683ff0ad200c4001906d1792091c503403180223a1401180331d1600c467380450ae63a3402593230ad2365c001805b03d211642b3405b8a6228aa025c0331d1615cc74680111d0a008c2678e730062339c0458123008a136c27884ef1b2e39dc082812d22d20e6c1ee87670a5e41ca019c0111d0a133401140318046004474284cd187a004474283ff019a3a3426680d8804700447428123008a3514019810322f21d643af874f0eca1dc40118e8b00623a343d8857919ce39fc02580f507fe1e5c2398e77239631fc043815f0a7a04245dc8081029e365a018cd450206011469791790eb21d3c3b2877100461d7c3a4803317ae00c473f806500b6021c0458069844a31fa02dc123008a016c6738567090639dc0c5813d1b2e1e1417680bc80cb0044742804509b613c40a1405b80223a14022891d018639dc22c9376806314ec74580111d0a01145e8849507fe1604066881d1036339c7d887bd0116030c45b815d02be11647f6836b114e0cdc343946d046e31fa011c0111d0a0114521857307fe3a340668ce70116030c22c856709e20502008c05b002215ec74593810299004600880310046140c022830b0d8e27f2008cc7f0afe39fc09b80651a8a01148348ce7010a01a40a180230246011417682ef1cd607cc71b8273002101a626d94d902d90196011804500ca378c7ac830b11ed01960ab805b80620114483813701da0592018c0231cbe01140328507006235145dc8d9705da394c16c88f28063011447e84b90af63a2c01180651cbe04dc0918bd711da365c018810500d21d9c3b2900d0ee61dec02d8c7f012206640dd830a80b703941008f728063378c01281688047048c022805b004631fc01880e502e6221c47689070a0e142c6cb8131024601143b587650e7a1dec0ed81990612454472941739a8a016c0228887120e141c28588fd09722ee46cb817322f202346f14173804631fc0728031026e048c0228bd70ebe1d6c39e877d03320c240108e52804705cc02d8503008a241c2bf857b1cfe3a2c13491cb0046100483d8a5482e7016c2818045120e15fc2838e7f11fa48fc823405b826e05cc02d809181be339c048822e82e731fc072805b80b60596022857b1d1615fc73f81370a062f5c0b288fd244a412425c802100c6135c27f843b08e230ea0b2c57f1cfe378c09b84db02ca3514476816d9b2e13849c28e7682cb04dc02291790eb21d3c2b3845908ee453c673405b82ae04dc29d8503008a016c046852d0afe12c436188ff0a4e16f44088671120905561028ce6829b15fc73f414582da3ffa0a1cbb91b2d05066cb813d827a454a09bc5771d19042602481db0e7a0f841ee8e8501ff132c73940d98ae63a2a066c4770f2d02666f180479d16016c2b98e8d260a011c6cb406583e623da02dc0cd1d15011e0238f591a8a011491c4047808e016c863830a80b7011447b4047808a026c47b4045808e096c6968d9702fa3a348348c3d008e34b45eb80d9008e365c12d8d2d02fa3a340328d4502020b5c07f90691cfe016c04c822f008a04dc747810928f504de023825b1a5a01946a280ff008e34b412d8d9702fa3a348348e7f024604042bf8e8502aa1b0451284cb1cee1d8c739410983c60bac71b40ff9ca6011c12d8d2d01fe365c0be8e8d20d239fc02d8099045e011416b81230afe08745218e8518fe3a2c26690c71a8a397c459875f0e92464439e8e1903c207bc0ce88771d1e167c11492a11ce503fe5eb803101b3034463f405b87d60f7c1f28e851cee39cc24184ef2141011e0238e8d030205dc0c18ce71bc639ac476811105da02646a28e5302ca0cc472f830b05b224aa023c0ed008e3a1402d84f91cee) (ReplayFast.packedGroup 6 0x1e2035c8ff11ee47bc153864b0dae077c25d84b9097a23f42b3850705be197c47c863b205a484486980b3068a02ec06688f511de0afc1b5806b0e55034e48386d711fe4f9c25c88fd05be23e431d90d30166087c111808e819f0aa48d880108047074401140cd83a2044a065c1d1036d03260e88152817f074408d40bd83a228b205dc1d1137902e60e884be816b07441d240af83a22462047c1d10f3900be0e8802e806723bc15191ee800b136c36d81d50d3a416c26d853106aa1b8c433880b011e055c503869d0a620d5437188671e7a21b44138f231412202ca438a03108a17fc05a85f70be221bc41a84b30d9a1b6c05780330e1e44844f282c927e2281478b8fe9232e075c1e682230d7a001205ac65f0e360da41918fc313c9023e46a85290816259a019c0af0e1e158c29d8531170a154c43788350c4a197c04780330c9602d4a0d866f03aa04640e740b58cbe02bc5c285630e1e023c01985310aa621bc3cc849f016a27d44b383550b9e04642de89c10b0608e405d8a14816b0b34298855310ce202c14088d480670744298855310ce202c4e7803311a9023e8f780af170a158c387813b0a62154c4338f3d08b2023c97388f6811f000c298855310ce202c43788350f3e189436b89e3118627a415385cf2836049442288d5032a16f425089e50bfe023c0ab80b5036202e482f89ec817316f432585bf0b9a251c949880f038609da05ac5bd0d9102be32f92e51f6a444c42d8715000614ec1b4813b015e2e1405a89d5138e27244e786250a621a7425988cd0bfe07e205ac0b513c627c481b83030d8d02d622c88550f821f0c7f7879f102621cc6d98a1713fe367483382850022282c8b986cb01ee129411f40af943a27ac4e8910313b902b632385da8153188c8a440a79e6a1c0204ec48f0f4a0ca204dc64928c9026629f8fec812f00c4048c71d0d8d021e38e86c280fb02fc03e40858546246a040c5d323dd006e00d8e810ae63a0a03ed4ad0f4a1924204849908cd01ae1548629041a15f433788410f7a505436887bd1072148419340658c8a1274a158fc080af1f0443e915480a31504408887d0312149201ecf3d06321b6c09d86fb11ee23fc01b819b26da3ef447d8a131f8a01ea00ac7c10f7e20bc4138f8a801323b40b084fc800f00ec29b80a30a761b5400486ed000e1c8c1d68563094e002c0658171004223b468a8c0f172e24ac6f682d91bcd002e253800b11f6241447a88ff11f223cc47b8649068e3af46f6839106420052003c03b00121ba405184b90daa039c28887b70e3a15ac00380510d92168c181802125aa429427f803d0906120423d8271166a47bc48288f511e64e6447b405180121c7401d8537014614ec2de8057120a242c47c849f0c4e014202bc0090e3a00ec051853b0a6e064c4b18957172e250409f8950807b1b541c4866321ea1064032402792c6255c4068940800f002438e856b0a221b54073803b0dd21bb429b80a30a7612e400388ed007a4b442de91f907fa009c17a8fbb1fee2b7c99b825f1252079428d80410326258c1e1805180720612003c5110daa14dc25c84ff065a001c96880f900fa16cc3644009807614dc25c86d500ae00247a180510a2241240ff802105aa4b42028c03b0146015c004910d12521bcc3018f430a6e01ac2b18715094e0da43c188ab09e213bc2878965047a4dfc028841a80d724a40f28def038e2e5c01c81930479015e25c86d501610026051803b06be14dc25c86d5001214443db9049244a07fc26b802109fe0e7461d8007090211ec4f38b308013028c1af83450daa0024172802124fa01ac02b856310b647bc06b827100f1015e051853b0ad6032402b40098076028c1af83450a6e14ec25c88ab001203a4040856300ae064c02d4057858e12e436a8057118a0b445a64081894e0ce457b8b9700d2064c5cb40798bc62412034c907060e23ca032c389009628b202dc96312ae25043e4895080af242c47a801d23dd012e07d80ce807712e402d9097219600ec31d863500ad00ee02d90cb009600ec2b580a30daa1bc439180b90f6e0d7c0fe8481079611ec08980b280b700ec28894dd0096028c18f404b8096144401d942e80974d8c908804a80af001c0fd403b807648449b180570097432c476804a80af00ec9b186f50e3a13bc287937f0ac6484425386f90c06464c05188ab030e25944948ec88077028c01d870f06fd00ee1a280010ac612e436a805b0dd61c7438588c505a201ac01d832f212e432c086805700ca0bd427f8ff91ef20fc42d88a2d232e03ec04e8069094e16441db935900f227244ec89bf13f231845434079840e15ec0564069a12e12e427f8f792772012c005947f0b46092c37f88f680cb432c47682fe80af1b542b1800100b61c74385803b065e432c086806b0dd623b425c84ff05fe09c47fc809d021628b201dc05b0e3a1b5400082d10972231438586eb0ac6028c01d84f109de0194034890505fe26c4035827122ce025c04e813902164ee40b8826b1e2e034c1498249143e01e418381e704323a7c7238057010e0aca034c6d524fa02bc173808104e22412032c03b09e21b5402d870b0e3a1bac00085630146019493e80af05ce020414a827100d1020604e815101a5019601d84f100b61c744d880a312ba24140bd836d060e29c201dc05b0e3a)) (q (ReplayFast.packedGroup 6 0x2c2006c63d000a241c391800d0ded003e002890b0c8e00ac87a8407045223cc00d88f5059209ac36a8883110e23dc01b83470486015c38387f10ff220d443d88790f561ef419185f3006623ec08788f900b2518c8f5842b1676003c65389008067191c383887f0e621274233846528a6026c07092cb07c2051c15690dc805b00144858647003623d447986d5054223dc01b834700ae1c1c41a887928c61ef447c8323021e17cc04d88fa805700ac31e852d0df2001448589050cba240c35386430cc623ec2a5870110f21ef443e88350ff21274479801b11ea0b241358883110e0d1447b803714b20c8c8b085ff042a084c04d87fb08ca0abc47f92cb0782056c394402b800a242c482865d12061a9c321866311f6006c47a826b11e6220c47b80370a961c0443f8731093a514c0a388790f7a21f441a87f905920d1c191819722c217fc10a809b28e61fec23280c1055a1f9200dc01b11de0d74793401b91ee006c11481910082241200dc005121618d41c08025032244841698903023a02d4162864d025e1c0448288fb10fa18a415493d4802f0644481400d800a242c35088f306ba23dc47a80370019004e07388fc8017045c36d88f30086438a002c0050056010a002c8f7120a00b4005870f000a23bc01589090e4a005c0188012802f0e1c0054013855247bc15f801b0a5a2b0c01a400b8056242400288ef0c62002c47f85310dca21bc3cc92190ac623f4433880b108a17fca5f84110bee049447c8883110e005c48180330026240448288f7055206549b49221277612842e6916a802742cc00940338d361a5448090b3120d005e00592190ac623f447f802b121214c400288ef0c621b94433880b108a17dc4378835024a23e425986ab002e228c480905f0b7a241400cd1ff11ed005e00592190ac623f40158909000a23bc31888ff0a621b9429d886710162114208840f0966149c00b82c911e5005e0838883110e005c16588f2801700ac484800511de18c43668883110e23ec0058903006614ec47f853123e6103437286790cfe1a1c25a84b710de219c00c93fb1016083c10580170a5100ce005890311f600ac484800511de18c438d8661120a47bc10482a500ca23fa005ca670a7623ec0158909000a23bc31886cd11e63cc4433880b11fe14c48f9840d167e1a0c29491ef02ae0d9c9ed88f5041a1cd43248904800b0014015890911e623dc482919910ce202c1c180cb0146055c47e88ff0a622352002c8f70056242401991ef11e61a7448286e110ce202c1b186610dae4f9c1c3853b000a158c47f8169001623ec2988099018e12c420b8415017d00169f3853b0056242436b88fd0266043c00288fe809f02bc063404b883e127c2158539295500ce47a88ff005624244418887009d00b601589090dae220c443802d0cbe23fc47b804b082600cc05b810f11ea47bc027c0e3120900ce015802d0cbe012c027841f171a242447b88ff0a62158c47e845911de18c441e886f10ce1e643cf880b108a17fc2fb885b0f0a47bc019836904f1013e47b890902760d5c08c88ee80972e34016802b1212158c47e88ff0a760014479402d8096015402785bd0056242436b84b911fe14c401690490a22018c968831d075201a2016c02b121223fc298804f0b7a23ec483802d11ee23cc02194a5225a19fc433880b013100b60158909171a23fc298853b10b23ec439780430059015602785bd11f62e3429d802b12121b5c441888711f2015447e853911fe536c809905929d62c8c25488590022036c0a3806b120e1a5428586b3072e10e2035d04900c61f1a02acb8d11f6013c2de853b00aa23fa034c4df1201015601589090c5e405c408883527ea2412027c02b1212013c47c88fb0a72129ca6d404f91f600ac484905f1202013c47e922511fe241ca4f886f106a4fdc482404f89b6012e2b38b8c8057241436b8091012e012c483863d009e141c47e802b0e16059c003402b8122241c027850711fa140c03586d709fa23b40158070809f024403586d701620154027890314ce01a42de82f1101d01a602a804f1206299c1b48091120e23dc47980690d6e217c42c88350f7a01e402c88f90bda189c153866923de17e47e3832311e901e6048806b0dae013c4818a6701e223dc03481f711fa000c47f853d1d5d013e0488907009623dc2e186a300f2217c41a8a7911f207dc29b88fd291a23fc25988f511e61b4402740799e4223ca02ac091120e14ec03c805911f202cc02a8903106a0a2203cc0970e160244035804b0a6e4844a46808d00f2001c8f790d321e902ce04b870b0a760244483805911f2015413a88fb0ac61ea202ac81d09c61602025c09100d6241c47b86d711de18a415480b311ea0d24479806906be01e43d685990fa247bc0d3890106d219847ca93ad283e18d40d081b9016203340eb8f17073a02f4025822302a2015414f40cd9fb241fc72240b3812201ac012409791ee025c06788ee812f024442d942700f247ba048c8f70e3a022404881df018a1b1c8f78303054e004415f818d11ea4e6447940918e3a23dc36b80b1058e025c30186610de647bc1a2832f054e02440088303057e15440c688f4812f1b5c058871d012e0b9438a406b80d61984069406b920e01ac47f88f723de0a9c25c88fd0006141c16f853d11f23a0c29b82bf291a) (q (ReplayFast.packedGroup 6 0xcbc043874d0b7a14ec4ab86d1003a20443fc8835209a19b478f826d00ba008c2b3401d92ae14ec2948b5102ae001a00bc52d00f601b4204864900d6258c3dd8017128200e41068211042a007c00e831b15b500e6367852d1e3e024200fc9630812189c4a0801f041a085400e803900ad007620486270fe220d421791eb240e026a00bc6cf0b0a1024324862701221fc441a8f1f002e10bc04d835d0456244200bc01d002e2442048c05112ad005e20486490ff220d400b808f9e7247ba00ec01d041205ba03dc06100f61eec20f806b094e15ac047401d8d9e10243248627112e20e443e88411f4652ec7ee8fcf12aa0da400e895a811f3c14374808b96923bf203dc71d0c7a01ec0628081002101ee38e91b080f320d4005407182ea03f2027c031009d01b6002819312a501ae20f896480d346647c7806280cb028c02a400b8cd2506c00540638c8e00141ba856127661c244c289790c8e00141ba87070a763ef422d807a80c3064c00240598a6a09bc24f86270c8e206441f85810cde19a41f7814701d607b488f4055800a064c4aa404f9f9223b486540438aaa5302020d361001b00f4a4691210146003402091ef03260d144ae8911125625544b1864706fa0824314870910fa1e6441a9051047225640d390d1211d0106020895d224252340404041a2425234040948d2242246c1518926807b0e0c0654037902221f47d38526806b003c0284033892e218c40f858080571a54283802a805b129c3928f048057151480e402382d2001a00dc933060e266200cc19312c5005e41a87f10c4e10bc33780a5054243e2009c71d2219003e297840b093e2cea005c5bd232e47ba002c8f3001a242400580051216241400c91ef002623bc33d88f5059a1b6400b85bd001e21bc3cc83590f3608e448081a723aa13142d24019802e16f400d4017800a242c0068909001621bc41a8905002623bc3238018801f001448589050c8e0034484801311de002c4378835001e16f400c400f802e003c481800d121200144858905002623bc00d91ef11e61a743cd890123ee0c0c47b83730fa5006e007801a802f003448480051216241400588671e36241c4238061000a242c482800d1212002c4338f1b120e13dc1b48847001e240c323801311de18c44378835002e007601191ee802f003c481800d12120014482801311de002c4378835005624ba007c00d1212002c4338f1b000a242c0078fdc8027005c8f7801311ea0034484800b10ce3c6c002803d1215005e00988f5002e0034484800b10ce3cf478d886f000a242c1bc89050c4a06f49028681031e148c47f4013920a0b3401688f70db20034484800b10ce3c6c002890b003a07248f794310d52004a00ec02d003a23dc10d8017001a242400588671e3621bc4179027000a242c481811d1f7a50c41b491ef0066240431c82cd0db247541698343000a02d409792f0806716fc7d493ab0386069c3058262805b0034484800b10ce3c6c4378835000a242c150802d120619347de83692742092c48286250cd616f42df91a1120100b604a88f70db20034484800b10ce3c6c002890b28621aa41668012803b0014485800d121200748f7800b10ce3c6c47b9431023a005c002890b001a242400588671e3623dca1886a911fa21bc41a8905267e00ae2de910b25e1007636c80d1002e0034484800b10ce3c6c437882f000a242c166819107023c9c8908903023a095c1288093120a4eb414a945d038601b47d480b923aa240200bc00d1212002c4338f3d1e360014485801711ea23dc09d936c802f003448480051216002c4338f1b002e47bc88088f6802f003448480051216002c4338f1b1fba005a006c005001a242c47991ef005a23ec2a588f7003a23d401988ef06e63cec43e8835005500ce002890b005a23ec2a588f7001a47bc1b98f3b10f6200c43e879f11e6007447a865506a60a8c81581cb03860c0c05182cd004a23f417e84b10d5223fc09486890af613a2016c00d23de23cc002890b001e00b447a88f7003b0b241a3801c805b003c22c8005121600348f7865511e6220c44388f706e61c1c43e87990f3e00b40ab803311de4e941a982a3205621d448081cb0386022c0ca819706060c1406182cd004a1d4c17e8a8d097a1d7439d88ed279623f42b491790a0a3582019c21b06ba480a016c005121600348f78655001e23dc1b9870710f23ec443e88350f3e1e6422c88f3005623bc1048353054621d401284b111fe515c29591730be208ea015c005121600348f7865506ba484448288f9054e518a006c005058a003447b401ba32e240a006c00d11de006c47a88f3000a242c1b781ad1fde2204a5d8904801b003c0068904801f0014162400d805a003c296800d003623d4002890b006e23cc47b86470e0e21e43de83230be621ec1a38057106a20bc813802b21ea085c31e86d500663fa414d829712061a7c08586a7008229ea019c52d0c7a1be400d88f5000a242c01b88f311ee1ef419185f3005643d436a803314f6069c01a8151008219d4353890326ca465c87f8900808300ac479801b11ea0b2436a804101620b44167804f09c50106002890b0d9e12c4047814b036a240201ac6d5000a242c0e18f7705e2075c17580b1120616bc2de9235098a1b22019c02b0c7a1b5434f825701f6513c9d682f1011e) (ReplayFast.packedGroup 6 0x4a003c1f1000e0112005c00312bd0026001895f0e3a063400840038032001445580030326003400281930032000c45586992986150c9f391ef0c96002422d93d912b6250435185c3059243ec19584b10029002636a800b12a2484429b84b9065e002426a400d8ac6002c4a884b9004604840034003800a064c024800500321a64001863b0a6e48444aa85070d4a152435a88570fce255c2748035025225040128383001a31e41698115016a06cc0fa81d8806b1b4401a400392aa0124455801900061ab400286990daa141c35285490d6a218439883c30b0214b4025927924fa12bc77d80ef0e1e00840b180fc80973abc758870f1d363a9417d817f19d50126002830712aa1524352850700321ab418188ab0d32177c4ab86d10092215c3f384e9025231e44a08035859200d2024d2130d6247944ac401980920064500804980c20014024805b2936009a024c05d000a012432686550087064c021404990ca21ec35080490d32209c35a850700c9012635683070092219443c8fb101462d44a2d89508093193432a8043a3de06444ad40418016254201cc2cd008100d640584b3008617ec39f40338cc23e4a018c8a5030605fc672402d80520322015c52f0816191c01a401f8c4a1034324853f091e127404d948708ce11942c081ed01c20f8c1d3401d881614bc24f941900a100467db8010801f003c0124011857e004400bd1ef0102021400b401b86ce3c9a00bc08112b9003e1c180bb1e5d002e313806b00da192400780170036002c00e89b9133a258c34a853329ae243c4378079135d00763ea895700d224ca005c6490c4e26ec4db899b0d4252dc43e88350cd2170c4d6800b12c1006e00b800f00da1924035801b003a140c288801f0a9614d405386752039007e36684090c92189c17189910a8a00cc015901d0b021c144d783bb0cee20742de90a70c021fe441a808e803b006c00b800f00da01ac00e801e80571024324862708ca02743fa87f30b7a1fbc397883f075610bc0d786e50cde0ea44d38233246a248200fc2e3003e21bc2a9893e803f192431388350cd216f4534401d803601b4035801d0c4e157435480ad1f4621f441a80ab03da102432487f908ce038423283bd00921fc421688790e5e14d405381af075614241e2401d80aa006c25c806d001e005c3ea84090c4e107c3e683db1142227c02580590fe23c6c43780771075006e0078017083e129c036806b003600743908f00803b003c20f83da803726ec390852d0d9e30cc0318960802f003c036806b0036005c20f84a70a720f6c00e8efc802f005c00d841f001e14e4027401d8a8a015200dc01700d601b4007841f094e159c29d80310c92107c25c80050a720f6c26a84d311da0ea46df817900fd005e00d800f002e01b4324806b136e14ec20f84a7000a14e41ed899929b6404c38787f51ea9006e20f84a7002e003c036806b003647bc00e84090c4e107c01589ad0b864fd441a801e8057198429d82750812107c00fc81d102214ec002853907b6266c78085810a521c3c2818070803b14ec03684090c9201ac3138695005614d486c901d051621bc28587f10ff220d49b7846527ee020c3f183ae8037005c007806d00d6006c366853b083e14d486c81c510de0e6402b401b800a005c29d800f00da01f44b04017801e531c00d800f00da01ac00b87250112257a00bc627002e140c00e85c30d464fd4421882705061ac434c893c803b26b4a758994802f102432490cd0776005c4d690d910de1fe4232853f1329005e35180168037107c253806d00d6000c00d80550a8a141c77c401b883e003c036806b131a151401640178c4e170c02987ff27e9003e00f806d00d6005c00e800f0b36017c02a800f0b9219249fb8843104e212439888210752006c01c8066803714b428186b70b0214fc00d895680bf007c036806b002e0074007864910420ea436a807b212e0c04289805e80f70074035801f00da005c007859b00a9003e02e800f00c22562007c52f0a7e1024324841f26c6003c408881d013214a42c084b102ae140c03085df000e14bc29f84090c9213ec1dd84650fea1fbc1d583a900cd01760308956803f005c8e8401d80ba0074376852d002e01b4035841f094e01ec4af8089003e159a03dc9b90d9e30cc031895e80bb0074376806d00d6107c03084a700ba107c253806b0f76021a02ec6ed0a5a0d14197828f0a0e25544ab853f1e0a01ec02e406380c6152c0c9805710f9021e2b58f0480f7001c25c81a880bb008c02a40398146008a00ec061002e01ac20f8039003a129c045401d883e177c00e803a807301b429f8956802f01ac20f807b002e1bc438e84a70f9a00e45a4856b1df900e6036801700f61bc438e87cd0c9201ac01c806310fa21e43fc88351f624854a5691eb077647bc2de81fd00aa419c8b190a71329015e20486490c4e1fc43fc88350c0210bc8268d47013500e603d80170de21c7446088bd00da107c25387cd0d5a1924035862703d63bf42b28197032a136c2888ef7007219a404d83ef055a447a01cc83f0fe648541dd81fc802f0184296807b00da1024324806b083e129c00b89590072258c59d809080731c74379832f010e1d342de85d712b620b44aa801f800e007625c808c802f107c253852d00f601b4204864900d6189c00b871d0de6)))) (q (q (ReplayFast.packedGroup 4 0x1844ae8061001a001401f8b8500324d6c433880b1e7a047c4ab4025859a0e0c843802300ea194a011c02320f20d0a011c2212175000e001804c8037000c00d401d80061e0200cc00301a90056001833c8027000c7f0401180061c92006c00312c1002e00183668013080c03940078a62477c43788350ff2189429f849d1f063ce43418830800701845c2800312be00244ae80070a6e0102003c009000e258c4ab895d0a5a191c29b8951078600ac2058627003a25640289093075220d44aa92d10152144425c88ed065a256a004c00712c6255c2a0895d0c8e1b3c36a8005001a15a42b5801102ae05a40148fad01e65234017913312220024314895107862d24015840b006e002c4ac81bf1e3e1fc40d5947d045a388a008c007001a00ec2b4400d800a001c0068011169248441a28039004d0046006800712c6255c2a08e0500722e5a006c00712c6255c4ae815702d252340068149008e2552006c911005205a40ab8005000e258c4ab854112ba1b545a4921104fe0cd41988959037e039c0d589551c5240e42be8373107e02a4021400b82d20cc404684f500e5002636a863b278e11d404f400792ae0024005871d04ba14b40028b97000e1f0c4098b3714e625543998952800f002c0048169172e001c1b48941059247a41928911068a) (ReplayFast.packedGroup 3 0xe0c00692191156000c1538006801b000c006939b0ba622aa006c8ab054e0004008826b002e0d14356800d12ae007409588710e62219c405886f106a1fe438580152662225444c801f12a500562b3811916a5001e5c2800d12ae1a7400389528007000436c8005002a000c38788b11ad603cc8994003802a001413581a3098241e490c833101ba4e6c0014015800a09ac00a8383059a4f640118030802b0004387870b000a1b64476826b0042124400a939b10ee01bc5c24015970a0b3436c88ed002a002c08880250142069416d817f0f41000688a80010ace2a6a000c2cd000100a61c28032804f0b34169827c8033)) (q (ReplayFast.packedGroup 2 0x2400581110141002e1c280ca80030e0c06580010db203cc899802923dd000e007800300150036030801c800f00048f74003800247bc01e86d90cc203cc0164001800609ac15f921d0706000c1358001057e448c0038253001a299c01380a32231003636c870b036603cc0504007800609ac9cd82be8007) (q (ReplayFast.packedGroup 1 0x4a5188790e5e00342a98b848003006400088e88007028c00c4001800e000400186d90cc23edc7e3800f068a006c15d8061033e2d2415a92d9000a) (ReplayFast.packedGroup 0 0x8ab0026000c02a80050a92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31592 : (runProg 6 (evenMask 217) (s31592,get4 s31592 0) p31592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R (R Z4990 u79 79) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6570,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z7387 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R Z5388 u90 90),Z1160,Z1160⟩,⟨Z2020,Z6830,Z2020,Z2020⟩,⟨(R u57 Z2922 57),Z7678,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4745 u14 14) u78 78) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5986,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2241 u123 123),(R Z7015 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3232 u64 64),(R Z7839 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z714 16),(R (R Z4856 u14 14) u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u91 Z1590 91),Z6274,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u48 Z2475 48) u64 64),Z7211,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z5042 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,⟨Z2753,Z7525,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z5594 u96 96) u120 120),Z1182,Z1182⟩,⟨(R u48 Z2047 48),Z6884,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3000 57),(R Z7704 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4767 u14 14) u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1461,Z6054,Z1461,Z1461⟩,⟨Z2304,Z7061,Z2304,Z2304⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6390,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),(R Z7247 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨Z1104,Z5113,Z1104,Z1104⟩,⟨Z1964,Z6690,Z1964,Z1964⟩,⟨(R Z2805 u120 120),(R Z7622 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z302,(R (R Z4047 u14 14) u78 78),Z302,Z302⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5648 u96 96) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6920,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3098,Z7742,Z3098,Z3098⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4813 u14 14) u78 78) u96 96),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1498,Z6122,Z1498,Z1498⟩,⟨(R u48 Z2404 48),Z7115,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3359⟩,⟨⟨(R Z916 u90 90),(R Z4912 u79 79),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1777,Z6454,Z1777,Z1777⟩,⟨Z2668,Z7280,Z2668,Z2668⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3863,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R Z5245 u96 96),Z1124,Z1124⟩,⟨Z1986,Z6745,Z1986,Z1986⟩,⟨(R u117 Z2847 117),Z7654,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4676,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R Z5795 u109 109),Z1311,Z1311⟩,⟨Z2198,Z6973,Z2198,Z2198⟩,⟨(R Z3180 u64 64),Z7794,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4836 u14 14) u78 78) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6202,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2421,Z7164,Z2421,Z2421⟩,Z3418⟩,⟨⟨(R u4 Z978 4),(R (R Z4950 u79 79) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6510,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u120 120),Z7341,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1027 53),(R Z4999 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z6594,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z7395,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1165,(R Z5410 u90 90),Z1165,Z1165⟩,⟨Z2024,(R Z6838 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2929 57),Z7683,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1412,Z6002,Z1412,Z1412⟩,⟨(R u48 Z2249 48),(R Z7026 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3237,Z7843,Z3237,Z3237⟩⟩,⟨⟨Z722,(R (R Z4871 u14 14) u78 78),Z722,Z722⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6290 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7220,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5050 u79 79),Z1076,Z1076⟩,⟨Z1942,Z6654,Z1942,Z1942⟩,⟨(R u53 Z2757 53),Z7536,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4028 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1197,(R Z5607 u96 96),Z1197,Z1197⟩,⟨(R Z2078 u112 112),Z6901,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),Z7720,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R (R (R Z4785 u14 14) u78 78) u90 90),Z493,Z493⟩,⟨Z1472,Z6074,Z1472,Z1472⟩,⟨Z2319,Z7083,Z2319,Z2319⟩,Z3319⟩,⟨⟨Z879,(R (R (R Z4894 u14 14) u78 78) u120 120),Z879,Z879⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨Z2613,(R Z7256 u64 64),Z2613,Z2613⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3831,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,Z5147,Z1110,Z1110⟩,⟨Z1969,Z6702,Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z7637,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z310,Z4243,Z310,Z310⟩,⟨(R u57 Z1242 57),Z5657,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2169 106),Z6928,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7757,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1502,Z6138,Z1502,Z1502⟩,⟨(R u48 Z2408 48),Z7124,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3376⟩,⟨⟨(R Z941 u27 27),(R (R Z4924 u79 79) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1789,Z6474,Z1789,Z1789⟩,⟨Z2677,(R Z7289 u64 64),Z2677,Z2677⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R Z5281 u120 120),Z1128,Z1128⟩,⟨Z2003,Z6753,Z2003,Z2003⟩,⟨(R Z2880 u64 64),Z7658,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4706,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1370 91),Z5860,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2212,Z6986,Z2212,Z2212⟩,⟨Z3198,(R Z7807 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4841 u14 14) u78 78) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1553,Z6218,Z1553,Z1553⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z7172 u64 64),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3425⟩,⟨⟨(R u4 Z986 4),(R Z4970 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2717 u120 120),Z7350,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z5010 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),Z6606,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),Z7502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3994 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R Z5519 u96 96),Z1174,Z1174⟩,⟨Z2028,(R Z6862 u64 64),Z2028,Z2028⟩,⟨(R u121 Z2944 121),Z7691,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4755 u14 14) u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1420,Z6018,Z1420,Z1420⟩,⟨(R u106 Z2271 106),(R Z7035 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3257,(R Z7851 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z766 16),(R (R Z4875 u14 14) u78 78),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R u16 Z1614 16),Z6358,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2560,Z7230,Z2560,Z2560⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5061,Z1088,Z1088⟩,⟨Z1951,Z6666,Z1951,Z1951⟩,⟨(R u53 Z2762 53),Z7561,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z264,(R (R (R Z4035 u14 14) u78 78) u120 120),Z264,Z264⟩,⟨Z1203,(R (R Z5626 u96 96) u109 109),Z1203,Z1203⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,⟨(R Z3073 u64 64),(R Z7726 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4790 u14 14) u78 78) u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1476,Z6090,Z1476,Z1476⟩,⟨(R u48 Z2351 48),Z7091,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨Z888,(R (R (R Z4898 u14 14) u78 78) u120 120),Z888,Z888⟩,⟨(R Z1738 u42 42),Z6422,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2649,(R Z7264 u64 64),Z2649,Z2649⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z5185,Z1116,Z1116⟩,⟨Z1973,(R Z6712 u64 64),Z1973,Z1973⟩,⟨(R u53 Z2819 53),Z7641,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4303 u90 90),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5694 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2180 106),Z6947,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7767 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4826 u14 14) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,Z6154,Z1509,Z1509⟩,⟨Z2412,Z7133,Z2412,Z2412⟩,Z3384⟩,⟨⟨(R u91 Z954 91),(R (R Z4929 u79 79) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1808,(R Z6489 u64 64),Z1808,Z1808⟩,⟨Z2683,Z7310,Z2683,Z2683⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z5336 u90 90) u120 120),Z1135,Z1135⟩,⟨Z2008,Z6803,Z2008,Z2008⟩,⟨(R Z2884 u64 64),Z7665,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4734 u14 14) u78 78) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1378 91),Z5947,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,(R Z6991 u64 64),Z2222,Z2222⟩,⟨(R Z3205 u122 122),(R Z7822 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4846 u14 14) u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1561,Z6238,Z1561,Z1561⟩,⟨(R u48 Z2456 48),Z7179,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3441⟩,⟨⟨(R u68 Z999 68),(R Z4977 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6538,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z7364,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5028 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z6622,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R Z7511 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z3999 u14 14) u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R Z5538 u120 120),Z1178,Z1178⟩,⟨Z2033,(R Z6877 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2950 57),Z7699,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4763 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨(R u106 Z2284 106),Z7046,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3261⟩,⟨⟨(R u16 (R Z779 u14 14) 16),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,⟨(R Z1628 u64 64),Z6374,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2582,Z7242,Z2582,Z2582⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,Z5071,Z1098,Z1098⟩,⟨Z1959,Z6674,Z1959,Z1959⟩,⟨(R u117 Z2786 117),Z7582,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4043 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1209,(R Z5640 u96 96),Z1209,Z1209⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6913,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3078 u64 64),Z7730,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z546,(R (R (R (R Z4795 u14 14) u78 78) u90 90) u120 120),Z546,Z546⟩,⟨Z1485,Z6102,Z1485,Z1485⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z7109,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3352⟩,⟨⟨(R Z911 u90 90),(R (R Z4902 u14 14) u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1761,Z6438,Z1761,Z1761⟩,⟨(R Z2663 u123 123),Z7272,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3859,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1120,(R Z5231 u120 120),Z1120,Z1120⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z7647,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4465 u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,Z5724,Z1300,Z1300⟩,⟨(R (R u106 Z2187 106) u122 122),Z6964,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7786 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z615,(R (R (R Z4832 u14 14) u78 78) u96 96),Z615,Z615⟩,⟨Z1518,Z6170,Z1518,Z1518⟩,⟨Z2416,Z7159,Z2416,Z2416⟩,Z3412⟩,⟨⟨Z966,(R (R (R Z4939 u79 79) u90 90) u96 96),Z966,Z966⟩,⟨Z1816,Z6494,Z1816,Z1816⟩,⟨Z2696,Z7332,Z2696,Z2696⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R (R Z5369 u90 90) u120 120),Z1153,Z1153⟩,⟨Z2013,Z6821,Z2013,Z2013⟩,⟨(R u57 Z2917 57),Z7674,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4739 u14 14) u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5966,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2233,(R Z7000 u64 64),Z2233,Z2233⟩,⟨(R Z3209 u122 122),Z7834,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u16 Z710 16),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1568,Z6258,Z1568,Z1568⟩,⟨(R u48 (R u16 Z2463 16) 48),Z7185,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3465⟩,⟨⟨(R u68 Z1008 68),(R (R Z4985 u79 79) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6554,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R Z7382 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R Z4991 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6578,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R Z7391 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,(R (R (R Z3973 u14 14) u78 78) u79 79),Z175,Z175⟩,⟨Z1161,(R (R Z5395 u90 90) u109 109),Z1161,Z1161⟩,⟨Z2021,Z6833,Z2021,Z2021⟩,⟨(R u57 Z2926 57),Z7679,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4746 u14 14) u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5990,Z1394,Z1394⟩,⟨Z2242,(R Z7021 u64 64),Z2242,Z2242⟩,⟨(R Z3233 u64 64),Z7840,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z715 16),(R (R Z4858 u14 14) u78 78),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u91 Z1592 91),Z6278,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2507,Z7213,Z2507,Z2507⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z5044 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z6642,Z1935,Z1935⟩,⟨(R u53 Z2754 53),Z7527,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,(R (R (R Z4020 u14 14) u78 78) u109 109),Z225,Z225⟩,⟨Z1184,(R Z5596 u96 96),Z1184,Z1184⟩,⟨Z2053,Z6885,Z2053,Z2053⟩,⟨(R u57 Z3001 57),Z7706,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z4771 u14 14) u78 78) u96 96),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1469,Z6058,Z1469,Z1469⟩,⟨Z2310,Z7062,Z2310,Z2310⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z4891 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6394,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),Z7251,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3828,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R (R Z5119 u96 96) u109 109),Z1105,Z1105⟩,⟨Z1965,Z6694,Z1965,Z1965⟩,⟨Z2806,(R Z7631 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z303,(R Z4065 u79 79),Z303,Z303⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5649 u96 96) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2163 106),Z6923,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3099 u122 122) u123 123),Z7748,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4814 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z6126,Z1499,Z1499⟩,⟨(R u48 Z2405 48),Z7116,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3372⟩,⟨⟨Z917,(R Z4919 u79 79),Z917,Z917⟩,⟨Z1782,Z6458,Z1782,Z1782⟩,⟨Z2671,Z7281,Z2671,Z2671⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,(R Z5246 u96 96),Z1125,Z1125⟩,⟨Z1995,(R Z6747 u64 64),Z1995,Z1995⟩,⟨(R u117 Z2848 117),Z7655,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4681,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,Z5854,Z1313,Z1313⟩,⟨Z2200,Z6976,Z2200,Z2200⟩,⟨(R Z3181 u64 64),(R Z7795 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4837 u14 14) u78 78) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6206,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2444,Z7167,Z2444,Z2444⟩,Z3420⟩,⟨⟨(R u4 Z980 4),(R (R Z4966 u79 79) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6514,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u120 120),(R Z7342 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1030 53),(R Z5000 u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),(R Z6598 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R Z7396 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3984 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1167,(R Z5411 u90 90),Z1167,Z1167⟩,⟨Z2025,Z6842,Z2025,Z2025⟩,⟨(R u121 Z2939 121),(R Z7684 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4750 u14 14) u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1415 u27 27),Z6006,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u48 Z2259 48),(R Z7030 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3245,(R Z7847 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z723,(R (R (R Z4872 u14 14) u78 78) u120 120),Z723,Z723⟩,⟨(R u16 Z1609 16),(R Z6292 u64 64),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5052 u79 79) u120 120),Z1079,Z1079⟩,⟨Z1945,Z6657,Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z7554,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z251,(R (R Z4030 u14 14) u78 78),Z251,Z251⟩,⟨Z1198,(R Z5619 u96 96),Z1198,Z1198⟩,⟨(R (R Z2080 u112 112) u120 120),Z6903,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7721,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R (R Z4786 u14 14) u78 78) u90 90) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1473,Z6078,Z1473,Z1473⟩,⟨Z2321,Z7084,Z2321,Z2321⟩,Z3321⟩,⟨⟨Z882,(R (R Z4895 u14 14) u78 78),Z882,Z882⟩,⟨(R Z1734 u42 42),Z6410,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z7259,Z2623,Z2623⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,Z5182,Z1113,Z1113⟩,⟨Z1970,(R Z6706 u64 64),Z1970,Z1970⟩,⟨(R u53 Z2810 53),Z7638,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z311,(R Z4272 u90 90),Z311,Z311⟩,⟨(R u57 Z1244 57),Z5660,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2173 106),Z6929,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3104 u122 122),(R Z7758 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4823 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1504,Z6142,Z1504,Z1504⟩,⟨(R u48 Z2409 48),Z7126,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3378⟩,⟨⟨(R Z942 u27 27),(R Z4925 u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1802,Z6478,Z1802,Z1802⟩,⟨Z2678,Z7290,Z2678,Z2678⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z5308 u120 120),Z1129,Z1129⟩,⟨Z2004,Z6757,Z2004,Z2004⟩,⟨(R Z2881 u64 64),(R Z7659 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4708,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1372 91),Z5861,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2216,Z6987,Z2216,Z2216⟩,⟨Z3199,(R Z7814 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4843 u14 14) u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1555,Z6222,Z1555,Z1555⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z7176,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3427⟩,⟨⟨(R u4 Z987 4),(R (R Z4971 u79 79) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6530 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u120 120),(R Z7352 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),(R (R Z5021 u79 79) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),Z6610,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z7503,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3996 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z5520 u96 96),Z1175,Z1175⟩,⟨Z2029,(R Z6868 u64 64),Z2029,Z2029⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7693,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4756 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1429 91),Z6022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2272 106),(R Z7036 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3258 u123 123),(R Z7852 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u48 (R u16 Z768 16) 48),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨(R u16 Z1618 16),Z6362,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2576,Z7232,Z2576,Z2576⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z5064,Z1090,Z1090⟩,⟨Z1952,(R Z6669 u64 64),Z1952,Z1952⟩,⟨(R u53 Z2763 53),Z7567,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z270,(R (R Z4039 u14 14) u78 78),Z270,Z270⟩,⟨Z1205,(R (R (R Z5628 u96 96) u109 109) u120 120),Z1205,Z1205⟩,⟨(R u57 Z2095 57),Z6907,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),Z7727,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R (R Z4791 u14 14) u78 78) u90 90) u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1478,Z6094,Z1478,Z1478⟩,⟨Z2356,Z7093,Z2356,Z2356⟩,Z3339⟩,⟨⟨Z891,(R (R (R Z4899 u14 14) u78 78) u120 120),Z891,Z891⟩,⟨(R u106 Z1743 106),Z6426,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,Z7265,Z2658,Z2658⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3841,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1117,Z5186,Z1117,Z1117⟩,⟨Z1974,Z6719,Z1974,Z1974⟩,⟨(R u53 Z2820 53),(R Z7642 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4446 u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),Z5695,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6948,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7782,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4827 u14 14) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1511,Z6158,Z1511,Z1511⟩,⟨Z2413,Z7135,Z2413,Z2413⟩,Z3385⟩,⟨⟨Z956,(R (R Z4933 u79 79) u120 120),Z956,Z956⟩,⟨Z1813,(R Z6490 u64 64),Z1813,Z1813⟩,⟨Z2690,Z7314,Z2690,Z2690⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z5351 u90 90) u96 96),Z1146,Z1146⟩,⟨Z2010,(R Z6805 u64 64),Z2010,Z2010⟩,⟨(R Z2885 u64 64),(R Z7666 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z4735 u14 14) u78 78) u79 79) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1379 91),Z5954,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2224,Z6995,Z2224,Z2224⟩,⟨(R Z3206 u122 122),(R Z7831 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4847 u14 14) u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1562,Z6242,Z1562,Z1562⟩,⟨(R u48 (R u16 Z2458 16) 48),Z7181,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3443⟩,⟨⟨(R u68 Z1002 68),(R (R Z4979 u79 79) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6542,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z7367,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R (R Z5030 u79 79) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R Z6626 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),Z7512,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4000 u14 14) u78 78) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z5555 u120 120),Z1179,Z1179⟩,⟨Z2036,(R Z6880 u64 64),Z2036,Z2036⟩,⟨(R u57 Z2951 57),Z7700,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,(R (R (R Z4764 u14 14) u78 78) u120 120),Z436,Z436⟩,⟨Z1449,Z6038,Z1449,Z1449⟩,⟨(R Z2293 u112 112),Z7047,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z7244,Z2585,Z2585⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R Z5074 u90 90),Z1100,Z1100⟩,⟨Z1961,Z6678,Z1961,Z1961⟩,⟨(R u117 Z2787 117),Z7586,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4044 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1211,(R Z5642 u96 96),Z1211,Z1211⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6914,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3095,(R Z7731 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4796 u14 14) u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z6106,Z1495,Z1495⟩,⟨Z2401,Z7110,Z2401,Z2401⟩,Z3353⟩,⟨⟨Z913,(R (R Z4903 u14 14) u78 78),Z913,Z913⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R Z2665 u123 123),(R Z7277 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1121,Z5234,Z1121,Z1121⟩,⟨Z1981,Z6734,Z1981,Z1981⟩,⟨(R u117 Z2844 117),Z7648,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,(R Z4466 u96 96),Z334,Z334⟩,⟨Z1302,(R Z5731 u109 109),Z1302,Z1302⟩,⟨Z2189,(R Z6970 u64 64),Z2189,Z2189⟩,⟨Z3158,Z7787,Z3158,Z3158⟩⟩,⟨⟨Z618,(R (R (R Z4833 u14 14) u78 78) u96 96),Z618,Z618⟩,⟨(R Z1526 u14 14),Z6182,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2417,Z7160,Z2417,Z2417⟩,Z3413⟩,⟨⟨Z970,(R (R Z4941 u79 79) u90 90),Z970,Z970⟩,⟨Z1818,Z6498,Z1818,Z1818⟩,⟨Z2701,Z7333,Z2701,Z2701⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R Z5371 u90 90),Z1155,Z1155⟩,⟨Z2014,Z6823,Z2014,Z2014⟩,⟨(R u57 Z2918 57),Z7675,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4740 u14 14) u78 78) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5974,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2236 u123 123),Z7005,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3211,(R Z7836 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z711 16),(R (R Z4853 u14 14) u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1569,Z6262,Z1569,Z1569⟩,⟨(R u48 (R u16 Z2467 16) 48),Z7186,(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3469⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4987 u79 79) u96 96) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6558,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z7384,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R Z4997 u79 79),Z1018,Z1018⟩,⟨Z1865,Z6582,Z1865,Z1865⟩,⟨(R u117 Z2738 117),Z7392,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z3974 u14 14) u78 78) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R Z5406 u90 90),Z1163,Z1163⟩,⟨Z2022,Z6835,Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z7681 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4747 u14 14) u78 78) u79 79) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1405,Z5994,Z1405,Z1405⟩,⟨(R u48 Z2247 48),Z7023,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3234 u64 64),(R Z7841 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z716,(R (R (R Z4868 u14 14) u78 78) u109 109),Z716,Z716⟩,⟨Z1594,Z6282,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7214 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5045 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6646,Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z7529,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,(R (R Z4025 u14 14) u78 78),Z228,Z228⟩,⟨Z1186,(R Z5602 u96 96),Z1186,Z1186⟩,⟨Z2060,Z6889,Z2060,Z2060⟩,⟨(R u57 Z3002 57),Z7718,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4772 u14 14) u78 78),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1470,Z6066,Z1470,Z1470⟩,⟨Z2316,Z7065,Z2316,Z2316⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z859,(R (R Z4892 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z6398 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),Z7253,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3829,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R Z5125 u96 96),Z1107,Z1107⟩,⟨Z1966,(R Z6698 u64 64),Z1966,Z1966⟩,⟨(R u53 Z2807 53),Z7633,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R Z4127 u90 90),Z304,Z304⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5651 u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z6925,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3100 u122 122) u123 123),Z7754,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4820 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨(R u48 Z2406 48),(R Z7117 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3373⟩,⟨⟨(R Z938 u27 27),(R Z4920 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,⟨Z2672,(R Z7282 u64 64),Z2672,Z2672⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,Z5247,Z1126,Z1126⟩,⟨Z1998,Z6750,Z1998,Z1998⟩,⟨Z2866,Z7656,Z2866,Z2866⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4683,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1368 91),Z5855,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2207,Z6979,Z2207,Z2207⟩,⟨(R Z3182 u64 64),(R Z7796 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4838 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6210,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7169 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3422⟩,⟨⟨(R u4 Z982 4),(R Z4967 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6518,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u120 120),Z7344,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R (R Z5004 u79 79) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),(R Z6600 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R Z7397 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R (R Z3987 u14 14) u78 78) u90 90),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1169,(R Z5416 u90 90),Z1169,Z1169⟩,⟨Z2026,(R Z6847 u64 64),Z2026,Z2026⟩,⟨(R u121 Z2942 121),(R Z7686 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4752 u14 14) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),Z6010,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2266 u42 42),(R Z7033 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3246,Z7849,Z3246,Z3246⟩⟩,⟨⟨Z731,(R (R Z4873 u14 14) u78 78),Z731,Z731⟩,⟨Z1611,Z6350,Z1611,Z1611⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7228,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1084,(R (R Z5053 u79 79) u120 120),Z1084,Z1084⟩,⟨Z1947,Z6658,Z1947,Z1947⟩,⟨(R u53 Z2760 53),Z7555,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4031 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1200,(R (R Z5621 u96 96) u120 120),Z1200,Z1200⟩,⟨(R (R Z2081 u112 112) u120 120),Z6904,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3052,(R Z7722 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z515,(R (R (R Z4787 u14 14) u78 78) u90 90),Z515,Z515⟩,⟨Z1474,Z6082,Z1474,Z1474⟩,⟨Z2348,Z7087,Z2348,Z2348⟩,Z3323⟩,⟨⟨Z885,(R (R Z4896 u14 14) u78 78),Z885,Z885⟩,⟨Z1735,Z6414,Z1735,Z1735⟩,⟨Z2634,Z7261,Z2634,Z2634⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z5183 u120 120),Z1114,Z1114⟩,⟨Z1971,(R Z6708 u64 64),Z1971,Z1971⟩,⟨(R u53 Z2817 53),Z7639,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,(R Z4291 u90 90),Z317,Z317⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5662,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2175 106),Z6930,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7762 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4824 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,Z6146,Z1505,Z1505⟩,⟨(R u48 Z2410 48),(R Z7127 u64 64),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3380⟩,⟨⟨(R u91 Z948 91),(R Z4926 u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1803,Z6482,Z1803,Z1803⟩,⟨Z2679,(R Z7291 u64 64),Z2679,Z2679⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,(R (R Z5327 u90 90) u96 96),Z1132,Z1132⟩,⟨Z2005,(R Z6763 u64 64),Z2005,Z2005⟩,⟨Z2882,Z7661,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4727,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1373 91),Z5866,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,Z6989,Z2219,Z2219⟩,⟨Z3200,(R Z7816 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4844 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1556,Z6226,Z1556,Z1556⟩,⟨(R (R Z2452 u79 79) u112 112),Z7177,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3428⟩,⟨⟨(R u4 Z989 4),(R Z4973 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z6532 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z7356,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1043 53),(R Z5023 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z6614,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z7506,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3997 u14 14) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z5521,Z1176,Z1176⟩,⟨Z2030,Z6872,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7695,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1430 91),(R Z6026 u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2278,Z7037,Z2278,Z2278⟩,(R Z3259 u123 123)⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R u16 Z1620 16),Z6366,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2580,Z7235,Z2580,Z2580⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5065 u109 109),Z1093,Z1093⟩,⟨Z1954,(R Z6670 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z7576,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4040 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1207,(R (R Z5631 u96 96) u109 109),Z1207,Z1207⟩,⟨(R u57 Z2100 57),Z6908,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),Z7728,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4793 u14 14) u78 78) u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1479,(R Z6098 u64 64),Z1479,Z1479⟩,⟨(R u48 Z2362 48),Z7107,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3341⟩,⟨⟨Z897,(R (R (R Z4900 u14 14) u78 78) u120 120),Z897,Z897⟩,⟨(R u106 Z1746 106),Z6430,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2660 u123 123),Z7266,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1118,(R Z5188 u120 120),Z1118,Z1118⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,⟨(R u53 Z2821 53),Z7643,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,(R Z4448 u96 96),Z330,Z330⟩,⟨(R u121 Z1280 121),Z5699,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6957,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7783,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4829 u14 14) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1513,Z6162,Z1513,Z1513⟩,⟨Z2414,(R Z7136 u64 64),Z2414,Z2414⟩,Z3386⟩,⟨⟨(R u91 Z958 91),(R Z4935 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,(R Z6491 u64 64),Z1814,Z1814⟩,⟨Z2692,Z7317,Z2692,Z2692⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R Z5352 u90 90),Z1151,Z1151⟩,⟨Z2011,Z6818,Z2011,Z2011⟩,⟨(R u57 Z2914 57),Z7667,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4737 u14 14) u78 78) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1381 91),Z5958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,Z6997,Z2228,Z2228⟩,⟨(R Z3207 u122 122),(R Z7832 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4848 u14 14) u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1563,Z6250,Z1563,Z1563⟩,⟨(R u48 Z2459 48),Z7182,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3445⟩,⟨⟨(R u68 Z1004 68),(R (R Z4982 u79 79) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6546,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7368,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R (R Z5034 u79 79) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u109 109),Z6630,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2751 117),Z7516,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4003 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5575,Z1180,Z1180⟩,⟨(R u48 Z2038 48),(R Z6882 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2953 57),Z7701,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,(R (R Z4765 u14 14) u78 78),Z440,Z440⟩,⟨Z1450,Z6046,Z1450,Z1450⟩,⟨Z2299,(R Z7052 u64 64),Z2299,Z2299⟩,Z3291⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6382,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z7245,Z2598,Z2598⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R Z5075 u90 90) u96 96),Z1101,Z1101⟩,⟨Z1962,Z6682,Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R Z7587 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,(R (R Z4045 u14 14) u78 78),Z281,Z281⟩,⟨(R Z1229 u96 96),(R Z5644 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6915,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3096,Z7735,Z3096,Z3096⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z4797 u14 14) u78 78) u90 90),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1496,Z6114,Z1496,Z1496⟩,⟨(R u48 Z2402 48),Z7112,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3355⟩,⟨⟨(R Z914 u90 90),(R Z4907 u79 79),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1770,(R Z6446 u64 64),Z1770,Z1770⟩,⟨Z2666,Z7278,Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R (R Z5239 u96 96) u109 109),Z1122,Z1122⟩,⟨Z1982,Z6736,Z1982,Z1982⟩,⟨(R u117 Z2845 117),Z7649,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4467 u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z5743 u120 120),Z1305,Z1305⟩,⟨Z2194,Z6971,Z2194,Z2194⟩,⟨Z3175,Z7792,Z3175,Z3175⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1535,Z6190,Z1535,Z1535⟩,⟨Z2418,Z7161,Z2418,Z2418⟩,Z3415⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4944 u79 79) u90 90) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,Z7334,Z2706,Z2706⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R Z5372 u90 90),Z1157,Z1157⟩,⟨Z2016,Z6825,Z2016,Z2016⟩,⟨(R u57 Z2920 57),Z7676,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4742 u14 14) u78 78) u79 79),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5978,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2238 u123 123),Z7006,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3230,Z7837,Z3230,Z3230⟩⟩,⟨⟨(R u16 Z712 16),(R (R Z4854 u14 14) u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1573,Z6266,Z1573,Z1573⟩,⟨(R u48 (R u16 Z2469 16) 48),(R Z7187 u64 64),(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,Z3470⟩,⟨⟨(R u68 Z1012 68),(R (R Z4988 u79 79) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6562,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7385,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3729,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,(R (R Z4998 u79 79) u120 120),Z1023,Z1023⟩,⟨Z1871,Z6590,Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R Z7394 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,(R Z5407 u90 90),Z1164,Z1164⟩,⟨Z2023,Z6836,Z2023,Z2023⟩,⟨(R u57 Z2928 57),Z7682,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4748 u14 14) u78 78) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1407,Z5998,Z1407,Z1407⟩,⟨(R u48 Z2248 48),Z7024,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3235 u64 64),(R Z7842 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z721,(R (R Z4870 u14 14) u78 78),Z721,Z721⟩,⟨(R u91 Z1597 91),Z6286,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7216,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z5048 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,(R Z6650 u64 64),Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R Z7530 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4027 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1191,(R (R Z5604 u96 96) u120 120),Z1191,Z1191⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6900 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),Z7719,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4780 u14 14) u78 78) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1471,Z6070,Z1471,Z1471⟩,⟨Z2318,(R Z7067 u64 64),Z2318,Z2318⟩,Z3317⟩,⟨⟨Z864,(R (R Z4893 u14 14) u78 78),Z864,Z864⟩,⟨Z1706,Z6402,Z1706,Z1706⟩,⟨(R Z2611 u122 122),Z7254,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z5126 u96 96),Z1108,Z1108⟩,⟨Z1968,(R Z6700 u64 64),Z1968,Z1968⟩,⟨(R u53 Z2808 53),Z7634,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z306,Z4236,Z306,Z306⟩,⟨Z1235,(R Z5652 u96 96),Z1235,Z1235⟩,⟨(R u106 Z2166 106),Z6926,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3101 u122 122) u123 123),Z7756,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4821 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1501,Z6134,Z1501,Z1501⟩,⟨(R u48 Z2407 48),Z7122,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3375⟩,⟨⟨Z940,(R Z4923 u79 79),Z940,Z940⟩,⟨Z1788,Z6470,Z1788,Z1788⟩,⟨Z2673,Z7287,Z2673,Z2673⟩,Z3599⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,Z5259,Z1127,Z1127⟩,⟨Z2001,Z6752,Z2001,Z2001⟩,⟨Z2878,Z7657,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4697,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1369 91),Z5856,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2210,(R Z6981 u64 64),Z2210,Z2210⟩,⟨Z3183,(R Z7802 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4840 u14 14) u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z6214,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z7171 u64 64),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3424⟩,⟨⟨(R u4 Z984 4),(R Z4968 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6522,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,Z7347,Z2716,Z2716⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1033 53),(R (R Z5008 u79 79) u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1888 53),Z6602,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),Z7501,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z3988 u14 14) u78 78) u90 90),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1172,(R (R Z5517 u96 96) u120 120),Z1172,Z1172⟩,⟨Z2027,(R Z6855 u64 64),Z2027,Z2027⟩,⟨(R u121 Z2943 121),(R Z7687 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4754 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u27 27),Z6014,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u106 Z2270 106),Z7034,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3247,(R Z7850 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u48 (R u16 Z765 16) 48),(R (R Z4874 u14 14) u78 78),(R u48 (R u16 Z765 16) 48),(R u48 (R u16 Z765 16) 48)⟩,⟨(R u16 Z1612 16),Z6354,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7229,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R Z5055 u79 79),Z1087,Z1087⟩,⟨Z1948,Z6662,Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z7556 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z257,(R (R Z4032 u14 14) u78 78),Z257,Z257⟩,⟨Z1202,(R Z5624 u96 96),Z1202,Z1202⟩,⟨(R (R Z2082 u112 112) u120 120),Z6905,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3072,Z7724,Z3072,Z3072⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4788 u14 14) u78 78) u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1475,Z6086,Z1475,Z1475⟩,⟨(R u48 Z2350 48),Z7089,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3331⟩,⟨⟨Z887,(R (R Z4897 u14 14) u78 78),Z887,Z887⟩,⟨(R Z1736 u42 42),Z6418,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z7263,Z2635,Z2635⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5184,Z1115,Z1115⟩,⟨Z1972,(R Z6710 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2818 53),Z7640,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z323,(R Z4296 u90 90),Z323,Z323⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5693,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2177 106),(R Z6931 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7763,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4825 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z6150,Z1507,Z1507⟩,⟨(R u48 Z2411 48),Z7131,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3382⟩,⟨⟨(R u91 Z952 91),(R Z4928 u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,Z6486,Z1805,Z1805⟩,⟨Z2680,(R Z7292 u64 64),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R Z5334 u90 90),Z1134,Z1134⟩,⟨Z2007,(R Z6778 u64 64),Z2007,Z2007⟩,⟨(R Z2883 u64 64),Z7663,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4733 u14 14) u78 78) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),Z5867,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2220,Z6990,Z2220,Z2220⟩,⟨Z3204,(R Z7817 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4845 u14 14) u78 78) u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1557,(R Z6230 u64 64),Z1557,Z1557⟩,⟨(R u48 Z2455 48),Z7178,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3430⟩,⟨⟨(R u4 Z990 4),(R (R Z4975 u79 79) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6534,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z7361 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R Z5027 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),Z6618,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z7510,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z3998 u14 14) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z5528 u120 120),Z1177,Z1177⟩,⟨(R u48 Z2032 48),(R Z6873 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2948 57),(R Z7696 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4762 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u90 90) u96 96),Z6030,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u106 Z2282 106),Z7042,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R u16 Z1623 16),Z6370,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2581,(R Z7237 u64 64),Z2581,Z2581⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1096,Z5070,Z1096,Z1096⟩,⟨Z1957,(R Z6671 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R Z7577 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4041 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1208,(R Z5638 u96 96),Z1208,Z1208⟩,⟨(R u57 Z2102 57),Z6911,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3077 u64 64),(R Z7729 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4794 u14 14) u78 78) u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1481,(R Z6100 u64 64),Z1481,Z1481⟩,⟨(R u106 Z2391 106),Z7108,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3351⟩,⟨⟨Z903,(R (R Z4901 u14 14) u78 78),Z903,Z903⟩,⟨(R u106 Z1755 106),Z6434,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2661 u123 123),(R Z7271 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3858,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1119,(R Z5222 u96 96),Z1119,Z1119⟩,⟨Z1976,(R Z6730 u64 64),Z1976,Z1976⟩,⟨(R u53 Z2822 53),Z7646,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4453 u96 96) u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,(R Z5717 u109 109),Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6958 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7784,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R (R (R (R Z4830 u14 14) u78 78) u96 96) u109 109),Z599,Z599⟩,⟨Z1515,(R Z6166 u64 64),Z1515,Z1515⟩,⟨Z2415,Z7139,Z2415,Z2415⟩,Z3390⟩,⟨⟨(R u91 Z961 91),(R (R Z4938 u79 79) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R Z6492 u64 64),Z1815,Z1815⟩,⟨Z2694,(R Z7319 u64 64),Z2694,Z2694⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1152,(R (R Z5359 u90 90) u120 120),Z1152,Z1152⟩,⟨Z2012,Z6820,Z2012,Z2012⟩,⟨(R u57 Z2916 57),(R Z7672 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z4738 u14 14) u78 78) u79 79) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),Z5962,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z6998,Z2230,Z2230⟩,⟨Z3208,Z7833,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z709 16),(R (R Z4850 u14 14) u78 78),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1567,Z6254,Z1567,Z1567⟩,⟨(R u48 (R u16 Z2461 16) 48),Z7184,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3446⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4983 u79 79) u96 96) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6550,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R Z7369 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z5035 u79 79) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6634,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7520,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R Z5587 u96 96),Z1181,Z1181⟩,⟨(R u48 Z2044 48),(R Z6883 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2955 57),Z7703,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4766 u14 14) u78 78),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1459,Z6050,Z1459,Z1459⟩,⟨Z2302,Z7056,Z2302,Z2302⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z4889 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z7246,Z2602,Z2602⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3826,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R Z5102 u96 96),Z1103,Z1103⟩,⟨Z1963,(R Z6686 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z7620,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z301,(R (R Z4046 u14 14) u78 78),Z301,Z301⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5646 u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z6916 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3097,(R Z7740 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4798 u14 14) u78 78) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,Z6118,Z1497,Z1497⟩,⟨(R u48 Z2403 48),Z7114,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3357⟩,⟨⟨(R Z915 u90 90),(R (R Z4908 u79 79) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1773,Z6450,Z1773,Z1773⟩,⟨Z2667,Z7279,Z2667,Z2667⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3862,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R (R Z5243 u96 96) u120 120),Z1123,Z1123⟩,⟨Z1984,Z6742,Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7651 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4674,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1310,Z5746,Z1310,Z1310⟩,⟨Z2196,Z6972,Z2196,Z2196⟩,⟨(R Z3179 u64 64),(R Z7793 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4835 u14 14) u78 78) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6198,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2420,(R Z7162 u64 64),Z2420,Z2420⟩,Z3417⟩,⟨⟨(R u4 Z976 4),(R (R Z4946 u79 79) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6506,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,Z7340,Z2707,Z2707⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R Z5386 u90 90) u120 120),Z1158,Z1158⟩,⟨Z2018,(R Z6828 u64 64),Z2018,Z2018⟩,⟨(R u57 Z2921 57),(R Z7677 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,(R (R (R (R Z4743 u14 14) u78 78) u79 79) u109 109),Z387,Z387⟩,⟨(R (R u91 Z1392 91) u123 123),Z5982,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2239 u123 123),(R Z7008 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3231,Z7838,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z713 16),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1574 u27 27),Z6270,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z7204,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3471⟩,⟨⟨(R u68 Z1013 68),(R (R Z4989 u79 79) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z6566 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z7386,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31592 ok31592)
