import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 999913479102775376) (lf 90117)) (node (lf 7046766631) (lf 918836583665713180) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 963872581281824826) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 120958896668684) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 102263507337244) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994347) (lf 139646433361948) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465358) (lf 119853210615886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1728691) (lf 972865490375082004) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 102263641767994) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530148) (lf 9298185928430976794668) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348809) (lf 1135033558256894048) (lf 53332287348809) (lf 53332287348809)) (node (lf 2081020) (lf 990883187821690906) (lf 2081020) (lf 2081020))) (node (node (lf 12819112091) (lf 119855827910746) (lf 12819112091) (lf 12819112091)) (node (lf 138551150198964) (lf 8486340042399976734772) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 1022424879901212728) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 855787294299766820) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3424615) (lf 999920076709412932) (lf 1335435)) (node (lf 15637881001) (lf 1026932871938015260) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 9371981919621785370682) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 990873291411587086) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 139646903238684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 810742497369554988) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027423888) (lf 117654187327572) (lf 14027423888) (lf 14027423888)) (node (lf 8523800663) (lf 936852086518841364) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 1026932874152804428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 7896044228741662457902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350227) (lf 1022424877082640398) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 1044956070164627482) (lf 3178765) (lf 3178765))) (node (node (lf 14966841495) (lf 139647037456480) (lf 14966841495) (lf 14966841495)) (node (lf 17114325167) (lf 98962489638964) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 1022439174492110918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522875) (lf 7674728331454972461094) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 6443139100) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 112157702914124) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 846767998940528654) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 1135001673023848492) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 8412634126500250615852) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 126451354222676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 6493947550754970746902) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 138547391594574) (lf 10268893333) (lf 10268893333)) (node (lf 104465551376534) (lf 95665028448302) (lf 104465551376534) (lf 104465551376534)) (node (lf 14832845004) (lf 124809334964250) (lf 14832845004) (lf 14832845004)) (node (lf 3211543) (lf 120958628397112) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 918828887084204060) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1035926877187604532) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 7231790286609372577804) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391821) (lf 7674728336952530599984) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 119854284357660) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 9371972922318135263308) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 990900779202691086) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 918833288956182580) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 963864884700430380) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1035945569556414550) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484285) (lf 972880883672088598) (lf 16980484285) (lf 16980484285))) (node (node (lf 10404224881745549475850) (lf 139647037456468) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11585104751532957843482) (lf 981880382721572910) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612375) (lf 936838890701586468) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260709) (lf 120959567921222) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113556504708) (lf 95663954444316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 9371864826031473524794) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909411) (lf 846766899294666764) (lf 909411) (lf 909411)) (node (lf 3490133) (lf 999902483718062136) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 122060556173406) (lf 286731)) (node (lf 3825606697) (lf 981886979388424220) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 990899679556829196) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476770955) (lf 9060384796) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 783720898397323308) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 125351037239374) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 6493992585651732906004) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 102263641866298) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447603) (lf 1135001672419770412) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691760790363645214744) (lf 1144052852273938528) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 990893083426488346) (lf 3260675) (lf 3260675))) (node (node (lf 14966595735) (lf 119855693824090) (lf 14966595735) (lf 14966595735)) (node (lf 1564735) (lf 918833285667848244) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 124807724630084) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424565) (lf 8560145024297365651492) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3391851) (lf 999920077514719312) (lf 1597603)) (node (lf 3959791659) (lf 1144026463994478620) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 963882476215320652) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 846759202847375374) (lf 16980484269) (lf 16980484269))) (node (node (lf 774698310208405636) (lf 810742499852582956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105872015) (lf 837764093925867564) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1144031961552699476) (lf 5839167571) (lf 5839167571)) (node (lf 2007257) (lf 1044938477575929876) (lf 2007257) (lf 2007257))) (node (node (lf 14429659287) (lf 1144026464464650316) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 8486340039101441851438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 124807187431444) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 103365234393126) (lf 3162383) (lf 3162383))) (node (node (lf 999903581619568790) (lf 1144039658604183652) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 175926021652528) (lf 1144013269855010868) (lf 175926021652528) (lf 175926021652528)) (node (lf 65427989127207) (lf 120960238706768) (lf 65427989127207) (lf 65427989127207)) (node (lf 3473729) (lf 8560118009296671146032) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 138546787287068) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 963882476886474828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017630382) (lf 846777894545326094) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 981879282807193644) (lf 7583703057) (lf 7583703057)) (node (lf 12544308434414017740820) (lf 139646433362004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 103364831658006) (lf 2056411) (lf 2056411))) (node (node (lf 12416393365) (lf 117653516222469) (lf 12416393365) (lf 12416393365)) (node (lf 1405154423310975000) (lf 981880382318870574) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826911) (lf 124806919094328) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 107764757299268) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 981879282806915100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9371972909123995729972) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 846759202713157644) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359055) (lf 990900781484392496) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 126450683084828) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 117653516222542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 846759203250028564) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 963869285229969460) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9371909854331165917228) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1026940568519573594) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 990906277297782806) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 981902375571374166) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 1026916379263762478) (lf 103916399648923) (lf 103916399648923)) (node (lf 139652943790294) (lf 124809335062566) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211559) (lf 1044949473497514064) (lf 3211559) (lf 3211559))) (node (node (lf 10847144904496058220550) (lf 1135002771930857500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 1035930175722340410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 7674593209172499939340) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 1044956072177893432) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 8191291221909447508030) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 102262098051100) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1026922976333529146) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 990910674673270796) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 9060483100) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 783720899605282860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 125351842578510) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852433461) (lf 846773496901402644) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 102262098051079) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 8043591159733843034158) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 1144040757645934694) (lf 119311374549144) (lf 119311374549144)) (node (lf 3547567) (lf 120958896783386) (lf 3547567) (lf 3547567))) (node (node (lf 10403111055) (lf 125353251864672) (lf 10403111055) (lf 10403111055)) (node (lf 69823216705583) (lf 9371864822732938641460) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 936853182742134846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178809) (lf 1044956070835716132) (lf 3178809) (lf 3178809)))) (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (node (lf 3154468875) (lf 6443089948) (lf 3154468875) (lf 3154468875)) (node (lf 13758980291) (lf 112157702864972) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7010456380421731205134) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 94566926155820) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 837764095133827116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 1135026961187029076) (lf 6107586579) (lf 6107586579)) (node (lf 16443449529) (lf 7674728321559367811092) (lf 16443449529) (lf 16443449529))) (node (node (lf 1761431) (lf 117656804573262) (lf 1761431) (lf 1761431)) (node (lf 12819308711) (lf 918829986730311726) (lf 12819308711) (lf 12819308711)) (node (lf 120410684874907) (lf 124805308399638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 855780696961564720) (lf 3293455) (lf 3293455))) (node (node (lf 10805772432) (lf 126452897808486) (lf 10805772432) (lf 10805772432)) (node (lf 1597507) (lf 963869283820683316) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 720654015100207116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 936852088397889584) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 1026938369496236060) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 9371909871923351961676) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454063665) (lf 936852086116188174) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 981880385204600878) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 1144008871808450604) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 9298140915524447191126) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 846766899965755414) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 8926265428) (lf 14564139161) (lf 14564139161)) (node (lf 1515673) (lf 1135002771931168814) (lf 1515673) (lf 1515673)) (node (lf 53332690001999) (lf 124808529707088) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440925) (lf 14765490336) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436579) (lf 1144008871808172060) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 1144013269855240244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 792721504743063564) (lf 15638257893) (lf 15638257893)) (node (lf 3178833) (lf 8191327243009885143088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384601) (lf 94566925828124) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 1035953265466703900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 139646433132622) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007267) (lf 990876590349172756) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 1035926879268028468) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 981879284283686956) (lf 1466531) (lf 1466531)) (node (lf 999917878962176198) (lf 1144034160576036954) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14093884496544902398014) (lf 855771900465889306) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 981886983751221386) (lf 1035945570965700694) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 1144009971320225838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556818512) (lf 1022424879364341808) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375405) (lf 127558114082920) (lf 3375405) (lf 3375405))) (node (node (lf 11745419427) (lf 98961281417244) (lf 11745419427) (lf 11745419427)) (node (lf 963880284776317062) (lf 963872580610719802) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 8560081960708442816524) (lf 1941731) (lf 1941731)) (node (lf 3293529) (lf 120959031279678) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 8191246189211708604484) (lf 1597573)) (node (lf 12416524453) (lf 112155823800348) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1144016568389992506) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 6051198666989325418510) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 8926396444) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 9371729710346070769708) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461298454544) (lf 1144040757645852750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980549861) (lf 8191147083631627206676) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966046916740) (lf 112159112200268) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025301) (lf 9371756733043346669614) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 1022424876948422668) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 990906277566218266) (lf 3227913) (lf 3227913))) (node (node (lf 14966546575) (lf 138546787385349) (lf 14966546575) (lf 14966546575)) (node (lf 12819325103) (lf 98963563331636) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 124809335308356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 8560118003799113007142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 138546787237916) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 981896874993287244) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 936836692953399310) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863934074886) (lf 1026915281966759980) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7516979284) (lf 14698569923) (lf 14698569923)) (node (lf 15638143161) (lf 990910675210141716) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972893719) (lf 9060483150) (lf 5972893719) (lf 5972893719)) (node (lf 104465954128038) (lf 963865983540903982) (lf 104465954128038) (lf 104465954128038)) (node (lf 9224362949183415074970) (lf 124809334931478) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 1044931881311469616) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 139647037456496) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 981883682330198068) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 990869992742436876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 1044938479454978096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1144031961552699420) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1035940071327137868) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312604388730732592) (lf 7674701296663068655630) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456909) (lf 95666438012974) (lf 11879456909) (lf 11879456909)) (node (lf 97318457376912) (lf 1035922479140995116) (lf 97318457376912) (lf 97318457376912)) (node (lf 103366625961301253300994070) (lf 117655261151318) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 208915598835820) (lf 846777895082197014) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 50029725442067) (lf 8926396500) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 8486466139891008454702) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 127558583844968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359011) (lf 120959031050302) (lf 3359011) (lf 3359011))) (node (node (lf 125906229502117) (lf 95662746484764) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 918836585008037946) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 120957017620492) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375445) (lf 882808893406216248) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 95660598853639) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 126451354222620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104534031) (lf 1035945568885194830) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056403) (lf 103364831641620) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 918836587491065914) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 94565516967980) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 125351842578528) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114718399) (lf 1044923084815794202) (lf 17114718399) (lf 17114718399))) (node (node (lf 1279038238836817932) (lf 1135024762768031830) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100906021045) (lf 837768491972378676) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 124809335144496) (lf 843875) (lf 843875)) (node (lf 3506477) (lf 7231916400593078714404) (lf 3506477) (lf 3506477))) (node (node (lf 1384489) (lf 98962489376796) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 1035930175722389562) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 8191183108030599725068) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 936857586761334854) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 1044949475376562256) (lf 90119)) (node (lf 3288670245) (lf 102259816349724) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 8486466146488078221370) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 999902480765272076) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 102263641554972) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 1144052852273938460) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 119854284357710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1126034062429536434) (lf 120957017686036) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 29139004465171) (lf 963872583899070522) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716797751741530132) (lf 9371972904725949218860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348761) (lf 1144040757645852768) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 846773497304055834) (lf 3162371) (lf 3162371))) (node (node (lf 14966595739) (lf 1026940570734198874) (lf 14966595739) (lf 14966595739)) (node (lf 138551150198956) (lf 837768494254080052) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859779) (lf 936849884207251512) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 120958896865316) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3457383) (lf 999920076843630662) (lf 1597579)) (node (lf 1400875) (lf 1035940071326973980) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1135009369001164858) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 8191020979543525720078) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098436) (lf 139646432673799) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 8412526040109193527340) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027391120) (lf 1026938369496236116) (lf 14027391120) (lf 14027391120)) (node (lf 7986798679) (lf 972880883537870868) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047977019793414) (lf 112159112429644) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 9002857885867424759956) (lf 8043618181331607306286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350219) (lf 936826794463068174) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 103365100175396) (lf 3195149) (lf 3195149))) (node (node (lf 14966841487) (lf 1035953267547095140) (lf 14966841487) (lf 14966841487)) (node (lf 2089151) (lf 1035926877187506228) (lf 2089151) (lf 2089151)) (node (lf 9003056068993060733092) (lf 1044959921408114758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 8191291208715307974694) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 125351037141020) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1135019264605585484) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7674593210272011567118) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 1144008872278605868) (lf 1140973581) (lf 1140973581)) (node (lf 3288702993) (lf 9371864818334892130348) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623812) (lf 1135033558256894036) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 846761402407534614) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 139646903238734) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 1135002771931119662) (lf 1515577) (lf 1515577)) (node (lf 16913244378) (lf 124805576917028) (lf 16913244378) (lf 16913244378)) (node (lf 3227927) (lf 999900283084193848) (lf 3227927) (lf 3227927))) (node (node (lf 55528894308389) (lf 94563234840604) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 98963563479092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 7674512144379207122956) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 7969876242132420296752) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 1135026961187029020) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 9371981929517390020684) (lf 130306960629901) (lf 130306960629901)) (node (lf 974947) (lf 990906276760911886) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252850316) (lf 98964972617780) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 8412679162496524402732) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748119) (lf 9298194958719975735382) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980353213) (lf 120958896750614) (lf 16980353213) (lf 16980353213))) (node (node (lf 12550627475) (lf 981902372551442437) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 981880383795314734) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070935) (lf 124809335046180) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 972891879459455056) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113757855876) (lf 1026916379263352860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 102260219166778) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 7674584201973245181964) (lf 909387) (lf 909387)) (node (lf 3539285) (lf 8560145035292481929272) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 127558114312296) (lf 548875)) (node (lf 7046832169) (lf 102261024309276) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 981886979791339578) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 990900779068473356) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 117656804573212) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 783720898799976492) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 7516979278) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566517) (lf 846766899831537684) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 1026922978548154426) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 1144008871808729132) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 9371981942711529554020) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 855787293628678170) (lf 3416479) (lf 3416479))) (node (node (lf 12819112079) (lf 119854284357639) (lf 12819112079) (lf 12819112079)) (node (lf 4228341807) (lf 7896125296833490157620) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 124808529936464) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 7674728330355460833316) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 1044956073788506192) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 5637783580) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 981896874993238092) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 7305586271203111387150) (lf 15906480301) (lf 15906480301))) (node (node (lf 918813498284261508) (lf 837764097616855084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384938639) (lf 837764094328520748) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107603027) (lf 119853210615892) (lf 6107603027) (lf 6107603027)) (node (lf 2007225) (lf 7674701299961603538964) (lf 2007225) (lf 2007225))) (node (node (lf 1237139) (lf 1144026463994478599) (lf 1237139) (lf 1237139)) (node (lf 12819308723) (lf 837765195719196718) (lf 12819308723) (lf 12819308723)) (node (lf 121510733373595) (lf 1022424877485293588) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 120957420437542) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619568782) (lf 126451354222597) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 21475344440) (lf 8043744285419708792884) (lf 21475344440) (lf 21475344440)) (node (lf 57731273252903) (lf 1044959922079203408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 855787295105073200) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3309943) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 139646433132572) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 8412679180088710447180) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 7674674275065304383502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 95666437734446) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 94564443078700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 981902372954128470) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 972865490509299734) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 117656670355540) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 95663954755630) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 15235252384) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 108864268927046) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552483) (lf 94564442800156) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926090784102505085681668) (lf 1035926877858742324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 990874390789013516) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440975) (lf 990906279042613296) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 7516979228) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 119852807913550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 990874391325884436) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 981883683739484212) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 981879283209945132) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 1035947767908532314) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826975096895) (lf 738678310154043418) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14698373275) (lf 117656670437462) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 1035923578652721198) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018385) (lf 103365904982064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 120960775880792) (lf 3227943) (lf 3227943))) (node (node (lf 10847144907794660253702) (lf 1144009971319816220) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821735768226848774) (lf 102262098214970) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 846773496364531724) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 882809993186279486) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 8191327250706466537534) (lf 1138821)) (node (lf 12416524455) (lf 1135009369000722460) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 1035930175722487866) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 999920072951316492) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 125353251864604) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8412499018511429255212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 1144039658134208590) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072821) (lf 7010555462912068419604) (lf 2072821) (lf 2072821))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 810743596881182766) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 1144052852273938544) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 999902481704796186) (lf 3383707) (lf 3383707))) (node (node (lf 12819062935) (lf 126452897726560) (lf 12819062935) (lf 12819062935)) (node (lf 12819325103) (lf 963869282075787316) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 1022425980218163268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277113) (lf 6789194543922755797030) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 125351037091868) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1135019264605536332) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 990876589946519566) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 94563637493767) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 8412553061706957799468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1144034160575987796) (lf 14698602707) (lf 14698602707)) (node (lf 1908953) (lf 990899680093700116) (lf 1908953) (lf 1908953))) (node (node (lf 1253401) (lf 119855693643854) (lf 1253401) (lf 1253401)) (node (lf 12819308695) (lf 918829987132964910) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956933029675210) (lf 1022424877619511318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 936845490254381104) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1135033558861054054) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9298122882434240004148) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 6124958620587021942796) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 972880885416919088) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 1035945568885194780) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 981896875395989580) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 972880883135217678) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 95666437881902) (lf 11879456911) (lf 11879456911)) (node (lf 97318457409704) (lf 981879282807242796) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106488855) (lf 9371927891819419615318) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598884980) (lf 6494001593950499291158) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 7969822190145161576596) (lf 125353251864660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 1144009971320127534) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 124809066578008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473693) (lf 122058408460382) (lf 3473693) (lf 3473693))) (node (node (lf 99517413531813) (lf 810743593928343580) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342723) (lf 918836583800078394) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638257865) (lf 103364831576076) (lf 15638257865) (lf 15638257865)) (node (lf 3244369) (lf 999920075367235632) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646745) (lf 94567060045852) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 125351842578460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 981902372551442510) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 738678309751390228) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 98964972896308) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 9371927868729675431980) (lf 1466515) (lf 1466515)) (node (lf 999917878962176150) (lf 1035947768579670106) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093884496544365527102) (lf 936836693758705690) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 1035923579323858990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315920) (lf 936845486160740400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391789) (lf 1044957170078908510) (lf 3391789) (lf 3391789))) (node (node (lf 15503515811) (lf 98961684070428) (lf 15503515811) (lf 15503515811)) (node (lf 1035937878814244998) (lf 981886979388637242) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 846777894411108364) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 999903583498125374) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 990906280384790596) (lf 1138823)) (node (lf 15637749925) (lf 963882476215304220) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 8486529196882861523002) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 6124985643284297842702) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 9060614172) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 7527082324569524437036) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027423944) (lf 138546787516494) (lf 14027423944) (lf 14027423944)) (node (lf 16980549813) (lf 846777894947979284) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966248267908) (lf 963882479369502796) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 7527109347266800336942) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844702937114) (lf 1022435872064864268) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 8191291202118238208026) (lf 3260681) (lf 3260681))) (node (node (lf 14966841499) (lf 138547391594592) (lf 14966841499) (lf 14966841499)) (node (lf 140200551866543) (lf 1135006070466002996) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 1022439174357893188) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 855787294433984550) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3539313) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 139646433083420) (lf 11745452195) (lf 11745452195)) (node (lf 981896882577490058) (lf 112156629172300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 120957017636878) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745239183) (lf 1035922481221517356) (lf 11745239183) (lf 11745239183)) (node (lf 3288719405) (lf 918828887621337132) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 138546787385428) (lf 14698569875) (lf 14698569875)) (node (lf 134155989614776) (lf 999920073488187412) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825410069) (lf 125353251864654) (lf 3825410069) (lf 3825410069)) (node (lf 104465954128022) (lf 981880382318821422) (lf 104465954128022) (lf 104465954128022)) (node (lf 9224371956382669815962) (lf 1022439171270885398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 103366442352696) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 783720896249823260) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 9298140896832749518900) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999238) (lf 720657313635139596) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260743) (lf 7969849220534656024624) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 119853210615836) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 112157703012428) (lf 121510062301381) (lf 121510062301381)) (node (lf 974965) (lf 7305793436785970806798) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 1135002772535476270) (lf 14026940557) (lf 14026940557)) (node (lf 97318323159184) (lf 94565516869676) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151126) (lf 1135024762163822678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549853) (lf 855787293360242710) (lf 16980549853) (lf 16980549853))) (node (node (lf 50031738724379) (lf 7516880903) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 963865985285799982) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 124807187562532) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424547) (lf 999903581619077182) (lf 3424547) (lf 3424547))) (node (node (lf 6641602578041397330052) (lf 95663149137948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 8486421110491804434490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 999887087602483212) (lf 909421) (lf 909421)) (node (lf 3391829) (lf 936852088934760504) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006739467) (lf 95666571690012) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 1135033558256893980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 117655261069390) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056371) (lf 855771900063236116) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 102263507501114) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 1135001672419639340) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1135032458745249888) (lf 1777753) (lf 1777753)) (node (lf 17114587327) (lf 846766900234190874) (lf 17114587327) (lf 17114587327))) (node (node (lf 156132597465100) (lf 1144031962022789206) (lf 156132597465100) (lf 156132597465100)) (node (lf 139100906021037) (lf 837768492375031860) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 999895880944042032) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 7674638258362913259556) (lf 3522861) (lf 3522861))) (node (node (lf 2751782949) (lf 98963563118620) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 102262098264122) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 855787292689154060) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 972886383780364358) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 120960776110168) (lf 155655)) (node (lf 3825541157) (lf 102260219002908) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 963872582355566650) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 7674701295563557027852) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 9060335644) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 6641611587432091074604) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 1135026961187029070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 999887088139354132) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 981886982274367546) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 1035922479812231212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 138546787516512) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 990888685379911706) (lf 3227907) (lf 3227907))) (node (node (lf 10805764239) (lf 1026940570868416602) (lf 10805764239) (lf 10805764239)) (node (lf 1135011022429913260) (lf 9371783757939645825076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 124809335210040) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 999902482375884836) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3309929) (lf 990910679236673616) (lf 1335443)) (node (lf 3154485291) (lf 112157702848540) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 1144016568390123578) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 720658413281001486) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 139647037456412) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458762415) (lf 810742498443296812) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912656949392) (lf 1035945568885194836) (lf 114912656949392) (lf 114912656949392)) (node (lf 1684415537855905878) (lf 120958896734228) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 118207768879251) (lf 1135019265209892940) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 837765194645454894) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350171) (lf 124809334865934) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 855774099891798052) (lf 3244301) (lf 3244301))) (node (node (lf 855771900466610318) (lf 125353251962980) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325167) (lf 98963563380788) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 120960238510160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 846777896827027504) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 126450682986524) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1144026463994544204) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 846773496498749454) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 810743599364210734) (lf 3288473615) (lf 3288473615)) (node (lf 7583703085) (lf 94563637772332) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623764) (lf 1144040757645852756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 990876590483390486) (lf 2072827) (lf 2072827))) (node (node (lf 14563877015) (lf 139646433083399) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 1144009971320078382) (lf 3825639465) (lf 3825639465)) (node (lf 138553297944780) (lf 124805711134758) (lf 138553297944780) (lf 138553297944780)) (node (lf 3277079) (lf 1044936279357980728) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 94563637493788) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1135006070466150452) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 990873291277369356) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 990899681972748336) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1144034160575987740) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 1135019264605814860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 720658413683654676) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 98964972666932) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 8486466138791496826924) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 1135024762163953750) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664395965) (lf 999902481436360726) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111123) (lf 981902375437156438) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 9298140893534214635566) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114587355) (lf 1022424878693253158) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 120960239009872) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 1035923578652311580) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 963872580610670650) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8191093036038052151308) (lf 909355) (lf 909355)) (node (lf 3408215) (lf 7674728341350577111096) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 1044957171957956702) (lf 286739)) (node (lf 7046897705) (lf 1026922976333217820) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 8486484160886587736122) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 990906276626694156) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 119855693643804) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 7895990184446622285868) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 138546787385422) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564565) (lf 990882087907393556) (lf 7852564565) (lf 7852564565))) (node (node (lf 83417800140907063963435012) (lf 102262098051077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 6862999539014284247086) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 1144039658134306916) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 936852086921494554) (lf 3449251) (lf 3449251))) (node (node (lf 14966595727) (lf 1135026961791287386) (lf 14966595727) (lf 14966595727)) (node (lf 8523341883) (lf 918833286473154612) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 127558584074344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 7674737337554715590692) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3285391) (lf 999920078051590232) (lf 1089541)) (node (lf 3154468899) (lf 117653516173340) (lf 3154468899) (lf 3154468899)) (node (lf 6107553867) (lf 112156629123148) (lf 6107553867) (lf 6107553867)) (node (lf 1135037413527748780) (lf 6125012664882062114830) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 94566926106668) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 7896044227642150830124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1035947767908483156) (lf 6107619411) (lf 6107619411)) (node (lf 16443580633) (lf 990896381558767636) (lf 16443580633) (lf 16443580633))) (node (node (lf 14429642899) (lf 8926167118) (lf 14429642899) (lf 14429642899)) (node (lf 12416606375) (lf 9297996778346138517550) (lf 12416606375) (lf 12416606375)) (node (lf 122610245066907) (lf 936830092997951508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 828759099197292592) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619536014) (lf 126452763590758) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 21475344432) (lf 963869282746941492) (lf 21475344432) (lf 21475344432)) (node (lf 108203214782563847118798918) (lf 1022439175700070488) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 882808892869345328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 981902372551442460) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124496039062568972) (lf 963882477960216652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856716849) (lf 8191183109130111352846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 95666437783598) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526761) (lf 1026915279751987244) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 120957017702422) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 117653516222471) (lf 12416458905) (lf 12416458905)) (node (lf 1515701) (lf 1035923578652622894) (lf 1515701) (lf 1515701)) (node (lf 53332690034767) (lf 124807724400708) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 114361827065936) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499043) (lf 1026915279751708700) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 9371981916323250487348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 720660612170072076) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457359) (lf 8560226095687728234544) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 138546787385372) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 6443139150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 720660612706942996) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 98964972765236) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8412697176895033917484) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 119854284406874) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 792721505682587674) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 117656804655190) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 95665028595758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 124807187660848) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260711) (lf 1044953871544025176) (lf 3260711) (lf 3260711))) (node (node (lf 11745435815) (lf 837768490630152220) (lf 11745435815) (lf 11745435815)) (node (lf 118210990497987) (lf 1135009369000886330) (lf 118210990497987) (lf 118210990497987)) (node (lf 109412288176133264657432618) (lf 7674638245168773726220) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 936853188714823742) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 999920076306759742) (lf 1204357)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 102262098362426) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 1044956069225103372) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 126452763508764) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 783720900679024684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553310987325458780586000) (lf 126451354222670) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 7674638249566820237332) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 1144016568860000314) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973625493) (lf 8486313017503677579310) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 124805308317708) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 990896381961420826) (lf 3178761) (lf 3178761))) (node (node (lf 14966546583) (lf 8926396512) (lf 14966546583) (lf 14966546583)) (node (lf 1564859) (lf 981883680853704756) (lf 1564859) (lf 1564859)) (node (lf 134705812644037) (lf 1022431477776384068) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309881) (lf 846773498109362214) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 126450682937372) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1144026463994495052) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 792721504877281294) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 963864887183458348) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 8486340038001930223660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 125351037239380) (lf 14430134467) (lf 14430134467)) (node (lf 1908921) (lf 990906277163565076) (lf 1908921) (lf 1908921))) (node (node (lf 1677910037) (lf 119855827861582) (lf 1677910037) (lf 1677910037)) (node (lf 12416508055) (lf 7896125293534955274286) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 120958091526192) (lf 3178773) (lf 3178773))) (node (node (lf 87650737709102135901454371) (lf 138547391594608) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97322144410151951708749891) (lf 9371909858729212428340) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777063) (lf 7010402336126691033100) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 120958896963632) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 117655261069340) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 981896876469731404) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992432) (lf 120958896685070) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 1026916381478387758) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 94564443127852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 1026938369496318038) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915598884972) (lf 6789194535126662774806) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1269787) (lf 126452763508820) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8043744282121173909550) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 15235514528) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 127555966599272) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 837765192095219740) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 918836584202731578) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241481) (lf 855771899526365196) (lf 15638241481) (lf 15638241481)) (node (lf 3260753) (lf 1044956071641022512) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646761) (lf 95660598853637) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 1135032458745249820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61029271347279) (lf 117654187327566) (lf 61029271347279) (lf 61029271347279)) (node (lf 2007219) (lf 792721505279934484) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 1135006071070359604) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1026915279752134700) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 1135026961187209306) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 115457101795695841518534718) (lf 120957017735194) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 156132597514260) (lf 117656670568534) (lf 156132597514260) (lf 156132597514260)) (node (lf 9224227823600260169882) (lf 1135002771931398190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556769360) (lf 1022431476434206768) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440941) (lf 7674593222366639472676) (lf 3440941) (lf 3440941))) (node (node (lf 15503581351) (lf 963869282075574300) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 102261024522298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 7674674273965792755724) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 1044939579771912254) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 8191291225207982391364) (lf 1204359)) (node (lf 12416589993) (lf 981896874993221660) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 1035930176393625658) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 7010429358823966933006) (lf 8389500973) (lf 8389500973))) (node (node (lf 80999653353768227677749252) (lf 138547525812252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155303) (lf 810742496161595436) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912656949392) (lf 139646433361998) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443547829) (lf 990893083023835156) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 981896877879017548) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 837765193437495342) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 124809334849548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 990910675612794906) (lf 3293449) (lf 3293449))) (node (node (lf 12819030159) (lf 139646903238752) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 1144013269854961716) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 1044959921273897028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473723) (lf 972880884745830438) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 117653516222492) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1026932871938080844) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 7674584203072756809742) (lf 8523735119) (lf 8523735119))) (node (node (lf 11745222795) (lf 94566926385196) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688749) (lf 7896125292435443646508) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380672499858) (lf 139646433230932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1024123) (lf 1044956069761974292) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 126452897726542) (lf 5972893717) (lf 5972893717)) (node (lf 101167016493206) (lf 95663954706478) (lf 101167016493206) (lf 101167016493206)) (node (lf 139103053766861) (lf 124805308432410) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326229) (lf 936849888300892216) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 810742494416699420) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 9371927873127721943092) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999206) (lf 6051198665889813790732) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342663) (lf 990896383437815856) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 1026940568519524380) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 1135019264605683788) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 7674728318260832927758) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 1144009971790233646) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1144008871808499756) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1144031961552781398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549821) (lf 891816090379272214) (lf 16980549821) (lf 16980549821))) (node (node (lf 50031738707987) (lf 138547391594580) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 9298122879135705120814) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 1022424878559035428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 936856485370658884) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 963865983540641820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 918836586081779770) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893003) (lf 1044923083876270092) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 972880885953790008) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1812045835) (lf 98964972404764) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1144040757645852700) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 1135024762163740750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859795) (lf 891800697082265620) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 102263641718842) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 1144008871808598060) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 1144039658134208608) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555359906676926) (lf 990882088310046746) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805797015) (lf 1144031962157006934) (lf 10805797015) (lf 10805797015)) (node (lf 139100905971885) (lf 7896044232040197341236) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 1044959919931719728) (lf 811043) (lf 811043)) (node (lf 3359023) (lf 990888686051000356) (lf 3359023) (lf 3359023))) (node (node (lf 3288670247) (lf 1135006070465789980) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1144016568389894202) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 936852085981970444) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 999907981544636486) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 999917877149286488) (lf 155659)) (node (lf 7046766629) (lf 963872580610506780) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 990896381021896716) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 8926167068) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 6862972516317008347180) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1144034160575987790) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 1044923084413141012) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004497941) (lf 981886982408585274) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741415444) (lf 9371981911925203976236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103971162662587912732344344) (lf 139646433362016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 846777895350632474) (lf 3252619) (lf 3252619))) (node (node (lf 12819112087) (lf 119854284357637) (lf 12819112087) (lf 12819112087)) (node (lf 138551150149804) (lf 918833285265195060) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 124807321976894) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7674701308757696561188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3359083) (lf 8191327260602071187536) (lf 1597587)) (node (lf 3020251171) (lf 1135019264605519900) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 112155823816780) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 6124994650483552600078) (lf 16980484301) (lf 16980484301))) (node (node (lf 112711552868493) (lf 783720902088310828) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 9371756731943835041836) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 117655261069396) (lf 1728595) (lf 1728595)) (node (lf 2007273) (lf 999902481302142996) (lf 2007273) (lf 2007273))) (node (node (lf 1253527) (lf 1144026463994478597) (lf 1253527) (lf 1253527)) (node (lf 9002857884217955877012) (lf 8412553062806469427246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 124805308383252) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260685) (lf 120957286219812) (lf 3260685) (lf 3260685))) (node (node (lf 999887088542466190) (lf 1135032459349426276) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4228325425) (lf 1135006070466052148) (lf 4228325425) (lf 4228325425)) (node (lf 1892455) (lf 124809335406672) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7674674293757002055728) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171591) (lf 3539315) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 7516880924) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 8043744298613848326220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718383) (lf 7674638246268285353998) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 5435957263) (lf 5435957263)) (node (lf 7583703081) (lf 963864884029276204) (lf 7583703081) (lf 7583703081)) (node (lf 102762974708232082422267924) (lf 138546787516500) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089211) (lf 828750302433181718) (lf 2089211) (lf 2089211))) (node (node (lf 10805780629) (lf 139647037456462) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 963865983540953134) (lf 3825639449) (lf 3825639449)) (node (lf 16913244364) (lf 124806382223408) (lf 16913244364) (lf 16913244364)) (node (lf 3293463) (lf 104466222415934) (lf 3293463) (lf 3293463))) (node (node (lf 88253503491431971867082756) (lf 963864884028997660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 1144013269855109172) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498665) (lf 8191020978444014092300) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490125) (lf 7674737344151785357360) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 125351037239324) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1144026463994773580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 98961684070407) (lf 1543675923) (lf 1543675923)) (node (lf 1482931) (lf 963864885774172204) (lf 1482931) (lf 1482931)) (node (lf 122610110881943) (lf 1144031961552912470) (lf 122610110881943) (lf 122610110881943)) (node (lf 9335178535360133824700) (lf 7674701301061115166742) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627467) (lf 981902372551442439) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 9371927869829187059758) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587351) (lf 936839988602601510) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 999913477223727184) (lf 3162407) (lf 3162407))) (node (node (lf 10846892702916925472774) (lf 95665028186140) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 102261024473146) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 7010510422517748121612) (lf 811083) (lf 811083)) (node (lf 3424599) (lf 990906279579484216) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 990906279982137406) (lf 548899)) (node (lf 11342766245) (lf 1035930175722176540) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 981886980865081402) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 8191291194421656813580) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 119855827861532) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 8043564137036567134252) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 139646433230926) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 7010510426915794632724) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980732527781374738436) (lf 102263507779642) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996995733) (lf 810743596075876398) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 1135033558256975974) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 972880883940524058) (lf 3514795) (lf 3514795))) (node (node (lf 14966841505) (lf 1144034161046044762) (lf 14966841505) (lf 14966841505)) (node (lf 8523341871) (lf 918833287546896436) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 1022424880303865918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 990906278237306916) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3375473) (lf 1044957174105440350) (lf 106501)) (node (lf 3959808043) (lf 119852807864348) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 1026932871938031692) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 6493947546356924235790) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 94563637493765) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 8043618180232095678508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 119854284357716) (lf 6107586627) (lf 6107586627)) (node (lf 16443580601) (lf 8560145015501272629268) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642899) (lf 117656670355534) (lf 14429642899) (lf 14429642899)) (node (lf 12416606359) (lf 9371783754641110941742) (lf 12416606359) (lf 12416606359)) (node (lf 122610245001371) (lf 124809334915092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 103365905481776) (lf 3260687) (lf 3260687))) (node (node (lf 999903581216882830) (lf 126451354222599) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 21475295280) (lf 8486466143189543338036) (lf 21475295280) (lf 21475295280)) (node (lf 108203214782563847118798886) (lf 127558584336488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490115) (lf 891816092124102704) (lf 3490115) (lf 3490115)))) (node (node (node (lf 335877) (lf 3187075) (lf 335877) (lf 335877)) (node (lf 11068532857727317475340) (lf 117654187327516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531337228) (lf 9298122895628379537484) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129722695761) (lf 855787292823371790) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526737) (lf 94565516820524) (lf 97318524526737) (lf 97318524526737)) (node (lf 65427317923927) (lf 981902374027870294) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436586065756268) (lf 6493992586751244533782) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 119855693643860) (lf 14563942553) (lf 14563942553)) (node (lf 1515689) (lf 95665028497454) (lf 1515689) (lf 1515689)) (node (lf 69825498701915) (lf 124807858618438) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 118759873577048) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565667) (lf 94565516541980) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 1135006070466281524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 990876589812301836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490127) (lf 990910677089189936) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646737) (lf 95666437472263) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 139646433230876) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 7516880974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 846761402273316884) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1026919680013271092) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 8486484153190006341676) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 1135026961187078234) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 103364831690778) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868939) (lf 1026938371710943318) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 1135002771931267118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556818520) (lf 138001327194160) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309863) (lf 122060555944030) (lf 3309863) (lf 3309863))) (node (node (lf 15503532199) (lf 918833285130780700) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 1144016568389845050) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 990888684440387596) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 972881985733853246) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 7674737355146901635140) (lf 1335429)) (node (lf 11879653541) (lf 112155421147164) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1135009369001033786) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 720657313769357326) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 126452897726492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 9297942734051098345516) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901283135817486237712) (lf 1135033558256894030) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 990888684977258516) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 112159112151116) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 810743597954924590) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 124807187365900) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 990899680496353306) (lf 3211529) (lf 3211529))) (node (node (lf 12819062927) (lf 9060614240) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 98962489589812) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 1022435875822960708) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 7516831772) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 963882476215369804) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 103364831592462) (lf 7584210991) (lf 7584210991))) (node (node (lf 81605370723237347941498886) (lf 94566926254124) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 837764096207568940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 126450683084884) (lf 14430134419) (lf 14430134419)) (node (lf 1777849) (lf 8191291198819703324692) (lf 1777849) (lf 1777849))) (node (node (lf 3825410071) (lf 8926265422) (lf 3825410071) (lf 3825410071)) (node (lf 12819259559) (lf 918829987938271278) (lf 12819259559) (lf 12819259559)) (node (lf 9224371956933029609626) (lf 1022435872735952918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 999895885037682736) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 139646903238768) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 981883681256456244) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 999902483181191216) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 1135024762163740700) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1026932871938179148) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 999902480899489806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 1035923580733145134) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 1026915279752036396) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 1035945568885276758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 846773497035620374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 32437539397651) (lf 7516880901) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 963865984212058158) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 124809469231198) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 936853186835775550) (lf 3522845) (lf 3522845))) (node (node (lf 125906229469349) (lf 918829986595848220) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 7896125300132025040954) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 936836692819181580) (lf 15638241449) (lf 15638241449)) (node (lf 3342673) (lf 855787295641944120) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7379454317793767374980) (lf 95666437472284) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 1144039658134208540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 1026938369496236110) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056419) (lf 828750302298963988) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 1144013270325116980) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1035922479141093420) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962077846) (lf 1144034160576168026) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17114718431) (lf 999887088542007322) (lf 17114718431) (lf 17114718431))) (node (node (lf 156132597514252) (lf 117656804786262) (lf 156132597514252) (lf 156132597514252)) (node (lf 103916399665325) (lf 1144009971320356910) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 936845487771353136) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 846773497975144484) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 981883680853491740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575462789254) (lf 1026922976333430842) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 990893082486964236) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 120959433932868) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 8560226106682844512324) (lf 1204363)) (node (lf 15637815465) (lf 112156629106716) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 9298194943326812946490) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 7231790287708884205582) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 139646432673797) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 8043591158634331406380) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912656949392) (lf 981902372551442516) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800679) (lf 855787293226024980) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252013892092182534) (lf 112159112298572) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 6936804533563976614036) (lf 837765193840148526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 124805308334094) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 999920073890840602) (lf 3326217) (lf 3326217))) (node (node (lf 14966513807) (lf 139646433230855) (lf 14966513807) (lf 14966513807)) (node (lf 1564847) (lf 981883680853753908) (lf 1564847) (lf 1564847)) (node (lf 9003074085041039229092) (lf 1022435875957178438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 999902482510102566) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 119852807913500) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 1035940071327039564) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 8191093037137563779086) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 94565516541959) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703087) (lf 918828888426643500) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 1144039658134208596) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 8560289130689348747284) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 8926396494) (lf 5973155865) (lf 5973155865)) (node (lf 104465954029718) (lf 1035923578652573742) (lf 104465954029718) (lf 104465954029718)) (node (lf 138553297944780) (lf 1022424877887946778) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162391) (lf 972878685319921720) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 837764092583575580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1026919677798645812) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 846758103201513484) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375437) (lf 8191210149419573297200) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 1035947767908483100) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1144026463994642508) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 8191237152325639897102) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 837768495663366196) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8043744281021662281772) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 9371972927815693402198) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980484317) (lf 936852086653059094) (lf 16980484317) (lf 16980484317))) (node (node (lf 50031738707979) (lf 139646903238740) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751532957909018) (lf 9371909855430677545006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932668993614) (lf 936838889090973732) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227941) (lf 120959433703492) (lf 3227941) (lf 3227941))) (node (node (lf 8412526037914533249156) (lf 981880382318559260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 9298077849736501100602) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892971) (lf 6493992581253686394892) (lf 892971) (lf 892971)) (node (lf 3473749) (lf 120958897029176) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2885787659) (lf 98965106622492) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 138546787516444) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364581849158054887438) (lf 1144031961552699470) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859763) (lf 936836693356052500) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 102263507550266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1026915280557473836) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603593) (lf 126451354222688) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089213) (lf 7010510430214329516058) (lf 2089213) (lf 2089213))) (node (node (lf 10805797007) (lf 119855693693018) (lf 10805797007) (lf 10805797007)) (node (lf 103916332548268) (lf 837768493180338228) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876195) (lf 124807187726392) (lf 1876195) (lf 1876195)) (node (lf 3408175) (lf 990893084097576996) (lf 3408175) (lf 3408175))) (node (node (lf 3825541159) (lf 1144013269854748700) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 8043744288718243676218) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 972880883000999948) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 120960239239248) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p35008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448642688668d9f1afc36790d3223f1afc34f86390ddd16c62bc85b0a23b186c36cc6890db1446e86986d4a2330854107859ea22f16042c281f6904f1c4c41385eca22b1c3c3fe50fd85de055436590fca227156c35f91110d9e214c38987f510c2420a888c55b085a18f435f865b0cbe1bb42508516a21f215c3fb510d8872442e21b802aa21308dc85ec6cb05de42f2883c435086200aa250c4a10fed441604a83c101fa00aa881c37b0c5209ca880c29d05b143fe1628654a1fb0e641ba50fb8b8a16ba87cd0cf10cd43de33286eca1eb160c2c2802aa1e71b2c1778374a1e312cc2b1853aa1df1a842ae86eca1db216c3e2c8370f8943ae309848b0852026c22550e98caa439e42a885710614396825882ea1c7184c86586550efa218c41750e18c56424286fc63321bb1afc37750db858a195a86cc57f0d3218842cf50d7847a0aca86ac1310675434e8578860a1a31a0427c50c38d7e430a867c84d104143361178290a197089415e8290905320a42f650c987ca16c2863c823106e1fa2862c0d905b1430e112838f0576430637a90ad052142fe2f687fb106e20aa85ec39506d942ee36085170cbe1b4a85cc4a909ad42de2598563026213e2376c6bf0dd942d63fa88630f7d42ce11782bf052142c63fa90af90c6214a3c0c8370f0142b63c0883710d11c6e416871aa1570bcc34180f9067542a61db83f2a14f012c2da82a103ed0ca601d820f036e077a18fc31f0cea0ca2852c0dd036102a601b82630151428e2598534a14303cc0788682809f014c027807d01393db6174836c9ed30b9c19d4f4580721a5c08d4f3989be1a0a796cf451e5a083479c4f458412082c7a24f639ed23db42068f629ed3103c2058f68a13f16042dc8608a13b06dc0ee509b8d2e0c8a84cc04d077a0fc284bc04b046608d40fb50959a9e0ffc6a85035a06a0fdc849c41108261192848c6cb046e1822089c0ef02254226077814902254206119862b0866182283fc4eb0d0541f620984a2a0e3013420b8076a0d7098c16d4d1184d21d72670c75d015618ac139475d806e02a2001c8510eb900060058003000201641f387150f73213c3dc46d78e26214c36b4b738d7a1e5c3cf87130e1e214c3fe8a798a32146c32f89b18bba1b5a386c1c50e191f0e07681188e1b0f24346809b0aee164440b870d0eea1f0c3c185eb08991d3603585108e0f12a427e84d6892f125c6798d110e9a0e241ca839f183a2dcc53c8ce10ac612cc09884f909e610542b184b3026213e44d8906102aa41fc383506382ca05a4015506189661b2429d843707e529e631f86bf0d42154c3778a7910c1416e4318796a0b306441a05047a0ee15b2822c8631009128638588648937126c03784a0a07304c40d74bcb891210a422549afa07214ea3a6c49719e634444d787a50e261e5c4309045179641fc3a68c1ca08b1afc0aa816b183a0e34840835f0bca199c37750439fd637ec2218fec935f344424b8cf3135e30745e5cd11071a125c67987011796152483e856310c2338453cc713100a29e2660c4890ae12f2e83f8ff30dc6405253cc56f09fa33024d7c6c902d62f2a24bca791a22411438987a510a6125c0aa815b183a1b2c4d78bcb85de0dd411e8b73071e1b2c4d582ef160a08dc1ba49af8d961afc1c4839916e60bbc4d58b05046e0dcc1bd906b1a1d26ae15d83ac8e9b0e5435f82ef0d960dd411e904316e5125e6888a79208a1c4c40287a50e9a2f2c24b8c1c8f07187c83147078d7e0e4482344978a9e1afc4d589af071a15c42b7817502ee0eb41d5840b027a032c10480590e321c1c3c187d3092e0b2c823c63f045e1bcc8328360892f032c2a786bf2112026c28d842d092d2f2e6888a79208a1c4c4298bcb20e2343a5e5cd1114f24114389874d05de411c1bc817520c22f2a824c5770d1e186482d50478a9e1afc823905910ca1c2c3fb9048a11f042c26250458a9e21843fa86bf1362330425585170a32178c0aa815b0dda1bcc60e86a107121b2c1778ce106ea04c41a08241047a4112846c2e9064d0a8e0d482a3034d422e27e856ca11308a43fe870f0f3e1fdc3858865071a42022cec57f0b39421e3a188490e59421636484330a71420e35f863d085a1bb43328516a0fb152435f856319c23254350907ca1031afc1ae86670de241fe2aa8c94a0fb18f4376507b8d8a189c21986e70ce614e23d5c86d075a1c4638887aaa0f30bbc3415077a096201282cc6bf2086416283ac6d50bbe0d72839c3d5005541c635f86d30d123302837c68b0c3a1b42836c6cb05de0db2835c6d30daa1a2c30e8bcb06ee2c12834c6e30e01419e35f86f10de6196c2ed86d0a0cb21943ccc8570f31418e04d824ea0c3042c660505f85be0d7282ec2ef047a0db282dc1c50b2141661c98b72a0af12242b650558d7e1fd43fb87130e16214c43286cf0bb61bb2823c6cb208e0db2829c2ef06dd20a642b8828a0a31b042558516a09f0aec31f838f07521bbc826c7a52097218c43050478d960dbc0aa86c1208e412628c84ab1981411e11e8b73048217f436587f70e1621948218d1113621bf40ca8341208b0cec10981f6a08718fc1c786f2a0831c3c435503f8136374a81ec5390d020dca81dc539207312e425d802aa06f160432281f50b8140d61de83f8a067154421483e508f940c6035807105b5) (ReplayFast.packedGroup 6 0x9e40e08590a1f718c42bc90faa2671afc899435d8d860d721afc6c306bd0d8e36183628dab1af436a46f58d7e1bd228dc6c10a35147e360851e8a2f1b0428b45198d82146228ec6c10a39163e2bb858e8b2315dc2c8470d8c3e1c328f1c04d23e5454e2c191e2a14f084485340a981b202a288cc57f223142a602690a8a20708dc88150ef8c7a43ba878c6c921e1428e36490a29edb1b2c7b6509d841e4272844c0392111044e01c81129a23021c68841f7809607da1fac04d07e90fe602683f887e701341f943f1809a0fc21fbc04d07ed1bf636386fc83bb00ec0ee45378d9214da29ac6c90a690dd636583748a771b2429d45338d9214ca29cc6c90a7141ee29e907a815b00dc05640ab806e02aa0dfc585037d0f0e2c183c2823300e408c41158072045205fc047017d17062c085c08f8700e43e140af806e02ba08bc039022d046e01c811a8b3f15fc2cf45a38afe168a2dfc5810b7d16f62c085bc8b7716042dd41db8076076a0f1c03b03c5077e01d81de83c300ec0f043db807a0f6a1ecc03d07b10f7e01e83de87bb00f41ee43e1807a0f821b6c6cb06d90dbe365836e86e31b2c1b843738d960dca837c6bd20dd16862bf85a08b4b15fc2d246e78d8a1b9a88bc6c922a52c2602591168e071c0c00840918122182254bcb09057e0b1454b4b0996ea0aec58451f98d0603fc8c751f78c02090c120868323eb12d425b802aa31f18042ff809721e941068c783388b5f18e42d747cf8d7e18f424086f520821f3a8f9c3bd07e50a5e14c8297067147c630c81c5049547be17783952245479e8f3804d09ed47b62c2860103be09d28f5c4290912120273ec3511cf947a67af858b1e4d479e27b84f3077e0fca8f2c14f0361478e20a841b0785478628784f49e2f464c01280f503ee0d0273ec34f00ed385e73f8e1708e639f2759ceb31e2e05cc70451df86a2049c19d46d78d7a1b5a8abc22f215f0e448574855a2ae2152857c63f0f2f1af485747138e261e5a8eec6870c2a1b4635e86d0a3b71e2c3bbc8370eed47662169050a3af05cc69e4d299a52356c17d8d7ea3ab0f946d0514b807200ec34b908c8efb452c3be4eed9dda39d40b98dd0a3a741341d546d38d7a1b4a82fc22f20bd094e1298608a3a312b42ac8518a15f1b44430d0af10c13fae7f58ff48f9b20dc3e651cf871e0e344634feb8b163faa8e6c5590dd9472e6e981731ddd1b5e36b8796a393217c8e3c711075113862708682a38b079415751bf838a46fa8e1c771049547061808819903220dc3c551bf8d1e15dc30c82bb044a163c12591bd902e21343ba51b98d2e46e28d7c2bb235d46e601c803b05ce46e28ddc8630ef946e61a68324a36f07146ad519da33a0162051c059233a028a8dac06300ce0b428d9c0390076042c1c38e8aa363416c3d251af844a0a423fac7f510c620142b64821904221343e551ad85de0ce28d5c837103116b631c85ac8e33212438c80588fa712643e98058a30701648c181c6a3530ca419e51a78d0e18542bb83250382163c36891a5902e213442c51a3853a07da8d0c4e509d206b28cfc7eb0e7f213c39f5189829a462241fc857107e19ba39bc8510e6d46763918716a337039c0905199a332152c2a6854f18fd46668cc8c8f0aae33728ccc5590ab631d28cbcc810aba332a643ccd30aa2321a8cac5530aaa31ca8c9c04900960d028c8c68f10832134420866e8e53213c39450c78d46135c86385ac8e472144391518f83420cf28c6c1310679462e0a7918981ba01da8c3c04900960cf28c2c0df00ed26164c2898300ed460e00187168fa71c6442487d28ebf21243af518182a201da3fec6a10ab212b428c87fd101e1e7c43583610bca1bd28bfc22906c145f609b813f09b526c68288689136145ee1b087a10a3d45e636485370bf61bf28bbd1530a72182425d84b9047208d401551758c3a1b528b9c2f705ea441a3d0c7a10f5a1ffa8b8c571208b41143fa46f38d82153c37947e7909a1f9a8b7c80f0f9d45b60708076a2d71eb43d04823906e208a8b4c2bb05251bce1c686f290c321843cb86ef8d7e1bbc333835ca2cf201c2b75165a0b6214a8b1c56522bd458632a82b9055d457e2f985ef07461bf28aec4ad0a96145a8adc07505b5456630990daa2af215c40347c990c61f22864c5792191455634f86390dd9454e2ff867d0a7145461f285aca1ef203487b514f8b8a19528a6c61f01362f2a8a5c8630f49452620e8076a07b1b2c81d8373207a0bd417b910c8e371c6c02c503b8d96181c120824320751e564018794a28f12b426d5145824e01da389c7130ee11fde3fb86ec905718cc37645ed905617b2885c6cb0d020bd417b910b0a751c2e3858854a287122c32b50bb85de43523fbc6c110c22194389870b10a61fdc85d85dd0da943f611e90fca28308f4304513fa20e1822890d1210fcd44f61a183aea277218c3fa50f78d82146c28c85e321ed44e635f86f2a26f1b2c121816f06e544d64038570a26718f43795131875a29e642a88570f4d203635e886110ca1c4c38588530fee29e2387c70f10194176365905ca25f090c0b390f3872a43ca896c4fd09b544ae36582ef072a0dba894c5fd224d414e3659052a237187488d86ec85af04c40d442d385ae01b416951278d960e5c37e51258d9605ac878512382620d02367c61b0d9d)) (q (ReplayFast.packedGroup 6 0x77a98fc10d000e027298ec0ef02294c6e1978682a63316641ee531788b60f6298ac08701554c4e087873526231cfc42147638ec61cea987c73f02414c3603d80b5013e1cae391872aa617189430482590b3d4c2608692c302414c1e179802a816f01ec05b52e7a5ce1cb2377d04b20b61bba982c7a70f4a1e6482586eea60719fc19e53018d864bfc2f6879d10d21bba97fc6630cd64bf686e92fba0ca0d7297cc21703bd4bde87486d0a5eb08640ee5149807a4522979c4bd0d054bc625684a919614bbe333835ca5db031479952eb810202d2974c0c71c693f0e20584051f854b9e3a1811ea5cb06cc0f452e3895a12a4659477d8efa0ea2970d1f509e548563459214a5bf1a7c88f90f90b594b7634084f2a5b706cc0e352d984be077296bc03d006e11a296ad13925a741dc2b852d18d960ba434b83730c021a0a83cc6cb20f14b3e0a5811aa59b08dc1b852cb85de4ac2964c4fd02164b1e25484c4a1c7438c15952c581ae02ba961c7370e814b0631f86f486071e2418152bf82160c0a95ec48918994aee177833aa5731a248ff52b785de0e5c1b752b589fa15ba93cc61724f14ace03582d8a5630e4c11e8374a55f0efc25e52ad88561132955c10b09914aa68cf8508a54f18fc5b652a5901215ba951d1f706d94a860fa8340a53f19942f18516a53b0d34948506790d62174833529b97d612245ee529983820f142d250618c7e418294bc10b15014a560e2868f0b1d4a4e31f9138a5230b9c84d528f8d121b4a946c2f103ed4a2e173834d06414a261198276a50f08cc159528584661822941c48708d14a060e28300a4ff185430e8afea4fb12ac28c527b8c8e0e6c37e52798792164293bc1d9064d49d65c78489173149ce17491f71ed9451e1b48682a24344848a352018d3a4802938c27908c21692937c7db10c949b68fb8372a4d71a742ce52698bce145a933c08500551ff60ad87fca4cb1a2c36852638c3a092a930c1d90b3d497e174836ea4bb090c1b8525b8b8616f292cc1d90b49495e34586d2a4ab1c7c42952538e321cb2896c4a9225949463038276a49f035c234524d80d61292925c26b0c11492639b8714a48f0764922c6250b49490e31183dca4830b7c1b1523f8d4213f4378923da0ee15ba91dc23706d948e61748682a46f1a2427e86d310aa15ba91ad11510d61bc2919c6870da148c611b8f6ca45f02243ae49b1895626c2916c6890d4213f4913856ea4570eec1ec52238da2434c37650558d2221024d8c6891362415428b8865244548a689084daa44f201c402870b20961b442ed86eca44b412c28b92238bc61bb2910c5c3243f0f8c2dd521da22a146290dd0d30da1486632285baa42f06ec0ed52158216132436887e110b9484e1db83f0a4231f143ef520fa21e145a906c3cb0f4601621ebc62307ae1672905c83f10c947b631091eca2cf13f44d8916689af135c3f387f8a413052408b5207847a0db2902c2df06bd480e8508116a18f185c863520183b20c828ffc61d0da126c6887870b136147f61e484fd09521a3426151fb82421cfc38451ed8d3216728e8c42b10494116822856ea36716348d3c4c323471f8440d519b8c361b428c4d0b10da5211e2448846a2ff42c4368517ba2ca0d828bbc7cd0ff545d62158516a2bb087c2ec5151885a145a88dc7dd0ff1438e0688076a19712cc29950c787921632861c42b20a1028e01780a2a1831af48d3508385f246ca83ac6c922ed41ae361917aa0c31afc860505f8d7a446a827c6bd20e940d62bf91ec9e2f0bcc78b50338af2431a3fec6c30ff926c635e89b099c30af487149af8d9226ba431c03719c1215e35f904e90a31a8c8a8484f8c7e430a426c04d2069212e02690609093156c84148478c7640ca2d7c5790b5d2116361905e908701048cd45ad8af216b241ec04b234520de10e9188906b1afc8e8482d8d8645fa412c6c122b9207e35e9174902f18dc865481581b241aa1b0c6c306c116362bb858c821b00c408641c9806607220e3c033038d0f3601a83cc879700d41e543cf806a0f3a050c02f01410276017809c813f00bc04f412180820482091c0410245047e020811e822300c408840b3807e02ca05bc03f016d02d601f80b4817300fc05c41e9808607a20f3c04303cd0f4601a83d083d7010c0f5410f8062043a1f4c04507d10f9e02283e687d701141f546f18d7e1bc23b9c8570ee51d3e42b874e8f83215c3e047db90ae1f6a407c85710291c7e431871e8e3b218c38e47d590c6207a008c82d00211ed641687b48edb20b43b64761905a1d82393c82d0e4d1cbe416872e8f7720b43ea47ad905a1eea382c8490e091dae424876a8e8721243a1478f8f5a1e3a3bdc7ad0ef51d5e3d68756876b203c1da47e1901e1f823e3c80f0f8d1d5640787548bdb20dc2f64803906e20d20dac84d03691e2642687888fbb21343ee47b7909a205a3d1c7a30f6d1fce3d187f28faf1e8c3eb47bd8f461ef2352c8030d49200640188248f0b200c3c2476f90061dba3b1c8030ec51ece42887b28e07213c38147af909e20023b3c84f0ecd1a9642586a48cdf211c337475b908a19ba3acc8430cdd1c7e41e866e876b1ebc1da41b58eb606d238ec7590369016638f80588e2f1c7402c47158e2e0162384c71500b1004638480108e0b1c1400851f38792185c346844d0132) (q (ReplayFast.packedGroup 6 0x24e633e8581009201344c984f912da475449c51978432077a6d6c6e92332465a6d0cd491a860bec6934d3b9b4236b42698d3aa85350849aa542781de021c87a54258afe1604a11c07300e21762a10c06d01ba035c81a541f80da06c2a0ec10b1979506e3ff916b06bd5066216851aa3ab15748ea54178842505607084a2a8271a6437352618d3a4982a08c5590a9e3002a07cbff0aa6302a954d2a9024110062f785f705650fa620083b309820fa428487ad0fdd5036312859ca8170edc1ee44ed89da1a0aa04c1b703b5501e06c875c851f0a3c7ca540585ea09041b64efb8b4a086c2ce4b31892212345984e8b9df637840b98e8aa80718ac13c54019c063e141248fb6a7ff03640708468a7fb1aac341524f81be493a9fdc049008e06ba9fcc16b221605ac9fb8374a2171a0488553f78c0e090412189aea7eb03748f253f3895a147a9ddc3c927754fc62198532a7df0bbc9e353ed8432078a9f3c51f222a21ac87745e78bce279a9d7d28f13b521462bc88508bcf179c4f58397275e4f9c4ef86810bce27ac43b887b20764fae37e85fd02d60dd281dc6810a4214b481d8374a7cf4f9c4ec854d13c14f9e9d784a70bce27ac92c89d927ce4fa637f89e8a7cf183c9f2c6d1216245423fac7f522a14f7e3859336a7af47fc87390fea75f4ebc4f4860f27ae277c9ef89dd095a27842a593b313b14ebe2f393aea7bf179c4f585670bce27ac9eb89df072e49649ef86ff13b227844f4842d0a9a123430786d110b621743e6870f08fa15b41f193e389f613c29f0c5610df93cf687a90789e673ccc7ab83a71e794f5e2f389eb0aca4f842fd93d6a7c3179c89389eaa7bf18bc37e47d58faa214a9eec85b1006194a885c53b0872442a2f3c5e713c14f6e25984f0a7b312e425d816b06ea0904121802aa437486c86e53d782d614ea8e6c6a1239940f6296903ca7ab10a423e53c7a24a05ac30383748bcf18cc9cf85e70d3e1a844f289dd278e4f463748700a78f0bbc2c0887710f61b2c34993d520f247dc4ef93d1222a21ac89c838906ea059c8f781f323e9179e319939f0dda2194385938f13d221a440187c527ae179c4eb84910c22195c15c82c5137618a411b827701322f2c4ec45e78c664e7c376886910062194887870b271e27a434993d710ce1afc92c887710f61b2c31386e713b614f44ef84ab0a2e14642f3815510820b749e384fd24da27729ebc37b13760b143098657091a27629eac4b30b024f4e3499078a7a3129c8a889d8a79f45ac43690dca79b07dc19c53cb8b8a4f2631890fea78f21ac38789e10ade4e7c4f053c582d644aa9e1d0dd0bca0d729e0c0fd097943fe30990fea77f209c3b853bda3561fea9ddc58d088a4ee63e3881aa76f18cc1c69300a4b349644f053b58ba21aea9d3c3e521de157443487cd08f9496692c93a6a76745449d8d11510ba1b5292cd259275f1bfc4f553ad87463da29d5d1b107514e963639324a7471f1c41c539d87461bf292cd25913c61a344ed5259a4b24e744e95259a74a27a431092590d0a4e8c43493ab100626ec0ec859f0b86279c31986110922194a9d5c8691006496430f89e7058a18cc2488656a75308a41ae53a793d24e9634489daa4b3496443293a38cb6279c31986ed273f15544ec539d8d22276a92cc9db0f32443c4eb865b0cbe1a14344868d0d2227a44f189d30c4e4e7429e89df0a9e4e7c28b92590b3a17742f189bb13ce170c3768869100643fa9cec6850dce4e741bc837d13aa4e8611489baa73f275c34489e90c4e1a444e987730f32443c32f854f0a2e17ac2ee85e3273a11844eb868913d2189c34889d30d1a278c32d86850dc61bb44f3886910064e7c4dd82c50caa170c2cf81c104954e7e0ec859f04f6170c15c8654a73b198434286e706f227541c6835ca7370f14236538985724e229ccc2e9211a0c840a48114a72f07643128272901f203c41853958ef620ea9c9c62308ca11b42ce80db0bae175403b539184f609dc0e6823900554e3e30786d4a71b0d347b4538ba1ca1bb29c4c1c104e549863129260a4e71b2c9395387a1ca194a9c2c49719fd03de07b80f90d5b1ab43414125804a007c09292e0a70742849b85381851e079a9bfc2fb038d4df607c80f70d051cce3de8732a6f719141575379a6d61c229bbc4c126eb039c088446f8bde17ec234446788de17d4233446388c61164304537385ea09041b9534b87fa0ecc087934b07954dc60a38114a6df0aac9a6536d8c4a167a9b5c73f023d4da601780cb0e114d9e2fb860708d54d9621084a4a6c70c5408b53618d3a16929afc4c107660f2a3c2c6430df90b2e38b878505954d7607084a4a6b7036c251535980ea01c428852b380e24aca9abc11f001a079a9aac14d03614d4e20b83f6a6a301bc0d8534f8bde17ec235534d8c564a129a5c7a30e794d26251807303612d565aa854b0aa22cea5aacb550a9a2ce29a3c075268b01b4251534381da04529a0c0dd05b201c40d8533f81ae479299ed2cf022a1a5c85052f78c1e4bda99dc4030e314ce607084a300ea0b6299bc60f24c94cd61738338a1a304c48689122a66719140fa85bca663200c3d4532f8bea181c139532d8c521a6c373445f88a6117c304532b827a039c994c4d302414c9e07d8682a64b0b9c34153238376077a18ec21b004a428418e93218b2e) (ReplayFast.packedGroup 6 0x53c797459780aa3ebc02b8fad1d223ecc2cb93290b0e130420b813501ca009c9af83d10f6253a639f83f1295f132c090535f803e10f40558deb08864d947d85329826a0104018804f2643039406093788b2f015c7d68e91026a039401281df05f253a21e7c13501ca00941d984c10b2e4ddc17c81df0b0e0f3c18e87b08b2f039439a831d8e7e4ca202ac05505530ff402b8fac80ab3a4402a86b31f65015e013931880ab009401394f326561d0439b8135289e4ddc2c382f903bd014e09a8041009e007c210841d1f623eb49b4935f1bd5013e0278fa5041a3ee41028f771ada35bc18e804f1f4a08347dc82051eee07fc7ca81f9004a009c6b68d6f1d224c647d694f903be4c842c394fd03ee0bcc02b86ad04fa013c7d281ff1f2a52bc76b805500a603946b68d6f01fa42ac78182a91c8a4b9ca4d4057809e3e9401282f3041a3ee4a578ed700ae007c00e8015004e35b46b78fb3289e3ebc2cb91f520fe13caa27c4c107664caca2783cea9fb013c7d282051eee08347dc802503f253e42e881dea9f7053ca5d54f9809e0bb484d54f785e61a0a39ec73d0fe61422357c5250a85013e00f801d002a00940138d6d1ade0bcc0278f7703f6081c7ca8fb929ee16dc2cb91f50d5e1a0aa7bc04f1eee081c7dc82f3295e3b5c02b805501ca35b46b78faf0d5e1ae48508fb31d22134c954932b09821d047d6872300a6009c6b68d6f083a0f741ec8595087a42843418e9101fa3c0c7da84611bd652960b994a4a9eb10741ee54f3a6323eb22cbc41707e9013e6b78d6d05e6165c0278683004a07e4185869503bd013e33980f301fa3a44781804f0d6e3ecaa76c1db281a077a027c055295e3b5c072811f0e821cdc00f804f05f24ddc0868fad1e5e53c47da404f80aa52bc76b80e5023e1d0439181f9003e00940ed81df048a18942ce8fb51e5e53c402794eca9e305cca76d4ed1bd553be6f58fb529db035ca75c4610155165e1a68596a9d34ddca70d36b0e69165e6b68d6f063a3a4417981f9004a077c2cb85990d063eb425b94af1dae015c02a80e5004e174435c85d51f660fd42608faf09a64aa2a57c1f91ada35bca578fa5066a3e5410081fb1f7203e47bb54afa9c235b46b781ff040a08347ca8f77295e3ee2a73c0d7015552bea57937ca9cb1ac49be54e381ae1d72a70cd6d1ade1a5c9be54df887a110ca6ec0ab1bd503e607c802526fa0c2c99054db89820f647d654d9876e10441ec54d788361442a6ac0cb0886027aa52c07d013d525609a94a52929534e03d80c30169534604280cf01550cae1958682a99f03bca53533b808a4ceaa66c015003a01da00dc013003601da7a2cf4502290c5e850811486170c5c1858682893b037c24e4117822e3d167a290a0a99711841ec520d808a0ecc90654c9a06208cc95954c78616077a045c31321110226044808b0c11531620f814509ce1442a61c47701694c6620e9318a813083ca0454c188e602d2a5fc28701655236018948ca97b033c3ae54bb806e035c03b54b9883e1292a5bc38b108952d61c682290ddd4cb61be932c85370a6c1538608a6bf0fec03787b126be10f405554b381d20bec08654b1849202828f1c4170b6e478aa57c597065152b6037806d07ba52ae01481dea953008c05f54a7829604523a6c06f0e995296961810ea947023c14d80bea9430a7c0fb8021017d4c5e20c9316a93702040594319863250f2a40c27304f203640555473869a50f2a17c08d21e950b6a178a66a5bf29bc5338a69285e4b7a3fac4ab0fe950863148671285a180433f949b284251cca408322a8431804a449420a93f19446a8549d869a5162521c4c11485526ea168d4aa93305046985497826a5256073811ea92719fc1a09193292304ac8c7548f90061feaa3bd4771b3a10146d5548d8e361ce4087548ba6221c22a44c03b006e09e2a43c07d013952162bf858525f1520e08a8322a6a301cc9a8534386460cec0a0c14126855206a3d8147214a09daa3fc147036151f638d8793069151ee0a380d7036151e62bf858328e151de20684091b29460e0d99182a8eb052498e531f8e321c543928737263d51ce0a681b101ba035c13b547188c20f7aa37c085017d21fe328887ea8db354c6ab856b1aa151ae3a28120a8d330c41e48c6ea8cf369c3288d78a8cb13346345463830205f419d5461828e046aa2fc0c30e3551760778118a8b71064a2254598afe16148cb5457a0b61e1aa2ac01f0155514e2c58d4ca8a30ca4981544f8f6a1d12a26c67d0b02160c1f984f4a89715fc2c2821b03bd46ce30b83c9236551266a684c11aa5511e2a584ad0a3150b6371942ca88b15fc2c183dc9003200438b487f850e0b2a43ec87d10fe01da43bc87710f601da1edc45b08320f6a8c3c67f230d509e01c9426a88706c40388143288319fc2c0858506760cf41cf81f6a87f018c03281b0a85b50b4031806503623552a16c62906fa50b2a1ec1490235290e2bf85811486291aa1dc2df06b9290e52285c5148536866d089f2a86321943cc835ea85315fc2c0806100be1762a10d429284150b6a168d55284319c4a109431036250e6a1286baa86f061419d54358afe160ca19c41b07b950c6a1091e4a85f29a42e28a6aa85b3554a14d4292857053403181b0a3ab19fc2c0858500e205444c9c1f7067925b60b4816521e9)))) (q (q (ReplayFast.packedGroup 6 0x14ca356c67506751a9e043875c8b9f1a049ec4597814a165611c80968a1318ac3ae84668a0f0f942e2903288b714e40c18532884707147bb44078ac6432a1e8c0e729290f3e0c0818f0a6d0c761a4936b0f210aa640085ce84f70bcc07f40019e5e000412cc071283d043e311859e81f7096430440f985f60d22000c0011e5d03c600e80150296107c03b404f81025302000c00101e603c400e80271ada35bc0a380fb1f62043ca6694bb1bd6013c206840501f23ee2027c0ef1e0603b476b80d11c8a01f401780c1008203cc078804f1ada35bc13d8faf0552530213dc0ed1dae00bc020804f01ca009c13d8fb3027253a4384427b805e03b476b804101de3c0c07980f1009e35b46b7827b1f6e11dc97582a98e5a1c6409b8fa506321a0a087c06f28fe000207dc00100af051c007c0df03610006095800f1f7200047d9840f00ae3a4402780e5004e3b5c02080fb021e3eb4260948d2626132c26884d31f6e3ebc1f8841305523ec2087ced700023ecc18e810f1e5d0f2e38d87ef0a150c7601384cb09a63ebc20883f0821f007ca77831d01f63b5c0078fb900023ecc02b8e911f5e1044207804f01ca009c08794db07963ec422d8fb4879701041e5410f8e7a043a18ec0fb1dae01040078fb900023ecc20780571d22013c072801f004e0c7499587410e7e1cdc0878fb529d637ac9b48fb10832116ca6d431d881e00c402780e5004e01bc06080d701a24ceca468deb1c8a1c94a6d807b087a027a07dced70082003c7dc80011f66103c02b8e910062013c07280fb1f5e134c1e78fad063a03048fd43cf80023ecc0078fb9081e3a441e78f770b16513a18ec31d1f6210647da845b09490c760078fb900023ecc02b831d1d210f2e9879368863b0104207804f003e3ed4a758deb26224da207dced7001e3ee40008fb3081e015c748804f003e03ec037841308223ec47d684c129be0c742688fb707960aa61548f2e879700047d98e91098201040078fb9081e015c018804f004a1c6c38a87390f664ddc1e882f90b0e162c0ef8f76863b3cbc18e8fb70ad6141c98887ea863b0104018948b0553031c0c68e4481f7000400f801d002a009407d8f2f25c203ec2658ed7001e3ee40008fb3081e015c74880e5003e04843a487f30a1213047d68fb529e20c7207dc02707e100060008f2e80ab1aa49be400180ae003c7dc8e910062013c07d8fb105523ebc00080551f6d0c760c18f0280ab060c0c68f031c8a031c040847326761cb405a400185523ebc02a8ed7001e3ee407d8fb1081a053c02b8e9109aa11c4000841b1f5a0ecc1f387bd0e92210a000c47109aa0104027801d002a52ec03b8deb018203449b480011c8a1ca4a6042a980aa3b5c020800f1f7203ec7d8840d029e015c027801d002a1054a5d80771bd6030406893691c8a1ca403d827b29863eda13dc415029e13942884055829e01547d784150b2d01560078fb901f63ec402b80551d2103f60b9807d01964674a6a405581ea3c0c018804f00aa061472280c726761cb497540579d2204d409e813b1dae3ecc02b8fa481f7107c99040579ada35bca72405588e211cc7db819f1c89014ea70810c801f014c7488027001e1acc7d984c11f5a3ed420e94ca801f015400786b51d223ddc7d2831f05f627ca029c6a71d2235b46b78053026a4df476b40539d22003c6f5805301ca043c39a873f1ada35bc9be935f1dad014e02b800f1d2200c402780271ada35bc0298fb3027a13047d68fb5083a0f741ec8595087a116c7d880cb08161c54391809f00fa3c0c07bc0fd264d015e0208f951dad014e00780551eee3a446b68d6f00a603dc76b4053809e039409a86b91f4a0bec13d810c801f3a446b68d6f001e3cbc02b8deb02e63c0c07a80fd01f63b5c1e58053004e35b46b784c101f33eb41ee85950d05015e00f801d01ae02ac02b8fb309823eb42308fb480af108ca7d400f9e5e3a4402b80f91dae01547bb8d6d1ade003c78180fd01f60aa4a66831d07971ab47d9431d81be3ec40608135008200c402780e508161c6c39c811105f61ad47d242a99d22015402b80f91dae04d47bb804f01ca05347d282fb022209ee39d8795069109c613885f704f5003e07c8ed7026a013c00f801d02e637ac7da94bb01ae1d74055845d29e2053c0a68245087a3ec47d68fb31f4a3f0c17d93770e721d843da81c7001e0f2a07cc01d01ea3c0c0b98f2f1bd6050ca5d405780de0fec20b8421084610747d78fb11f663eb409e80531dae015c797405388463ecc09e84171f5e0fec072831d00a5015e018804f003e03d478181731bd606140558e45087a483202ace910062013c00f801d00aa3b5c07a8f0305523cbc0a180f9080e015c0b98deb1f6a52ec06b818501561174a7884171c8a10f47d88fad1f5e4836063920c880f009c6b68d6f2632101c7d640579d22015476b80f91f2a3cbc0a182a9009e039400f801d002a015ca468fad018201dc83884211f5e3ec49a580cb087a537207ccd6d1ade04ec07c8fa49f2b009c02280431f5e3e5409784170b6e0fd2203c4c101ee3eca154c0551dae0fec1548faf00ae3eb42038fb3028a165e274851080ab01547d780571f5a165c2038fb3080a3ec420b8f2f2643053c06f94cc8b2f01547d78e91026a0104018804f0b2e4c8400a932920e14d7e072811ea653) (ReplayFast.packedGroup 6 0x56cad455ab873e4a82ad4c38b045e0d82ad3c4c11ed5569609881a6a28b06ac0d480bb22894ee69dc92ac8eb7130c3f0875aab4712cc34155a18c76209aacfc02907aa3beaacec39f2a61566e88787992b331474acbc5eb06c1560e31a9582ab2b021c0b8559387ba119aac8c39f067d563e9998a7cab1b0f1408084c8ab17056caab5395a72a195aac4c0f702e1561e74b95451b89561674895451b7d560e2458652901f203c329556d9fbe50f4752548da91a555aa40c1d92ada008ca40558187163eaaabfc6a310810a463c088030522195492dc1e524b555f60f28343067155ee32185bcaaf3106c1ec5577895610b428e55758bea181c13c5573858a0eb2ab8c03b006e09c2ab7c6470b3f0e8437e443f887e195a20ed361083a167aab6d24724c2107620e83d8aad718dc87f52778d3a49daab4c66b0bd9559e04d861f049955961ca836eaac70e5491855618c3e17b2aafc21d05a1557611b82e906ee0dca918c3772461556e216851ea28718d48a153f7a7ee442c1b9505d8d3a4172894c39722520dd2aacce971e0a05cc6f7554b8d1a0f24aa595578956554aaaac23721e547ce8d587c523e5554e215851caaa30224055554f8e524ddaaa6c80f0ca9552e9de8590aa93170caa3c3430d75551606c80aeaa8717bc2fd84648f231e441b95541a5960b4aa9fc6370ca941ce11e839906e14176311859d20e6167a784c1d100552dde1ca8faa8faf0e4c82e44958732543202cc0590fae125254ccb7715322c2a154c40d05513a7674e8f0902e637daa9ec04d07de00aaa9dc21303ed54e62fd853aaa6f01bc8f355358d5641e2a99c60d0b8a4f2c4079294aa6307d49bd4b77858a0aec5bb552f812a021c235515b80de456aa96d5230d0554ae255851caa53012402381acaa4f05047b4552581c20b6aa91c3c109794a5e94b8bd095330afc54c552183e20ab2a8ecefb00ea1074a8e551fa32600aa88cd11903ed54760ed859ea0db41b42fe86fcaa37184c126551988ce11ac01e9106aa2f0adc06982daa0e707448394efb8b4a3bec0ed5515904616c2907d1cd095a15649078864aa27445428d5511810e02b2a41d0ff104e20ba846c2e9290603bc84692f50645520e174939903ba01c410c9482aa1f170c32a550d847a3db2a85c23b03e206faa84c6150d0e163aa83c4330a6d443634082ed221a14ea7cac6371f29541629a85370976540e21c802aaa0307cc0df54ff897210dc29954fd88664382a7ccbfb148e056c65754f7857653ce11291f0a2c3191499981f50b864582a6dc8530bca536aa78c23720d953be81b933329d7105c1f8514f857e453a97cc62b28064be413b54c78c7e0afca5fc7ab227152ce30b860d18814efe15e8225277e0932a58c021046a5202a08c225057a41bc8f8877b10bd4596932916510894ea616f93a8a7271a549c9526d8d9649b2951c6cb254549c63119270863b04dc18e53b38a9a4eca985c57f261548fe2a9923ea3ef1b2c8fb4fb98c1e3ee27cac60f1f29503e58494f681030204a5f53a7a822503a1f4c13d07d104960328124a5ff18f49d3503d8a4240f22f0c5e125fd459e2a59166a06b17c481a4ce18c6e33828c2c0492309528609d94b2809f031c027537f819252c2986c0d329411c76061930c8afb08149bf41b58afa06d22bdc57d0e390ed62bd83b4a7b303649ec532b882e4caa994c21b26511ece1bc87b28b2f10d42cb53638432531a96dc1fb25b547560a291d4829305249b154e9869a4cd2428c63b10a102de06180b6a5b3085c96c52ed818e4bb2974c0cd25d149fe307927e8b5f1a7c2d74843826a210a2d6c69f0b5920f6108883c902b087440a49d58bce2752a5ec085297953960a3931ca947034ca51540b8822502aa37c0cf28dd491e34e9246a427104490950a9882242a284ec03b2139537e15f93aaa3930afc8e49336a83f0e5c836520d85da48329e7ccb90c1e32ec3098ad5279e53045fa53cf9972183c65d86111876507c29e8cab148217742ed85df02b6537c65e838d279e0d8433294e18f3e445428e54df9972183c37f8cbaa83f32e43078cbb283e1bfc65e541f9972183c65d861315aa4cb45d0860d196a1ed41bd8bf505be184461d85db0bbe0e34a32835d0d4245ac650886d283d4eae1c593ab296d53768b5885f0da5536e82d835ca997056c28d54c382820cf2a60c37b221152562ad851aa79f0e340ad93cf06c152363d08362a917128437a54658bb6177c97e544f8ace1e12a0fcc6d2272156c6558433080d504e23d9464a30308748c053d9842e097c16d537d842e076a18cc1490631043e1ec810f07b94dde20580cd0e114dae06d80ae86330c6418b536980ea01bc16c535f808204e438c526b83b649ac0ee41c98402162c0d981c8a6971a542cf533b81a602fca518090a65716dc1f953298b32077a993c0d90d4d4c8606d845d262903c60a580f102294c4e2f785fd04e54c461dc83d8a61f037c8f252e781aa02fa91cc09501261822906c2eb005546764d7816d005546160a19184a1971b2c91c5033885211127dcc2c523fe3ebe87386569f2b0afc32a4d6f88260fca15ad2eb01d64b9a156c2b50bfa0ab2400c63705251fce2bc8631104d1ef62e893328f6b1884a0947b39eda1a6c3c8c5f70dcd1d2643691388a131424232473da48611aa39dc4b30ac2)) (q (ReplayFast.packedGroup 6 0x40cab7ec635091a194ab7dc6310ca55be61e285c323d95bde89d961ea613039c98456f5845e0d728a1c61122855bce657854f19715bc6635854f18d95bbe3349174addb123432b56eb8922184432b56e98c66194ab73c6c90b0219148404c65891a3192660c55519814f5624493d4abc315545ca448f891e11f2224c6532bc21122ae9c61b2ba552c62bb86170d8618fc11785eca5330734a584783a5321e0a617c48d092230bab72c491170d5b8e2aa9132adc345ac436879f222a12b42ac86f50bc6147a924d24902215b7e2a79174adbb056caa950578aaa415ab6dc35706fd5b662aa848d0ad95b5e31e855d0de9098612882610c111d6e2bb83c90eb55a5e8fa91072d2e00aa784c69d1e115b0e83d819b2d855b56a32921aada71604ad156d1878a40cab54ca0b2d523042936c2e924d9597eb2f86ecad9b17bcb6656cf8c1e1b42b66d34f08da106425156cb8bfa591a193c2e9064e03bc9cc56c982163aeab63c6330c7a322ab62c049008e0692181c30310b15b0e219853d2a3e5b063398532aa2b12ac2548ccaa44310a4329922108f91fa6a8a87e8ad7f08bc3d8539784664e5ab5ec4330a7a101aab0c4292ac15aee37181552cf95ae60b5856322164f1ab5bc63f094320d425091ccad6b18cc8e656b3a47205c2934c6c10dda219c9348864aad308a43099568ad63427419e56afa37a47c2b56c08729cd5aae0e2929510320c12b54cab10e1a2f62b53c4330a7a14e2a8fc6272a3d515e16f8229038a0d8ca2b8304a5fb0e4431f822f25f95a962508518a237131488d8516ad4702c415b56a1a0b6204ab4fd3e10bf61ceab4ec23f056d1ec63208429104d0f363d883ccaba310b4ae8569b8bfa09dab4cc681260e10dc29d5697aa7a5a561ea83c2aa0753fca818532a787412c82d93c2ab4315e4ad045b18c7216c2b49c36f28ba3a92857c2290c3a42bab48c7d7280a07da8bdd17b0da5075e34e81d706495a3e219873aa4ab0b7c92a9264ad1b57fc42c530d84224c32a8ed51d2c4201dab42d68517195a2e25981310ac613ca983c2f1260d5a26303843708725224015568789661b2437186dd228e428ab42cbc309162e5ab41c16b2cf95a06a5a8770acff287c1e48a66acfb158c8514f09ac423c2295bc30d0d05474e8e9911ea0db12cc2b0853a82db0bbc89b92b7072e05b4836567ba0961dc2b07c56309661b2427981932c1e43c2b3cc03b00720c9a34dc69b264959de32393e0aceb416c9d456738a824cb2b38c38f2ccd49de312927683af075c0e881f6a0730e7c81c566fac7a2be415d8b6cacdb035c9aa566b82d64ac2b34c55b23b1547e29e86e6a4d3210488792688bc31afc2f052d78c4e0e5417784332bc605ac29e8243048214e425c84bb25ae547a335c6c30f3219aa4d8c559136148d62ac92351069599e31f90dcaccb29b48ee8a66acc70e7c7b45661838a19be3718e8c8bd30b741ae45e18bc219bc420916b10ce4f0a2f0c5e90bc1597e250927cacbb1b8c7775655acaa30641c78b24acb706b40d4808d017d5376a6e8844acb301ec06180a0acaf51bc0d35655871a0e2c5b842d184220b42b29c6c70c8e4502b28c6432c95593e3638647210159362b2956eac1358241ba53eb8aca0e749f5564b8aca4e72335c66b107d59265db95d5172d591e2b39126a5af01a403184a325ad59161e48c10ac870e8cb20c5670df958fe3718fceac7b0b1415f8a90ac770deca785639832a4a82b1bc1a50df6069ab1ac54d208b4114b0f405381ce04d4029563386420c641935589a4725622b18c3a321a958be822927cac5b20242ba539b81324e6ab15c6430b754a163149421250954fe15f953eac53106c1f0562785763ef43718faa8b3f191c2cf56259006202ab11c2bf2c45167e2b3859eac4718dc32b5621807a00ec2d24f099e121072b0fc54d23b158761d181310ace06b2b0dc05b005558661cf8f46ac2f06dc13a5615886611aaac6c2372bc54d862bc863b085a17b2097c12f096e03fa93bc1d926c2563493b478f8f1e217ab09c2ef072a43cc0b3919302c643d2aefd5df2aad584611282bb2acd583e886960d8bfe1a0ab05d0f32256582611b8386ac0f0e7c8b05569aad20d8a886c2eb2219581627d95f6ac0712ac0ad851cac03483434155ff8d121af4254957e8cd717a4335835cabfb170cafb47218e061c82afdc11d03ca0d02afcc141271957de34b834d0d7557d61ba837105d20e1aaa3c4fb2a8d57ce3118468abe3162c1e655ef8d2a3beaaf6c6730d7557ae20687189e7b05cc6ec416d82da14b479e55e9a8c23d42af3c3c92065579608588f6abc705ac87955e18b860f142ce55df82aa43caaeecb030b8a2c1aaedc6750d755766311934a86b30d642f655d7aade2d8aaeac55723b1574e21485ecaba319042f655cf8b864ccaae6c04b009a1702ae5c60704e956feadf88d48edb079c3b68744ab932c5c15d8aa4ab8f2bc415d8b6289930f2426455c58c1e1b62ae1c1b703ed57060b59128ab7f18942d055bd874e3d623e8c031006a13223d7c6230b41157e2af87af0fa144a61779128a4db1a7493655bb872e41b2adcc3a30f0956de11b941eab6b0eec98c557f8af255faad9d0a10231542e178950a8f1b1f843c655b1891640ca8d1d1a30b21553634686112a9a431aad7c1f129d14a2e34b928aab5b) (q (ReplayFast.packedGroup 6 0x26544cb973092ef25d44bb9730937315244dc89b72e614496b979124af0b012402684f88d9f256434489230d9e26b2bc1c09b18cd5dfe085975110ba1d540ba577d85e21a0aba5d68f184a30542aa8beaad1f0e8cb4746e5a7ee442c372960cad1f1524bbe8bfb0a925df460a977f0dfa17ec29d8a1102aa2fac2a88c052e965a2c5c184fb0d22042c0ba875710be2044369857518461224b478bdcaf0313ec2ba577f8a925df42598c0517d6154460a577d82d64fac3409538aef718a437357798d2e0df419156a383ca5a8ab1cc2ef2c724b2abbbd2cb047a19140fa92a103220adabbacff71d4a1304802577390ca1e64bb8c38d27511c4ea5b871329ed5dbe31f8796aedb0554250576b8672064c19e576983ca5d9e41190c8ada710b4b85917709095a662f286f4aab712b4aad562d8fba58b29cac6110c6e0af49ca95669097212cb6990f108725a62bb2d11f21f216ba864c6a32191580634b86c90bfe10e4b00560d8d92583429d576389521a842f056e18d3e1bd2784c4b9097617d478456d7a7524194b6b505589564152acbc38d0ab21a84256815b0a3e5b84acb524182b64902bb0c2bd22854d9630994828daf1b5c1b1444f81b64d92223c44f0bba111abafd4b72e0e54fa97dc229071a1e5e3cb975f0cc24beabafd0dd0cb61e5a919c61724655d7688a886b0ffe45acb99575b8b8216f41de94eaaeb3086c0ee42f585ea09041ba5757811202a2864c63b21915d5621b83c2a92b10b4a4a57538d22042c18257518c364992b6ac0870055568e36495a2a9b719b4332865f071a5194b6a94db0da10f3e219853d079d50fe031943f2cb55d3e0d4808d03595d3634b803b00720c92643d199190d58ce34b96329e1310e42198f08ae971a5c9ce85f9274958fe03781b12cb54cc6b1f8fb2a4b74cc41d648178c6e183c368885b0f020af440b925b25ed5d262a58551190954e6a9c86fcae8f55d423457458cda147a53cd1ff14f226aaba1c41707e55afe36196bea34b469486357418c0e1192b9fc22321e55cf62a88a3a85a3034c14f82d090975a2c85b841510955cee1c6921aa34b469488e5739849e03241255225a2764892b9bc62b08c95cd60f290cca5270e3c9495733871a4bbab98c39527f14b1e27e92c69c13026c704572f8c0e578a977d1390de2179497755fbabf61372ae8c22f2ba15cb63ed8806899312ac2644feb9fd63e029dcc3c9277249e23b0c7610f251fa608e81e50fd21372876c60d079243b488e49b18d4226c2b95c63322715ca625593e4ae4f1714428508b891a1b6442a908a981b30348cd50eda1da56c2b92c5c52df55c8e15f838b22624772b90c4ab0c2a4f92b8fc48d2c455c76b2585652a715c6e219853aa98f11a42a3548baaae42c488e48618c7e08bc1c88861251d4e1e31e855b0dd948b62ac948b1069423e42d88031f29308686193bd24f1307e15f9142983b18cc9c3882a9827037416d4c0da1ce588a262c4c51825300e319920e97030b148a14b298912154484544c5898a300c5c0904b183a2fe461086ff16512fe62a98be98d4220aa5edc38f298d2e065fc8805098a300c27e8b290ade154c37f8c20965313146018c1f18262ca46108553245a2fe2594cc1f183a304c3078b8117b60e945948be90c1e1234b8e4bdb8c1e1bf43238be92e3e2ca25c0cc13098a300c2b28be9181a283e25693b2898b131460947c18b864a52262d08f183e2fa4b8d87c118421554b9084fb098a3034b5e8bdb0852122482b880b0f9a11f41f190b6898b5c8427d8bf917d21f0461085552c3e12ac88887f9222a1f7443584c522660e24098938d1702042c507572197f22fa43e08c210aaa5c6cb90868109663034b0f91110ff244543c4886b22661bb41c4866702624e3486a8b8106864afc5075721ad1630345fc8be90f8230842aa971b085a587c3fd87cd026213d41f1847d091a3072847cbe92e361f0461085552e42216442987dd2276412c89986ed10920e24332865b181a04c4b45938d141e13ec5c0908f17f15c865fc86d90c1e30728a6c2bf07592ad615f82252a351f0660e86ff18265c845ed8c1f17d21844246859f1652283c3e088312c451f063e0870b2066453492b91dd078a2ad2b90cbe918261234b91860f183e5a3c606854d0ae25c8440357238b3e2ca46098be92e3f1234b8f5721a21e587c5fc571f8dfe307cb8ed62310621c2c30786d917f1306e219906c956b2ad460d924717015c6e60e86330c6e30842cf8b28a6af00840128170a30707ec8c147438e861dac9ab571980f602ca993c263264d5c5e34180f70a5205c28c0c41b007a011c0699180ae2b051c0895249827a03a49245713aa8a4b1479a571181b20b6ab87d0c707924ee2056c0ad2a22090c1b9570d80221d2c0b0570b895a155c8a85509aa1246948ee570982b650662a69418ae0f200c3ce469b8d8a1a6aaf8c4092be142063649080ab3f188cacf4081818a0202092c05d02495b5e35096d6ada71b24b6952798d1a49e22d8c69f0b614a163629284ac271804b0950c78d1a431aa80c2f12a014a5630c9294a6c706ec9b1537980864de2954c1392551470630c9295038a4702843d08701655bfe30b96fea74308bc9d05211890e11aa226d21108995c1625584a919a55c0e3109620ad1f14f4b47570181362b42b7fc3c90912) (ReplayFast.packedGroup 6 0x34e65e8830317463f54a1287010dc62f4433f8671064a050408a8d3901ca36146b1820506393f562bf85c31a1a19fc2c2867106365d64a1090c11a252e8e181857f1a1a19fc338832103823f542e18ba3284254246894fd58ce20c0c33f8321060619c435d8fd520ce4fd46a550678c0215fc2f8858504ee352c0ee806d23c93f5699f8d4a86070c0c1a68bd086073f5415c83430afe34348338b0b0afe3434a108d130c2a0be416f868f06862a94181506785be1a3c11481c523e2476c1804fd59faa0d5c1a6837f06ae50841c04fd5869a15fc68686010be251645e88273236e2c2a746c0f5285d330e2fc860121c62c225d1c5c30afe34342c28b0b2eb218649458bd10d1e34a416f81012d552d4654c8b4da8421c0258ac2fb1f052c3e20f84a295b357944504aa5a52e3322406c6972cf249ca3bec4f309ea15241f186b1a2aa43e42d846739e4e3cd41248dd884830e54120963b2855022e1778395278e04c4446961301160904b1d823721e6055485d83430ce632ec658854f0d62146425395348d631ffc88a871110d60eac8aa838f198656ac5a84673872a0bbc9e38131271a022c120823721e605543398ba1173e153c40690f722aa44545d190672b560e3c587467385de0e549e38131011642ec1a1925710a6217c89d904b0e2219cc65583ab071e2d249508c6b195a15548aa4673872a090417793c7011608dc879815521ee5254b784241a3de0bbc1ca9193111a584c339869320f212d48fb90f302ce12dc01581f303e20554098938d0d96477c08b90bb28120904045834303ca4f1c26583570dc60b4c56c86b1154a042c4ea838f0efa3ef415f89ce954b1ad435b86e32f1639ac7468eb91d7a03040208033040e103c09c871b0e8a048a358caa5162e2c54319869f0d612a961c7877d1f7a0afc55246b196222c4c2a7965e8ce709041ca8131271a0e1a120c88d05de0e548c990bb026244ac85e92a3048219cc35884f495b3022c4469613072a0bbc8f790bb068607948c993c70d2647dc83c90f3094e12d425b815502ce00ac0f881f31faa2d341c7877d23a62b625a6cb4d169218e434f854f2d4a1bb27eacad50efa2d2a045cfc9111a584c1ca90bb02624e3417791df232647bc365942b2c761a4ca04811723ee4a8c83c90f3096a12dc0b3802b03e207cc37186b521b20b4ca1f808b153254745e88bcd179217147ea551d95325474b04408ba8560e54b1d8fc90115582653b810b1d2d54760e28f7ca87f2ea46628add199254cc65f542b9f921c028e4c6cd0e010daeb04836e8483058c0b3888d23de0e5485d821306d60904a9e96909f930e5448ed0bb05de477c098859f289e159c35b963f23cd223644683e9112b167c380488d82620e5417783e925421f5c8f790bb0426464cb1d83790d262474446806500c601a4438889510fa224ca998898911b0e548f790bb042658ec1f487d706f2018c44688a90dc64d5416d88f3131b0b1479a488d85de0e548c991ef2176084cb1d83e90fae0de4349891d02624a8444696ca923b019403180170c425472446c88d12aa254ca998958911b018c01c810b2f151df631f838f05761df48d743e9872a005c8f790bb042607dca27834302624e341f4963b111a257c4ac88e5119a25741c791c8911b0e541f4963b1f920bbc9e38131217647bc10982372f1218ac9c6815528562634446891d2efe23aaa15c39507d258ec7e48131217647bc109801703ee08dcbc4862b0c1600eca158155287e170c35c85b709ee152493e87fb222a46ac42e978d0d1a431c3688924a87f0e5485d86ab07d21b2c1778395026242ec8f782131612005c0fb82372f1217bca1f85baaf1b269ca458920af13018c01b803b2abf0b6413a543fa0fe50faa15c6250ba24d2a1f4c3e92abe1a4ca15555f872a0bbc9e38542a85747bc1ca90bb04262c2483c83e900c6005c0fb813126aa50acbc685fd0dc642f2a15c3950d6a42ea1f4c3952176018caaf8131271a005c8f7821303ee169c58484cb05de1b2cbc485fd0b7242f4a1583872cb61a4c79c83e8af1f1aac83f5789872a42ec031955f02624e3400b91ef042607dca2785a71612132ca159789070e1a4c83c978d0d7216dc1f4d6cb1f8a0fa2bc6c5bb09d6596abc4d0bd0bee1aac3738700a8570e54a1590ba9f93018c1ca90bb05de04c495893552f113f1615d82c511b10fa601c803d1f9e3f2474b83e91f895e2603180132f115b2e8dc88a9116200e41ca887102165e3485e87d71d3e5b2c453838f11855e3645891b9115221c408591b9070e0e54031803921765e2e9aa86e31d055e2605f81a4811747bc1ca8131271a502455388c32c260bbc8c990bb0d561ad483c91f7254643cc0458add02ce47d44e883872a02042c86c86e3160e3af458585c516055e1e7ac86e31e8d0c0e18186d0aeb74c1c3414821908e2084428574b90ca443c8ec490180ba018428889012f0a1a0402580490d6e0cf29f8c4b327e15cc62599784ae5f4554262504580c201742884901920223f2483c42925fd2406484854900ba018427d85111202158c8228906ad1f190cae655058c8a07d4bad9284a2d353fc8319504a24b0afc92d96228f1f495c3c783049bd337a470283311be926e64dc85530ab233b24dcccd90a9e333a4cbc22522d125deb47974b224a26e42a489770aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x353433f9462801b02046c08101041208146b883231ab9000e0f38d950102360409d80031a66039c07c8d19038e043400680cd18c235c20e3c0811b0215fc2c282f905f635746c4826903c103e60018d3301ce079c6ca80811b0204ec2bf80cb001a043417c82fb28a23572006c0e7008236540408d81027600c42c085830e6a1ce439f871b07f60ffc6c994af07e9000e0408d810276084c3c9800301f23572002c5850b0600dcb6a400383ce365420a80310ed202046c0813b0006348401f87150e46084c39c8049020217e4300857f0b0a160c01d83231ae2001417c810d01ca001c074802b1a7e021c68c809d048a5d6484e8d9d1aca0ac4328828713cd00160408101064635c401f8d81027600c42bf85850652512c0f08d651b3a091443f400383ce365420a82130e721da402480811b0204ec018857f0b0a2c246b880031aba00ec7468d3f01d2043417c8329289607846c48d651b3a091413493031a321c8c101400384261ce45848d7103ce365420a8769009202046c0813b00620beca50810d1a7e00140068e8d0e2a00dc0018d190492071a584c0811b0204041918d5d2942064469f4415818e34840c28d4c8427079c1098414853f084414f8b08882b079c6ca87690102360409d80310ce21c6c0228d9318c6105420b86ba98c700c40f38d950ed202046c0813b0e3601148db8d928ed30fec20583ff18c6365a101c07d019202720f3cd4d01be3f52040cd4d0102037c9aa40819a9a4d546c78d71040602040f382130e4619fc06b80d11a3234848fb807b013a05cc6be8d3e8103080c6b28d8f1ae207f410980430ed200c40c08d3f030e062c6998d21026a494c04051f78afe1614122824925ea35726c7d1d51a99084e6ca80cd018e032c6b88d211a3247dc6c442038ed236541098b09040603340638d71053e3482101c203066a34cc09a929700621c6c3a294968407084c584827d0afe16149e487450e5e080c6b8829f1a425c6405c8d1908e64b646c98d5d16a2081c6ce42038afe080c6ae8329062236220f3c7412792079a3b4cd95081651dc35c8d9683cf35943b493c706664e0435a8d9d0402363c0f381b3293a35726c7cd8f0bf21bf41c78302a7034f341998d8f0ed252746ae81b32702067c69053cd84021ad46ce53c78e824f1a9e4c335278f525c69953038086080438a5297808601046b283351a651d861a48761038d318e6318d92864719fc3388d8506465212939c269297947de04280a88f571eac88f4b058c6618e458251efa4a6526a8ebc0390b0a160c04680ef0055474e8e98d4e87b715fc2c183daa3ab053485251d39a8a16ac6ac51b78b02160c1f95187843a549287bd4491a4d438e189943c96172c2c6ac50bd82c6059c87a50bb83360dca833d2952d424ea27ead3552885362e68b8d890886362a3eac7d510a136ae68a8d470492350a6bfc5850b06018cb0d4d7d82fa0d026bad1d71a4d342e13a838298c716042c184e907e9318633f85810b0a0cec41e93029617514c6a1430185be0c0232cc2df0e3d0c0e32c834d0e025084181857f0b022c2c67e8d03178e54cc57e4b0b9aea016c031806f0cb21ad41a6870128420c0c2ff857f0be216042c183dd1a1620dc06f924f161612445618c6318c254cc5c84d0b8b0615fc6ba806f0e0217c433894210cb20d34031961306fe1b9c1ee805b0d6a17e42ff86010b0a342c16980d327fe0e7c15b8335034a418c2a04d0ba842342c1814d758cb21ad41a8834f0e02508418182db0362342e6ac90bb058a35b43718d78961736ac6ba82c52175196638094210cb21b8c5854b4d8cfa19fc33b8671030e06048fc4b0b969a35b46bf8a99074e0e7c6c3465996162d3438094210b0215fc33f86590bb2085419c839f153235e232cd1870cfe16042c2806900ea510409590f50cb2067405e93cc8cb301d4a208131161610845a685810e022c1ca1086591066433c35985c30bf218046858d7928da2a640d082b29a1733746818851191d2c1e583942503612c1e2bf858100de01b42ec46598afe170c1818583160e53d432c4b078afe160458193c91a1519662ff85f10b0218347ea8d7d08ca121c32986590c620b145834fd58c1a3f546818b0709220b1432c4fd58c1a18c49e5865309222bf26becc6327962b0a5a8c5810b065d0a5a6c5810afe2c2c10f915d00de2d3416d4b0b86062d3433886bb161635f4a1a85ff0cfe15fc2f88b5105a642f46a18d4d0b1633f41cf833904220b6c07093ff1faa35425a8c303169a35f485d82c520ce2d4285dc57f0b025772833c5f90c02351c83390e296a319c435d867d0b02160c8ea8b511a8e42ec28890f70262063c1f984f8a1ef19fc86a50bb8cfe16042c28075288207dc0c383389afb2d3485d8d59217a35f454c85f90c02438e1cf82b2a17b19fc16980dd05b60e7c0f68338a1773564833c67f031650da7eac49118c136162bf858504ba085c0ee4d39961217e4300839f288206141594b0b8cfe15fc2c286710d761c04a1081dd213a2c2c19e4d0da8ce36ba5d1cd59293e351a585c07100ea04c42884303936e0c0cb098c2486070c0c38082f906ae15fc686858528422c2c0f081c506fe356a181cbd117460c0c38086e31aa90c0e1818d390ce22f445d186bb0bfe19f438086e31502479422d806d19ee51040ad817d1a81) (ReplayFast.packedGroup 6 0x4ccc4d14d33a66626ca698c577232134ae8b891d0931f45c4b8548a1931e228268cd41b0a31263e032806300d2263cb2686ff125a128c4a881b112b2150c2468f6495b3183c68c498fac9a019403181b1131e26a437f8542935300e401e8928931f0194034859f0a21257e7418f3d1de924a67af95a71d05228603280630072257c8dc870115b234ac46187a306f622844c7892903623a0a494c8fd13520194031853d036224a2450c915114200e400a80130a26056c0b886e31ce134ae4af8ad911fa26a447b806500c600e401d81c5036239ca690c15b28ad347e34a9244933b18ac13a4929936e2674031803d00d224a425283c909223d7268dc37922951d8e3b187449a3315448454d1587ca42e24bfc90b11fa244a4bed33312a9250e1bd87a29267185430e88b887ff01ec06183ff2e3124be2bb88270ee247c23afc39f0ebe01dc00c85492ade24bc098893d18ee0fcc85b8933128626742a6898e926725f44bf85551265330e34691b298ef4ccc0fa86b9067d25f62a7855b126d24f609884f323ce1a04ad5492f8ebe01dc49785492ade24f44a18551133925ee4618553116d24be2a4956f125d25aeb579294925f25ec497855512d525a631186952c4124f62ae8553126d24d600c94ee92631a5c17395a292070f2482448fd8d325c0a3d1c2330c5252223afc5492ade1d7c4a3804d0a9255bc3af804b073e43444be855113411d9602580490d020d023afc04d206e012c02385490ebe0e7c15693fb05721e8c49e89310ab224d40b5876511f91e8e2ae855b12e625a40b589030ecb0e343d5475f809a012c024854909f21a041cf83408393032412481c90eca1d7c3d187252be2002c0504c63842a105c2db85d89747058c17b92b0811f2e8c05f85b9086a023c3044ba381aa104ca5483f28ec700bc01f945e8afb15f43b194a096131b143658380917f095491747d38ab65c823c9c61727751dbe2a3971b0a851db63b6901d08e640623b6c47b08ee405a1fac0370b0a160c1fa47178cfa13d4209944c8b8f16042c18d6e853f10843b4420387660f9a028c051023d071e3b6811e81ff15fc2c085d881db19c435d40e58cfe0cea001c0030f2603fc001857f0b06347ca7a945b1ab2171c6a182070066011c01e8d51081a0394a1a8d53053e351c3e980cd038e1d7c9af8d3101da43d40428dab066a351410192da838f071c69e87251aaa15fc2c1947107be345421e807d26fd0a7e2c18d51053e032c68a857f28e235521a9c38d09890a7e2e3829f01ca35140218d591aa210346a1820700660d4c38b876f1a8a3564103857f2816474c9724353a86a354c09c949881cb35646a8840d1a4e2c2468a80cb06a6039409d813d1a9246046a940e58b8e350c14f8d45008635641038033007a15fc2c187150e46039469e8c772949039614f8d45008e16142c1808d1d1a00ac69880e526f10d4e6a88b091a2a032c6938d59081a171c6a182070066011c01e86010be216042c286711a8e2e8c6d58275117e318c7468d31026a0b2c13e8d551a9650d437186bb070e0be41a9918303ee351263bc43d07bd318e68a8d75139d2c26a6884611aa91f4e33884fb0d75171e2e38671286a1aea2e3d4590622352a1edc31b289503fe00180ff0b8e0f6a3c9d35128891ce609a930887b716048548d4f08e61ce207fc0ff07b615fc2c1800329ea15fc2c087931b4628d451985c5146d1cc63b787308ed315fc2c0915c8e73516c6a843db81fe0f6c001943507c615fc2c1876929ea1ce23b4cd5307c619f469884f509a628b239cc581146a19c48e983350d750f6e0018739000603fc1f183db286a060c33e84f102fa105451643db80060f8c0588885007a463c3b480b10cfa19c4442867f007a19dc8fc857f0b060f7ca1a8a2b087a06242788a2d07b613f4518476987c619f42bf8583286a03b427a8a2d07be28ac518843d09fa0f6e38e8d1a81ff000c1ed80ff0ed251e46aa47698afe160c3388d151aea50d46a590e329ea1aea07fc3db00061da407f944500de51fa07fc003016217fc3008097007a19f433f86770ce21f4c07f91f91afe21fe02e81b08fa702c401e804929211e4e2bf940a8ed3000c39cc0d7036201cca2243db8b8e0f6a39ad1951b59171e2bf80030b064d441ee44159a76105426684d11a6910566cf84d51a6d0f6e39a8415007e000c33e857f0b02355c693803107b6354485480c708ee353c84a8d55286a354ca3684f1027a133463b8c791a961b8c63e86150d0e477442d91ab0b1a17142e387d2800b012407a800487b70f6c6aa47358306352c6aa852501f11cae3718544882b000c077944500e604521ffc72b01390fee205850a87eb011c933432383fe0d2206ec6e30a8d020622e8546800702040018d2b007235340a38183036206340c7806f00da016c06b80dd1986524a109c19f09e9080e17c87c283cf11749b540819b32079c04041c7808e475a086cae10136312207cc6e30a8502066a680811b2a366c0018d2b0cfa16042c18147036201bc06880f91a4234fc23b83f302fa364c27c8d3309aa31d2040cd951b36000c695867d0cfe19c42b58d4d1b2e533c04040f9800634ac33e867f0ce20554040d60d0bfe17c49b885430a82007ca108469249e1d72006c723290d000e6a680031a32035c7ea40038102003400181731a7e)) (q (ReplayFast.packedGroup 6 0xec033862b046e557a3afc75f071e1e8c305801523721f4c470881710ca437c35083e91235205e9ef860a8fa746e43e988650e164474ba888e48fa71d7c3d1860b0c1e18cc35f90df223e196c33186a10fa6252c4b88817110e259240bd5e30bfa08dc40b88b4910f447442d842b291617b40aa973e8fa722343d1475fa372005446487a307d20054462860b119a183c0328063002e00f403380690ebe233c25495e310ee17dc11b92152bde0f2446a47a3802a1e8c46488c7237223148e7860b002a233488e885320b64ea4453891911aa43b446547a38c16183c36787a30c1623fc88e885b10060afc8a188fa8f47182c30788f90d9f0e44367475f8c1618cc00a88cf1a762342367c22f2edd182e30589588cdf1a242ad97288c17005446c928f10a6412c82d96710d4225d48dc88f30c160fa4487460b872221122d7d0d32d9d16364d28969124512fe098833e894b21a440196e8802b46e400a408b807600f431185a4802b129433788a911420194031806700d21d7c16d88bd011622ac1c682df2e5621943cc835d04460054ace88ba802b019c032806300d21d7c252866f117a228404588ab071a5cac43491ab11520b7c2d7860d002a1a342c380390b4e1a7c2e285d92db617842c684bf1d51022e337806700c60b6c252808b118222a42d7858700d21f042ec860b117519be04586cf0b5e19bc3d189b48cdf2284319806700ca018c034875f0fa620bc82586ed2e561a841c687a30cdd1f4e30688a10c6608cc3d188b1110e266a3d1c6e30f45022e2d791dd117208cc429904b10b6200c30a801511420194031806700d21d7c045915511de26b499985c30fa64694b73892291df2284033806500c601a43af91550c665cac1c4838d22c2223426248b98b5e12948ee885320962284032806300ce01a416d88bd0ebe4554b9588bb071a1f0445547d3802a1a3445089890fa624fa449c8f302162262438c6330ca91b3e2d7801500ca018c01d803d036247a47b886b3135119be4bc82411225182e450806700ca018c034875f22aa21a4411839325960d5c34f84a50b5e005401c89431a7e0b6c43885c521f6042c0f28ebf03320ab2252c4a50b5e0714305824500ca018c033806905b61d7c00a86cf257226d40e288a1007200ec44989ad22aa5dcc48787d70cde2262449c8a12666170c94a881320b65dc448787c1847a0e4ca9846cf91420194031806700d2216c42991ab20964a542e18d488c17091445086e900c600ec03382c505b63ddc8348f7c894b09142d7806300ce182c47a82db11e60b1425288e10c5a018c01b803d00d2128c233462d80ca018c37181b11e5d1296479801500c600f4034843d079223b425284911f81182e2d788f3002a1a348ff885b1006228431993cb27ae573c47845af802a228401d803d0b5e23bc47e86950b46246447a88f30b8622a4344863327ad16be450806500c600dc01d806700d216bc30588b9134a08cc319862d134e250c314890b04ea0e3415c875f297d18b6450863300ca018c0338069266e183c42d88531006412c3af9155227235144d1460b802a1a44450806500c600ec01e806700d223f434a85a30b4a174448c860b11762304582869f125916be450803b007a16bc316882f20961b3c47e86950b4617444d9869f0f811b3e2d789a70c5a20c48878951124200540328063007200dc0d888930216026c6dd462d8b5e2284032806300ce01a431689a70d9e24846a18985132225544858951222a21ac49d90ef12dd2546032806900ce018c6a18985002a25444c849559142153c00a975d12a3587c49d46cf8b5e18b430f86ce929f153cbae96de8d9f22844d28633058a195c24889908c5b228401d803d11fa1a542d189b50b8624d22d7c03b007a41bc42d8823100618b434a85a50c4616ba316d06f10a6412c42d880311420194031806700d2269449a85c31a6916be2fb85ef0d9a09144508063007600f403382db0c5a1a542d185d10b8624d436789ad071247142d749358c6643fa496c75f2445246601d803d1a3d22c62e185c51a65221e01b803b0ca6195424882b9133a24923e0c06700ca018c034875f11421bb431989b48117019c032806300d21d7c45088532096455449a88a112e22fa44d64015802a46e4033806500c601a43af88a111ca257404588b120de216c42991ab209645544aa87bd26661f044a9408b802a25748dc88e50d16019c032806300d21d7c450823312b218cc30786d12446216c429869f1006412c4aa8d4522710056033806500c601a43af88a1006e00ec6a680151232185c04588b1046618a44a1827512b223fc15c8633071a44e443488030caa170c2e2897c811735348dc88e51142022c4aa933312b2170c31992950f6e20cc87f408b9a9a46e4472806700ca018c034875f1142455443491ab252a17144ac40159a8600544a5808b11fe25444a7806700ca018c034875f1142221c496975d2e1100566a689511a86253c8dc88e50d1e15dc34986c511421afc00a801909961a8425684bd12b22fe443488671006210416e86830b0250844aa93cb1161353647e89529a931d7c9999155135935161c491608cdf042c3374d438c4e00dc01e84330a7a11b269fc90f128622f24b7c88d12dd34f604d810b1b890a7614e833c9a7710ac9074d37808247ea69ac75f22aa) (q (ReplayFast.packedGroup 6 0x1b4442d88031232194c2c588d4806f09fc01b848b050100de031801500ce019416a8069087a127c00980bf0f3a00dc14682bd08fe09241418db6851b187c1128063002a019c03282d50c8210a4034843d093e1e740168039007635dc74a8f7b1ae60bfc41495611062216c32b86d1136909fe032802d117a09fc4604283807200dc01d8dc31bc637b417d8289050e37a2032c28300ca0a06244899480cb00b414189b50c361e7434586bd0c82018c034843d093e1ebc0098015017e019c0328d232336216c42995d32d7e0b644878e47072e0a0472c4065850600b44da861b0f3a1a2c35e806300d210f424f806505120a3443787b110a61b42437c01500c6019c16c8d7280cb00b44da861b00c601a421e849f0f5e1e740329165121e0e740d88f5688ff00b44da861b0f3a1a2c35e864100c601a421e849f0f5e004c00a80bf0076357c71e919b10b6214cae996bf051a243c1ce8f868507018c034843d093e1ebc0098015017e00ec245827f0506357c6b08e3d08fe0e8c7c3447f8c220a2414691430f6220ba141c283002a018c01c806705b20afc74a42838f3a0054031806705f60a0c16c82bf1f4d0a0e141802d002a018c03382d9057e24644d386b50b163f32141c01500c600f403382d9057e3f0213fc6110f3a1af434586d109161844320842900c601a421e849f0f5e004c00a80bf0f3a005c033885b10a61f3440186570ca6170c141847f1a460f8c3d8962b04fe07dc72142838916184401c803b05120a0c14387b11ace36446968d5f06620bec6c148178c0e11a23e9c2bd29e51ebe01687008f3b23cc00a88c5005a23d430788e311da1234b1188310e165714472476d870255c21f4c3972359072622181c8805b1bfc016422b8d1e4a02016c06500c600ec0d8802d07d208ac791402d805a019403181b1002a237446191b505763cbc3afc6e31e690fa6016875f07d223da3afc02d00ca018c0d8801511ba00e401d8067136e0b6415f91031cea245417d94de8e433cec3718f408d0b5bfc85a961e8cdf1db472e8e5f08e2396a316c6972749023e30c892e811710b485f961e805b023c31f838f01160afc0168441845e0a4698283ac805b46e4047808b057e0e3c00a806300ce0b649e8863f005a00dc01d84410c52440c13a897f044617f4337860d098a0a443d483ac88831104047808b057e0e3c00a806300ce0b649e888ab0d0a2dda220c08b0c26023c11282bf002a018c03382d927a218fc35f8037007600f43908f771bd63eb46b5875f038a162ca41842708822384313862d08d91d7e00a806300ce0b64047808b057e1c841c78fab005a0e544bf4721811e022c15f801500c6019c16c93d10d0b019403186e303623cd2045c01500c6019c16c93d111fa023c31f86bf006e00ec01e89a50116243c68d910311e622f41128619038a3f146ef8f791eee24bc37186e10882109c236892281174f4447e89a50d26023c31f91b911e61a3ca5b82df0f3a1e6c8b585a123561f743c4886d0cca22644ac8893257e0c141a1808b218e248c6a189890de62652337c60d071e18fc8a790e5223d182e17d8df28b430b7c97e408fa372023a1f4c01500c6019c1be82d92ae108ae3718f26811f005446c8015119a0054462802d11b623f446a80630076019c16c808f114e07141628f770dc63df2047c015118a018c03382d9005a236c47e88d50c1a18cc3478065006e00ec01e80690c52440c13a88c7239e088c30382df06ba1bbc43b916b0d26204c3c387d9105e4afc085886d06860c1486f86650116431cb7492831191022e2e1858b0d7613ec263402d802a182c319875f0116023c3d183e9119a46e44628015114e41bc42d88030eee46ac437806300ce0b5430786cd007200dc016803b058a4f5c7dc86850b8608ac113878f11aa071482490831bbe3a241e394d5020a1c821f4c08f05de182c3af808b07d25d341a196cf10be0e3c15f91c687d3023c3af808b0c1618cc2d082bd25ee170c1f494110cde1e3c3e98983136225ba3c7c03b007a1eba337c5a10c16183c31982bd0ebe022c04796cf10b6200c32b8487006e00f433743e98c16183c31985a1057a1d7c045808f2d9e216c4018657090e00dc01e83e911d619be21984690bee578a1f4c8e5011e00544d883e911d11686305875f011e1e8c45485a127be21922d0c60b0ebe023c3d186e90b4222d44bd8be88b432234047c75f0116182c30785a1102e023c8ab88aa811f205c3af860b0c1e1b3c47f808f0866241433788fa811f182c3af808b0c665b3c42d8803110e183c40b88a10d9e242c47f862b002a018c01b803b007a11a424386530cae170c2e282b9098a09d42c086050bfa22042de85bb0216023c45d82892436199433392150b161e3a45dc039007600f470c858b1c3d22e6315860f006e00ec01e82712aea0ae4234848711633ebcb6748a1902e46e446f886111c9221e4b4875e902f005440b91b91189205e00a88c70c164cdc429905b05be1d7c2d088a70c56018c01b803b00ce205c1ae82232abd205e00a91ce8b43182c3078633002a16844638229239e1e5a342c015007600f432a91f10b861ebc46a45a18ebe022c305860f0c6600ec01e90af057a46e446f86d12822216c48588030c46543c2d0408b8d0a1a24343808b12a51f4e472941112a51e8e00a8063006e) (ReplayFast.packedGroup 6 0x26c24dac15b1367597477a49b1aade31e459f8241098a32544d186ff192d268e1c589a2935f074488c49a9841e570a4a3c9470a9e15348cc8c9d057e09045f7838b13521e9c1d649ad85ce5de24d4c7992b5215342a789a892fb56a48b5806710be25f24d4c15b1475269eba7895c934b0eb48d88844928f15342a78c990a9a153c8cc8947168a0e7c098903703ea191495083ef12ba02f4b4e478381361f143bb8783088d268e30782bf22621b524cec4310785266e43287990e161b4c330904e8fa3122c472444d805e00d42158611089a1f424cac34d05ce076419e81410649264642890f921dd0b5606c82d4931319b41b1498582ce00aa3e8c4ab0fa1260e18291db049d25fe36a90b12e1525f632f86d280a303ac394873f00a2526a4bdc139027a39aa009c013217925e60098b4c92eb004cb00497180265d6a372c0130dc9212e009884a92df004c8b4496d80265a5a4b5c01327f125a6009926c92cb004c9fb495d80264c1a4acc01320c52556009950292a7004cb5c49518026583a0b6c01302d9252e00996129287004ca9e49418026417249fc013228924ee009910c926f004c8c2493380264832497c0132339173e00985ce925b004c4b64925802640ea491c013272124860099392923f004c885491b802640f248cc01325c1245e00992a2922b004c8fa4913802640d2487c01323f1242e009918e920b004c88248ff802639f247ec013231520de009883691f7004c83a48f98026441a47bc013135d23d600990708057004c0154077802601da46dc63f11b523ce1b3838091e3462428c48ef897212cc1fc48ed8c7a1a842a886ed20ee2ca2475c6470c8607da474c013083e45b2472c61b1819230e34b88c2917b18dc45e48e38d824152470c68f1a412036174880c91bf155cb6948dd8c2e579a46dc6a12459236636095d091af1a24b9448d59486000a469c6790b55108e245842281ff108407f43018d160c02468c5852ef9132634684c8919f185cb8748cd8c2e4ee245ac69111690ff630b954a8477191c11d420387fa080a465c0c32e3104be179812e91931a5c86543218d2e0c82463c5612e611d6e346875a918b1b0cab448c385ce4d0a460c697211922f630993be917717ecb6648b98c4a520245bc6972181123e31a848e864f1a5c19348b585be4afa456c68f28ad22ae34594dc8d3b17d4b44441d8d3a1072454d5bd1e69229e34b939891431844ad84899877653d2005c13501ce1354005946a90730e84323928684770bc41d1823b03e220e415b489386f21f5a446c6912591221e34986e6910337647b284431ebd21de1bc87b490df430c9de90c6907b47448bb88468afb06cc2be43258d2e0c9241cd56f033e0d023d8c013260e448a3d6d16f10710f9e00990ab227d02d6236846b08320354251400b8e5e1eb405a800b07cd1ebe01780c30e111e8e09884f48f3b0cfc946833a8f1f1aac07b476d883e4d72337c031005e36ea2d5c14b267916361a6869705de4a7419283772139127e256855727c911fe31a88030f9a122c9104423885218d423e43f18c26089415e824a85ff32fc0e2868f0c320b7c11482ff252a5aac409881d20b61dec1b1824f02e6292a17fccbf048a170c3898b5305f24ccca1f428d8d1e08a44b591c1074e419a141c0130cf645cc8a042818046009c0b8427f8c5608e40528274817304e409040698922122c5f340678f3e45ac88a885f0a3a01962ee86d480c718a401ec27104ee06e40ef403b8482578c25e4039867620f419e4037818e11cc05c402d8d1245fca9540198bde17f413c40178eee216c36a40158aa248da009d1b9005a005400c80690f3a1ebc00980170b8600dc46d89b5124a1e3c01c89a71182171438989b3122658ac7e483f0806f004c01b891712460054464860f0f3a4cdc42d88032c46123448f4037802e170c00a879d0f1e00e44998037117a229c456933710b6200cb8f88b6806f1e743458015006e236446586351f7212344694037802e170c3c7879d006e18dc3458fb9282224ec2468990806f00e400b85c30f1e0054031806705b21e74016803b134a3f141c38422802f004c3ce8017006e248c01c88bd237e163201bc01700261e740168037124a00e446091bf12d2269a01cc01500c6019c16c802d0f461db201bd08f266d005e00a80130f3a00b446d88d911962324345863527ae229c3d183811171004e00a8013119624fc31b802d1282186c3ce9337057e216c4018657092224da009c037002a236431a879d005a236c345848b00263ee44534013802a00dc46c848b0c6a00b446d861b0852018c034843d093e1ebc3ce80170076019c009854900725d4442d87cd100611f432983e30b860194b1581f711ae16ac7ba40398f3a00e401d803d1f163ac417d8fe50d6a1ebc01e879d00763e2c01c8eb105f63f9400186c7003201a480f827f2c5655ec1f8832d2f1d09fe00a8017003200f4033806903ee0fcc46b8fa10b56405a009c7af2b72004a032c015007600f42e1858b2b7d004e00a803711b2122c31a802d11b6186c3ce868b00c601a421e849f002602fc00b8019007a019c0fb83f311ae19bc032828108f609fc7d14281802a00dc46c848b0c6a00b446d861b0f3a1a2c0318069087a127c00980bf1c8609fe36885ab27b90196016801511b6186c345803b1f1a)))) (q (q (ReplayFast.packedGroup 6 0x539c13a4b018aa6152c532473396062c0233dc67b0675053e0a794d684071b1c362870081fb101407e41ff8be217fc234404f88e6013c399820283fb07fc746820b03fa3e62746c1ff1f2608047d441ff83fe08341048f969d130834af54e7d832a13c273dd25d005539ce4bb89b89cbf12ac47844478132111a72ec0291df5396e8e58e78800f0a1c0034e4b8e9a47926facdf507fe392a005c47b001519762a78a4c8c83187411286bd085a190432e85ed0ff6216c8a8865f23fd1976334865d27c9390e30793b2907b277c4f089d713b2277441e89e49c7b05c4baa802a89af12b426b970a9c3f10a46fc4d4f8592353a70cc2c5151537e630888030f8a1114b7c86529bd31a449554de58d2e16049924de391f243826efc2331b8f15fc3128608850719fc1414dc58d2e4ada6e1c645250920a636084910856195c418910f2dde20a2005c0c3001536ee10b825d05b502e6075840b017136de09e813f1ced36b6018931e9b5710842514da3829e14426cfc6bd24a9176e91288530bb536761c6923e9b375d74acb4d998bfa16ea4d2c38b1349365e21b8d95887225726c9d2ff0ca226426c8d17d0755363e2bf85a52bde00940dd92f29b132fe493792c69b0f07148f891bd24f1360e27e8bf90aa6411a6c0c525034920fe1f2883f0fca42e241ac15b06c61e8441a4d7f8ab2430a5e4c6e91aee2f245754d7d949e156452d4d779aee153c2a98ade9aef2bcc2a58ae89aeb05cc73d4d7381a601da6b8d74f02e1359e6e38df905f637926b2ce131e3e05cc75d4d4d8092012c19f48c5a7f606bc0d480d100ed193604d8613045210acac5815b0ff61ffc3e2877722d6112cab3864d11893516025821500ed34fead995849a6b18cc31f8a948f3f056ca89879e97a7411cb954bc98ab22b82581cb030a9e154c5d54b03976e15645d64b01978e2ef42a58bb495ff1a343488bc895eb2db42458b3c95db12442448a3695c729ac50f848b14612b5e346858e90335aa45fa422b845620648244acd8b162182560c06925363052034c06917b212345e942ff97522b7417f8bfc8e6b466439a4ab382b623c200dc01b299a05c239ac735190e33c2551ceaf05f63f8a470c10b11c12a4e2158639241d26263cc910f02b6532c28c85eb13111e4634b82e906f21e42430c8611a9a2aca4e6c86b0e1e33024cdc49125a52186430899b071235145818ad70d262bfc57a89cd1a6a2bb491f8ae31a7e5af45668ac110d221ac436861110061c3c38896e90aea0eac2e1954690c32b5c580899b1a8a2c0c1cf88611525266e6a68ab3139a3514581899b16021b14349838d15ae3594551837f0216361cad98e9e9aa33e047eb82fb1d3d266e6a68ab313362bd26a6c2ef1a8a2c0c6a6838f04822a4c5718d51259659ac43281551ace2bb26a8cd45160609046a88ae29adf1a8491a4d67a21e20d26a6cad71a8a2c0c57a923f1a9935969c681411ab93586a0281dc9abb53a484e8d3293373514581838d13362b366a28b031aba15545664d4595ea35146b0856515d935866b08ae30dfe2c0493f84ad27662b326b0c5671a89357e117839106c13576b958afe9aaf1a6c1bf4d51a1de2b326a7c8030f9a1234b7e82c7090211f420191ee9a9b09045714d49886e25d26a2caff0dfe2c0493f8d45156649ec5498ad7251e216c4018d3f2c45351657f86ff1602268cab78a929a8715c442a86d49a7f1234566498f8aae12344c74d3bac661a5c0388219062e426a69ac4ab071a056c4788af49a670b9c1a68324851b0b7c1464d3185ee058c1b74d2d8d4e11a2691cea705f63e12690c4ab08560f2493c8c211a3e206c2b587c70889347e1e491a724f1346e112939499c71f74952443f8c6608a4162838d296a26dc980882f087d333634882df2ec53296039924c9933086c1108324992f184424896fa8c3f187c86d4c958c364ec48e84c038aa6412c5f44baf85be34c25acc38d21ba41949024ae5805e032438d40b98272142c8cf80b894f310ac60149738bea17ec22c808929cd1fde2bf86950d051bae37586a10d3e0bbc365824112960e548ef87f719c658ec5298ae512e64b2c8958b5906f20aec5d78117194a042c74990a51cf525ce34f86a104821fdc671839512e6252c34990790b9e3334375866502aa335c478ca430a9e48723fbc6a10d3e09041ca82ef11e208dcaf18375199a05543fb48f18d3e1a8412086eb0cb62b9447892cb14f22d62478c2410d3e1a840aa816b199a1fde3fb854f19ad1bae350869f04820e3c37592cb16b11bae34f86a111e20904529838905de464c349894b20f2173c66686eb0cca0e3c5ac87d7192a0de45d74c9582aa14643ff8757194a31e6085817491e31bac17786a10d3e0904671838f16b24b2cb358155199a1fde32d866511e1176e36a86d30bb6196c3fb4c0d8a9e290c3789139222a4a7a5d7c241175d1d0ebae927c838f18949a5400985ce0c82003c1fd0e861cb405980070012071a5a6c14b29ad2c161c892c09487153c43586f10a9e21ac89c8a430c7a1a842a7886b2e562c14374938518f64ccc0fa8131073e1ad419f4a438a9e21acb95863d0c7e2d023cfc15b10d61e7c1af866d14852cfe336835e960b18e4b704a439a320d843339698936f08a431982c52d02546a4d8c6612d9d251e2a489472b7215244a3854d0a96) (ReplayFast.packedGroup 6 0x154078874d23ca4d6416d8b0f0b993e2617480ac9f0717c42ff84649eff0e9c7974f778be217fc2364e7b9efe3d5222bd12907050f0ea028d311cf509be1b38382829f01240b4895c81cb502490b833880ab0e8c13780e51cce115c0a780a7161e47949ac86ff0d6e1acc05280550dfa17f42fd8647218a4c4c4758f771f0611841e14f839f2e106c1ee802929fe3e641404f77a6b243140538b0f23ca17343b786810671244e499909a88af09bc0a790450d521adc35980a50d8e15fc75481c707aa115c0e7930b00561be4855453f8df24e720a7c05504de1adc3a694b9029e0e8c9ac874d0dfa191c8628e4b1e662bd498a92cd1eae2b020a7c74d29721bfc35486b304de015437b86c7029e3aa472585650a7e17347b293d9185e3fdc805858b1f050f0e1e181ac829f58a40a7930a84df1d34072805526b24e7432382d91ef5039637f80e501e315942a140e58e9a47947a8805584de015435980e5284250d42ff867d0e9a4d64489814b299e0454078876f003e3e12489c05504de1adc35980e504d219fc19289131ebf107c9ad491384c6508433e86711226150c686426f80aa1acc07294350df61d3435b8f5f04de549c9674f5f8df619fca62833a84df09a4a1085ff0cfe3e4404386af1f09039602a942101ca1adc9ac874d0b0250d42ff867f0be216148f28e2b08d2107c288814504dd039602a94350bfe17c43a680e50296144420f846928424794715c5471aa9039637d8055284250d42ff85f101ca53140ca84691c55039602a86b70df60392715c6b70cfe3e446c2874d23ca52e42a385cc84cf1be4479869704cd264e0208e2a84df55bc4c9414f88364c42048c6470df2596a02ac74d0d661aa437f8055012209a412d826f262a053c13385fb161e3d7c1ec8f970a52150a1ecc41b0776043a133c6c70dfa18242198f88829f1b1c07b86f71df21824a7e83692a590246048956f029e4d643a682d90122015435486ff161e4e74363934f0a8614a47d08912829f4d6436380550b561bfc35486b3029e1be41ec8ea911e634cc1358f77169a14c47c4414f8e9a4d6416c80910d8e1aa435b86b30dfa1e142f785fd04ea3e4c20d96290a22073c88c8145067d024602a86b7032a1bfc37d8c5680ab1d340a791e500aa191c37c86f728de06aa02ac14f04de096c3638609012201549ce85652a463d7a048c2670e9a053c8f2826f0121099e37f86b718ad053e9ac86a90d6e1acc3a686c704ce17bc2fe86470df20b6413a814f1f273aa45a68681067223ae0db88ea829f1bdc37c814f1c8f106c28881450351099e9ce82670dfe1d34723862b1f26150c2198b0f08d13e4e58784669c8f1bfc2a38e4684a709941294e478d8e1acc35b86ff0df61d34a5c8e470b563e443408f5f8d523e4a07ece831bb23d047b28ef51ebe3d8409d804501f9391e3a6825d23ca17325a6cdc50e5117367238f6484cf4d6437f86a90d6e1acc3a686c7169a106c1ec8511028a099c0878431269a0b6437f8d330b99099e3638f7707720f74930826687b3106cb1483d9038e0ee47bb4fa99cce06aa7d3d0912b113e8e307897e9f4317bc2fe85f91b8a09d2489c3810f5f1ebc33f85f92c1a0d9c37e47af8d8e1a0c3d783692a7117361c0891321c117262e685c914e13e667b681de9f2f029405385089f271bfc316907907013e461928f909bbb3a1c79a86511bb93e461b583809f1b17c430082789f17085c991832906713e2607b83672d65315e9c68267872e0e0212ac25504ce1822617cc2f191230bc2458c569f0f17c430082769f0b14240554f7f9e5e19447a64f7d8bea49427bdc5ef2d353de61ce81ac9df31b1c07b85652d653a1e5718aed091a285a6eece871bba05cc77c4f7784ae492a6ebc1731bad024637c86c72c6e0e9405f823901213dd6315846a9eb70bc41f34aa39e6e0e9c7ad4397872e4aea542c2c5057e2a12136caa31f1103ee13680fa9dbf17d4ae5400b9d423fe48018edf200239446fe840300153d76ab783a30f39269615f89a49eaf0afcac04e0587fe3812773d6250cad0f0e3c280490dfa0ce44ae85fb0d02454c1e14ed19da239e274ace951f4e0bec7bd4e77842e545c1694dc184ba0b4a01ac031006a00bc6e04729a9da4c8c3944e2b808a38aa71cce391cca04dc73b4ed5ad0a1234b724ed3a68e54926dec031006600bc6de4ecf9eae08141068f9087a33aac1e88ee69d8317dcba04e67819e02147584e479e6a19447b840438082010a062c0c51c8d15f67608ed51cce3b3c2be8ed29c4f1e1485484f88f5f1b1c1b28682818b033406247298b0a1a0a05bc7af0e5202da021c043007e389a7abcf7f040e3fa2283c6310a0d38960208e249d8f3b1c76c4ed19e760bec7914ec785f63b42717c23d07360ada03dd487013a01ec7174e7d9cfa13d2712c03f1c490f0e1fb83c29c7304ec09a8ec69ae7011c6b94e3581d60c7210ec217043a0c7a6e8ce35018637426d8ce390196031c6d84e399bae030c71c4f3d874a06b278fc047019e01da723d2ed25d2391a547c2c5057e2a3a77dc569034d2a2616282bf15113afe32295cc95eb2cc457a8b36818b031471c40e381c601da75dc24910c138ae01f8e2a959b092456640c9818a03246d84eb1aade02fa757c13d026a3b2a70dc2850512386a754c6251d1b1a542ce4b038c52)) (q (ReplayFast.packedGroup 6 0x15343fa426780f61b8c35482670a8e150c8f287010ace12cc2198c1b0f5e06040be862b1c4e493a133c4570d5201ec37185470a861b2425995a31bba306c2b088c70f5e232c07b964f070249846e282eb04fe099c9f08fa108c251bc8d08e3c84cf099c0c9825b0e72205a6f8c5bf0c91115e98784569bbb41a403d445780f6115cb0e90689bb301ec3718db98a86151c60d87009aef257419d4979831625e2425c5631095355e108910098af1b049b0443f8c2210fa5a6c60f2df925ce1c9963892ab04d49ba495181ae3fda49fc60312e5242e218969491d7083c47549018aca57021f3cd4d07cd1126308844891e700c4924488f873e24fa3b0c2050ec1222634b89508c0b323c2458c5e8b771cfc421457d857e3f2a272c0891aed01ee35b807a84070d344794045808a00fc730407b840601ec99f8dd885af50b449a42039ebe01ee03d86b305ae080c68684e485af01ec35982031a1a1b142d54203893601ec16b820309cb052c967811501e6181216bc6c50b56080ea1a8f76816f03440d8407b80f602dc06891e4816f04c403d91e500da080c98786b3016e06bc27282d71c2a3c847238db91d7a11cc0b98e0a85af15f474382d71f9515f69b3934f056616ec3ce42d7858a0afc16b83a71be90b5e7028e58840701ec98786b3016e132c0c781870afa0b5c38086f9224e080a39cd433281612d427c420387020e0c17c926104063a1c0fec46703fa3dd216bc6ff016e01ec0c7967d05ad172691594d909f10b5e359930f05ae15f66b28e1506cb391c23b8db885af09bc1b240e381be128a03dc0b701c601ec16b4365a0523f4c328902e80f701ec1d1870084073ad439c8ee883fb0ee4a19407b80f6038c05b895f2cfa115c37f826f0d663cda071c07b016e159c0d184570d521c0410186e10d6607f475880e31e7107f66ee8f3281c7011c9b3934f1eb501ee05b95a512161b8405b89550d5259f42b386b300f6377424d8f6480f713ec4af85490a1e143427384e509be1b1403d8eb108ce11ac79c83b906ca50cc087830d06fe038c4808885114a2244444888f2eba587a03dc95f071238e44c986c50192132c24384a3268e016c7e4890f06ca2c0c122932d0b2e2d349918fc11b7a09d42fe82330b7607dc7b981fd18ae15f409187410e8a1c8c38d807b0b9237c262bc2bf17a627aa5a6c6c523da0f544b84b0386ca355a485c0b712aa1aa438085672c6e1be4893900309c604b41c0890b274925560d284e7035502de05b86b308ae25524bac6c506f63c924aac17f0b99115e06a8b0e816f02dc8f2805b0d5206040c1845702ca05a425984072d064fc4a7f969f125a255430389750e02568c0dd8b0306fd115e05b818102fa115c37f8c5688af02dc8f286b3261e080c03686a9267e060c0be87010dc2405c33f868106d2562427c84570bfa53647468b4d04ea4066173837ea02f060486a40b7a99e02da7f2d73112e13c967f28170816f02dc6ecc6b30b99232e3659146816f132c05b94c511952d9e6ea82491e49232e24d841f26b63cd421e8e831bb238ec4658ecc968b2d142aa854f16752d165b3854d1689232e46588429e5b58f454c854f151d02de359849b087a107c9ad84cb1e5a3a0c6ec8e3b1e823cd47b8813b007e232c4218ecd032613a47ac8f6108f60a2420180b691971d043a287230e5e596415e88ca9f9b04c40d6426f9f9a09bc51d854f145d09be2a6855514c9099e133862b04dd3f365378a310ab6296a6f3c2bf15e9342e1438de68c0b0c6c2d588c90be618146854d779f9a1d72407c80f0b1d2f265e48d7715f9384e8148e1308864082200c39f08012c6e1c7838d16353dce5338a0b285a27e44f08f438c1a5d7a551caa31e853d9e86f90e510e13cde7b98f370ca23d9a546c2bf058a2a32805c2cf059a01da801c049034d2c0636294210b55197632e8a6f1602296232ecd7d1602197270ad3f523ca4c3c99f80c11e4238546dc4f219e42391a70ac03f25d61cb47238ebd02e638546fb4ebd9d2e194475e4e15806205cc09d8e891c293fe67db900d0ca24002790cf050ca23c820eac6a10b41038e0e381d504d2038a719d38b0cad3886306861310c136e67108db902e638ca7fbd45526e111ee23d8f6e9de70e0c1c08269064937463078611144d22c630788b0819303246e84e7f8e9a2c3a23dcf6108f638ea6ebcef31bae39fa0a8c1510a213fa68a985109fcb508407b4fe3877612f27e6c62b04b618227e4c6710cfe19f44874fc582e638027e0c62b046a09d27d4c219242d3e66131954490030afc4004f93abea0e0a7c8c107000d391e75a8e0d02e63c62696c30d242d03c62db833c80ab01540a0805502964c743a68055029603c40d88115003e391a02ac3a300a9115e2339435083603dc39e81712c2a53fc92140559f22115c3a68b0f26b2411407880550dfa17bc2fd8f99028a01dc20d8d2c8f5f1bfc3d783829f23015437f84571f2606041378f909f27015437f86a90d6603c437e85ef1f320514288841b0b3a35747c94f9981e21bf435b864726b21e143ce48178bee205a22bc3a308ad3ac6a1a8f829c8f3ac40d3473d88ce008c21a873c88af03c47258fa90e9a2c3c22b80f10dfa392c723846e88af01543a686ff01e2479422b8f909f271d348f283871f23151c7a84097886a025a078c6ff0d66) (q (ReplayFast.packedGroup 6 0x3786039806b0945182e6df860b1bc13c6ea9291871cbb087c35d4d8f9cba363a75dcfeb1f023aec6fd423f847e025a14ec29d06753c56178833a98c70cfc63186ba9caf3edc72b82871f3d3bfe4438700974f2e9c27e8bb29a8b3d1c7bf8f3a839708d478f8d45039606fa767cecf14dd3bde49d909a9dd3042c5d64ecf949e15745184ebdad8e1bb21efcafb191a3174bb08b6e80eb0f841ef80752955117e06d936b245e117a75bcf7b1f4d3ac6256842d27cd3a3e75481de95db3a1c5764e858c4e5852252c4a52e5539de3018d629cdb07d419f4e63975213f45da4e618d2e4c9255fc4ad2a2a328253ccaf915d62b8453c8abe9cb30e343fe42d785ae29aa71eca0b14de29ac50f843f139538c627e8f6a9c5b3b347b084d31ed538ae90c8cc49c4f44b402992c68cd70b7c3354e1dabfa24d25d7c6c3175d386e31984a09c2b13f48124e0f8d265dea706c2e7069a5ac49454e0bae5a15b2702c60f0c664bea6fac6031a0d37767b58f6f0ad63d926edc19b1bb306549c64dc5846a00aa6e0d5db2bee46a26dcc1cd2c6536d6aae819b24612f7e5f6848917bd254e1cc89528be717cc23795889b67159cb2181310c863d726d7cead1e2a05cc7034aed95da28926d6cc5f01362bf26cace851bb605cc77b4d85971a2afc9d48bd89ac7319c2448c9c9a5b383c75b81731e35342e6968d0b050a0a246d94d0b9a1636d2696cd2d02e6358c14282891c59358e71882871dfd34b670d8e8f050e387254dc2fb04922a6a454c8a91e812d9e0989590956730541c68d068a1f04c40f6c1ed067d07262ff892d21e101ee5b38ab300f61adc3599421000615fc2c2850f1a5a4fd499f81b1261e01b469c81dd1b5e35e468e8da71ad207246b14d2d96ce355403d4b678dc62ace559807b0bf2591c3804ab395661c023a4d16b0e912c2e255911a960b0e641694ab396060e024d3c39f271925f64d3833a80f7090403d86ff12fa01a465c8c1500f6341434486d310a6416c2cf8b6d296e2c0c5e1497d848201ec37f807b00d22acc6638ddd17f6167c5a78caf29f225f2559cddd00f601a45598b038746071a559c59f15664a3c429913b20b62c0cb0f8beb168252dc5cc4b03981e2ee4a5b8b629567308c5ba8cf519362f3ca5b87a12c3d231e30d84891a8522565b38f308f5f1a2c5d047438d7e1a7c9059154817702ec9434065a9b60e342a78c0d2eba219428b870b00c91cf6b228bd88c0b0e2cb7a44e9873e071a273d1110da6214c89d843ba0962122132c389038f04c49c6407b84821c0436286e30d5201ec25984070ac610e421b8fe480f701a403d8a6b182a32e46838ced02b609943a1407b80d213ec27384e9087601a427d8605071a071c641807b247a44ca302c4fb181e58d45f544e989f62844530838d0a9e290c387856e88775bcc5fd8caf0ade0e3421d44e780d213ec6648a81184a33dc0ad82652c5d0c364c4838d0619138ebae961f146d10ee3878a4287730e341c78b2a861b2194606426584ca153c2ad8c8a84cb341c2a68c9c80f733dc03d8cec838f12ac55940fda0ca2c1203dc555190501a603d8069118e143407e81c70afe16048ae93f51b0a1b8c00183c50afe369c5858c2e838f000c1e285ff0be21b8c23240fd80d201ec9fa88c70e0238ac00183c50bfe17c40ff8465264e1eba048c325070d01a60e3856701fa071c04886c5118e01ec186826504c60dec12e83b90d661adc28690d907c24fd42d58245087601a226fc38f0716285221dc19b0346257c7438dac877311ac23386a90d660ee420d810e861b024403d81c709ce1b143498f390d6e137c302830d11964062186d3f5034a0b4419f41c781221bfc04886c50b561a4c07e807b27ea231c0e38f990dc20c341be837b087601a67ac8f650c060e34034443b887612ccb98853329fe3654ad1443b89d23d944af8ed52b120a9403489a515e90c36048807b27ea03f436281c70d661b84349850d05a610ec1bc873d042e0c346e295a309c612dc915926b004205c4151473d812210ec36285ab1a6518163408b0288770244463807b27ea03f436285ab038e3e641bf968705a61b8434983991f9a0a6c05e843b096a232c4af84e99d0e09bc81441c78a1a0244463807b0c4e1acc274826304ba071c06944e981221acc313850d0d8a231c03d860521b2085c9ec8dbb1a5a1cf402d84e903a224543fb44e9918e01ec04886b30d8a1434313860521b24f649a784e906fe08f4a0483931ced181606994072eae008ca19954289d3370416981c704c6034a07ec6e30121034e6ec846a812322546dc854700f63e6446392b31b824da4169934104ca1aa438086b70d664db436385672c5216ac01a86052676034c05f8d73012202340fc84e901f9181603d870126825872301c6030c0a123461a4dad9d9e3f9c7318e0d1f1e40ac80d8eb5007e030c204813b05f636b26dcc8c700f637d444a80d326d251bc05f808d1b721cf26fac07b0e024fd4b0e4ddd92620e026ecc4312b2511ce2398f609837183c874938e918f01ec20f94148feb13e4340976b034d0a6614c82a50c11099e3078faf271d01ee03d86e304ce19f42c285831bb21abc2a1978512b11ebe836854284cf1acc1334739968a2cf2301c4910c0907be0f7833e8be717cc30184688243101469b40eb908604840758e6c88af) (ReplayFast.packedGroup 6 0x52c65e874d0e021a4c1b080f51c9613ec58080ab12725dec996895f1a0e2f1c359826904c6042c86c8f35057e2dc42838f8f1ce1141e18185491f02370c28340aba6b21d346da837b11d202acb61856892731c04580814b06c203d47258c190ad2341c34986c5060633742a485230a4214f46478e7f0c06317c2148dd70c22026422587bf20b61f2421183e51a06370c3418b7105ba18121ecc6a10d3e335a0a5c0f50ad2052c2198e7f0e9a0d8472587010d2614f483d8627210a3a1423286b308360f642888dbb04d2051479a94bd034a0e7cb3740fd872203f4422426d9d7a45543508cd6829703d49ac874d06c2392c1368701127202bc57a814b259e04541bc80f325a124e66da80aba59e1a4c1bd86b315ea4dcc83980ab218a008c881957929d909b672583610e9a03d4380893904da02bc3648af50b56445c3718d4a95eb257c3718e5a84db508434980f50d92152472584fb0d6e1acc2d5826d19b232e464586a121de219c3f390b907c60f9490c8cfe84db39fc57a977b265a257c7b28f991daa09a45608f35071a19441cf826c95eb50843148e7f0d921d3429186e31cb602ac01180212af247b457a82991cf52bd673f93591e9a2b04617838d118653b47f549398e9a1b249ac82d9127202bcb378eed1a8e16aa49cc74d0e0250849ac82d91cfe5b1c36486b70b5624e466c8c151916316c5b686a121de10a497e85a110d252c47f28bc303b233e249cc54912720e2489c88650f322bd47b28de71e692bd629086e30d363d3476a8ac1296e2bd249ccf331582379c57a875f1ead23a61bd92cc8eb755cc570959715d514ee31992a686c30d845378a4f02aa29ac3198fc106c2282c5378633149e1a8407a8195033605545ac938d13f10d8607a83610ad114261bd977a86c3411407a81950332066c2a48e4b0a4a05ac0b4852f0a5a24b4a67874d1cfe0d846838cbd191e1424909853b271a2f1a284c5090c063d921b0ce7f0d921d34b63870106c23a1428492130eba1a4ca678155265a1a0c16e846b17ea2f9c5bf853b8216385a235c38d286244e21b0cf591eca053e1c68ac081eb392c07a805519b229acab786ff029e1d349ac82d908d633b42a18361182a0e7435b88a888d70154535874d16da392c480853b182a1dbc1c5867d11a60e8c0d5946f12710d8637f8d052ade2db41c5822f02b60d845b982a38aae322a0a7c0f500aa336437f956f16da392c0aa814f19da150c64585571edd053e6828cb90d12240460a838b045e45ea07ace4b09f611ac0a7875b149e197452d80f50e9a4d6453786a114d60b6431982a3239a0474890475b829e11ac72587010e9a4d6407a86c505b60b64a1082a3046605043ad87351b2a3dbc23182a5054e06aa3adc54112be3e647a840f5a6b21d3482287010d261b140a7846b1c960b6ca1086290eb605140c980f50a2223a4b1d841b2b1205c439a85fb010e11a47d3475b829e392c3ad87010e9a11ac9ac82db05b21a4c0a78e4b1a452ace66c8d0719da305455987fc9a470dec31494210d8a25d4ac482a52e9d34466918fe092733bc46ba8dd48a7714d488b88d30a750cce0d58333034d07361c0838305d60734192414f88d6392c27d814f14de293c53586a10e9a4d6452082d9095224e4151811d1d9e48a475e4939948218cc0aa816b299e282c6888a6d0c1e1a24b9d414f88d6392c0a7874d26b20b6415181410a761c0437186e51cb60e7ca6881aa829f24e42358e4b0e021aa4822874d26b20b6416d8629029e25bcbbd8dbb2a15053e0b4816b0d9214a4295971705320a6c0d681451fd2053a29dd1171fb511ae2358e4b0a761c04371875b8e6a3d4a29dc7351edd11ae23590450e021a4c7e58fc90dca1b2435b86b30b5614ea372c53d2a0d14ee5378a4f0d42290425486bf0e9a411427d94b9143e14ec25c957923da299c37285371d9e3e0470946e58dc61d6c948896513f20b7c505453b8a6a14ec37286e31f023df471e4fc98e0211ac72590450e9a4d647e44fe585be34cc5e14fc98d261b247e585ab1f923f6e4af8f810a6d3f2634986df0dc614f47e44fcb8cfa3eba7e4c6b30d6e1b242d58e5b015e02ac7c095510046008429d93132af21a0484d94ec9f8305ac2508a5a9a2318cc1c68b5921be27e44328799105a272c1be86b7252111ae380846b1a213e9e2a08f6e88d71cd423587011a23392c440cf6f0dc63d4a235c1690e021a4c3a68e4b0d663444a7f88812a3e10cc2998e7f0866142420d846a91034c54a5c95791e6a3dc47b286511102316a688c74d1c961b8c29e94b91eaa3cbc7a686511f4124e61818939125925f66008fa71831166ea94897c88d710cc29484b907b20f74688859b08d521062bc88412afe1a7c66e4faf8cfe24b4b064ee99dd232827d3c55d17cd365e29d8d972c193e866838cd90aba322a7cfcebb1f5537ee7858e9f02e637ea74dcfb5074e3f7a6f9cdf31d3605cc783450799ba323c65e8d0319fa12a42834f8f99e2056c60c4f818d9217d42fd84332aa13c86790849a9eff35346bb4f779d5e3a020ffc003078a07fa492c9250a713dce7a08e8305f63c9a7afcfb11fda0e9c7ed4a9b95363eaa79cd4090682502490b8219067d36fe018802f1b7d2a6e6fd8fd720863a7c54d8f809e63353419d8d770d022672792c21903b53c86769964f2671)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7e3b285ce87b30dec895426d95f62dbc1ef83f12ad61f4c0e085c32bb233ea0eac4a115d503ce0b593fb12d5026e0798c150136302c60c8c010c66483c2168be6813703cc3808c15180202ac0ea8ab101363064afb85c3126a20bc825883481372fd455882c50d261b145bf837f0216547c5ec8819013615fc69f41d581e61c044849421034e03cc5fa8b7f0d221c04a108c1518321a4c60084a90d421b14ad981d51832300435086bf07125954a82897d17ce09b426283e510ce55fc35887e705ba57ea0eac10b0c521a4c86f886910ce219440187dd0e9e37a41e281d50a7a10cca8f846d1d5a098c1cf8e97057e2c920eac3c502162f6439e861123da170cb74844302f503ce055870103aa17a46838cbd19e219ac57e864d18be189c1ec82c50d263e3c1818cdd0d8a0d34afb869b0b8603cc3718751073e248485595228ea359545b888b52ad503ce1a686c5253a03cc4618f4503360e7c9598f028cd73e3c66e83030c520f641be856901e71a6c94e80f3097a05041408ec31e1e134478943d9997a1a4c7c78cdd25c60c0c3628bc70d22042cad983d916e219ac68186452b1239c43718e6e8cd71a4416f86c310821d4463c45e983aa17a41c68ab30cd60e34432886d221e1c443ad45e983aa17a466c8ca119960e34a8a815b2b362194335c7352e5517a638081d50d4217a41be838d15661ff433587350ad20e7c7f9466b871a437c43487810c662d8415f90cd253a0b9c1a681e5298517a655987cf071a18cc35090df16b221940ad85af195507560ea8cbd0e021a4c0558d070bd214f4219951f0cd62bf41bf89210c2659545b888b52bfa54fa45ac83b0eb31c44ab9466b8a7a337425486930d864cb45e382df0d220f645b896e71a06323c2bc86a30e3e1d643c38823116a552442843d985be1b0ca6f94b707b20d0c3cd860d108233f426d8d028bd3341c62f86110bd22bf46d68229058a09343bc87c721d6323a2f4c303134217a40d3c37d265a18a434986c5069a1a6c94e88c3097612e4294852102824e0c7a2839f1246069a2f4ccbd178e042c34983030d8a56cc24d8df51d421b8c75a43d9a9be5524baf41d58e0202ac0ea85e919b2328431986930cd614f4219951f131a14f41c696e7265a0f645d68b5905be1a440aa85e1094e4212335c69319b20e343628c49087e2b84a108c750936122c335837d073e3fb2335c38d1dd20e7cad98eaa8bd3075438080ab0d2617a429e84332a3e19ac4c6c37f12430e7c17395f7271a477c8c981411a6635742cc89208cd70e3433549398bd6364a335c6a12842420431790dd10d2208c432853d265a5b9c2198627073e19ac2d78bc317822e5c8649727132207945df85c321b2097413480b5055919ae35090dd10ca1e6465c8ba1287617ac33545e983aa02ac2f48939071a0e7cafb94e90b8607940fa976519fe2bdc21f8c58927317a44c6893915430b7c348838d2ec524e65c68bc3087e2a82293d32d1b863afc2938d4888ff184423f45e98e0207541cf95050bd2241e1a6837d118517a61c696c70d42437443289070b5e17a465c490797822e34b428907172d17a661d8c6d196e122c48345af895216ba0eac701015614ecb2a869303aa33645ab82bf045e4c1437783a9105e0d0c35d85c30caa24d4308860d15c2312466a853d0ba24cb41ec85a11759075635096550a761c0449c853d21ba2194436871103aa2d2c5b684a92ae616bc548932d16250756350853b2caa14f486e886d0e2221943cc88690f0208bc6af85e902aa1b94b2a81d5265a0d34b37973520810756b2a81d5057e42cc1d481e5068641024c6ccb9187610fc56a49398d42595429d8701015624e437a886910ca21b48d58711131a2d2c5b68b37095255cc2d78a9116260df4173834d2bee48042e190c716d12636350853b2caa1bd4117898d05a659bc83081e516020b9c1a694e9067a061c0a08f350dc64a72580c22f10ca1e6443487771b0a2114ab38aa0931b1a4c36294210c522634996837d0d364a7425d84b90a5214840a093831e8a069c02e8923a56651bc491498dacaa14ec4c649398aba2cf42ae86a12caa02ac49c498d845e1a842d08bc3057e0a4249ccfa1185a0afc30885a11ece57f45cb4835a1de2f9a2f2c15b106a179425047cf975a2edc3998d9a8f5f0504699466b996e32846368d930f55141e34487ae83ab341c60a8b6d03aa2f0a26dc69527690d861c08e5a81eb33bc2ab8c8c815702ac37f80f4829708bc1c5906a81eb03d4055856500aa152427d8a6b19b2322c6768d05095a5c2c21687f9222a1f7442e91dd19f232e434492b91616130c57c810b078a491c5e140af92964f4a055c0ab149e29042548a6f0d4203d42a484fb14d618cc37688670fce136c08e80af1396052c50583950d6e4aea0a5c2c50d4218cc376886d0e220e341d640af81ea02ac0a58361015e29bc52786a10a9229ac31986ed10ca2904254838d0a0e4cb44fc85af8d2219aa283ca6f071a091452786a10ad2152453586330dda21a440187c50a7a28c450f8ae308521844b1187cf07fe112a0a5c0ab01ea29b4520868914de293c2a48a6b0b5e2fa2057d555141502ae725814b0e9a4d640558afd015e341c16d898c815f052c055870101ea2bf49ac874d1a0e0b6c16285691a0e1d3429e8e7f1b5a02bc3018dec8157) (ReplayFast.packedGroup 6 0x1cb4041828b016502ae01d809b002624041ce86c701560bbc4a591df1e8a052c34b95f729d20d347308d330b1a42aca9185932ca6075a0a5c01305de183c04d89010a860e74283836b0da20554429885d22761d542d7814b157e1474aa98519084e10b4616854918da457c0859215273605e20a5c5070c1e1b44429913b0b5e216c4118543199632ac6408ceb03e612a408597270b864854b498ce9078a3aa41c3409b802602ac0a5839d0f0a15246468643120233bc65d91d90ff611fc62e88030eee160436382ef23be3d140d3839d0f0a25cc17786432d1e16045e2836b04da058c04d8de282971604009839d0d8e02ac17791df1e8a052c0d3d5f729d217442c6414b80261b1c2c0839d05de477c7a2878512e6183c32189010a86141c1b581a70b9e052c0b1819502160afc1cb96931d2e4ff41c3952304a514ee92b881f178648c457c449fabf643220f9cccb176e320467587d524c9026e3c281f3032a0d0201dc49f002602ac01d83a305ce57dc9c6834d0136170c0a088c3064a22dc1c181d919aa33e46748fa31911127e009803b05af0e8c17394e9271a0d34b25814111d60c9204dcc1719de056c66d83a329d2323416b809b03ca07d43fd97671a01075636888532276056c28d85190bd619b436b403b802600ec0ea8c17178a32ec677815b05ae1ffc3ab8c7883ab004c01d81d510a644ec24f8c0118162fd4aea8be6893f004c01d81d510a644ec2d78543093e14ecab785490e7a0e04326473d8bba183c9e7905119d919360ea8853227616bc2e7810b2bd23a922e7cca1195625fc63645af975a59245d0453b96ae2d845a595d51679127e429905b296d00ee2b283a32ade457c3c2803b093e336460a8bc3197233fc16f968d251d00ee1d187852ade00ec66d8c17178a2dbc65d8d0105be12a4348957f0f3652da24fc60f0a0e1b4442d8823093e30045bf8bf517ce131425488512e4e48542e18c11078a3a3224fc5070c1e1b44429905b10b2127c4d18b12893f127ca5b8b56893f0b7ca5b8b4b2bfe2daa16bc0f50a75069e5d68bb7093e2e5a0b3c62b01f611a204dc09b01eb03d466d414b96ae2d844bf8b3c8137336c60b8cef16de32340ad84ad085a052a01dc6bd0d86305a009c1670e02004c5378a4f0d4202ac5358633034e0de424a89e10076197452d86ed013621a44e588032bfa55aa01dc167034e00ec38041a780261c045358a6f0c66059c52786a10156110c32e8a5b0dda21a44328803221e53044e590ff1296170c520869327a61aec6bf8343143e215c4f08ba3266612f4acf82d682cf004c5058a4f14de29ac1c6816714b61a8486f8865221e5c2c51841678026059c505801314de293c38086a114d60e3486f886d0e22069cab989ca834f2244a1081a682cf004c50589f914de29ac52786a1071a437c43285af1481026ebb6955c8027026c38085cf06f244ac009809b0b9e1c041bc849516e219346838637057e337434b951f25c633c44d080ab02aa058c0b383270382442457e82d326620fc43b8877b227620ec28c90ff09a2170c76b89410326501446045cf8026026c32687010e7a0f642e786930ea11d6e34986cb22561b8cad98e968ea32f1c65e810b15fa341c16283030d961cd42b492cb05a656cc74c45cf934210cc372853d124a0e645828a990b9d1cf6009809b0e0205ac5e38cbd28ba1ac608587350ad25b243718ea68c9b004c04d8d070e02530457e8dad058a19341748379092a02b4358464d8e02026c0098d0719ba530457e82c51b5a317c3268cf1085612b43608bc70e7a05543a886e32e2655046f747519a0e2bf4162907316e20b4c6b588bc8e7b36b462f8cf12aa61ffc3ab941d02f11936221864c8d630b4c6f5466b97024e8c875464d9a0e317c6848c8f2b1a2bf487587c510b64e3a2f4c3d5005514ee66d8cef2ab632320f0c39501e5075628386d2821b1c2c40f401381360d5c3808013021a336473986a106f212545b6853b0dda21a4432886d0eee443c388838f03aa33b465c927d02aa55744d58af883ab0de424a8b6d0d2e05aca8f955d18b6584457c410d81361c04009803b06f2125429d864d05a659bc0868b57071e2dda086c49522561a840aa8327094207540e08b6107e259ecb38403b86f24f12009c7010136004c66c8bad088653045708ee90d260b141ca82ef12964f4c8ef811b021a17a411e8ba3240e00ec014959f03c2598466a45e995c233641628b5705a61ac2086c541021a561a009c09b06ae1a842f480131ce633b4b6386ed10ca443c65c96691915004e2f48701013618cc3268013176e483c2168b968027004c31986a10cd61d442ac84ad239a21a4433877710061f7439e86130c4e18cc96590f32cde088c30388710cae546c8f8824b0b86121c04c81c108d243641e28de919691cf656a8691021649a416e83952596477c169966f0e7a2a423a8ccab15d6042c162839505de4b2c8ef82d316c21cf608d86b1871e3a4a335c54114f20b14b89839505de4b2c8ef82d302365562009c63302aa004c2508bb6802718cc0aa81d528ba058c35086b11c362604009869327a612f41df959f0cd633a481b953319d51ac60aa854114f254442508cab1a7a314a335caeb16c233a4b38967b29ed193638094c1013517a604d84430e01173e29e83cf1e69110e1ca894b27a6)) (q (ReplayFast.packedGroup 6 0x164c2aa849b12e631a4085897c8b270e344b992d4868f03f429e8347176a339c63f848d124632a40858e831d6a037c9a4434781fa0d1c5d88b7d071a164c2f0c5551725164e31992d5091a2e4a1a3c53d086603f41a38c0517e2248c08585931d060e2422d868123be2f940d8848d01be3ad21a3c38d0b260d1c65345938a7a042c4918602868f0d1c2aa8c68868f2694319838d05be5cac235886910ca21b43cc871128760eac1d68c69129a25240a7c5df0bd60d1c6a740fd81fa053c2c945a1931e2e720a7c0fd029e16845e885e1172218442488e630aea202c3e688032c462c64a828b9d108e2f322f0cb8517a22ea45ce84fd0aa215bc40488110fce1c442d78bcd2dce2c641c5914c8b5f1a8c68a45a1917a16841c68b8316f624945bc45a18a7a154c35086f1247e2194435886d0e9e1c3c38885710ade0eb41d58487019a14041048e85013205dc0bd88e711e5120e560857083ab123461540fd83aa03f416542fd9dce15c2165cc870f0632cc664898f18e103f60ea814f0aa603f416590ef17f22faa165c86710ca1f74887888d17e65c2c5f140fd8d420b7c72c838d01fa33343789465278632bc5a488650f4a20bc31982332c0e1e641d685af195a24e41ae41d5829e0b2c29e82fd03aa2ff4491848283ab053c16582fd0a7a508431486930d8a248c0ea848389fa042c7418e4b1d71075616f8433199226945a996e718e207542a8848d2dce33141f290810c5e25841cf848302aa05a42f0879b0f9616841b145e192c2433c24f97270d0632fc485895c89070f942198539097212ec24f87cb106611f424185dd0162195c2cb82b92a4200aa24fc681094e0f9435187e7219e127a17ec6932a3e154c17e87830aa62fec3198bdb17f22c7c43496e7073e1f344118be3098a12341f289912e4e432424185c317ee079405890d904ba0ab217ec5530d4210cc29e82df071a1bc49e188650f4a1e641d5920502aa14e449184a70bc20bf4301ce83079e3ab2165c2cb0c0630945f0849110a22ff2301c2cb0c06327466485510f05180e30189a50e1a15446388851911a13f4b16470d8c061e0c2b88c4518e22d4c4058611085218d43e688032dfa11f442385c307c638aa2d0c5eb08f90b2e0a7855305961e0c5ea870d17f50b2e2a986a1048a0b7c1c685a1278633343d28805075a0eac10483470ae215bc066850110a2256c4ab82ca90a31244246885092cb48fc5cf48bd8aa622f427e923f0ade0e344028c03170522f65d2870d17111e0e44684fd19c51c362a9899b17f1173e16289352a920eba0a7c14f0e1a164e39a85930b9e43bc5e8898f1779173e43585cf0e1e4ad22c9cb790b262e72386c37f0d26547c3868b7917322e7454e843f170d1c363868bd1154e19ac5c8470d8aa243bc435870f0ae2330476a8b8e829f0dfc0a785690e6a3d4ca308ea702161c346358c711cb22f8a386c5cf21de32cc4c78aa48b9f2194435910f0e1e5c2c2b8848d195d053e1bf86932a3e2594428814f0aa631c464e870d17de2b4444686030c4208a43c187de829f053c6388c9d0c0622f20a7c5cf117a053c91f45cf98de173c5f148519862309c4288c3492cb15444bf8965117a311456e866b199125fe2a890ef10ce21ac3ee870f111a33042b8848d188125f675a94611ec925ce4b98c29092231ea4b9c48d257925ae11486c32b4125962468d62924b12346c14923a8ba046425d9084917b13f445e474998623254641439187221d24b7a492191be24262448c6491bf126c2a29028917b382c44648b58dc640b2428c10b0d223622420cc95171d175634a85d507ad135626684d51dc120ee34a85d51d52106c35d480f8c1a203a41ac2811a9a05c40958d76903308d40e79270900343cc0aa94468e1b324c5ce8c3515a21c3463843f9877e0fe23fecde9078a363a3f4d21308ca10d484c806f0eb91f5615d8ae68fa72a345ad47cf871e599c85691ae8f3f0554b054751abf234ca242c63b07ca1f3441184852d4643223a1c38f13551cf630e897e8deb1c2c92b46d782d62592327d50b03e2097482c82ac8c9b1914159406b8f86044c035965a8c870a049e045e599222b3c61894691c11176e21f8ac68baf0e7cad745cf958a10fc61345af8bca31aa2c9ce59172915662ad842d071a1e7a29dc38d0de914762bc874284a7056c216855b04a5141e9db86570132109c90844ff891637e226ed7072c45135e0d681ab02565652247c5d722910e16117838b10010a2e350855904db12b42ed4253aeba5d1423541f38ffe45acad641d784ea0e120ead09307ed069e7fe8ffb09a23b720bcc2232c0d03d60fa94e881771c2c9c740ab8c8a02ea009c03b149e004c07a86ff1462240452d855714da02ac53540f580260e8c37f803b14d603d4505803b14da183c5278a690d4615e45188a410d1212a4b678d9f10b627e4bb494e882971a8ca7487e9271903d600983a300261bfc01d80130f0a159452d854914d628c453680ab8c1e235c520403b80761bfc0094083a312020a04dcb3f2b31020e0ad81d50bba146a01dc013007624041ce808319b234146768cb91916575488a885d0a75020e009803b1202026c0558cdb133233bc65d92f101ea3234680863523b210b435183e50ff61fe426b88df0f9a208c3f384ff08fa123c864885109ba193c100935f18ae) (q (ReplayFast.packedGroup 6 0x3d4c7a88f4f0a8614a42b5816926363d3497381ac835703f41d181ab035244a4a3787c306c10c0634a85990d750396a3080fd04b2058cab793410dfe004c08386c707464e742d0878501ca05fc0be8f5d0d6e1ad4355935500de030406b80df07ee4d3c2a1890102d20e04b8b8f7b00160cb490b84ff0ad63e747298ee11d463e447d940e581fa058c9ce85fb07461e148af946104b255bc9a086ff0026041c363912907020c047ae81430362035c06f924f1ef614549a783c501ca2a5c3b7860b1d16495c253824910b21f746f48a8b057e2b6a180c5fb0b4209649a083430d6a1aac9aa814d00de035c06f80d1249e23147bd8515269e4c6c19a8a970a8612e46859257021e1f4c42c81c10fba1e244468301163d13fe7fc94011cae2a520b1c0fd0dfe041c36385650dee1bec0b1818308760bdc2d084930a863fc47528f111f8a035c9aa8fdf074e13fc58a45a18be217fc0018fd5078a493a28ace911bd605cc781403d8c5600f227fd3d91f69124e0a3811685ef0e041c3836b05ea19fc17b8de282c703f437d86f70aca1bfc08386c70a863d446aa8381070e0bbcb05848921c24ff40b1843109791226b0581952575081e35b8f4f0d6a3d542078d4b26ae1e3c0cc819503be05c471b8ec91e46021ca4b82070ec6374a1cbcc550912320a15ac175090e37743718f5302ef15ac7a741759eca1b8c7a64107820e1bfc07e4107802603f408389010aca0e04b26817502ee301c67289a516b905de24d82b5200215440bb8bec856b2f7c4848177993626945a1417581fa041c48083810026126c92b885320b605d44b985471ffd05d62a385651202126c8048fff0aa22b04b2694b716622d02083c01309361514083817707023ffc4b9890902e905de009810702ee15242a2849b01fa0e7415a8c4f19ca25cc63e86110c6a3d9417e86f7031a0ae415f90d716b90ad6009810702ee151407e86c712960bbcb058163032a0e5c35b93fd255e14520bbc545093605dc668897318fa15348144177ae9224840bacc85193613fc61941078026151424d80fd24ae214c42e913b20b61c3c08383811ffe3d445608973296e05dc2a48183031a06242b781751e2239547718503091a124c15a4177a01255bc5aa4107a4ae151424d810682eb1d24463970b18a9041e07e839d10be1c4442e875500260bbcb0591df02aa044c0ba81770206041c04c83af273a56ec2fe85a1070d0ebe42e875502aa05dc42f87110e1e15240c18199032a15bc2b88e25072e3b3420583430d6a047c1d78f710e8a082c57245a185de0e749ce915f0b420fa4a3185cf91d63dca2d0c3430d6e0ebc6ee82b902fa09d447583408a2b060c0ca8e2c861b153c18640fd8e0203f4009443b80b621fa165c1731d7105ee1c7838d1619053e4e690ee81fb10ec07e8bd1029e2ef42d08bb481fb10ec0a780fd19ee339c2a5817a81fb10ec0a780fd0596173c5af851518a2124468d94c115d11456358862708760b2c07e814f0b9e2d7c31b8cd30d8a0e54b1d894715d215e4a998613044a337c34c8cd31952042cb8287fd0d821f7c3f185ed0eae14540ba46b188760b2c07e814f0b9e2d7c15f8637072a58ec574861305fa123463f45cf99a6321c63f848d0ae2201c88790fd283113fe2a584911a550b2e21d814f059510ee0a784ff0e6610ec5d88bab068e2e4a21dc14f09fe1ccc350843b177212b491288050ade13f45d2443b829e13fc39980fd0b9e2fe4435870f0d6215bc27e84fb1c360554436871110d2200c5ed843a8d632c441c789648b9f053c27f80fd07322fe443488030c6658ec96581551c362a7c16286130cae12345ca44ff829e03f427f85cf13720e54b1d8ae70d622d6c169838f2c4d1ac607e814f25961f5c653945d0ad21b8cb6445cf829e1cd45ed85cf09fe03f435883952c761f4c1698b4728ba042c74c81831ce91ac627f85cf01fa0e64319814f2c761c341a3945d0d6231a2386cc7315be1234379c2c50c260bf2301c49105f9173e0a7873509fe03f45ed92cb072a252cb1d87d305a62d1c085875a89ff154c3c184ff029e173c0aa8caf094218f463745e1871e1d0c82696668b9f154c350814f01fa32bc25692250f4a0e54965963b169e1d0c56d44ff97f221ac38785530f06053c27f81551c3615c42c9c48d18d513fe5fc886d0e2221ac38788691006154c5ed878301fa15bc27d843ba5960e54b1d86930b9e2a2a0bdc7831991053e22180fd81fa05ec0a78ce71812334c6438c7f1312123489a414f82f603f40a78c05199e26e4186414f82f603f4319814f16fa1ccc5d5898910ca1bca0a7c17b01fa053c5ff93a717ca0d1e2468571100e2014887843a829f05ec07e89a5071a0b7c319873508d644e40ad886910ca21b44b3896318e61e64388943b0756053c1d6417b81fa0d1c2c98c0919ce126c63f8bb5134a2d7c628866b15d208cc314849105be32a4085897d09fe1d4c3c5817b2ea602640e086e304f113fe31a84290f8a13fcb7f8cde8b270d1c07e859317622df45c58633071a12442f092d48b270d1c07e8593180a2f5c30884910c062c845f28555198219ac4028aad20965414b974603871e44922c9c34701fa0e342c9897318f6155431e92d48b2718cc1c6897325aa15542c986e30c05003e652800e8c07126c6348f4d0216518475045938c66) (ReplayFast.packedGroup 6 0x68c36281330b2e029c08190c51aae0bdc1a7821f231a192417880cc8207063c0d081a30016132c062811b1c723cec7a683451cf23b247a4803102060482099c39f031e06840d182d3018a046c71c8ed128120da208dc18f0342002c26586b70d6a0c02083d43d02364b3ca1c95b280ef002c1208076819b250c2df40978d22042c6f4878d060d01de0058541002a1c0436d86df0d8a04c404b90d50cfe1a040668183033220d4ac48093010e0cfc38086e300ee0a846a240778e021b8c6df8f3b1c723c5419f8d4d0db619242d381ef040e16e435d8f5513264784286820d00ee03046a282d326724be42c382a91e99033604b8d4d0016150400a81311e2a435417988f90cfe0cfc38086c5019a069457a94bd26de51ba066c18d00164d4412c80971a9a150400a81311e2a435417988f90d0210f438086db0dbe1b8c36284cb077209f4736823f267e52ec230845d0d761e8c099942307e6161c2d283b127b20332028ce451e063eb476b8fc300a103367af84d3019a041c1e6840b1e163b6c74f8fd701d200c41f644d39d2239147d28ed71f8600c408180c707db0d1469b43cd820e0e9c2058f071db23f64724805180a20f3211fce6d26a2096419f8d4d047e35dc1f685d92b3e377c1508f7a87db1aec9fa82548773096419f879d2682081c35d933f04a9081e35985b70f45025e0058541002a1c0436d86df0dc61adc35a834f06a2025c1f683b90f46122499982068913013414086c507e601bc20980870d4e50844b8441385020fcc20990a909a617ca103c01500161adc38086e30dbe1b6c2a080970d6a0d3c1a883ed07721e8c02682810d8a081c0438171281e1ec2103c01500161adc38086e30dbe1b6c2a080970d6a0d3c1a883ed07721e8c09884cb09a6122410344d38b8e07fa103c01500161c0437186df0db6150404b86b70d6a0d3c1a883ed02621b14ac48f7b1e72081a1dcd357002a002c1a786b50d6e04c438086c50a92132c25386810cfa1d944828915068256240438f4707720a8475b81db040f4d2c35b8e791d5e081a1dcd6550772122699c83019cf2042c18043b99eaa055475b8f2f15320ee4547865122e214621fac8050ae10fb609886c5034a5b1457a812f297a118422e80851e3e51bc22c83f5084a4dbc1f687b0812f00540058351069e1ad435b81310e021b1421d9351030606349aa8837297604bc04b87a311a2243c47c924f281642a486c896d0b2e485a04bc5490d0213ac1a083af012d0fde11a8914875f07c411f8914812f12d41d789152a76366404b43af8a2a06f40db82772696043c54c966f1d760ee4547834715110da671b8ec91e52001c79743619cee37d2180ce791d923d3c7b181032551058e3e192cf09e5046608d8119259e0492088c56b1e9903f654295c881cf50149ab406d82225a12035c4f723ce13cc20b95ec802b002c1d181310b3e159c03580152cb501ae1d1944f0262159c037806d23ce1adc6d940158746513c098856704b236cc35b953726a9002e07e86ff002601ac07e8015070224041ce800b01ce1bf4ab7862f060204440b188de82ef401c2698ee4802b002c073801300d603f400a8177093604447a64177aade060400796ad268205fc37e81111ef63fb47d88e51150a0a2458b400b81fa004c073800b070224040bb839d0dfa55bcb05854306c222a49939339269d058e0b18b55057e099a0bbc381073a0e1c31586fd2ade4d04894836902fa08dc95d83412cda23ac13a400b8016004c00a80fd075e039cb268f531a960e8c1b08d451e424da49598f4d0a2205da1d7c5cf00170054073801301fa0ebc0b4843b125a24040c0878502fe1b1c37e964d268217bcb8a825902fa1e7435b86b50d564d5403780c101ae037c1fb8f7b2c2a002cb8b8f39065a13fc2b58e531dc23a8c7d98f9d026a001a1d7c01501ce0ebc07e428f851e39121d7c1810dfa17f42f7956f0f0a09640be941f0f3a3c5c0b8854326aa037ca9741ab9e263a9c0b98e02802b039c07e956f002a06aa0b1cbb90a962ec200ac0fd0746039c07e956f00264d0403586fd02c617bc2fe83af04ee145454b8a8517622e6400a8ba4875f035c73381b1028606ba088ced524e9039e07e85650a92004c03586ff0602039c0888d430c36183c5c741119daa25cc4208bb881cf03f437f80e70df60444244838086032ecc5dd8bcf131e2e6a088c11101fa159437f85ce85ef036445f846284ab37cc28a83a71bf5044607e86ff0dee1bec21d818305ee09640c480e70aca1b1c78a85a10676124c17988f90a863f7c7f88f111d4a0e9c7e28fb504aa304a073c01301fa159403586ff0602039c24d85451eca3b544b98bb910822f3a073c3010d6e004c07e856500d61bfc37d86f70bf6065484485431d9a3dac7418139292e2e9c07387411ea21cdc1c08111075e4a3a2fdd6c505ee173e2a18f508b3305cc752430181fa159437f834303064d5406b960b0702150cab68e0102e63c420b1c7c3028e02dc0d741079fba0e9c7f740e5828e480a035c0e501fa058cab786ff0026041c1d1939d035601ac1b08301070224041f485430b9d0c066a28ed125664ce49b493d91f1611bc288830086c30e8cab7806b273a17e437f86c70d6e1aac3c783610702232c480912f097a150c1df83bb1ed63d846ee8f6f1252504c9738e3a86c3)))) (q (q (ReplayFast.packedGroup 6 0x1e01e8f5128ba002c00a807b0e021b8434986c5006200f404b837f018e508403c808d01260254043923901424d5c00584cb093622ec23680c101c23cd413a93290d7600dc1988f6b12f6001a01bcf351eb23dac4bd8ecd1c76048c1449086800f3b3471d80071e5500c6018803d1ea100c6018801500161c0436286dd00f600dc01c810715e900e600a87010dba1b140838031002a1c0436e800b00f600dc01e84cb1eca00e435a8f71081a04c4020819b032e0d9c6ee8db106fe09741988dbd00863dac795897b04020f2a020c00b002a00f43808f650dc23d6412080c72a5e00fe560838d06c100e60058015006201ec38086e10d8a00fc0cd819306ce13cc9ab80c70d0219f491c8059007100fe0058015006201ec38086dd0d761b84362803f032a090478a8c61067e429cac4403f801601ec099403784c6205472e9710806300f47a88031002a2c243808693020d00c6005807b006200f40058f351eca257c2658f6b006e1ad47b8820b0ca201ac6ee8199032a19bc7418e251d5e3b342dd9376806f257c01b8ddd033622a201bc95f007e065c4544031807a3d44005807b002a2c243808693020e031401e80450d6a3cd47b2800b099617340358ddd1ee23a0c7b5820b027a00c40d0819f006d00c601880411d9900de7ac8f6b1d0604f46ee81a509de00da035ccb91786042c7414045818a00f400a87010d261aec79a8f41041201ac7b2800b099601146ee88a90346068471280319d063dac766803126ee1cfc0754045801600fc02394bd019e021445481a3033a13cc48c84f702a61a0420b81ca807f002c265803e806f3d940228e3b05123d847418f6b006e00c4aa740c5807a005406287011dfe18a43139510818b002c04380150e020904063403f80d603147a08e831eca3cd47b58e3b041200c4205803e818f1b744ba837e81873abc7bb81391cc900fe01f83ca80d736dc03540a18262002a04bc241001502261068f3a807b00f42a0406b9e7e04ec740405989ee16ccaf6404f8ba23a3201ec0150e021b6c36f86c5007a002c0278131048201640438171096e03dc06384f880b3002c09880150e021b8c36d86df0d8a00f4027806b00b20e7cba780e880b30054027800b0e021b8c08c803d0d8a1b7c36d806b1ea609049ab8131087a132c0448245284203dcac481710bfa18bc7bd80190c9201e4046974f25f20ae499c81c10b4e17440ba85f31eaa0f1402c80cd0186251caf0405982ea36c46df80590142010401f8e2880b310341c486c506861adc195833107520ad407e84a700861ea404b80590f022d2c5fa8201219902261698f2f2cde2a6479685550a9e320a035c24126ae0a04098825926a206042d080e3023656242f98f7b07ba076c9a586b30d6a1744035403d801600f43718241070100f6005804f023200f472d813101aa06a201ec00b009e040c08c86df087609649a880e301124fd48f2933f01a204940058515025e40e401e966e824b002c08c824126a2038c12c843b0a2a06ac00a800b025e40e45a2803d1e5a0aec092403d84ee00f47be8595046a17a440b412595322adc69a8af104a62b3a044c1030db61b7c362800b009e02249a880e302f6002c08c813526a2038c12c843b001604b428a893d2cdd02269a882590876035ca5d9355024a04a435d84f309ee479c5a884b50b6602242318dc529c505ee0058119024104b613b803d04e208e40dc881707aa2464096802a826b24f49a0413382624b7486a412180a206ac2b58f0f1bfe05cc7514103802a1c0207ece79027a3d3a02cc3cb00b2401c23b8e5281ab04c41cf965681872e742468bd08167035483e40a19c7236fc0ba8f3b081a0834744871b0e4a1d1405081231b9101de1448e4080a33c3475081731bf9013e027945d0a82005438086e3009e01dc36d86df01664c8400a800b0e0210f40ca81990306066c12080e900f238dc6e980c300a102ce00a800b0e0206540cd80b3010e03a6362824102e220d425b80f70d6e13d4063c581091102ce00a800b0e0210f436281ff01ee09040cc81831b6206540cd817100f201467a3800b002a132c73c8e371d92374c42187410e8a1c8c39780a10166091413e82d30205013e2a08051031e005438086db0dc61b140838af508c2117400a87010d8a041c0c78d4b002a002c3808af50342068c362839f099639e47778e371d923d347a4804f006203a40638135080a43140fc8d36819b2f1c5cb8bb716fe5b1c129404f818a132c73c8ec91e9a013c09a907f066e0da2028c0150e021b6c362810700a1013e7778e371e92013c7a540518a82002c09880150e021b7c37186c500a22bd40d28d4b08c21164a5e80cf010a51bc14d936f0466218c89180cd2b21014621e800b048204c403b80150e021b6c36f86e30d8a10ec12c9351031a046c07e80d7267e52ec230845d26aa1aec8ef833f1ebe1a0427a820718c64cac3ce8587076209f402883cd1e163a7c76d8fd701d2082418e40fd84aa03f406f88fe823716849a88259087604c49a0883718260a745b3823305423d6a07ecdfb0a2a095435b86b511fe03f40819333055a42a41d787a2820705ec5c28b191eae2f4207ed24f102e11bc7be82b301f9033635a91ed26c501de00a87010d8a1b6c08380770a82066c005812f073e005438086e3031e352c57a845d08c2) (ReplayFast.packedGroup 6 0x324076867f2136512c00280d281930324048812501da355437186af0a8e150ca36845d0235032609280ed000a19fc064909b289634a44fc40c98122049407685c3000a0324076811901fe10849a240c98cfe15fc37186af14ce22442a18a6d116e03a2048cd55024a024406480ec8123352c09280ed0c0217c4371812d01fe0a7c067821b04ea049404880ec825b1b8c00183c50bfe17c4a63867f0ce219f409286e30a865834078870081a719fc19280d31b410496a3981248253000c1e2867d0cee15fc338821906221ca2092c6b51ab2354c693800511a9048e001857f1a2e356c5668d8c81d703ac3b7411980060f147c18005000615fcb3f8a408227000c1e285f10b0a086493541039f1a000c1e285ff0be211a42bf8d8b1ab628844f781c51381034e00183c521ed001608c8103000a19fc2bf85850d6e4fd4003832102263e1c0694119800a01ec72581028227040c99f80048207352c6aa86e30a86040c002807b022319c48228fca81d303a41c0410ba71a001a06cc21b01b103f633f857f0b0a5084bac942501b30c8408940cf88ba113a002c11501da0014064c1410191001633f800501b2518c06c80cf000a000c1e285ff0cfa17c42c085830ce24d54037805b01be493c1f984f102fa00ec7e584150a8225cc6d340d981fa033c00183c50bfe19f433f85f10ce2583408580ed000e326407f84690a820362085c67f0ce219f4067960d01fa001400183c50bf217fc2f885810b064d54037805b249e15041f98d6509e21cd44bc86fc819f00140c1800501fa19f433f86770ce2062406740fd800a19fc2bf85852cda03b40038c99064a03f484d40059aaa00146a586710222046408586e30a86046c35d85f90e02080c37e411b8c0219fc2f8829f01fe50a464c821b01d2075a085c0051a96000c1e285ff0be211a406e40058232044433e810b000a51b4279803a8233044433e867f0ce258346a580f91aa904561a680068223040c6aa410b810250840f341039a961b8c075854281fb09a40ee40f18c0219fc37d83751de503ae2b2870081d317fc2c2858302de24ba070d5f70701007600e9426812319fc2bf85852eb2024206ccd411a3a05cc697401d803a017408a40d585d25592069c25903b9033e21d818d121d03360988568819319fca2082150679031e4988540818b4b0c4aa40a19c220b2c78e4097826e04fc76540958cea50349b1408988ba126a042c60f1a8501de034805480db05f4279406b930a0f0a01ac035051d018e09882412d164d5c04240518d02245401e9122808742ec1b6403f8d8a508406c82f72aa100f60de9616806b0a1403b40159f363eac1438e4e80173d3c0888f52800f001c0058035080e10e42ff856329fe12cc36480150e025cc43498970806b001c0058035002a00f421d87010db6212a01ec03500a2002c01e92cf00f6396a01ac00b000e158c259803502fa00fc9fa84f2807f00d40be97150302001c0b580510016158c25986c9002a1c0412c93512d7a1b8c36d849d0b9213cc35b86b323da018c3948a9b007e3d7a01ac0070a5605a4028800b0ac612cc3648015099601ac04a81032d7a1b7c36d945d2e623ebcad1968b0a1a1acc3b686b71eaa05d420680970326065c19b82991c72010c27c85c91b620224169803512e21c241f7873f0c9201b409182611d8e39a204bc00b0ac604c42cd90b7067e06b41f7930c812b01ac00380510016158c25981030db6517401e97310d6e3ebcad180950326065c19b8e3901920da204ac03d0d6e3514035c007001601ecb454051800e002c02880d700d643c42ff8f8080d70144003801500d65ab2028c007002a0144a68806b8a7a1c02028c0070016158cb98803d0d52212c00580070ac65cc401e807b03921aa4ad186b70966058c0288193066e040cb5e93150182036471c836880a3158c7e6403d800e5a2c0054007800e518400a87010d2600f4035977b000e3bfc31392c5001e002c120825918264d443da83e1012a1454028836115820e346fd818f073e06acb378f2d0aaa179204ac0150e021a4c01e806b2ef6001c77f8627258a003c005824104b2304c9a887b507c2078c0c1818102fe100404a86b70d6a5dd47cf82ff2caa2c6c1c78b451c25025674d8a9a80d7002c120837f002a1c04370807b0d26001c9a8843b026200f4071806b0712063c0c0818b073e13cc27b91e7025e4d043408087068659b46b2809707561e9c3cc8e4706ca01b456094b70e71021e07886ba80d7001c9a880e3001609041bf80150e021b8412c843b026200f4043812f012a59b441b806b012f3dd40699519039e3b7a04ac7010dc201ec34986c5067e0cec35d8681040e13d43ce85d9212e478c8548dc70b4a0a841348e9d1b5e0e9caac40878dc201ec36293510306031c04984f309ee479c04a8681213e0d02042c4f7009a2462035ce47007e36ba022c48f1131010670085991e2100de23388f91f2d00c68128eb50982406a003c03d001600c40038f5100f61f0c38b8de11612045a003c03d00163d4403d8031007a001c4af80db1ea200540058037008e41f4a5e808529a2096c134845316121c04a10803925ce1a0448a936f037d00e610984f0806f00c401e800712be3d4400a800b0e021b843498b0901b6126c6d5907d08a61aec0988717034a0e7c1988df109c9)) (q (ReplayFast.packedGroup 6 0x5cac432910f2cd22902191c00714d60c764fc838d2e5621943cc94b71482014c16f84ab0d2214743de8a688633001c52042e5885a31b2110c64503ea16f42e08e6d0442105c41b814d11ea034415642e389663524878408582aa397a03ccc4905c6314403c8b352ade1bfc2a48c4f189a25cc04242e39436001c1728abd05c6558c5eb42e39436001c1728abd0dd20b8c1cf834d11860c5e1be870085cb286c0038c4905ca0e241c6838f17ae2cd417792cb069a4e34449966b28c6065462385450a9e3dba172ca1b05ca0c5c3d387a50e16207c6278c4d0c665caca5a854f17ae110c62342e5800e2194436870b0e22207c3a18c4f166a0b9418bd57318990b961c6889317ad01e613e8c49189a1bfc627807905ca2e2c0d584a71202311c7218c2885cb313431b82bf0d1625cc45842e386ae01e459a8c4d023e1bfc628411f8c6e0afc1c5844080f32f5c59a8c4f00f2312cb918c4c80f3313c5eb8b3500f20afc6264079823e01e41a1834d27562e2a08fc5c3189a3e5441887990e1626c430240798d2a1aec03c8c510d9e183c626407980aa3132029c05313d201e442993ae80f3275418589eb13c2412c82d939f2e65014e18889df13aa0c2c4f5838d13c2496443c8875062e0be40ee89dd0d42154c378886710ca21b43ee87e70f321c4418c89d70a7a10cc313932d27420d7433682e305ca36444ed912d0e0e13f4029811f098e1d141e283b308ca11b400880db00f21d7218cc30b13d6278418889df062e07744ee86a113aa0e342a986f110ce1f74173925906320df44ed84a923fa49dc4f14319861627ac4ea831913750c5e18889df061627ac2f389d513a61a4c18b89bb06fe547c4eb8319887e279a18bc31113be1b2418589eb13aa276c349925913c20e3416f976313ba12cc09482f311a218a418b815506be45ac4368319273e44e218cc6c9061627ac3178639037a27944a190b6862f0c444ef887b10950c464ec830b13d627844ea838d14864454188430ba7d20c2c4ef89e124b21b4c429913b13b20c46b0f89da8617278437f89e913b64a3c42e870f061627644f3848d0ae90c2e4f084fb2d16277427e89da860f123422b430389fa115a180c54b1c4d07561cb849103a90bde1d687a70f4a1e6482592ee8313063c0c442cb831e001c0c4c18927190ace10d8006856318d441342a98472371214fc751135253a214ec9a906790a6e48a81aa85332a3cae3428f857e3862144c3892c75069e04692e682ef069c26a8176850f077400340c78482280a001c003018d098600184e084b7000c24940e5800603920b3c00302cd09560018f2084a7000c6dc423f8006117a10fc0030be5086e0018e60842b000c9fe40fb800603ea109c0032b1108360018f5a8413000c77c420780065aca101c0031a750806001893e83ff000c3c741f980060f9a0f7c00304c1079e001931a83c7000c46941dd800624c20edc0030b55075e00189708397000cad141c9800658ca0dfc0030d3506f600192388373000c84041ab800623220cfc0030535045e001811681ef000c07b419d80060c5a0c9c003061505fe001832a82f7000c7a2416f800613b20b1c0032705054e001936e8277000c9a64139800618b209bc003214104d600190aa825f000c83f412d80061822094c0030d050496120801281ff0d3407f41238dda45543508a5282370e3c1c689d48233157c24c4113a596179a088d26103b21ad418f4103804600a421b88f680d7501403540ff85ce0cf204dc15b013503f6001831881f3439cac140f1800641e2076c6330c7a28da075c63f072103a631f87ce81570b3c05540dd873e143a06cc1312cc5034e09b8322819f14f474240918c2220a2038c68d1a4100763468d1e800b149400d4003803a01c49878071003a4fd40018071003a1adc00286010cfe15fc2f88585267e096413b81dd0642040a038c07101a603b2038c01d0d6a000c30085f126aa475406b82770226048c6b64003803a01c4987800280e3000c00e8071267e07fc06e801d267e07fc2c0807b000a17e42ff867d0c0247949fa825901a2116c69c82b1019e20f2038c6b700070074338800301be01c49aa86ba80e30074001825901fd000e001867100e21aec8ea801c80e3000c00e93510ed1000e06986710d7604a400e809100060f147c1800500e10246300867f0be21b8cb36870104ea07fc048838281a72c1c00e40cf9af235a41438d24803b00746a540c9a6b20b6a00ec01d1aa901c668680030afe291c53983c914490076038801d299e19f437180eb01f101c6371801d00e201ec24380c9019e1524002867100aa226c5358a550a963f2c53040cf890e01ec37180c9000a19742a48110819313ec002857f01920c0c02a8a6b14e629fc2b6885523b903262bf80c90b0245545388a6914a629ec2b686a10d0e489a064c86510d61c2c387856d2cc902469f5854480e3007403d86e3000a15fc038815520d2015444d8a6b14e629fc52a91dd10a644eca23892d14c101c603890690dc619f42a3876f01e207fa038c6b7003b049407680910192033c03880ff003a3552038c67f00e2036200ec0c90122049407680cf01fa0072067cd55024a03b4069829f0192180407f8215019e17c41ed82750dc60e0c1f4870081a71b8c0648091003b000c1e285ff0be20074a6340c9824a) (q (ReplayFast.packedGroup 6 0xde45698cb1048215fc64f80130d42154c82f4153995e31ac31a86c70b26191c119938f04ce216c15c87cd0b3e0e9464f9287055e1544058848123d6109c0a98c388b030be42c0457f8c7a31aa2afc5430abe2fccaae8377246206047a8455f8afe214c825905b0abd16060038a3e8abf157cb99457f99624e3c657457591d61d422afc3190aaa31aa2a2c5c30a574ccc029451f871a090450240eb85be03aa28ec5550dda21ac3878515891a15c2287d5f92539141e02e813a89ff59dc02943e1826e4822002c00507c10f6e00283da8443001411042e3800a0b8a154c00505510a6e002829a82070014081406b800a01aa27cc0051ded0116002804480a300140284037800a00da279c0050dad13c6002895289df001480544ed800a5462272c00512250836002820c89c300144b44283800a0a0a26ec00529f513560028f0883af00140eb44d3800a25ba263c00512b912de002869c896b00144ac449d800a22220b6c00502d9124e0028940891f00144474489800a24ea233c0051265118e002892e88bf0014a5d4453800a2032227c005123d1106002891a8877001448b4437800a24521d4c00512090a7e00288fe81ff001447e4061800a20da02fc00511f5017600288f880b7001447b402b800a00aa00dd56f2b72001c1d1829e800b006c002404d86f60dca00dc01b000d012e3198e328093189c18b4047a96a20bc49a400580ba016c0d8889b00be220c002839f00a608bc1d188a50c7e0e24026804b008e012415f930507520d0c19e82dd25fa03ac35085490fea222a02fc3950009006e025804901fd001600d8441086e017402d805f00c200140d896c48037006c44e84410a9210dc441805d00b6017c030889b08761bfc452838d2e56219443687990e220ecc439932d10fa48140aa96c48883017402d81b12a5110de00d889d0d261d94078401ba392226c02e805b0362006c02982bf086e268c441443780b6017c02e81b100360b6402e805b03622244b478897009a011c02480611ef2159c44284a3111612341f28fc68037012c02386471c5e017402d80470092017c0308f3d2c6e159400d4423969a1eb421144178c1e283a20ac6352dd910362a69150880f12cc36487f6880b188c74644018576273a1fbc7d516b50fce6b881a887db0afc02943e98ad63f4a1f3c6db0a7a12f409443e18d2e24cc09442358c5608d409643db8c5604b411c83f6879b44c49c743cb8c22124426e94b6877b18d4214848b09010d6e24686350de50c763088637057e180a18bc6330c260b1411494b5136e20bc28342659006588c029409b8dfe29bc009831700a60c64535838f013615242b1972b14625d2c52d409b80261bfc537831d14b60494505826f04ca026a18ec6ff14de004c18b8053071e29ac349831d11221b5cb5e81cb1416287c21f89cb0c5204c417982f1109642dcb45835b02d20f8c4a186b31d1a4b7a18bc0130dfe29bc18e8891077a29a42bc869f14620c5c24a839912a6481c4fc8a5b05ba4e1c43388e306310c5e5188a6b0dfe29bc1de8a690d3e18e4009831d14160e3486f886910ca21b48d5910f0e220ecc4e5862904660c64b34831714b6299cb5e8a1f15c6387a1deca6b00261bfc1e58a6f079a370c4e583db143e10fc1de43db8dfe09bc52d8a310c8a29bc3628627025a0c6411e96692eba282a1e6c6ff079609bc52d8a6f146218f4322831d0bea181c44383cd100611fc50f8455009e299c3069606879b1fec43488488797191400986ff14de0c74448856312a65af42598a0b143e1a4c21f89cb2ef64a142958d96877b0904505431d8dfe0494505831d02aa004c537807b14d60e341de916b10da5a2c137972a863b004c1208a0b063a272c1bf8229002629ac03486ff14de0e3431986ef105e387218eca0b0dc64cb44fc80132cfa29ac18e83c3934a014a18eca6b14b6004c2cf826f14de0c7404d43bda40a20b44fc837d13950ee6362821b0a524cb2074c1e501d10ece1c6957281eb0e8407a43b19d1e3c920b7c16f06810ebe03d874c861f0c3c0944397800e014a1c8c007150102e6268856b01710dd617c8e3486d3008c1de8f8486cf03dcaca4085871202121b2c6a1109e55f442b432f865e13ca1afc64521510316062884286b753642e4850d09ed064e3fb86950b465034aed81931f510c6618c8bf51482090401d434585d259aa18cccb906322e8417383450b860d6c1d1834d2bee435402a435b99720d142e1835b196a171465b933316960afc1178cbd071a0d76319829086b70d142e1831917421c0465c8cbd0c664f3c86c926103822b5411482c5296a470a1a2c31917420b9c1a683452c62004a1a2c31917420d3465c93cf197a0e341a288711ece20c433386a10f32181465080d916950d1665c831917420afc5a580d900250cae0ed909a86330be418c4323816220e2172c59f0025026e04d8c8b0ab229aa04dc38d2d8e026c53396c7071a026cb958865221e0c8c32f868d05ca145a191c60d0aee5b1c518838d2e5621a4361842d11b217b4111838d2e56219488788691006290418884ab0a3e0d6c28e960714d10c5e306869f0b8a3d9c9c48ad684cb0994676838d2e5621b43888317000e296a18bcced071a55cc575831703b24a2a132d6c706460994195809ba2722194887879901350cae5358a31071a) (ReplayFast.packedGroup 6 0x2194887879904fe4b542468a2b145e27c42558517005317aca1d4025826e001ca7881672ef60e3c029803f014e029422c84611b8600949a88259036213749aa812723be1aec19f8f310d0207949a9877d06a5009601f82332a3e09bca7886290d8a009409a959502a604c42b48f52804b5dec01f846108ba029c11981370c521b141a786b50d6e0a7c2028425005209cc04a872907620ca40b783bf004a0f9a014d77b007e1164a7881672a3e18a4362819f0052033426b403f846653c4bbd81370c521b1413b94030256475401f412b826a3e2c2ea88190f7a13bc2838127079900fe119862904ee059ca8f86c5005204ac09881e70ad2190ca91819f066500a601f86b506a20d3c31488870d261b1409b91d504a200a42ea8819080a13bc6b98455025a19240f78f47000e046a13fca091406476450241ef8d6a0d0c349951f0d8a04dc0bf8331094e16fc90984370b2e05548848389000e026c02988f113ee537c504402984fe00fc35b86b50d26547c3628137232e0ca49b18029004a04a41a084bd094e0e241cf9369267207bc2de83dd08dd07be9b4864903de479c21385492e560904003886500a6443c3cc8517069500fe35a8351069e1a4c31488872bb200fa13fc6b506a20d3c3498629110e11849ec91ed007f00fca8f86290d8a440c997827f262609c4109813b046a029ca3781b1034a05fc21b8efa807f547c31491d5053a029401f90c5054e0a9415087d706820bcc0b881a4853b4754a8f86290d8a09e400c82370466528c1099369053a0f741dd817f03490f3632482a505420cfa14ed339218a5d1a09bc6c506fa0b9c09b929d069a4a2c0a081db02f64804a118dc082cf059c1e6800706fa0b9c94e8907069a4a2c0a0839f0539059e1e68007026f1b1434b837d05ce4a740df814103b604dc0ce80fd0392094cafb8de1067a56d402e85b502cd0f363628a3b0d26026c2468a4b088229642a884fd08ae299429e951f265a14244ff8107142a1a4416f86c308c629f4a8283cd13d60afc25783af26b22c3c16c80cf04d23a52257c6bb09b6170c7a18a7688c712a42bc86a3107d11065258a3b01361234b5e8a6504de45c4b0f43cd86861ad4a6f852a83a307444f9434b93ee21145044345ad825dea17ec68d2346130a118d61f291e1052116c6110922588c418910f057e18dc215809122ea146c1168231095e12c4b8642e38c66153c24892d485574ccc35a8e6c8523200c3e286110896195c04c82b92511003600687ec80130d2c0e98008851715948bc424b87fe47aa106c9b919ee152c67341d1908a28120bcc2fd188a0834599838f18820aac1068b3318820afc434880302f230f4a598319082a309a0bcc11f17aa05e40e88c42823f0bf4622820d16660e3c62082bf02f2310c319811f05c608bc0238655157652cc1488c3d0ba230fc88f976510ca07944ca879928762e22106c1791886310417e8c4505160d142ef94b30c2630f455d8233041a2f541c682910ba230fc88f88650f3250ec1258b88851705e46218c4105fa3114171828a868b310417e8c45041a2f5408f96e906321234613420d82f20834621428b97aa0836449820c82f3083417e8c4502f22f5412082fd188a05e45ea8c41186e0a2c00b834516660afc1c783cc85fb0bf437f8c4285fb310417e8c37184e0c642208bd51202105c00b444186320bf46208c270c1e30dc4d18b33141e593400b42fd863231042cf8b33057e18dc2b386ff1886183c4d18c2717aa12341ce80f3002e153417e443f800e19720bccc41071a10fc432911f187e20c408f86330c1e3e543cb8179166510fe385938f18810b8e1c6882f20960aaeb9583190aaa309a023c633008d0a4608f8319052230dc50c8553000e0df47aa82cb20190a4608f838d1432001c996837d0a823fd47aa818105c5047e1c685c3023e30fc34f8c410b8a437c61e886d0e2255cc55d92610419047e62085c3023e4ccc599424b86fa22e20e8c2ef0d8a08341bc887704364a2c0e88541226e12e426a844108c508360038a1882a70e7c19f81a5067619ec05dc2ab0419022609895aa802f005c5f9804919620abc6598581173e157c5698e05195d012651f800700920df45698caf0dfe0a446594049811202ec65880491c1e2b4a024c0bb1962012437f8cb2809302ec6588089002e2fcc657843f009230e205dccaf02a602ec4184153802e2fcc18c89a316921b3412582c515a6054c380424b8632183c12543ad91d61bf2044c2af0e021b7c1578cb3195e0a4456983ad05720afc5a49289055e32cc6578319075a0afc5a48593002e2fcc1c6839f01123fb21d6c633002e2fcc1c683ad0f561ea49828cad1006088c2ef822f2c0e2d22148c633002e2fcc1c68229058a0a42157c01717e60c6437f8cb1195e268c9c7860f1692216c0a9880315a60b14125c41518d5005e51f82af221215fc5a482af002e32bc15f800715a60b4c11286130002229c0e0824b0eee1ea437f87431965005e2bf8b490b062b4c15d8cb115a618742bf8b49044a001c17482af0d9607240e0801724c5160e00392310b060e7465945838abe001a157ca3f000e160c1578cb28b070c6465786ff0b2632c42bf8b49057e18dc133457f8afe32cc323839b147e001c24a837718d62b4c37e8caf063215241ad457f947e001c24a82af86ee))))) (q (q (q (ReplayFast.packedGroup 6 0x114008802f800e28a2008c4ab011e1a3c2bb86c108560f2430b88cf10de431c66187931026206c205856b22761f84aab84c900d237a403e8105133e00443f7874b0a16133c32c81608023032c01787bb0e4e126404e847508e2209c1da82270021023e00389fe80d312ac1e484c9027a130a02fc22905be0f244818d870456204c1d3967480a312ac11482df29c20d8a024c1af0352034405f403d809200f40288379092a017c5a7838f00d2557456d8319181a21b438889aa80d300f402f805106f212545a7838f0092055412088db194d017e01e86ff1991014601e8007148d00f601e837b2b6e00f4314837b110e00942a0403d8dfe0006024803d0002014418c854f000e271417792cb072a090418883651479014618c8049007a000431981550942014488a805f14850146024803d02aa153c3498519094e03c201ec045000301241bc82e9007a0c640288add058a0004270836f06e632a411e854b05a63cbc0c78fb68003014456e837902aa00041c483272ae607043d4877707e212545a9400180a22b7430982c506f20c64174950d280a0db41698b530446090c31b829b1952152ca2380910ff6311440186550b860004249405186f20c64174805102aa01a41c4850e80d31b1447884a70fed01461bc80d4807b012401e82e906f2218465f83190a9e01440aa836f07125cac3ac886c80a30c6417483790d2e386c65181ab0876129c1c488f0807b1bfc024803d0b0e01445a9806906f23834037c141253901a656e82250c6e0b143608ba9011e10b46384051807a224c022c007149500f602483190b0e01142e2803d10d61c3c43487770b861834028806906f227144f98a4529ee14aa034c7d710060a3c20a8a2a80a3170c2a780072c0a15ba01ec54f0d8a5cac5fc8389007a001c1bc82e9040635840e440458a9e18340228833105e1edc825882b2e562fe432d858f0382014402fc00700790146362837905d20722022c6330caa5bf41628ac4807b147c51e4039891a1a7c2aa8c1c80532cac1cb8029164600e40ee8b2080532c940148b2f0a9e0d1c58e403980522cbc5928b2b17f221ac3878553007a15ba014cb1d164a00a4591854d163e587c89d88050a2a2caa014c029163a00e458f40298052004a01ccb2b005200e4590403d89fa2c7a01cc6ff15b22cb2014cb1d164a00a458f8b2b091a014c37f8b2d2b8a217438780072f021272014cb1f165618d42b093e10f0a1bfc59285ef098a2cb4246860f0d1257147dc885b10b22a1c4018789169a5c942e18b27080e4d2c93082dd03822c34ba9830a804b059c014963b019a00e401e826f004a1b8c80a809b071a28241a38a02807b04dc31486c50a7a10cc1a286e529fe05940954039805218a405180390a7a10cc02f853920f617f434084bb0972477c01e806f11760294134802b2a165404324403d8a7a10cc29c84b9097641ec31486dd00be17f401e935b282a02d423682750b2e0f740e7802a807b12e4219853d019e5cdc0538269008a043a01cc0a30a92059c066809b005258ec09b86c50ad204c4034803926a2038c0c68597007a12fc19d86ad03ca1a0417982f101ca1df43d18943098a297c51a83532eba1234b0f83d0807b09649a881310c521b140a691d526aa1a4c12d845f00a209ec3d188d103ae01741db924e807315a40988069014600a431486c5034a00f405380a528de08cc05880250d2649cc054950b086e00e409481d701660cb49bd90a90dc60da2058c131097e0cec35680ba807b00a40518569026206940348167019a026c058803d097e0cec0f2930d0d021df401c8a350166068a01ec0b10052028c2b48131034a01a431486c50d2600f401c812911a202cc85482f300ba11a201ec1310d020d04986803d2a7602f402840b18052028c2b48131034a02c4034854902ce0334b1d8633004a1a4c06084f5206e1a040298341071e0794b95886910ca1e048878295045e09fa060c6290d8a02cc275812f11a20bcc37184ec81471524014963b0c521b140c18151050215a40ca819900d2028c25f8f7f06761ab405281bd0d021e8c2dc8412814701a4014963b26ae055421e8167019a026c09b8629048a1b1484480c3004a1a4c07b82132b2a0174371816f08da22ec6e1835f059e0ab4060899303ca028c28f835322aa2194887838d1412587c50140a3ae5621a441181690b625d9420185cb0146381a0b4ca5f1cbe2912034c069004b1a4c012415182ce060c06680290a7a05bc0b381952d7a18a429e88870a5a10cc0c181550a92033404d80292c7618cca8281b902d205948a98151075e0cec1e684a305ba11ac50181a3891a3cca0b7c053071e3d620b4c1952d7a14f43148199110e14b40149505109a0594485899d07a605a433a816f0d7607b42ec416f86a20cb427782ac82d31b14349812882cb05a425a84c70c9d033609b8006805304dc00381370c521b14014853d0866221c1cf812b0346066c2cb908500be12ec25c85fd0c920334015412b8866541ca7f84d302ca0aa411a8649019b540413481cf08da52b445d402982ce04dca608028804b44240128167026e547c00380298712026c137972b10ca443c3cc827f00520d2c01fc39f00a500a63198029145614743329150805312ac8ec8517005227c2012c167026e547c31994f1004a001c04d826f2e56) (ReplayFast.packedGroup 6 0x412c023805197f2004a023c7a5209600e452b8051013500e601c804710da1c441d980c6808f00e4023838d018d011e01c84cb058a28c404e822906b900e601c8053008e1ba4047c09b0e01011e30982c50aaa10548729292807300e42e18613058a18cc999824127a2026c2aa848d082a012c417869f296a131201cc613058a21c4418882f2096023c04f80a30e1620cc3db8047048204c41cf938d13da4cdc94a8a13141a1ef404d80390989028e877805e813f023c30982c510e220bc8258047018e280c516823d2bc65ad4517409d818e0142048c09b14d9023e30982c510e220bc82591bb10621dcc31986bf00a60e3cb38822525263384149911f0cc64d9423c83f1156a06cc0fd94d30e6207a2045c051149d01f6999835280e34ccc51140699bca4ccc81b8089077e53aa006ca77001a2992016ca55011e022c503802d00d2014a016ca570c1e2964ab78a4f005a271c11482c52c9a01c45168a4d0cd24eca016c07d0059023e04586ff14b1022e02f8a5480ff00cc52a407d94ae183c03e86d513461f2442d830b1006293c03f89c7058a1054516407faade152432386c7027628b42138635091a105424082b9064500b652b802d10b6200c3078079134601fc1858a510c8e55bc2a48a4f09225c94529847f145901fe312880306ae295c02a86c713460c2c32387bd1bbe294c2138631149e325c24885c301c20a4203ec853005901ae698806a80e315945168a4d005f1054017882e80bf293c019c05110ca1c2c434805f00a600cc52b802d8c1e00b202fc05110d2200c3c087770c66017c503839527a258ec4e38613057a5bac20a838f132e1c7455a405f80be01a64d18a5680bf0144436871110d2200c31986e9057e0eccb7589c7004a01e2028c069023618cc1cf806900be048c4158051266640dc0fa865b14ae28b42e185d107c653a4307848d2226108c52889f5149a01e440796e7038a271a02fc6e900bd01a6b9585551459017e2a4865d03c20e3450340518d8a54149999037138e53bc2e183bf1bca02bc3de89f5140e0a34528403390061ba40198079004a271c5168633091a4562022c6e9004900ce40186330c2212448ac89c70466581c4e386291006124430887cd0f8a09f43198a532e4a294434c8a2d0aaa10a41de83ff089100b636c8a3c803b12441fa4011a96e2852006c0450022023c0068391006600b400e4033801a00ca016c007266e214c89d8a3b0f3e55da006c02d001a00941c8402d872200b40518011008a001c30c8577142a179c5378637044a28ec360808a805b017c0168051011e1f5c1bd8007150229f4a9989d080bf0034016862700a208f43628645050604b4218839303ea448ca77405180220072016c011003a01140198615005a001c51d402d885a4b2c0aa802c8067001c541402f8d8210b41584011800e27fc0068a8100222a0c2c3804515fe18343688853227629bcb0f8a3a8023004401289d080231c4c146953300a6170cac7400d808a0034008801d800e2852008c02f079210ac028808f046e00743fd87f9222a1f7442e805f24660044541401d80a208dcaef802e80230dec31491f2801b0044047800d0b1600743ec8033188a28a402fc4ab1bd100ce00e87d90f7e0044006858b011e070c2c4803305be0144122868f0856011425592ad1bd201a426184450196103c45187150e46521c04e807f29190076022808f003a44ecac590c30a2609ba00ed05b2276311451492410bd6580a006c01d0bd6017c89d800d188a580c514400d80be00742f585df011e0b7c02882450d1e011489d85770d8212ac1e4807107fa49e44668c212b161c7c17e881b099e1f1c3f0844500d2032c00683fa80bf023c409805f24f2011200ec01d0956011200ec08f05be1a3c2bb86c100fa007438f407d811e204c02f927914965b743d0924080bf1e1c16f8c452ea628a200ec08f20b64904514808f20b6490400885770d8210ac30b882714960f240389279119a308400e881b081e133c3e384450196192c23a811880a30044047868f0b0e15dc360809105fe12ac02f892b124e2b0c5f08619038a0b7c11488e100fa02a48f89739049e082c0538051013e04243928305115a1dac3c5878702ba46ac82d871f0b224ea41e387050af60a1405840a985be071430c868f0eea1de43db87890e1e164418284c118ce317c2b785c5128d029e470822905be071430c84ab0d1e1c6438487250ece029c08280a9049e1dd43b887b7175e416c1b1815f0e2602c42c881b5078e1c0a058c5a903d502a64708051013d029e11482df038a186434788ad1306057c04f407d8956103c20482fc80a301f4217805080bf161c04882ff00be023a051c00713a1017e02f8afd0d0a2b4202fc617038a01c402f8c188123023c0038a4b145227440e2890307fa20740aa877b29ee044a008c02f0022023c34785770d8210ac02284ab089a0f24467886f218e330c409881b22761f84aab84c91bd201f40828091099a133c1da871f05be0b84451970c8123011404780110d8212ac4678cc30d1e10ac3c980cb0922102c86388132276555c40d87e1099201a41e48de9020a01f4245844d0aee142c3f587ed0f721c8c04e80a30e3e0b8404883eb076a25143814091a18e204c30680908147431c28587f11026183435280918c621fcc123954c8023)) (q (ReplayFast.packedGroup 6 0x6147a84099821601041cf946e8083026477a809d008102660208099013b051c05b40998082001c7a8831b1e4e0c4c7a0820506ea3b340a0804192be06140688041013247940508e6b031a35940c58ead26aa4d4405c8e9d1c8e0e9ca0a95588133257c0c2804101a205cc8f280a11b9602740c5818d000e359417c84d1018a1304759841126aa02e404c409d808205cc4af80d123ca028408e818b031a359427b80130ad64d549a880999c8e505404e404192be03446e78e71030a3b1402091e50141010609e81010132257c068804102e6062c00394971b5e0be43a38795013e053474e83a70692034c78282051e023bf412e82d0813f040404c81b112bd02766f78e07074e37da04dc05d2be502460318b03000d018e0488a6b024a282c031808f9346014a031c2e5011d017e1c692d4803b026c04e8051003a01b402f806310d2219443587c51046443c385870f223a028c04f856309661b2430888dd206629d41e280a727b6064c1f185c30ba216b453d40a789f65b6404840a3acd2298a04fc86b0e1e2194385801d00da017c88e8a571652024200ec05f00a200742aa8318803b412c00e8318813b01b4031805f0c6a18445418a4b0d1243b488e809d1f7229dc42d85c313a21f14b688ea8813b184407c911c813710f4036854700da018c21e809b1492126c04e80771ffd0276048902509fa295c2b3859f1bba014c9a0857c8137017c031843d0936026c520809d055e153420b90290ace28f204ed64d1202014c4d18a0481371af421486350c2243b488e86891b4a216c42987c5100617b489d88a10896194c32b8247078a170c04e961f01361f44b26830a813b299c75489ca8137297475489c880fb00044e2406d80be0274349809b0dce1bfc21e849b0d9a024404f86350c2201b4000805110d21f143e6880323d6307c366809107fe2f2a036c06d013a10f424d80631ec901b602f809d0d26026c37386ff087a126c3668091013e10a431a80630c2201b403e90291b4a36a42b88509031e060c4058a15201e0d6478c406d8136027434986e70dfe10f424d86cd0122018c036935114b2292c6d18e1480db59f403d8563096601b204fc5490aa215541378a59214601ec259806d1bb90276366805f085218d403186110122027427d80a3013e15b440587c50f9a200c22591eb0c3e0ffa051c09d0d9a024421e86ff09361b1402f80630a9215442aa826f14b201ec28681db09e61adc50a929113fe0f2c029839f01ba3d3407f8f5e813b1bfc366809100be02742a8855504de5a2c52c409d8d9a024437f809b00be10a431a80630c22027c04e800100a221a43e287cd0496112a04ec6cd012202743e2880b0ae1027630890330146027453b40a38c2240cc1e284290896014c36680910c6a10f48f6804f0b8629f4b7e8821105e29643e491eb07fe25ac50a84f10a81027e366831d012102761e48a4a81371b7c031843d09361b847ff407d80be09bc03e834706b6274203ec9c90002299202fc05f147201f437f8a3a80fb018c308863300a221a4401807d013a28d203ec0630c2218cc02f8a3900a221a440186530b86195c15c962300a61f1400089c30c521a4cb928a330b3a0f1403e837b14060e3402f8a390002270c031805110d21f1430888032c46014c31986570572194c2e186930c525c94519859d078a01f41bd8a0324c227c44328799287617ac6fc407d8c52111c944405f80fa017c51d408b82d6113a03ec06300fa28ac34488e50113167c185407d80aa28b43668063087a126c51885471c2a28aa031c43d1d0d017e02f911d1455017e429870b2096011a028c05100be028c1c683890dd2280c053809a80bf18cc86e86a100bd0146028838d048201f2028c05100a618cc89c8549026202241cf8221266639b40d4974f0d72018a028c0470f3259c4333860500a20e3c04f8a0280a30904b3886a10115011e0238050814f152412080f30cb9026e177863325265cac376805307125ddc37540518c66026c03e838d2272014441880010dd2022404e86110c1e029c2aa8090814f270c50b80251471027632996230a89022688f8633227228d42aa8a6880fb00044df8a03013e0e241c780530466022404e807c811319140fa903701120adc1f780bd098d027e3199139013b1554505409b8c66026a028c77f0c66011c028809b805a1a8487790dd071a280a028c0510136447c51a848d14d1026e1c68a03091a282a03ed72b22aa0d4a028c0010b4e014404d92932e56014c1c4838d00fa26fc2e980ab02620a7c736409b8a261ba4137405180a228bc2468a5a80a30144949972b00a60e240988c772d1501460008051091a122c23b8a0b143e272c1c296e700a5014600089c3140607744f88e872dce0f0a023c63300a2011c8e6824101150146028839527de022a028c4cb00a1011e1208a4d17d22fe46be400180022194023803900a100060868000808f00e402f40018072004c01c8033008e000401c80130c260b1435085530096123404e4001813600e40098bf910d61c3c30982c50d42154c025848d048a1ba451c8513256a000204dc03900262fe443487810eee184c16286a10aa6012c24680470136014c04e8399145e05ac1ef8e872d4e28e204ec3b31405026e01c80130922123430982c50c660e3c11289970e3a0932023c0390f4a) (q (ReplayFast.packedGroup 6 0xce0228035017e003c02880328117176c5f24051817e003c02296bd0ac6126c74380ff003a01442aa88650f321a4c0e5808b14020e3404f80a7240a5aec800409f8ac640445e984fb09390116022800703ba003c056838d008a001c05f803518f6155489982f710d61c3c66080790a7a4cb404f85d7073e134c1658f58815b01140038697006a02b4602816b06f20594aae951f1f120b2c573903f00f102b61438045806a01140b58a552cfa158c37184f2808b284401a80bf001e0e3451b85550c7a44cc434886b0f9a1c3c52a84b32d7a158c51293d507c64f8c82b4035817e003c37486c50aa61a8401a8045088602b407189cf14220e3487796d710ce27ec1a682e70fce291c27e85af225a4e1408e8069067a03a402940e3815a011401a800f017e154c877886b0e1e4ad456d80bf001e011422180350d8a154c877886b0e1e4ad45fd86a10bc243bc43380070aa61ba46ce8b4f00d20e7c10d849f092d02b60078045015a001c877886b0e1e4cb429e8443006a132c05f811319822f72056c045006a02fc00780ad13f64cb4523853d11da2892056c00f006a110c0a74045806a1a4c51b8007008a2fac0b5837905d20594aae951f015a2b3c165903f1861011605f800f006a36746374035801e1a8405f8553099618cc415886910da200c38880e301f2189c29e8433006a01145018007265a2aa48ac90ff2ae6121c2e1838908ca0b9cafb91df29ad011601a869301f2547c29e800f06f214240918007138500d607c92d7017e123400785530d4220ac4348803006a038c02289251555011607c8045001d03e608280e3001e02fc2a986a1105621ac387848301fe001c0b5889306f20594aae82d3151203e2082c00f017e154c350882b10d61c3c660848d0ae613f40bc40f985963cba071c00f01c602fc2a98d9d01f103fe07f8a1681f318cc0bc849100bd038e00780f901c6001c053838d199a28aa071c0e301f214f405f800f265a367456240f98d26547c1ab800f017e154c350882b10ca1e644348803071a03e40828007014e0dfc0e882df2876014ca3285eb2dce10546c98a44820b03e4007853d01c60e3405f848d0aa61a84415886d0e2221ac38782f9265a22cc45782f7075615cc16482c70a061404a3e40f9801e249405f40e38a7a189c18b800f801e02fe05f8062819b0094540400f801e1bfc06680d79452007454040cda5ae003c37f8a3b15021234313853d110e5af452c80cd0d8a28540b389d106fe057401a8389071620cc10d8053093e01a453e40c98e9a032205ac14702825394462400f8dfe003a02dc3e91f9d003e0038697001e547c24d83611e9a001c34b800f2a3e0d8424d8259059602d43149299017a016c067c0070d2e547c16580d712a25ab49aa84f8817b09649a880070d2e547c9a084ef27ea4754a648527028e22e42ec95db2135016e31482771efa08e41dc805a816b001c07c8c131bfa40047d880bd0aa202d41629782816b0774574400f801e14f421980b526a209641e7845b01c61a0406791df08bd02d6007853d000e5af4219862706fa1b140a2846d019e02d490984191bc23b4c288816908f604140bd895e820b001c0cd852d1eb23cd41d381051e810516003814526b6108420f95f6828b001c1be94bd001e14f4b5e84330c4e1a5c23287e902de1adc1d7935908361a9c91782db0a223cd40a28153153105be71d816908e63d920b4cc711c6231fa007c00f06c2126c0ba400f800e003c1be92c50d2e1b14173834d02c61b8ca3183611c8d05961bc84f282c31714252415f947629f41f28a5882bb18d424682c524b64562097ca55025e2962037c34d05ce1a5c362928b00de0cac706833d0c42136c4d741519502053e5088aa1148d053636693d080db0df400386e900da0094510413d948e00740bc413785be3462097c001138d04ae0558a64824b0074092407d80fa291a092ca2900022702091c379000e000208dc1770059046612f82d480cf1b4c36a865f0cc2177c033836282271b1408985290435044e009853d02263674620814f18dd044e009853d0d8a1b8c08982cb093625cc7a641138912026c34b929d033a058c652800a806b18d48ac4015806a0052020c0411c750436205935e8217126c99c8451033d042634b830e820b1a5c184812881371adc195406b800e01ac3d981810f2101ae00382e9018a13cc884912f072a44aca7194051a6201ac460854107aa026a07fc06d146d03e6962936b1e9903ce07784e481cb396c22e8f4c81c32bb403140dd943a007453040d596ca15345a140d39c9a388c17d8e3e81a310e401540cd8aa65cf2065c5510a9628ba062c0df00ae4d5484d40c3872a3db2060c38d137d02fe1438012817b5c0461a40bb8d020cba05cc0b91906152c63d40b98aa2153466740b7800e029a059c4bd037d02c611f846c8157298400089c881531a8413640a7815202ac4fe80a713fe27ec0008025137902ae8e480a793e6018c05389f50dfe27ec4fe8ad913e1029e03189f1014e27dc2a689fb0dfe27f430788d713e5029e48089ed014e27f4b5e80a993de00744fd40a78b3e014c4d189fa8147289c00e8a7e8143014c1f68400813f2a341fb406985ce01a204ec67907b5024604880128133156c1a340418082026404e800724e61eba002c467000a094c21b409d8132) (ReplayFast.packedGroup 6 0x1400786ff00122992002c6ff000a000c03e923f00c50016031854b000a132c001800f150227441628025004e00c42b490128063000c06440279f7a3eec37186b70e9a47946a2402580c613f452540118bc62092002c063000a000c00889cf138a24944e14011800a018c35085530de221b4388839f0e86014a006c00300f9002600180aa800b0e8c00189d100c62a040ae8a3a8007003c00186ff00120554008803100c6009c019800d007a12a4012800480670a24008402780fe2962006c00d0062014c03180270dfe003c0198a6514c2287435082bf092218440254033801a00c40298063004e00441ab800902aa1bfc2568d6f000a228c44f822d145100c6003801106f60ba411b804300623d4c013c6ff0006003c39a401180220024001800f0d8a190c10d40118006003c004800d02aa1bfc21f80b7000e00b402980452d6e137c2568137142900361cf800d06f60df4008400d810a00340048693000618a400786c503fe4424aca928923aa0fcc32181e6801b1bfc001800f0ad20e7c0068907016d00360078009004e0e7c073803303220034119862905f23514166963b09ae049c13c84ef1076077a019c00f0012009c1cf80e70c52221c00686ff00061b140d68735006602dc0038d45054e042c80080e10a0e34c40364033801a0e7cba780270012003c449828101e60fca013c27d00121bfc0018629048a003c362837d06f610fc05b8007004e098c12e80850066065c152820701de00d2019c37b004e021412e826306fa003c00380b70dfe000c21f800d04fa091401982a7035a1f0c01acd6707fe034a019c0090d2618a400786c50425009e00786ff000615a4001837d001e1bfc21f800d073e2a8a006c00d002200240c0963a8023001c05b806d007d00360048181120d002637f80030c52003c006935104b2004c1ec8011000e0df4013803500124fd485281470222426c18f82ed05d6576c12f915d282e15a439a8dc31a5a017401940098c5200349a882590022001c1be8027006a08cc99686c5272e4a241398201267e51ec07d8dc321360024aed403586aa475422f9288804f0044003837d253a0034008800726820df49a8862928f6015c13b827103b200d440b9371004e0f7201ac011006e001a008c00307b200b40088051016d00461ec806d00061bfc007865d00260f64016803f00a6137c01a804523a21ffc88a916b14860042022ca6501d6282201fc003005a1bfc007803f14ca28241c68ccd0b0100fe001802d2a0a00fc0228a0115261312022c003002612b41c68ccd129e047a01fc0032a0a00b400986ff1452285453e91d105be15e435187f911c6292a006c6ff0006003c2b483d900e2018c37f8003001e017c17c843f001a00b401f84fd116a401a01fc05f00e2013437f8a4b0712011437f8003001e0be421f80eb007d011603186ff001e282450a8a1105c60112026c07100be0034474808500c60ad400186ff001e0be421f804d1eb21b8c7f9404d8dfe126c02680cc80bf017c038c007010a0df499686ff0006003c2a08025002608347a9405f814e000caae802d00a30d344d68101265a003c2a0837d00061bfc32e80630d8a0b9c10d80252402129c5408a4714c229cc35092250d1a1f64963404580a2280201ac05f1451003635b8003001e011431486c50e9a4d640ed89ad014e022c16c8233001a221c2a0806d006a0dc4152828280db1bfc001802d00a20542006c0030e9a4d6416c82b90d6e1b140ed89ad014e1acc37f800f0cba018c314837b0dc6098c12e802d2696054400686a1105618cc03688690c1a200c02586552dd6121c2e281fd00e1022e02286b70d8a076c4d680a700061d3435986ff001e19740428f5306f600b40a88f37004a52e2042c6ff000601ae007856880bf03ac50040518dfe0092022c6c5000e0df4173809a806f003cb394031800e36d403540038dfe00c401286ff00be000c05b8007001e00da018c00f0a821bfc02f8003016e001c00780310936009401bca61150201340284031808a1a0437f86752ef601ec3d182f305e2017c00180070c521b1401884ed006e02941db81d68063018c3628033020e5364018813c80a30144523405f85de0112023c0e51ea1011637f8003001e001c0228047004a2982023c003000e033400180b7000e018c023804d00a20094523404d871a0132028c4ab00c6153c5218c0d222a219428b87990bd650ec026c0251421011e007837b247600f40428034808b003c2a08003000e18a4362888706f61a4c09484a7008e035c031854f008a2804bae840d142d011e00780dc808b153c8ba894f222a443c508886b008d00d611b804c800b003c0318a6111e22a02001c37d265a003c3628003006a00142188540806b4cb400784350a8100268ae85d903a64c4a001c37d265a1a5c362821b069a0b9c0018009120e4a741cf918d013a078c35d82530b6a07da019cac1001e07541b0830d01c1003e019800703ba00cc0038697006a02fc007837902ca547c165849b12e605d2007c051008a00d405f800f0116189c29e805f17ca2ab42aa835a80bf18cc18b8ac70aaa123402f408b80a200cc00780450c6602fc01a807912e6022c335855500be2ab2028c033000e06fc0198007265a14f424d837d0c5202fc3628681097612e4290809b05520ad405e80cf04ed)))) (q (q (ReplayFast.packedGroup 6 0x23ac0198e67023200541cb403384ee4da403082550063002c048402f80021c0410c86c90d561ad429185210dee08540dd921726c653b46e38239098e0f542a3402980021aac0b68700804b36040d64023802a014a00fc0010a8d003e00086ae801b0f0425d80d0801300041c34005942e007451b40038e0200060018001001208f4002837900dd0026002800106f2030a000c001073e0032000c0050d2e00043628009001a063c0c3816305ce34cc1a6929d231a01ec4d4808709ed003600781310003002412c9351004a003400f814302fa117c05a8000803f0034007d38d0009003600480050d2e1b140b180090302000400194e3003e008c00780b30009000600486ff001e1cd40128001002600349a88d651b461b8c090402580120624002400d8012037c9aa825926a224dc02b930f000a000c1738d33271a0cf40db909d073e136c0fb40098dfe00a40068005001200947a8802f001e15246ee807b0e690096012800500520024007800d00060b4c79a8a990532153c017cddb110100960148003004a3b4c79a402580520034004802f032a3dbc0988024805f269c0024029805200140df800d001e1504018864280531b8c94e800480130004007800d26ae001434b86c500760d9c0148009005e1b8c94e80318dc6003c00680050d2e1b14313836701ee0a04a539475263a1aec0398de1043e0f7498c84db06421a042098e7c805f189c00286970d8a03dc00184ed005e3c6c79a4029801a000400780050d2e1b1401d80f702e2023404993570006150401780290d6a00c498e8141206200cc3da8fb52eb2508cb3783210c9a066c96e4033800600340008031263a40c40a0800f00761b1400286970a8200bc01486b505021b84084831b04261074a11864500b259bcb2a819b1f7900c6000800f001a00ec36280050d2e150401780290d6a0a049ab8f510dc2084c01884db01b21922018c001007600140019759064a1a0473e85b32e8500be03d8f50805357dc00240258006003c5e482c5041900360068029004a001400080031cb60874b884029804a003400280010dc6257c9ec8d32804b00340019031000a1a5c362819c801b0034797875f001b00940008003005e0034007965d02b60a6437f800f19ee0e34018400d804a000c55b82bb00520034018c39f2f0d0036006802500062adc15d8029297a0e241d382ad034a0cd4390402f8002000c012800d297a003c0178ab7121a303c60a82c305820aec4d980290082526c39686ff184a00c41c482ad034a0cd445440318a9e3dbc7ac8a4303421c3c766856f021a15c2017c003004a003c017829900620e7c7ac4031801e0e3437f8cf6804b26cc15f82c5001a000c3628025006608fc01a80310052191c5548099157100d600280030002036c9b586c5047e121c1628697001e056c14c86470c8a4d6c6d58ac915e62bbc1eb8555071a38840b0886080670b140018025057e00cc0188029006a2ae42cf8aa9131e2ab201ac00301322aa2019c001058a000c007815b006605d2012c003001e2bac5588091004900ce2468ac8801b000457a800d0d8a03f2006c00d0066000c55b82bf006a00a41cf8d44806b00a40008af5000a1b8c189839f115100ce0008af5000a00cc371831b0ce500ce00682c5182a003c018800113660564488890d05820b0c57a80050d8a374c1248f23062a53e40a081db1e763b2404b8f4f09fa00da018c003001e2abc1628c0e801b1bfc0008af5000a000c007802f00622bcc1c680330dc60c6c189800d1e4e3d04001800f0532001434b82f90d8a3dac09f876100d21aec0d98aef0b865d92019c38d0006003cb0c829880630004018800f00060a6457a80050d8a0b0c16282c11316261c67b838d0066055c01a8dd304923c8c18a80170282076c79d8d9d1d92025c7a780378a0a47ea01ac00506360e7c44a40339b9a3bbc124831b1dd500c6001800f15d60b14676402f936a0002012c00100062bf42ac8aca801b1b140ed4009800a0004001803b09d259ba002c00700031bfc00280010006271c0028003001e27240318005000627140048005000609040608a43222a587c4e14009800a000c4e84005800a003c01e8a050012292c0008a3d00c6291c2cf8a2b004a014a004c00d000b001403186ff00120004001812f005e00e42a784e3142100be5408613058a08c451d40058002000c37f8004804b0e2c0ae40098006003c0954005848204ba000c6ff0012009400284cb006200cc01a82c500022854114802e806b2a041c68a108067000c06089d080631bfc0048025000a132c001803100a602841c789d115020894017c00313a2184c0078a6500c615a451d8d7b005d00c600487c10dfe132c0078569004a000c05787d725960fe437181552046057c05580ed0941009e1c58052804b018c00780ca8013132c37f8005000640c4852800905a60e2400786c5004e0b9c10d94e9069a0a5c1088569091e009437086df1ea1009e0318389000640c4852802700120b4c007865d0d8a029c08b837f006600c4035800b091e1adc10b8d1080631a4c00180311e3500ce0019031214a009c1bf86c5022e003c9ab937d0ad2000c6888ed30d6e002a013c00305a61b1417787d7015e08f496586e10dc6009419c83410d6e461c0ca8ddc804b0a840f883a902590026001915a800b) (ReplayFast.packedGroup 6 0x2e491b4025801a0064947885320b644ec42c87e70fba0e8c00a8689095610340128b410c0a52dcad6866717320c040e38c7a804b003400c928f10a644ec255840d0b3e459c63d4023802a0d5c00680190006008616b8007004d005600a89770042000a00ac00d00321a2400a8c0f0da62facb7b8852802b00540aa92cb00061b1c00a8155073a0bd412082ef21e601442fb869703560d347b494e90ea204d40a0820f03ee16347f1804e802b000c00a89770043003400c8901007e48dc6024015801a006434480210956008c255800d00321a2436988532276511ca9585dd04820052011c6d310a644ec2068bea8043303c00680190042090491b8cce8043006412080b8803302440014015801a31ec66c93b3199d003602280150032003401c802500460c341208020804b00342cf8025001a00e400a802f0053159c03780370099009601c8045002a006400680210b3e00a401281f32e1100be00a8019005215340224015801a12cc36482b3007100360068155005e00a401a80230aba00547588018802b00540b5800c806b005401a8901003100d6014802f008a1544b85913b100a01ca00ac029001a0554017802100c600642ab842d27e61fec3fc87ff222a45ac435806700460e8c03d803505be52dc1b180250446191cab78485032a0aac00a407b874600340178139093e00546ec878480cf1a8431e853a80c7008401780390026001c16b806700450036022807b002a018c01a8029001a00bc1f285510d4613f485c87e50fb6223401c406380f6018c011802f0272129c00a80290aa218ec1f283a3029501ee03d801900c65944011407b80c6008c289807b004200e401483a3005e152c003970b02721fe43ff849f22d60054ad680f5004901ee031802307460bbc9659129225600e4028837705960d341698075806e22a2031c02f0d42004c2a980630de221ac3878073a56a0032026c2d3009a3f4a033cd9d0019018e374838d00c64b2c010406380460e3c012403f92020a1c005402da162019a005c003074600fc03e802d00ea01cc00580430072018c01d854d091a167c2b3805320220afc99c8fbe80eb0e2c044400b80fa00b401f800b07120e2c27f400b80fa00b403f81dd014e158437e800b026612fc03d88eb00e901fe03e802d0ac214fa03ec0730072018c01d848d00fa010c181803c80fb00e4031803b091a154426580552c9a1594029803d057e13f47e89339204d01ce031802780e600fc04791c92c9a000c9c788532276009c00280dd2c3e04f2013c027007e4e3c42d88532276023c40187cd0d8e08cc1d286470b3e04ec0168427019620945178635091a2d34242847d0b86487c52f4073948e00fc947885320b644ec00183a3146e587c530964d00a60e2cad4807302aa0a2a013c00300c601f4025803f00fe167c01f804b0006018c03e807f005a009c02a964d006e401427e89c5058a3ed481890a51ea101fe02980a105a65602013c003007e018c025807d139e28dc30e8a0f0aa229842b2964d004e3fca03ec0030712012c01f86c70df60e8402980a105a63edc03e88450c0a029c16e809b1e5e3ecc062856b1f6101f68b5885f271e207c4e7407580161b24b4590b70d52076c13083371aa100fe0318a0300ea285401f8a110c1e12345028ad92b8a00b442d859f04c901d60a6803e80e700e403981e11422000cb25956f0746014c45580a70aea53a2039c0390d9215242908565146e2a04899821b10ca1bd40534071981e0b7c5dc406f873a48c4003406d817233b41518cd880d713f4183400b869a002c035839507bd01ae00586ab01e1000600080d480d3000405140618002374202fc001039901660008ef280af00047c9405180020daa026c001152d012e0008382809300045b2404780022d72022c0011a09010e0008a628083000452b403f8002284a01ec001149100ee0008a388073000453f40378002150a01ac001179d00ce0008b6e806300045a1402f80023392014c001193500960008b748047000468940218002308a00cc00119e900560008d0e801b0004663400b80020e0436486ab0d6e1ad4006800307c2002c00a8019000e53fc9a8810f2eea008409e40199ea2002e0008003001a00a435586b70d6a151caec800b000e4d44010810f2d161594a05810302fa046a005c00100061aac36483e10122151c00686b7004614a4290800b090e0204023956f273a4ce400c80a11e5d008e00186ab01221adc364817f03ce1594b26971d004a069c005402188664d548b1924e801b000438086c90d56003410c80290d6e1ad401085290a4a085490b809503ce02ec9098177000e00b2010c00d043200a436486ab0d6e1ad40108023242e502410a81cb005d008e014800d00421b2435580f70d6e1ad40118531096e06ec10a40238e7614cc0118329005f55ec003802d11de3d440be81768047073c269402184321b24355852d0a5e1bdc10482150bee485c6e39362801b003400ac5650005003600a8029214614d429b9507097600340a480210046073c00380a7005a04940a840238d6e01d4bba80070279008600a83a322f1005600086b70d6a1c0401780151e4a502401093ed0206001cb2682d307461bf402485ef1d1a4c5c0188185004500560008701002a1be4b254015800200bc38082190d6e1bf42f785fd0c8e)) (q (ReplayFast.packedGroup 4 0x3d42009c015057209f41698237120202441ce9231001a0064048827d002a0b4c03789010025005600682bf002a003431b8091002e008c02a95f70b86306a011c39d1202159c229803700ee016c1334021a71e306c42f85c30e2244f435d4017812224040068017046e006605b80070c1e0d5c99b885b10a6200c89d8415145e031c4008a2c802f00dc0048fb4802b24040488013073a001c1a6890100360b2c03a40138482003401d8043008201ac01e400d8026008400a8319002a003400b8c6f0b3e2d3c2a6864115b6008c5fd8019148d008e00a806f148d008600a8cc9002e005400684e718dd0066216854d02b600b4a6540138032004c0108015148d00860068017002a01bc6538c6f0e7a2b6a00cc0170a2601b4006801500162fec041815b0cbe00b428c40138032004c00b8513041a00340548017001a139c63d4019802a332200bc019002a005a00cc0150032332400a800d0632240401040198dd2000a00ac015001a00643448023004a009c67b838d0da6214c82596e31905009e2558019004a0054006868900ca1b4c429913b081a3272012c3a300460064006928f10b21f9c0128c83004e2d8caeb859f0a92333c27e85af19e640dc15583e3023a12a426c4027804a003400c928f10a6416c011801506ae18140388b03199e) (q (ReplayFast.packedGroup 3 0xe6c007823d24f600140048dd900ad0006480801300a60004048800d0026004459d8635091a099c0378a8e802300442a4801a802300349c7885d0e1e15bc27d800d002a4e3c429913b00260e740378007123a2a2434b8b390022008200ac60f091a15346a140018026014c0198013009200c40068001131e00a40234005800a48c400986cb000e014c323813b174608ec02e4005a462240400a800d000e590404880dd00d20014030801d141e01e200ac0130c8e01bc029400f802a003c3eb8013072d003ea0286cb0d2e06ac7b6925f246203dc1d485f70bfa024c37e802b0776003c0588ec0802b414cadd801f0306) (ReplayFast.packedGroup 2 0x2800d000e0b9c34b80030d8e000416b83a3069a4e34025800b05961bdc0ca80091a66016402f825704d6257c0fc872a8017000c1d1834d00161d42006c007069a000c1d188c2801304540a080088017000c1d693348013001c9d68002800b000c00580018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35008 : (runProg 6 (evenMask 217) (s35008,get4 s35008 0) p35008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h79 h91 h96 h103 h106 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R Z7756 u30 30),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z4814 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R Z5552 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3994 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1131,(R (R Z4900 u78 78) u120 120),Z1131,Z1131⟩,⟨Z2001,(R (R Z5725 u103 103) u112 112),Z2001,Z2001⟩,⟨(R u121 Z2944 121),(R Z7077 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,(R Z4384 u106 106),Z440,Z440⟩,⟨(R Z1310 u30 30),Z5181,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2247,(R Z5845 u112 112),Z2247,Z2247⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7328 u46 46),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4624 u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5335,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R Z7522 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R Z7812 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z4843 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),Z5580,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R Z6897 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z251,(R Z4046 u78 78),Z251,Z251⟩,⟨Z1162,(R Z5081 u112 112),Z1162,Z1162⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5754 u106 106) u112 112),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z7131 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4490,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1336,Z5226,Z1336,Z1336⟩,⟨Z2322,Z6070,Z2322,Z2322⟩,⟨Z3372,(R Z7393 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z4672 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u91 Z1597 91),(R (R Z5375 u106 106) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2609,Z6642,Z2609,Z2609⟩,⟨Z3596,Z7606,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R Z5668 u106 106) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2822 53),(R Z6961 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨(R u32 Z1193 32),Z5132,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2151,(R (R Z5779 u106 106) u120 120),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7176,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4546 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5264 u103 103) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6278 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3424,(R (R Z7440 u16 16) u46 46),Z3424,Z3424⟩⟩,⟨⟨Z864,(R Z4756 u78 78),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5398 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),Z6740,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3672,Z7661,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R Z4879 u78 78) u120 120),Z1115,Z1115⟩,⟨Z1968,Z5697,Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R Z7018 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4266,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R Z5158 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z5807 u120 120),Z2217,Z2217⟩,⟨(R u128 Z3199 128),(R Z7252 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4588 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1471 u30 30),(R Z5285 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2439,Z6379,Z2439,Z2439⟩,⟨Z3493,(R (R Z7470 u16 16) u46 46),Z3493,Z3493⟩⟩,⟨⟨Z915,(R (R Z4777 u78 78) u112 112),Z915,Z915⟩,⟨(R Z1764 u106 106),Z5531,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2726 53),(R Z6796 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3713,(R Z7694 u30 30),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R (R Z7763 u30 30) u46 46),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4818 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z6859 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4012 u78 78) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5062 u103 103),Z1137,Z1137⟩,⟨Z2032,(R (R Z5732 u103 103) u112 112),Z2032,Z2032⟩,⟨(R u57 Z2952 57),Z7083,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z456,(R Z4396 u112 112),Z456,Z456⟩,⟨Z1315,(R Z5188 u120 120),Z1315,Z1315⟩,⟨(R Z2266 u60 60),(R Z5852 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3323,(R Z7349 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z738 79),(R Z4634 u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1553,(R Z5353 u106 106),Z1553,Z1553⟩,⟨Z2573,(R Z6538 u30 30),Z2573,Z2573⟩,⟨Z3566,Z7537,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7837 u46 46),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z4848 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5654 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),(R Z6907 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4126,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1172,(R Z5104 u103 103),Z1172,Z1172⟩,⟨(R u57 Z2086 57),(R Z5760 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7135 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u79 Z526 79),Z4510,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1340,Z5230,Z1340,Z1340⟩,⟨Z2328,(R Z6130 u30 30),Z2328,Z2328⟩,⟨Z3382,(R (R Z7413 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z754 79),Z4690,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5381 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2622,(R Z6659 u46 46),Z2622,Z2622⟩,⟨Z3617,Z7641,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R Z4866 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1947,(R Z5673 u112 112),Z1947,Z1947⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6982 u30 30),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R Z5140 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2161 u46 46),(R (R Z5785 u106 106) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7192 u16 16) u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4553 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5269 u106 106),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2401,(R Z6306 u16 16),Z2401,Z2401⟩,⟨Z3430,(R (R Z7445 u16 16) u30 30),Z3430,Z3430⟩⟩,⟨⟨Z887,(R Z4760 u78 78),Z887,Z887⟩,⟨Z1729,Z5407,Z1729,Z1729⟩,⟨Z2672,(R Z6754 u30 30),Z2672,Z2672⟩,⟨Z3680,(R Z7669 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R Z4884 u78 78) u112 112),Z1119,Z1119⟩,⟨Z1973,(R (R Z5708 u103 103) u106 106),Z1973,Z1973⟩,⟨(R u57 Z2926 57),(R Z7043 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5164,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z5817 u112 112),Z2224,Z2224⟩,⟨Z3211,(R Z7279 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z640 79),Z4592,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1479,(R Z5292 u112 112),Z1479,Z1479⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6434 u46 46),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3500,(R Z7477 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z941 u27 27),(R Z4782 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1789,(R Z5537 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6812,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,(R Z7728 u46 46),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7784,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z4822 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z5566 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z6874 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4024 u78 78) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5066 u112 112),Z1151,Z1151⟩,⟨Z2044,(R (R Z5739 u103 103) u120 120),Z2044,Z2044⟩,⟨(R u57 Z2956 57),(R Z7108 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,(R Z4407 u120 120),Z464,Z464⟩,⟨Z1325,Z5200,Z1325,Z1325⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5865 u120 120),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3339,(R (R Z7358 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z742 79),(R Z4650 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1568,Z5362,Z1568,Z1568⟩,⟨Z2585,Z6577,Z2585,Z2585⟩,⟨Z3581,(R Z7562 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1903 117),(R (R Z5659 u103 103) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6923,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R Z4150 u106 106),Z281,Z281⟩,⟨Z1178,(R Z5108 u112 112),Z1178,Z1178⟩,⟨(R u57 Z2102 57),(R Z5766 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3094 124),Z7146,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4520 u103 103),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1372 91),(R Z5247 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2339,(R Z6174 u16 16),Z2339,Z2339⟩,⟨Z3388,(R Z7425 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4696 u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1659,(R Z5386 u120 120),Z1659,Z1659⟩,⟨Z2639,(R Z6716 u16 16),Z2639,Z2639⟩,⟨Z3632,(R Z7646 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R Z4870 u78 78),Z1103,Z1103⟩,⟨Z1952,Z5679,Z1952,Z1952⟩,⟨Z2878,(R Z6995 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),Z4222,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R Z5147 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z5794,Z2196,Z2196⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7205 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4562 u106 106) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5275 u106 106),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2406,(R Z6326 u16 16),Z2406,Z2406⟩,⟨Z3454,(R (R (R Z7449 u16 16) u30 30) u46 46),Z3454,Z3454⟩⟩,⟨⟨Z899,(R Z4767 u78 78),Z899,Z899⟩,⟨Z1738,(R Z5414 u120 120),Z1738,Z1738⟩,⟨(R u124 Z2694 124),(R Z6781 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3689,Z7679,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3978 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R Z4889 u78 78),Z1123,Z1123⟩,⟨Z1982,(R (R Z5716 u103 103) u106 106),Z1982,Z1982⟩,⟨(R u121 Z2932 121),(R Z7064 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4294,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5168 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2236 u123 123),(R Z5822 u112 112),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3234 u64 64),(R Z7298 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4602,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1497,(R Z5297 u112 112),Z1497,Z1497⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6462,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3527,(R (R Z7484 u16 16) u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4788 u78 78) u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1813 u103 103),(R Z5542 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),Z6827,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3730,(R (R Z7737 u30 30) u46 46),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z7800,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z5571 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z6887,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,(R (R Z4034 u78 78) u120 120),Z228,Z228⟩,⟨Z1157,Z5072,Z1157,Z1157⟩,⟨Z2055,(R Z5746 u103 103),Z2055,Z2055⟩,⟨(R u121 Z2977 121),Z7115,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4474 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,Z5207,Z1330,Z1330⟩,⟨(R Z2318 u46 46),Z5998,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,(R Z7384 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R Z4665 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1593 79),(R (R Z5369 u103 103) u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2602,(R Z6614 u46 46),Z2602,Z2602⟩,⟨Z3591,Z7586,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4857 u78 78) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z5664 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z6940 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4166,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1182,Z5114,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3098 124),(R Z7163 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4528 u103 103) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5259 u103 103),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2346,(R Z6218 u46 46),Z2346,Z2346⟩,⟨Z3417,(R Z7432 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R Z4720 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5393 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6727 u46 46),Z2658,Z2658⟩,⟨Z3642,(R Z7650 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R Z4875 u78 78),Z1108,Z1108⟩,⟨Z1959,(R Z5688 u112 112),Z1959,Z1959⟩,⟨(R Z2885 u64 64),Z7003,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4238 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5152 u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2211,(R (R Z5798 u112 112) u120 120),Z2211,Z2211⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7238 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4574 u106 106) u120 120),Z606,Z606⟩,⟨Z1461,Z5280,Z1461,Z1461⟩,⟨Z2413,(R Z6342 u16 16),Z2413,Z2413⟩,⟨Z3477,(R (R Z7457 u16 16) u46 46),Z3477,Z3477⟩⟩,⟨⟨Z908,(R (R Z4773 u78 78) u103 103),Z908,Z908⟩,⟨(R Z1760 u106 106),(R Z5525 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2715 u120 120),(R (R Z6789 u16 16) u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3707,(R Z7689 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z175,(R Z3983 u78 78),Z175,Z175⟩,⟨Z1127,(R (R Z4894 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1992,(R Z5720 u103 103),Z1992,Z1992⟩,⟨(R u121 Z2940 121),(R (R Z7072 u16 16) u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R (R Z5174 u112 112) u120 120),Z1288,Z1288⟩,⟨(R Z2241 u123 123),(R (R Z5839 u112 112) u120 120),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u128 Z3246 128),(R Z7305 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4614,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1533,(R Z5329 u103 103),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3533,Z7504,Z3533,Z3533⟩⟩,⟨⟨Z970,(R (R Z4792 u78 78) u112 112),Z970,Z970⟩,⟨(R Z1817 u103 103),(R Z5546 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z6836,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R Z7748 u30 30),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7757 u30 30),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R Z4815 u78 78) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5554,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z6845 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z3996 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1132,(R Z4903 u78 78),Z1132,Z1132⟩,⟨Z2002,(R (R Z5728 u103 103) u120 120),Z2002,Z2002⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7078 u16 16) u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z446,Z4388,Z446,Z446⟩,⟨(R Z1311 u30 30),Z5182,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2249,(R Z5846 u112 112),Z2249,Z2249⟩,⟨Z3317,(R Z7333 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z735 79),Z4626,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5336 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6509,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R (R Z7527 u30 30) u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R Z7827 u46 46),(R u65 Z30 65)⟩,⟨Z1023,(R Z4844 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5582 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z6898,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z254,(R Z4047 u78 78),Z254,Z254⟩,⟨Z1163,Z5082,Z1163,Z1163⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5755 u106 106),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),(R Z7132 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4498 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1337,Z5227,Z1337,Z1337⟩,⟨Z2323,Z6077,Z2323,Z2323⟩,⟨Z3373,(R (R Z7401 u16 16) u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z751 79),Z4674,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5377 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2610,Z6646,Z2610,Z2610⟩,⟨Z3613,Z7620,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z5670 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z6965,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4186,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1196 32),Z5137,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2157 u46 46),(R Z5781 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7178 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4550 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z5266 u103 103),Z1394,Z1394⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6294 u16 16),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3425,(R Z7441 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z879,(R (R Z4757 u78 78) u103 103),Z879,Z879⟩,⟨Z1706,(R (R Z5399 u112 112) u120 120),Z1706,Z1706⟩,⟨Z2666,Z6742,Z2666,Z2666⟩,⟨Z3674,Z7662,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R Z4881 u78 78),Z1116,Z1116⟩,⟨Z1970,Z5701,Z1970,Z1970⟩,⟨(R u57 Z2920 57),(R Z7023 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z384,(R Z4270 u103 103),Z384,Z384⟩,⟨(R u57 Z1253 57),Z5159,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨(R u128 Z3200 128),(R (R Z7253 u30 30) u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u79 Z637 79),Z4589,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1472 u30 30),(R Z5288 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u79 Z2440 79),(R Z6386 u46 46),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3495,(R Z7474 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z916,(R Z4778 u78 78),Z916,Z916⟩,⟨Z1765,(R (R Z5532 u103 103) u106 106),Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z6800,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3715,Z7703,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R (R Z7764 u30 30) u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z4819 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5559 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z6865 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z208 65),(R Z4016 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1141,(R Z5063 u106 106),Z1141,Z1141⟩,⟨Z2033,(R (R (R Z5734 u103 103) u112 112) u120 120),Z2033,Z2033⟩,⟨(R u57 Z2953 57),(R Z7085 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨Z1316,(R Z5189 u120 120),Z1316,Z1316⟩,⟨(R Z2267 u60 60),Z5856,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3331,(R Z7353 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z739 79),(R Z4635 u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1555 32),Z5354,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,(R Z6546 u30 30),Z2576,Z2576⟩,⟨Z3568,Z7540,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R Z7838 u46 46),(R u65 Z34 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),(R Z5655 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z6910,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4134,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1174,(R Z5105 u106 106),Z1174,Z1174⟩,⟨(R u57 Z2089 57),(R (R Z5761 u106 106) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7139,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4511,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1368 91),(R Z5231 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2330,Z6138,Z2330,Z2330⟩,⟨Z3384,(R (R Z7419 u16 16) u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z755 79),(R Z4693 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5382,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2623,Z6666,Z2623,Z2623⟩,⟨Z3619,(R Z7643 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3856,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z4867 u78 78) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),Z5674,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2865,Z6986,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z347 4),(R Z4210 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1205,(R (R Z5141 u103 103) u112 112),Z1205,Z1205⟩,⟨Z2189,(R Z5789 u112 112),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7197 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4554 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1422 91),(R (R Z5270 u106 106) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2402,(R (R Z6310 u16 16) u30 30),Z2402,Z2402⟩,⟨Z3446,(R (R Z7446 u16 16) u30 30),Z3446,Z3446⟩⟩,⟨⟨Z891,(R (R Z4761 u78 78) u112 112),Z891,Z891⟩,⟨Z1734,(R Z5408 u120 120),Z1734,Z1734⟩,⟨Z2673,(R Z6760 u46 46),Z2673,Z2673⟩,⟨Z3683,(R Z7674 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1120,Z1120⟩,⟨Z1974,(R (R Z5709 u103 103) u106 106),Z1974,Z1974⟩,⟨(R u57 Z2927 57),(R Z7049 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4282,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5165 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,(R Z5818 u112 112),Z2226,Z2226⟩,⟨Z3230,(R Z7293 u16 16),Z3230,Z3230⟩⟩,⟨⟨(R u79 Z641 79),(R Z4594 u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1481,(R Z5293 u112 112),Z1481,Z1481⟩,⟨Z2459,(R Z6453 u30 30),Z2459,Z2459⟩,⟨Z3501,(R (R Z7479 u16 16) u46 46),Z3501,Z3501⟩⟩,⟨⟨(R Z942 u27 27),(R Z4783 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1790,(R (R Z5538 u103 103) u120 120),Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z6819 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,(R Z7733 u30 30),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z7788,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4824 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R Z5567 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R Z6878 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4026 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5067,Z1153,Z1153⟩,⟨Z2050,(R Z5742 u103 103),Z2050,Z2050⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7109,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4414,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,(R Z5201 u112 112),Z1326,Z1326⟩,⟨Z2295,(R Z5871 u120 120),Z2295,Z2295⟩,⟨Z3341,(R Z7359 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u91 Z1590 91),(R Z5364 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2599,Z6602,Z2599,Z2599⟩,⟨Z3585,Z7567,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4853 u78 78) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R Z5661 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z6928 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4151 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1179,Z5109,Z1179,Z1179⟩,⟨(R u121 Z2121 121),(R Z5767 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7148 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z546,(R Z4522 u103 103),Z546,Z546⟩,⟨(R u91 Z1373 91),(R Z5248 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨Z3390,(R Z7428 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6718,Z2645,Z2645⟩,⟨Z3633,(R Z7647 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,(R Z4871 u78 78),Z1104,Z1104⟩,⟨Z1954,(R Z5680 u112 112),Z1954,Z1954⟩,⟨(R Z2880 u64 64),(R Z6996 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4226 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5149 u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2198,Z5795,Z2198,Z2198⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7215,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z595,(R Z4566 u106 106),Z595,Z595⟩,⟨(R u124 Z1435 124),(R Z5276 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2407,(R Z6330 u16 16),Z2407,Z2407⟩,⟨Z3455,(R (R Z7450 u16 16) u30 30),Z3455,Z3455⟩⟩,⟨⟨Z901,(R Z4768 u78 78),Z901,Z901⟩,⟨Z1739,(R Z5521 u103 103),Z1739,Z1739⟩,⟨(R u124 Z2700 124),(R (R Z6783 u16 16) u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3691,(R Z7682 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3980 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z4890 u78 78) u120 120),Z1124,Z1124⟩,⟨Z1984,(R Z5717 u103 103),Z1984,Z1984⟩,⟨(R u121 Z2933 121),(R Z7068 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4298 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5171,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2238 u123 123),(R Z5828 u120 120),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3235 u64 64),(R Z7301 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z657,Z4604,Z657,Z657⟩,⟨Z1498,(R Z5303 u120 120),Z1498,Z1498⟩,⟨(R (R Z2479 u16 16) u64 64),Z6469,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3528,(R Z7486 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4789 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1814 u103 103),(R Z5543 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6829 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,(R Z7738 u30 30),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7804 u46 46),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4840 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),Z5572,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z6888,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z248,(R (R Z4036 u78 78) u120 120),Z248,Z248⟩,⟨Z1158,Z5076,Z1158,Z1158⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5748 u103 103) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2979 121),(R Z7118 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4478,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,Z5223,Z1331,Z1331⟩,⟨(R Z2319 u46 46),Z6010,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,Z7385,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),(R Z4666 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1594,(R Z5371 u103 103),Z1594,Z1594⟩,⟨Z2605,Z6618,Z2605,Z2605⟩,⟨Z3593,(R Z7588 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4858 u78 78) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u103 103),(R (R Z5665 u106 106) u112 112),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),(R (R Z6942 u16 16) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4170,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1184 32),(R Z5128 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2128 121),(R (R Z5772 u106 106) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7167 u46 46),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4530 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5260 u103 103),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2347,Z6222,Z2347,Z2347⟩,⟨Z3418,(R (R Z7434 u16 16) u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),(R Z4751 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5395,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u123 123),(R Z6733 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3647,Z7655,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z4876 u78 78) u112 112),Z1110,Z1110⟩,⟨Z1961,(R (R Z5689 u112 112) u120 120),Z1961,Z1961⟩,⟨(R u57 Z2914 57),Z7009,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4246,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5153 u106 106) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2212,(R Z5800 u112 112),Z2212,Z2212⟩,⟨(R u128 Z3196 128),(R Z7248 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z609,(R (R Z4575 u106 106) u120 120),Z609,Z609⟩,⟨Z1464,(R Z5281 u120 120),Z1464,Z1464⟩,⟨Z2415,(R Z6362 u30 30),Z2415,Z2415⟩,⟨Z3481,(R Z7458 u16 16),Z3481,Z3481⟩⟩,⟨⟨Z911,(R (R Z4774 u78 78) u106 106),Z911,Z911⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6790 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3708,(R Z7691 u30 30),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3984 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R Z4896 u78 78),Z1128,Z1128⟩,⟨Z1995,(R (R Z5721 u103 103) u120 120),Z1995,Z1995⟩,⟨(R u121 Z2941 121),(R Z7073 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4378 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,(R Z5176 u112 112),Z1302,Z1302⟩,⟨Z2242,(R Z5841 u112 112),Z2242,Z2242⟩,⟨(R u128 Z3247 128),(R Z7310 u30 30),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4618,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1535,(R Z5330 u106 106),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6481,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7506,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4795 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R (R Z5547 u106 106) u120 120),Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z6839 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R Z7749 u30 30),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R (R Z7759 u30 30) u46 46),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R (R Z4816 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5555 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6850,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4008 u78 78) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,Z5057,Z1134,Z1134⟩,⟨Z2003,(R Z5730 u103 103),Z2003,Z2003⟩,⟨Z2946,(R Z7079 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z450,Z4390,Z450,Z450⟩,⟨(R Z1313 u30 30),(R Z5183 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2253,(R (R Z5848 u112 112) u120 120),Z2253,Z2253⟩,⟨Z3321,(R Z7339 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z736 79),Z4628,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1551 u78 78),Z5339,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,(R Z7528 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7833 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z4845 u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,(R Z5583 u120 120),Z1865,Z1865⟩,⟨(R u117 Z2786 117),(R Z6902 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z264,(R Z4048 u78 78),Z264,Z264⟩,⟨Z1164,(R Z5084 u120 120),Z1164,Z1164⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5756 u106 106),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3024 u27 27) u60 60),(R (R Z7133 u30 30) u46 46),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z523,Z4506,Z523,Z523⟩,⟨Z1338,(R Z5228 u112 112),Z1338,Z1338⟩,⟨Z2325,(R Z6086 u46 46),Z2325,Z2325⟩,⟨Z3375,(R Z7402 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R Z4678 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1599 79),(R (R Z5378 u106 106) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2611,(R Z6657 u46 46),Z2611,Z2611⟩,⟨Z3614,(R Z7633 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z4863 u78 78) u106 106),Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R Z5671 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6972 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4190,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),(R (R Z5138 u103 103) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2159 u46 46),(R Z5782 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7184 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4551 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R Z5267 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6298 u16 16),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3427,(R Z7442 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z882,(R (R Z4758 u78 78) u106 106),Z882,Z882⟩,⟨Z1712,(R Z5401 u112 112),Z1712,Z1712⟩,⟨Z2667,(R Z6744 u46 46),Z2667,Z2667⟩,⟨Z3675,(R Z7663 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z4882 u78 78),Z1117,Z1117⟩,⟨Z1971,(R Z5703 u120 120),Z1971,Z1971⟩,⟨(R u57 Z2921 57),(R Z7038 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,(R Z4274 u106 106),Z387,Z387⟩,⟨(R u57 Z1254 57),Z5160,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,(R Z5812 u120 120),Z2220,Z2220⟩,⟨Z3203,(R Z7254 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z638 79),Z4590,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1474,Z5290,Z1474,Z1474⟩,⟨(R u79 Z2443 79),Z6418,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3496,(R (R Z7475 u16 16) u46 46),Z3496,Z3496⟩⟩,⟨⟨Z917,(R Z4779 u78 78),Z917,Z917⟩,⟨Z1782,(R Z5533 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6803,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3718,Z7706,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7766 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4820 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5561,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R Z6870 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4018 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,Z5064,Z1143,Z1143⟩,⟨Z2038,(R (R Z5736 u103 103) u112 112),Z2038,Z2038⟩,⟨(R u57 Z2954 57),(R Z7091 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z461,(R Z4405 u120 120),Z461,Z461⟩,⟨Z1319,Z5194,Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R Z5859 u120 120),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3333,(R Z7356 u30 30),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z740 79),Z4642,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 Z1557 32),(R Z5356 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,(R Z6562 u30 30),Z2581,Z2581⟩,⟨Z3569,Z7546,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7843 u46 46),Z35⟩,⟨(R u53 Z1036 53),(R (R Z4850 u78 78) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1885 53),(R (R Z5656 u103 103) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2805 u120 120),Z6919,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4146 u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,Z5106,Z1176,Z1176⟩,⟨(R u57 Z2095 57),(R Z5763 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3092 124),(R Z7141 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4514 u103 103) u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1369 91),Z5233,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2334,Z6145,Z2334,Z2334⟩,⟨Z3385,(R Z7423 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z756 79),(R Z4694 u120 120),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5383 u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2634,Z6678,Z2634,Z2634⟩,⟨Z3620,(R Z7644 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4868 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1949 u46 46),(R Z5676 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2869,Z6989,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z353 4),(R Z4214 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1209,(R Z5142 u103 103),Z1209,Z1209⟩,⟨Z2194,Z5791,Z2194,Z2194⟩,⟨Z3158,(R (R Z7198 u16 16) u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),(R Z4555 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5272 u106 106),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2403,(R Z6318 u16 16),Z2403,Z2403⟩,⟨Z3451,(R (R Z7447 u16 16) u30 30),Z3451,Z3451⟩⟩,⟨⟨Z895,(R Z4762 u78 78),Z895,Z895⟩,⟨Z1735,Z5411,Z1735,Z1735⟩,⟨Z2678,(R Z6764 u16 16),Z2678,Z2678⟩,⟨Z3684,Z7676,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R (R Z4887 u78 78) u112 112),Z1121,Z1121⟩,⟨Z1975,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1975,Z1975⟩,⟨(R u57 Z2928 57),(R Z7053 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5166,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R (R Z5819 u112 112) u120 120),Z2230,Z2230⟩,⟨(R Z3232 u64 64),(R Z7295 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,(R Z4596 u112 112),Z644,Z644⟩,⟨Z1495,(R (R Z5294 u112 112) u120 120),Z1495,Z1495⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6454 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3503,(R Z7481 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u91 Z948 91),(R Z4785 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1793,(R Z5540 u103 103),Z1793,Z1793⟩,⟨(R u53 Z2736 53),Z6823,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,(R Z7735 u30 30),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7791 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z6879 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4030 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,(R Z5069 u120 120),Z1155,Z1155⟩,⟨Z2052,(R (R Z5743 u103 103) u120 120),Z2052,Z2052⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7112,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4418,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,Z5203,Z1328,Z1328⟩,⟨Z2310,(R Z5970 u16 16),Z2310,Z2310⟩,⟨Z3351,(R Z7366 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4658 u112 112) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5365 u103 103),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2600,Z6606,Z2600,Z2600⟩,⟨Z3586,(R Z7568 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4854 u78 78) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5662 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z6934 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4154,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R (R Z5768 u106 106) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7159 u46 46),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4524 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),Z5249,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨Z3412,(R (R Z7430 u16 16) u46 46),Z3412,Z3412⟩⟩,⟨⟨Z833,(R Z4714 u120 120),Z833,Z833⟩,⟨Z1680,Z5389,Z1680,Z1680⟩,⟨Z2646,Z6722,Z2646,Z2646⟩,⟨Z3637,(R (R Z7648 u30 30) u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,(R (R Z4872 u78 78) u120 120),Z1105,Z1105⟩,⟨Z1955,(R Z5683 u120 120),Z1955,Z1955⟩,⟨(R Z2881 u64 64),(R (R Z6997 u30 30) u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4230,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1231 u120 120),(R (R Z5150 u106 106) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2207,(R Z5796 u112 112),Z2207,Z2207⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7227,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4570 u106 106),Z599,Z599⟩,⟨(R u124 Z1436 124),Z5277,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2409,(R (R Z6334 u16 16) u46 46),Z2409,Z2409⟩,⟨Z3456,(R (R Z7451 u16 16) u30 30),Z3456,Z3456⟩⟩,⟨⟨Z903,(R Z4770 u78 78),Z903,Z903⟩,⟨Z1744,(R Z5522 u106 106),Z1744,Z1744⟩,⟨(R u124 Z2706 124),(R Z6784 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3692,(R Z7683 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3981 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R Z4892 u78 78),Z1125,Z1125⟩,⟨Z1985,(R (R Z5718 u103 103) u112 112),Z1985,Z1985⟩,⟨(R u121 Z2934 121),(R Z7070 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5172 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u123 123),(R Z5833 u120 120),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3237,(R (R Z7303 u16 16) u46 46),Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4606 u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1499,(R Z5308 u120 120),Z1499,Z1499⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6470,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3530,Z7495,Z3530,Z3530⟩⟩,⟨⟨(R u91 Z961 91),(R Z4790 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R (R Z5544 u106 106) u112 112),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6833,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7739 u30 30),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,Z7805,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4841 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R Z5577 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z6892,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z249,(R Z4044 u78 78),Z249,Z249⟩,⟨Z1160,(R Z5077 u103 103),Z1160,Z1160⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5749 u103 103) u120 120),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2981 121),(R Z7124 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,Z4482,Z493,Z493⟩,⟨Z1334,(R Z5224 u103 103),Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R Z6014 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,(R Z7388 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4670 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1595 79),(R Z5372 u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2607,Z6622,Z2607,Z2607⟩,⟨Z3594,(R Z7592 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R Z5666 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6953,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4174 u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1186,Z5129,Z1186,Z1186⟩,⟨(R Z2131 u106 106),(R (R Z5773 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4536 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5261 u103 103) u112 112),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2382,(R Z6234 u16 16),Z2382,Z2382⟩,⟨Z3420,(R Z7438 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R Z4752 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5396,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u123 123),Z6734,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3651,(R Z7656 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z4877 u78 78),Z1113,Z1113⟩,⟨Z1965,(R Z5691 u112 112),Z1965,Z1965⟩,⟨(R u57 Z2916 57),Z7010,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4250,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R Z5156 u106 106),Z1235,Z1235⟩,⟨Z2215,(R Z5801 u112 112),Z2215,Z2215⟩,⟨(R u128 Z3197 128),(R Z7250 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z618,(R Z4582 u106 106),Z618,Z618⟩,⟨(R Z1469 u30 30),Z5283,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z6370,Z2418,Z2418⟩,⟨Z3489,(R Z7462 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z913,(R Z4775 u78 78),Z913,Z913⟩,⟨(R Z1762 u106 106),(R Z5528 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2724 53),(R Z6791 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,(R Z7692 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3986 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z4897 u78 78),Z1129,Z1129⟩,⟨Z1998,(R Z5723 u103 103),Z1998,Z1998⟩,⟨(R u121 Z2942 121),(R Z7075 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4380 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1304,(R Z5177 u112 112),Z1304,Z1304⟩,⟨Z2243,(R Z5842 u112 112),Z2243,Z2243⟩,⟨(R Z3263 u123 123),(R Z7316 u46 46),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u79 Z732 79),Z4620,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1544,Z5331,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6486,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3536,(R Z7508 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z976 4),(R Z4797 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z5550 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z6842 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,(R Z7751 u30 30),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7760 u30 30),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4817 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z6852 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4010 u78 78) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,Z5059,Z1135,Z1135⟩,⟨Z2030,(R Z5731 u103 103),Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z7080 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z452,Z4392,Z452,Z452⟩,⟨(R Z1314 u30 30),Z5186,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2264,(R (R Z5849 u112 112) u120 120),Z2264,Z2264⟩,⟨Z3322,(R Z7343 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z737 79),(R Z4633 u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5352 u103 103),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2560,(R Z6534 u30 30),Z2560,Z2560⟩,⟨Z3563,Z7533,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7834,(R u65 Z32 65)⟩,⟨(R u53 Z1030 53),(R Z4847 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R (R Z5653 u103 103) u106 106),Z1871,Z1871⟩,⟨(R u117 Z2787 117),Z6904,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z270,Z4122,Z270,Z270⟩,⟨Z1165,Z5087,Z1165,Z1165⟩,⟨Z2083,(R (R Z5757 u106 106) u120 120),Z2083,Z2083⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7134 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4509,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1339,Z5229,Z1339,Z1339⟩,⟨Z2326,(R Z6110 u16 16),Z2326,Z2326⟩,⟨Z3376,(R (R Z7407 u16 16) u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),Z4686,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1611 32),(R Z5380 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2613,(R Z6658 u46 46),Z2613,Z2613⟩,⟨Z3615,Z7637,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1079,Z1079⟩,⟨(R Z1946 u46 46),Z5672,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2847 117),Z6976,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4198,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),(R Z5139 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2160,(R (R Z5784 u106 106) u120 120),Z2160,Z2160⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7191 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),(R Z5268 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6302 u16 16),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3428,(R (R Z7444 u16 16) u30 30),Z3428,Z3428⟩⟩,⟨⟨Z885,(R Z4759 u78 78),Z885,Z885⟩,⟨Z1720,(R Z5402 u112 112),Z1720,Z1720⟩,⟨Z2670,Z6745,Z2670,Z2670⟩,⟨Z3677,Z7667,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z4883 u78 78) u112 112),Z1118,Z1118⟩,⟨Z1972,(R Z5704 u120 120),Z1972,Z1972⟩,⟨(R u57 Z2922 57),Z7041,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5161 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2222,(R Z5813 u120 120),Z2222,Z2222⟩,⟨Z3209,Z7259,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z639 79),Z4591,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1476,Z5291,Z1476,Z1476⟩,⟨(R u79 Z2446 79),Z6425,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3498,(R Z7476 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4780 u78 78) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1787,(R (R Z5535 u103 103) u112 112),Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z6809,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3719,(R Z7719 u46 46),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7783 u46 46),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z4821 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z5562 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z6871,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4020 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z5065,Z1146,Z1146⟩,⟨Z2040,(R (R Z5737 u103 103) u112 112),Z2040,Z2040⟩,⟨(R u57 Z2955 57),Z7098,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z462,(R Z4406 u120 120),Z462,Z462⟩,⟨Z1320,(R Z5198 u106 106),Z1320,Z1320⟩,⟨(R u124 Z2278 124),(R Z5864 u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,(R Z7357 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z741 79),Z4646,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 Z1562 32),(R Z5359 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,Z6570,Z2582,Z2582⟩,⟨Z3570,(R Z7553 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R Z7849 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4851 u78 78) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),(R Z5657 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,Z6920,Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),(R Z4149 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,Z5107,Z1177,Z1177⟩,⟨(R u57 Z2100 57),(R (R Z5764 u106 106) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3093 124),Z7143,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4518 u103 103),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1370 91),Z5234,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2336,(R Z6154 u46 46),Z2336,Z2336⟩,⟨Z3386,(R (R Z7424 u16 16) u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z757 79),(R Z4695 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5385,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2635,(R Z6694 u46 46),Z2635,Z2635⟩,⟨Z3629,(R Z7645 u30 30),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1101 u30 30),(R (R Z4869 u78 78) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1950 u46 46),Z5678,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2871,(R Z6992 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z361 68),Z4218,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1211,(R (R Z5144 u103 103) u120 120),Z1211,Z1211⟩,⟨Z2195,(R Z5792 u120 120),Z2195,Z2195⟩,⟨(R (R Z3179 u46 46) u64 64),Z7203,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4558 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R (R Z5273 u106 106) u120 120),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2404,(R Z6322 u16 16),Z2404,Z2404⟩,⟨Z3452,(R (R Z7448 u16 16) u30 30),Z3452,Z3452⟩⟩,⟨⟨Z897,(R (R Z4764 u78 78) u120 120),Z897,Z897⟩,⟨Z1736,(R Z5413 u120 120),Z1736,Z1736⟩,⟨(R Z2690 u60 60),(R Z6775 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3686,(R Z7678 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3907,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R (R Z4888 u78 78) u112 112),Z1122,Z1122⟩,⟨Z1976,(R (R (R Z5713 u103 103) u106 106) u120 120),Z1976,Z1976⟩,⟨(R u57 Z2929 57),(R Z7058 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5167,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2233,(R Z5821 u112 112),Z2233,Z2233⟩,⟨(R Z3233 u64 64),(R (R Z7297 u16 16) u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z645,Z4598,Z645,Z645⟩,⟨Z1496,(R Z5296 u112 112),Z1496,Z1496⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6456 u30 30),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3505,(R (R Z7483 u16 16) u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z952 91),(R Z4787 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,(R Z5541 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z6825 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R Z7736 u30 30),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7797,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z4838 u78 78) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z5570 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),(R Z6886 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,(R Z4032 u78 78),Z225,Z225⟩,⟨Z1156,Z5071,Z1156,Z1156⟩,⟨Z2053,(R Z5745 u103 103),Z2053,Z2053⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7114 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4470 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,(R Z5204 u120 120),Z1329,Z1329⟩,⟨(R Z2316 u46 46),(R Z5990 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,(R Z7373 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4660 u112 112) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u91 Z1592 91),(R (R Z5366 u103 103) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2601,Z6610,Z2601,Z2601⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R Z5663 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R (R Z6936 u16 16) u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z304,(R Z4162 u112 112),Z304,Z304⟩,⟨Z1181,(R Z5111 u120 120),Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R (R Z5769 u106 106) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7160,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4526 u103 103) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1378 91),(R Z5251 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,Z6214,Z2345,Z2345⟩,⟨Z3413,(R Z7431 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4718 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5390 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6725,Z2649,Z2649⟩,⟨Z3641,(R Z7649 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R Z4874 u78 78),Z1107,Z1107⟩,⟨Z1957,(R Z5687 u112 112),Z1957,Z1957⟩,⟨(R Z2883 u64 64),(R Z6998 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4234,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5151 u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2210,(R Z5797 u112 112),Z2210,Z2210⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7228 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z605,(R (R Z4573 u106 106) u120 120),Z605,Z605⟩,⟨Z1447,(R Z5278 u112 112),Z1447,Z1447⟩,⟨Z2412,(R Z6338 u16 16),Z2412,Z2412⟩,⟨Z3458,(R Z7455 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z905,(R Z4772 u78 78),Z905,Z905⟩,⟨Z1750,Z5523,Z1750,Z1750⟩,⟨(R u124 Z2707 124),(R Z6787 u16 16),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3696,(R Z7688 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3982 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R Z4893 u78 78),Z1126,Z1126⟩,⟨Z1986,(R Z5719 u103 103),Z1986,Z1986⟩,⟨(R u121 Z2939 121),(R Z7071 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4310,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5173 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u123 123),(R Z5834 u120 120),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u128 Z3245 128),(R Z7304 u16 16),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4608 u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1531,(R Z5309 u120 120),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6471,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R Z7502 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z966,(R Z4791 u78 78),Z966,Z966⟩,⟨(R Z1816 u103 103),(R Z5545 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6835 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R (R Z7744 u30 30) u46 46),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,Z7806,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z4842 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z5579,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),Z6893,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z250,(R Z4045 u78 78),Z250,Z250⟩,⟨Z1161,Z5080,Z1161,Z1161⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5753 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7128 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4486 u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1335,(R Z5225 u106 106),Z1335,Z1335⟩,⟨Z2321,(R Z6042 u16 16),Z2321,Z2321⟩,⟨Z3359,(R Z7392 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R Z4671 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5374 u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2608,Z6634,Z2608,Z2608⟩,⟨Z3595,(R Z7594 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,(R Z5667 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2821 53),Z6956,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4175 u120 120),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u32 Z1191 32),(R Z5131 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2145,(R Z5778 u106 106),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7170,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4538 u103 103) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5263 u103 103),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6262,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3422,(R Z7439 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z859,(R Z4754 u78 78),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5397 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),(R Z6738 u30 30),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3671,Z7657,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z4878 u78 78),Z1114,Z1114⟩,⟨Z1966,(R Z5692 u112 112),Z1966,Z1966⟩,⟨(R u57 Z2917 57),Z7013,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4258,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5157,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z5806,Z2216,Z2216⟩,⟨(R u128 Z3198 128),(R Z7251 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z619,(R Z4586 u106 106),Z619,Z619⟩,⟨(R Z1470 u30 30),Z5284,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u15 15),Z6377,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3491,(R (R Z7464 u16 16) u46 46),Z3491,Z3491⟩⟩,⟨⟨Z914,(R Z4776 u78 78),Z914,Z914⟩,⟨(R Z1763 u106 106),Z5530,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2725 53),Z6794,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3712,(R (R Z7693 u30 30) u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z3988 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1130,(R (R Z4899 u78 78) u120 120),Z1130,Z1130⟩,⟨Z2000,(R Z5724 u103 103),Z2000,Z2000⟩,⟨(R u121 Z2943 121),(R Z7076 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z436,(R Z4382 u106 106),Z436,Z436⟩,⟨Z1308,(R Z5179 u120 120),Z1308,Z1308⟩,⟨Z2244,(R (R Z5843 u112 112) u120 120),Z2244,Z2244⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7323,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4622 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5333 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3538,(R Z7518 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z978 4),(R Z4798 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5551,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z6843 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R (R Z7755 u30 30) u46 46),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35008 ok35008)
