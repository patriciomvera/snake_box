import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s41023 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 1153024868632461332) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1035914782559158300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 810743596881182766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 1022395190134030348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 3539315) (lf 1044931881311469616) (lf 1812045835)) (node (lf 59926403915789) (lf 113257751363612) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 963869282746941492) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 12349341819) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 963864884028997639) (lf 990910676418101286) (lf 14027202705)) (node (lf 11879686289) (lf 810734800788160542) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623764) (lf 954875277631717452) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 1022424880303865918) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 116557293027412) (lf 1153040265016705092) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 139103053717709) (lf 1144030862041104468) (lf 139103053717709) (lf 139103053717709)) (node (lf 3293449) (lf 990910674673270796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3293511) (lf 140748227002390) (lf 1597579)) (node (lf 56628540203047) (lf 1144008871808172060) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 9371873826633658515502) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 124809334849548) (lf 909421) (lf 909421))) (node (node (lf 42333143932939) (lf 3506557) (lf 120958896832572) (lf 42333143932939)) (node (lf 130303739076749) (lf 6443188252) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9372080995515052818484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886961) (lf 1022424878559035428) (lf 17248886961) (lf 17248886961))) (node (node (lf 14161207443) (lf 95666437881902) (lf 1153029268558086192) (lf 14161207443)) (node (lf 101716973740197) (lf 918821191442595870) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1144026463994593356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693419988264583256) (lf 124809335472216) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 1144031962157006934) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 963864884029079596) (lf 4228309039) (lf 4228309039)) (node (lf 8523620383) (lf 117655797973078) (lf 8523620383) (lf 8523620383)) (node (lf 3326229) (lf 846764700405825550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3227993) (lf 101165808435226) (lf 581639)) (node (lf 3288670245) (lf 98962086723612) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 95665565417518) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 124806918995988) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 8926216220) (lf 140751985180760) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 138546787581980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 1144030862041055286) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111830139851395718072385586) (lf 1022421580829409328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954846693886673028) (lf 1035926879268028468) (lf 972885284000301124) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 7896161313535881281566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 963883575995449422) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204256956) (lf 720658413146783756) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 105014166282383) (lf 139646903238752) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926021685296) (lf 8486430109994477797420) (lf 175926021685296) (lf 175926021685296)) (node (lf 811043) (lf 125351037239386) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 120958628249614) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3539301) (lf 792723705108496420) (lf 1253511)) (node (lf 10994466657705893576714) (lf 138546787041308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 98962489393204) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 1022431474689376278) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1026907585385365534) (lf 6936768496512700645414) (lf 1187857)) (node (lf 8781505959783715651750) (lf 6641611579735509680158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 138546787385398) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 15235514552) (lf 8121131061) (lf 8121131061))) (node (node (lf 963857191877664902) (lf 138547525812278) (lf 1153025970828460092) (lf 963857191877664902)) (node (lf 12819341491) (lf 86869472395294) (lf 12819341491) (lf 12819341491)) (node (lf 66526426865737) (lf 1144027563506270286) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249059068) (lf 1153011673955860492) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805772432) (lf 138547391594616) (lf 10805772432) (lf 10805772432)) (node (lf 1613893) (lf 1026915279752085548) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 125352379449440) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 855771900063236116) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 140752253517844) (lf 286739)) (node (lf 125906229436579) (lf 783720896249823260) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834058006599) (lf 95663954509870) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498665) (lf 124805308317708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9597722763) (lf 3424633) (lf 107764488863812) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 116554273030172) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 98962489688116) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 124807724400708) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 855785096081817648) (lf 1812111379)) (node (lf 3691405347) (lf 918821190502891550) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785989) (lf 9298113888429124780108) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800631) (lf 1022435875822960708) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 1135023663256404052) (lf 140752254009424) (lf 85232590831888008332066826)) (node (lf 8389107757) (lf 783720901215895596) (lf 8389107757) (lf 8389107757)) (node (lf 16913244364) (lf 1135023662652194900) (lf 16913244364) (lf 16913244364)) (node (lf 3244301) (lf 990873291411587086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 855785094336987158) (lf 7158066364012550996100)) (node (lf 96218610196643) (lf 954858784151683100) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489772093574) (lf 8412670156396781273134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 124805308334094) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 972881983854805054) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 138546787336220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 112156629106742) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144944) (lf 140752723410980) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 1153040263674527792) (lf 1220629)) (node (lf 103916265447589) (lf 918821193455861790) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1135019264605683788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040507) (lf 17181671523) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870927) (lf 138547391594586) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 1135001672419295276) (lf 8523341871) (lf 8523341871)) (node (lf 8523571279) (lf 1035945568885276758) (lf 8523571279) (lf 8523571279)) (node (lf 3277079) (lf 120957017636878) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3391835) (lf 972865490777735194) (lf 1630343)) (node (lf 11879653543) (lf 98964099989532) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1035923578652721198) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 124809334915092) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 125353251864604) (lf 828753601907441700) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 774706000950558750) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 117655797940278) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 1022435874480783408) (lf 2007219) (lf 2007219))) (node (node (lf 47832447049751) (lf 1144013270325116980) (lf 120959568117830) (lf 47832447049751)) (node (lf 34638307680279) (lf 954849990474891294) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108004270019068054) (lf 963883578008715342) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 747685508469276684) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 1135032459349426276) (lf 105014031999119) (lf 105014031999119)) (node (lf 21475328048) (lf 954857685445673004) (lf 21475328048) (lf 21475328048)) (node (lf 1859747) (lf 139646433230938) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 1153025967741452302) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3539303) (lf 101166211137574) (lf 1253509)) (node (lf 11611234443) (lf 112156629106716) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 918833286473154612) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 124805308432410) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 86870479274014) (lf 855785095410728998) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 7822203200455068467230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1135032458745249846) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 17181728952) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 112159112298572) (lf 1153030368875036732) (lf 5972893719)) (node (lf 12685041819) (lf 1035914782559698974) (lf 12685041819) (lf 12685041819)) (node (lf 103971162662587912732344344) (lf 9372081009808703979598) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 990888684440387596) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 1144052852877934716) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1144008871808548908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1135033558256894048) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 120957017686036) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 101165808402454) (lf 1204357)) (node (lf 125906229502117) (lf 954857684640038940) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 7822338317239982850094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 124806918930444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403045515) (lf 3539321) (lf 14765457568) (lf 10403045515)) (node (lf 95119232770189) (lf 1144030862041055260) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 1026919677798645812) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936113) (lf 15235514528) (lf 17248936113) (lf 17248936113))) (node (node (lf 5570224147) (lf 1144008872412823596) (lf 140749837828144) (lf 5570224147)) (node (lf 1466531) (lf 86867861487646) (lf 1466531) (lf 1466531)) (node (lf 134705007239381) (lf 8486466156383682871372) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114783975) (lf 1022431477910601798) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944730714125) (lf 117656804606038) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 7896017206044386557996) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510305359) (lf 9371972926716181774420) (lf 6510305359) (lf 6510305359)) (node (lf 3244303) (lf 828744804337893390) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3342673) (lf 1153024868766679062) (lf 565253)) (node (lf 8486285992611741450374) (lf 1026916379263352860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 963865984212058158) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1022421578547707918) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 3539327) (lf 936856485370658884) (lf 112711552868493)) (node (lf 26941189349415) (lf 8053850140) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 113255738097718) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153051262549885104) (lf 1022424878693253158) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 83417800140907063963435012) (lf 98964972421172) (lf 882808893406216252) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 7896134291938117009438) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1144026463994839116) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 828740406157099020) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2080563215) (lf 125353251864672) (lf 2080563215) (lf 2080563215)) (node (lf 11732696719070564040734) (lf 918828888023990316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 5839118367) (lf 8486529212276024311894) (lf 5839118367) (lf 5839118367)) (node (lf 3277083) (lf 990883187016384526) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204817) (lf 3539291) (lf 1153018271965249562) (lf 204817)) (node (lf 12416524453) (lf 113254932594716) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 8486529190285791756334) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 124805308399638) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938911371) (lf 810734803405406238) (lf 1153018272636338212) (lf 96217938911371)) (node (lf 131404458762415) (lf 7895981169550786134046) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396644407632368042000) (lf 125351037190198) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859795) (lf 124807187726396) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279848181766) (lf 113258623778870) (lf 1044953873154637912) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 963857188119035934) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 1035941170838716494) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 855771899526365196) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 855771900802187406) (lf 1144039658738401380) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97322144410151951708749891) (lf 963864884297777196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 1144039658134208602) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244331) (lf 1044956069359321102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1384593) (lf 3391851) (lf 1044926383753330726) (lf 1384593)) (node (lf 1400995) (lf 1135019264605519900) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 9371873829932193398836) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 1022424877887946778) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 1144001175831429150) (lf 120958628446246) (lf 10805715087)) (node (lf 3288719401) (lf 8412499010814847860766) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 1144052852273938486) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 1022424880169648188) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393367) (lf 113258623877198) (lf 140752253845564) (lf 12416393367)) (node (lf 12819194011) (lf 8486529181489698734110) (lf 12819194011) (lf 12819194011)) (node (lf 119311374647496) (lf 8486466160781729382484) (lf 119311374647496) (lf 119311374647496)) (node (lf 3449251) (lf 882806691430170636) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 86865042718748) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1135001672419639340) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1144052852273938528) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 1153012774004375572) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 891800697216483350) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1026915279751708700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 7896134300734210031662) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 1022424876948422668) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 3391869) (lf 882808891795603516) (lf 13624369291)) (node (lf 103915728511117) (lf 1035945568885194780) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 1144013269855109172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919761) (lf 1022413883442593828) (lf 17248919761) (lf 17248919761))) (node (node (lf 12013707411) (lf 954858787440328750) (lf 990896383437815856) (lf 12013707411)) (node (lf 11363716799950764785700) (lf 1134993975837900830) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 121510330671253) (lf 112156629221452) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295513) (lf 1022435876628267088) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1279055281468424212) (lf 1035945570965700694) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16980091053) (lf 810742498980167724) (lf 16980091053) (lf 16980091053)) (node (lf 8523620439) (lf 9372081013107238862932) (lf 8523620439) (lf 8523620439)) (node (lf 3178773) (lf 990876589946519566) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3490133) (lf 8560226081394077073430) (lf 1613957)) (node (lf 1384489) (lf 1144009971319816220) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 9298122879135705120814) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1022399588717477908) (lf 1958115) (lf 1958115))) (node (node (lf 918828891447050372) (lf 98964972404764) (lf 120959567921222) (lf 918828891447050372)) (node (lf 34637904994319) (lf 1144039658134208540) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 116554273030198) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 99516071190675) (lf 963869285229969460) (lf 1044938479991849020) (lf 99516071190675)) (node (lf 134702859460757) (lf 8486430102297896402974) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 954876377143345230) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653533) (lf 6051198665889813790732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357615247) (lf 8926462048) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551768223) (lf 9371864818334892130348) (lf 140200551768223) (lf 140200551768223)) (node (lf 193520556769360) (lf 9298194958719975735382) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522845) (lf 990888684574605326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598041) (lf 3391845) (lf 140749837647898) (lf 598041)) (node (lf 15637881001) (lf 6442893340) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1035923579860729902) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 124806919012374) (lf 1941709) (lf 1941709))) (node (node (lf 7600770206283894702214) (lf 86870479028254) (lf 140749837729828) (lf 7600770206283894702214)) (node (lf 105015105904783) (lf 8486276979910565527582) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 139646433181750) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 118759604641880) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 9060483126) (lf 140753059119208) (lf 118208171532435)) (node (lf 12416614552) (lf 9298122870339612098590) (lf 12416614552) (lf 12416614552)) (node (lf 66526426882073) (lf 1026933971449806926) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754603131070) (lf 1044923083876270092) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88521290481808) (lf 1144040757645852677) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 963864886311043116) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 138546787582042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457325) (lf 747685509006147604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3359091) (lf 882802294725836848) (lf 1646761)) (node (lf 33538393350181) (lf 113255738097692) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 8412670159695316156468) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089199) (lf 124805711134758) (lf 2089199) (lf 2089199))) (node (node (lf 11879456909) (lf 918828890909671468) (lf 990895283255083046) (lf 11879456909)) (node (lf 11879702701) (lf 810734797969588254) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 9298086866831360507980) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443416757) (lf 120958896332860) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563877013) (lf 1144027563506122759) (lf 1153030369411907652) (lf 14563877013)) (node (lf 104466222497946) (lf 9298194927933650157598) (lf 104466222497946) (lf 104466222497946)) (node (lf 119311374549144) (lf 1026937269984641108) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 7010609501709550452748) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 963857187447488540) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 9371972904725949218860) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 9372081021903331885156) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 882806691967041556) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 990896381558767636) (lf 155659)) (node (lf 99517145063587) (lf 86869471903772) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 9371756733043346669614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1022398488668962828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885787659) (lf 3252619) (lf 140749300826160) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 1135020364117164060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 963869284357554228) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 103364831240252) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 94566926204972) (lf 1044956070969933862) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 810734802398773278) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 8412670172889455689804) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147447) (lf 1044959920871243838) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1026937272199315540) (lf 1153035867104346182) (lf 1269787)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (node (lf 138553297895628) (lf 1026937269984690260) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326217) (lf 1153040261258608652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1153012774138593302) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 810743593928343580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 7896161322331974303790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 1044959917515800588) (lf 893027) (lf 893027))) (node (node (lf 42333143965709) (lf 3539325) (lf 1044938478381236284) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 125351037190172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 954875276826345526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 1022435873675477028) (lf 15638077617) (lf 15638077617))) (node (node (lf 12013756563) (lf 95666572099630) (lf 1153030368069730352) (lf 12013756563)) (node (lf 101716973740181) (lf 918821191845249054) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1026932871938179148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 1044959922616074328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 17044242358287) (lf 8926265434) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 94564040228908) (lf 4228309023) (lf 4228309023)) (node (lf 6107619407) (lf 1135024762163773526) (lf 6107619407) (lf 6107619407)) (node (lf 3162391) (lf 855771899660582926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3277145) (lf 846764701211131930) (lf 1171591)) (node (lf 7046766629) (lf 98962489376796) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1135002771931217966) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 846758100450377748) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 9060433948) (lf 127558114082920) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 139646433427484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074416623758) (lf 117653784674358) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023669) (lf 1022424879364341808) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 98964972961844) (lf 120959433900100) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 954849988461625374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 963883576398102606) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204125884) (lf 828744804203675660) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 87421577519247) (lf 139647037456480) (lf 87421577519247) (lf 87421577519247)) (node (lf 21475344444) (lf 9371873825534146887724) (lf 21475344444) (lf 21475344444)) (node (lf 1876195) (lf 126450683084890) (lf 1876195) (lf 1876195)) (node (lf 3326245) (lf 140749837549582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3359079) (lf 101166076919844) (lf 1384583)) (node (lf 11745468587) (lf 139646432886812) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 1144013269854765108) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 1022435872735952918) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 1026907583170199559) (lf 990888686185218086) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 783713200205316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 139646433230902) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 14765457531) (lf 8389566565) (lf 8389566565))) (node (node (lf 963857191810515078) (lf 139646903238710) (lf 990899682778054716) (lf 963857191810515078)) (node (lf 12819341483) (lf 1134993975838195742) (lf 12819341483) (lf 12819341483)) (node (lf 66526426865689) (lf 9371972923417646891086) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 138547525812344) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 1035922479141044268) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 1135032458745249888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 882793497827508244) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 720660612841160726) (lf 548899)) (node (lf 99517413531813) (lf 810742494416699420) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 1035923578652377134) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 1022407284762116108) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3449251) (lf 108864000491590) (lf 10403029131)) (node (lf 97318390292645) (lf 116554675683356) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960662733) (lf 98964100300852) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248936169) (lf 124807858618438) (lf 17248936169) (lf 17248936169))) (node (node (lf 5570207763) (lf 94566926450732) (lf 936849889374634032) (lf 5570207763)) (node (lf 1482931) (lf 927828389891850270) (lf 1482931) (lf 1482931)) (node (lf 121510330785941) (lf 9371900864724097204300) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798679) (lf 124809335308356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 1144030862041055237) (lf 140752254074968) (lf 10671579283)) (node (lf 8389107741) (lf 9371729710346070769708) (lf 8389107741) (lf 8389107741)) (node (lf 138553297895628) (lf 1144030862041153620) (lf 138553297895628) (lf 138553297895628)) (node (lf 3260685) (lf 1153002877996924942) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3178833) (lf 972878684648833046) (lf 106501)) (node (lf 127004935774371) (lf 963865983540641820) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 9298113871936450363438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1022413881966198798) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 120959031050302) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 139646433181724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 1135019264605519926) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469257216176) (lf 124806919143462) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 29139004497941) (lf 1135002772669693998) (lf 140752253747248) (lf 29139004497941)) (node (lf 103916265447573) (lf 9298077834343338311710) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1144026463994642508) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 17181728988) (lf 1007707) (lf 1007707))) (node (node (lf 2080595983) (lf 138547525812314) (lf 2080595983) (lf 2080595983)) (node (lf 8523341855) (lf 1144008871808253996) (lf 8523341855) (lf 8523341855)) (node (lf 6107553823) (lf 117655798022230) (lf 6107553823) (lf 6107553823)) (node (lf 3326231) (lf 1044923084010487822) (lf 3326231) (lf 3326231)))) (node (node (node (lf 139271) (lf 3440987) (lf 120957017735194) (lf 139271)) (node (lf 12416524455) (lf 1135006070465789980) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 95665565466670) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 1044959918052671508) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590043142) (lf 139646903238684) (lf 828759099465662500) (lf 81605370723245044590043142)) (node (lf 105015240155303) (lf 7527046288075924013086) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1135024762163740726) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 124809335144496) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 1144013269854748679) (lf 120960239206480) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 9298113863140357341214) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 9298122896727891165262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529086) (lf 792721504743063564) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7010483411371519295630) (lf 1144039658134208517) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1035953265466703962) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1153030365788028942) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3260777) (lf 855775199403425830) (lf 1384581)) (node (lf 11745452195) (lf 1026932871938015260) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 9371864822732938641460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 1022413882771505178) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 1134993975837704197) (lf 882806693175001126) (lf 5435957261)) (node (lf 1450033) (lf 7895990176750040891422) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1144039658134208566) (lf 14295916739) (lf 14295916739)) (node (lf 7852564533) (lf 17181376635) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 1153035866433257532) (lf 5972893717)) (node (lf 12684976283) (lf 86869472444446) (lf 12684976283) (lf 12684976283)) (node (lf 103972048137830297584074776) (lf 963886874530332756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293443) (lf 1153018271025725452) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 774706000279355420) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1026915279752134700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 1144040757645852768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391797) (lf 1044923084413141012) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 846764700942696470) (lf 1335429)) (node (lf 6641602578041397330052) (lf 963864884028997660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 7896125293534955274286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757233557544) (lf 846753702403866636) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476787339) (lf 3187075) (lf 127555698163816) (lf 11476787339)) (node (lf 103915460059277) (lf 117653784674332) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1035926877187604532) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040730801) (lf 127558583844968) (lf 16040730801) (lf 16040730801))) (node (node (lf 3422773267) (lf 810743599364210734) (lf 7010609521500759752752) (lf 3422773267)) (node (lf 1466515) (lf 1026907583170396190) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 963882478497087564) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 1022435875957178438) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025429) (lf 117656670437462) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 810742496966901804) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523620443) (lf 9371981933915436531796) (lf 8523620443) (lf 8523620443)) (node (lf 3260687) (lf 7305586271203111387150) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3391829) (lf 990896381692985366) (lf 1155205)) (node (lf 1035920284480454790) (lf 1035923578652311580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 8412679163596036030510) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1022424877082640398) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 86870478536732) (lf 120959433703492) (lf 774698310208405636)) (node (lf 34637904994343) (lf 138546787385372) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 113256140750902) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 1022425978204897318) (lf 974965) (lf 974965))) (node (node (lf 83418980732527781374738436) (lf 918833288956182580) (lf 936852088934760508) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 927828390697353246) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151127) (lf 9372081008709192351820) (lf 5839151127) (lf 5839151127)) (node (lf 1711436586065756220) (lf 990869992742436876) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 4228112407) (lf 125353386082400) (lf 4228112407) (lf 4228112407)) (node (lf 12819226783) (lf 918828888426643500) (lf 12819226783) (lf 12819226783)) (node (lf 8523538463) (lf 1026938370838528086) (lf 8523538463) (lf 8523538463)) (node (lf 3375389) (lf 1153012773601722382) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335889) (lf 3318163) (lf 846777895350665242) (lf 335889)) (node (lf 15637749925) (lf 116553870131228) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1026916380605972526) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1022407285433204758) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 86870478733342) (lf 846777896021753892) (lf 113810124955787)) (node (lf 131403519221903) (lf 774706003366477854) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 126450683035702) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 124807321944126) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 116557158711350) (lf 140751985377368) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 8412679154799943008286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348821) (lf 113257751461966) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310388927) (lf 936836692819181580) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 855771900802154638) (lf 126452763656294) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13356277955) (lf 963864884700430380) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 126451891093594) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 140752253468686) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3457387) (lf 140748629737510) (lf 1646737)) (node (lf 1400971) (lf 1144026463994478620) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386436) (lf 7896161325630509187124) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 1022435873004388378) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 783720902088310828) (lf 1044936279760633894) (lf 11879456911)) (node (lf 3288719377) (lf 8486285987109820284958) (lf 3288719377) (lf 3288719377)) (node (lf 963886882651390098) (lf 7822347340931912024140) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16980549813) (lf 891816086956720188) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 113258623926350) (lf 1153049060572987452) (lf 14563877015)) (node (lf 12013887643) (lf 1026907584512950302) (lf 12013887643) (lf 12013887643)) (node (lf 977398781112287384) (lf 963886876543598676) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3514795) (lf 972878683977744396) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 918821190502694940) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1144008871808598060) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 9371981942711529554020) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 828759098391920660) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 936836693490270230) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1035922479140667420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 927837186790375470) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 1022425976460066828) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 891816091050360892) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 117655797940252) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 9371972909123995729972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919729) (lf 124806919127076) (lf 17248919729) (lf 17248919729))) (node (node (lf 14161191059) (lf 963865983540641799) (lf 1153025970023153712) (lf 14161191059)) (node (lf 11363716799950764785684) (lf 1144001175226859550) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134705007206549) (lf 1035940071327088716) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077785) (lf 124809335406672) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1279055281468424204) (lf 1035945571099918422) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510272543) (lf 117654187360342) (lf 6510272543) (lf 6510272543)) (node (lf 3195157) (lf 747685508603494414) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3539285) (lf 140752253534230) (lf 122887)) (node (lf 2751782949) (lf 918833285130780700) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 9371909855430677545006) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 124805308383252) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 98965106622492) (lf 120960239009872) (lf 918828891648401540)) (node (lf 34637770711055) (lf 126451891093532) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 116554675683382) (lf 131405532684431) (lf 131405532684431)) (node (lf 974931) (lf 124806919225392) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 98964972716084) (lf 140750106329148) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 927828392710619166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 8412670173988967317582) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653501) (lf 828743704692031500) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282395) (lf 9060679776) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650795946142) (lf 7896134299634698403884) (lf 139650795946142) (lf 139650795946142)) (node (lf 827491) (lf 1135024762164019286) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 1153018271159943182) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 1153024869035114522) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 125351036895260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 9371981913024715604014) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 846759199962005526) (lf 1941677) (lf 1941677))) (node (node (lf 7600842263877932630150) (lf 86870344859678) (lf 1153024869706203172) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 774706005379743774) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 125351037239350) (lf 14027432081) (lf 14027432081)) (node (lf 8389599349) (lf 124809066774616) (lf 8389599349) (lf 8389599349))) (node (node (lf 711652314142883974) (lf 125353251864630) (lf 7231979464182001549372) (lf 711652314142883974)) (node (lf 101716906541208) (lf 9371909846634584522782) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332425) (lf 1035941170838765646) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754603065534) (lf 140748226920460) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10805821592) (lf 1144040758115811430) (lf 10805821592) (lf 10805821592)) (node (lf 14161600707) (lf 9298122878036193493036) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 139646433427546) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506477) (lf 792721505279934484) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3391859) (lf 936845490254381104) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 113256140750876) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 954862085102796852) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958095) (lf 124806382223408) (lf 1958095) (lf 1958095))) (node (node (lf 14026940557) (lf 927836090164428844) (lf 1153024869840420902) (lf 14026940557)) (node (lf 11879702697) (lf 7600869293167915466782) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 9371873843126332932172) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 124809335242812) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 116554675683333) (lf 7969930296323065118788) (lf 12416458905)) (node (lf 103366039781530) (lf 1134993975838441502) (lf 103366039781530) (lf 103366039781530)) (node (lf 119311240331416) (lf 1035944469373599828) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211529) (lf 990895281510252556) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 86867458637852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 9371981911925203976236) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1144040757646000230) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 120958628298772) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286731) (lf 3440961) (lf 1153029266679037972) (lf 286731)) (node (lf 99517413499043) (lf 1134993975837704220) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167501956) (lf 963865983540707374) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 1022399588180606988) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3375481) (lf 103366442352700) (lf 5033271307)) (node (lf 90673421184014633310388236) (lf 1144027563506122780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301381) (lf 9298122882434240004148) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 124807187529788) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 94566926254124) (lf 140752253665318) (lf 1204243)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 8486457149184428113996) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800679) (lf 1022425980218163268) (lf 8523800679) (lf 8523800679))) (node (node (lf 50029859676187) (lf 1035944471454072916) (lf 1153040265150922822) (lf 50029859676187)) (node (lf 8389107765) (lf 783720899605282860) (lf 8389107765) (lf 8389107765)) (node (lf 14832795852) (lf 1035944469373648980) (lf 14832795852) (lf 14832795852)) (node (lf 3178765) (lf 140752253452300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3440973) (lf 1153018271696814102) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 95661135872028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 954858784554647598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 140752723214348) (lf 1007725) (lf 1007725))) (node (node (lf 42334217805837) (lf 3359103) (lf 140750106132540) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 126450683035676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 963882476215304246) (lf 1695823) (lf 1695823)) (node (lf 17248690353) (lf 124809335046180) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161240211) (lf 1026916381478387758) (lf 8560226095687728234544) (lf 14161240211)) (node (lf 103915996995733) (lf 8412634118803669221406) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 1035940071327137868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988130267224) (lf 140752723837016) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 34636696870935) (lf 9060483162) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341879) (lf 94564442882092) (lf 8523341879) (lf 8523341879)) (node (lf 8523571287) (lf 1144031961552732246) (lf 8523571287) (lf 8523571287)) (node (lf 3211543) (lf 936836692953399310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3342681) (lf 855771900465889306) (lf 1237127)) (node (lf 7046832169) (lf 1026919677798285340) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1144009971320176686) (lf 14027399367) (lf 14027399367)) (node (lf 1071986468854513834) (lf 1022424877485293588) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81604190059559036492267526) (lf 8926265372) (lf 17181671584) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 1144052852273938460) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071970524325265550) (lf 117654187327542) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007267) (lf 1022425978875985968) (lf 2007267) (lf 2007267))) (node (node (lf 954862087250813060) (lf 1135006071070359604) (lf 140750643200068) (lf 954862087250813060)) (node (lf 9002857885867424645268) (lf 954849988864278558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 8412679181188222074958) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060608667254972) (lf 8559964867118130970636) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 105014032031895) (lf 1035953267547095140) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021685296) (lf 7896161321232462676012) (lf 175926021685296) (lf 175926021685296)) (node (lf 1892579) (lf 8053850202) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 1153024868229808142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3424615) (lf 120957286219812) (lf 1646727)) (node (lf 11611234467) (lf 954875276826345500) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 7822338320538517733428) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 124809334931478) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 1026907585519583262) (lf 1153018272770555942) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 7527055295275178770462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1035953265466703926) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 127558584041576) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 139647037456438) (lf 1153029269363392572) (lf 1253401)) (node (lf 12819341467) (lf 1144001175227154462) (lf 12819341467) (lf 12819341467)) (node (lf 66526963769417) (lf 9371981930616901648462) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 990883186882166796) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 139646903238776) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 94566053789740) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1144039658134208608) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 936836693356052500) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457347) (lf 747685509140365334) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 94561624227868) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 95665565122606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1022408384273760268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3473785) (lf 114361558630480) (lf 11476770955)) (node (lf 103915728511147) (lf 1026937269984591900) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 1135006070466101300) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040927441) (lf 124808529707088) (lf 16040927441) (lf 16040927441))) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 120958628528176) (lf 1812127763)) (node (lf 12148170915) (lf 963857187447685150) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 963882476483821644) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 1044959921273897028) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579275) (lf 1144030862511161428) (lf 10671579275) (lf 10671579275)) (node (lf 33538661785629) (lf 810742494550982700) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297895628) (lf 1026937271326900308) (lf 138553297895628) (lf 138553297895628)) (node (lf 3162383) (lf 720658413281001486) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3211601) (lf 120958628315158) (lf 172037)) (node (lf 127005338427555) (lf 95663551791132) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 9371900848231422787630) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 124806918946830) (lf 614443) (lf 614443))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 140750240350270) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 125351037239324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465167) (lf 1144026463994478646) (lf 5436465167) (lf 5436465167)) (node (lf 1153052362329948336) (lf 846767996055027750) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 46731190542357) (lf 1144009971790233646) (lf 1153049059767681072) (lf 46731190542357)) (node (lf 134702859493557) (lf 9371864810638310735902) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401671) (lf 9371972922318135263308) (lf 5973401671) (lf 5973401671)) (node (lf 2072701) (lf 140753059471464) (lf 2072701) (lf 2072701))) (node (node (lf 4228112411) (lf 139646903238746) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 7822338316140471222316) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523571231) (lf 1135024762163822678) (lf 8523571231) (lf 8523571231)) (node (lf 3162395) (lf 140748226936846) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204807) (lf 3473755) (lf 140748227035162) (lf 204807)) (node (lf 15637749927) (lf 1144013269854748700) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1135002771931267118) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 140747421278228) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124972175) (lf 139647037456412) (lf 6936768495413189017636) (lf 113810124972175)) (node (lf 97318524477583) (lf 7600833264370896437278) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 1144031961552699446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 1044959919931719728) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 1144013270459334708) (lf 140751448506448) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 9371900839435329765406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004270018969750) (lf 9371909873022863589454) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304358953199) (lf 101165808320524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 720663361889681550) (lf 1144039658604183652) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4765294659) (lf 954857687056285740) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 125352379449434) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 1153035863346249742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3309929) (lf 936839992696242214) (lf 1646725)) (node (lf 1433771) (lf 1035940071326973980) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 7896134304032744914996) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 124806919045146) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 1134993976576671774) (lf 936849888703545382) (lf 5436219409)) (node (lf 26941189365801) (lf 783713202621235230) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1144040757645852726) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 855787289937690684) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 1144026464464650316) (lf 990910677894496316) (lf 10268893333)) (node (lf 12819259563) (lf 1134993975838244894) (lf 12819259563) (lf 12819259563)) (node (lf 119311441764553) (lf 963886874932985940) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326211) (lf 846777894411141132) (lf 3326211) (lf 3326211))) (node (node (lf 11476967587) (lf 783713199668314140) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 1035922479141093420) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 138546787582048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 140748226986004) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 855771900197453846) (lf 1597573)) (node (lf 8412490009117514285188) (lf 94564040146972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 918829987938271278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257893) (lf 1022420478901846028) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3219847) (lf 17181376672) (lf 13624270987)) (node (lf 103915728511141) (lf 117654187327516) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 98964100350004) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 17181728928) (lf 17248919785) (lf 17248919785))) (node (node (lf 10134659219) (lf 95666437537838) (lf 1153024870511509552) (lf 10134659219)) (node (lf 1482805) (lf 1035914782559354910) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 9298122895628379537484) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 124809335324742) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025421) (lf 117656804655190) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 810742497369554988) (lf 12685058221) (lf 12685058221)) (node (lf 6510305311) (lf 1135023662652391508) (lf 6510305311) (lf 6510305311)) (node (lf 3293455) (lf 1153003977508569102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3424597) (lf 8560172038198548529174) (lf 1220741)) (node (lf 1035923583082487942) (lf 95665565057052) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 8486466139891008454702) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1022431474152505358) (lf 1941707) (lf 1941707))) (node (node (lf 918813498284261508) (lf 94566925828124) (lf 140750643003460) (lf 918813498284261508)) (node (lf 26941189316623) (lf 139646433230876) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 113257751363638) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 1022431475763118118) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 927840488210939956) (lf 972880885953790012) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 927828391100006430) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 7896161339924160348238) (lf 5839052823) (lf 5839052823)) (node (lf 1711436586065690684) (lf 1152999579327774732) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228112399) (lf 126452763508832) (lf 4228112399) (lf 4228112399)) (node (lf 17114325167) (lf 8412634126500250615852) (lf 17114325167) (lf 17114325167)) (node (lf 8523472927) (lf 9298185951520720978006) (lf 8523472927) (lf 8523472927)) (node (lf 3440925) (lf 6936768483318561112078) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598033) (lf 3490145) (lf 972878684917268506) (lf 598033)) (node (lf 12416589993) (lf 117653515976732) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9298185929530488422446) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 1022408384944848918) (lf 1941733) (lf 1941733))) (node (node (lf 113811198828687) (lf 963857187447488517) (lf 882806693040783396) (lf 113811198828687)) (node (lf 105015105904807) (lf 774706003769131038) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448521) (lf 8053801014) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 124807724597316) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 8926216246) (lf 127558114279528) (lf 118207768879251)) (node (lf 101716906541208) (lf 8486466131094915432478) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882133) (lf 1135020364117262414) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754603131118) (lf 972865489838211084) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 855771350710796430) (lf 1135033558861054054) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624713411) (lf 8412679162496524402732) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 1135033558256894042) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391789) (lf 720658413683654676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384601) (lf 3285391) (lf 101166882226224) (lf 1384601)) (node (lf 1417261) (lf 954876376337989660) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 954862083089530932) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 124809334964250) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 810742499852582956) (lf 140749837746214) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9297942726354516951070) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 7896134317226884448332) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 936852083230507068) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780629) (lf 1026933973664432206) (lf 990910678028714046) (lf 10805780629)) (node (lf 104466222563498) (lf 9298185920734395400222) (lf 104466222563498) (lf 104466222563498)) (node (lf 119311374647448) (lf 9371909876321398472788) (lf 119311374647448) (lf 119311374647448)) (node (lf 3547567) (lf 120958628233228) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 927828389891653660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1026915281094344748) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288167) (lf 1135032458745413732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 1153018271562596372) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 972865490509299734) (lf 1204363)) (node (lf 1368103) (lf 94566053412892) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 927837187193028654) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 1022431474018287628) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3441021) (lf 936852087324147772) (lf 1155085)) (node (lf 130304007577741) (lf 1135024762163740700) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 9371981916323250487348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 846766896543399972) (lf 15906513073) (lf 15906513073))) (node (node (lf 10403111059) (lf 963865986829303854) (lf 7674728336952530599984) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 7822338308443889827870) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134704470204565) (lf 112158239834188) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 1044959922079203408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020865789331144716) (lf 1135024762902249558) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138551150149804) (lf 9371756731943835041836) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523620431) (lf 1026938369496268886) (lf 8523620431) (lf 8523620431)) (node (lf 3227925) (lf 792721504877281294) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3178841) (lf 747685509408800794) (lf 188423)) (node (lf 3288670247) (lf 927840484519739420) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 95663954804782) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1022407285298987028) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 8925921308) (lf 140751448309840) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 1135033558256893980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071971074416656582) (lf 1026937269984591926) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974899) (lf 846773493613166640) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 98964972765236) (lf 120959031246910) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 9298086841542593069086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 954876378753957966) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224522429) (lf 6936642381429482881036) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521357582479) (lf 138547391594592) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358193) (lf 927836087278747692) (lf 4228358193) (lf 4228358193)) (node (lf 843875) (lf 1144031961552978006) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 846777894545358862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1106053) (lf 3457381) (lf 1153040262198132762) (lf 1106053)) (node (lf 1400875) (lf 126450682740764) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 1144009971320422446) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 1022424877619511318) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842271574581174406) (lf 86870479077406) (lf 990896382632509476) (lf 7600842271574581174406)) (node (lf 131404458745999) (lf 9297933719155262193694) (lf 131404458745999) (lf 131404458745999)) (node (lf 941365585509941392) (lf 126450683084854) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131109) (lf 118759604838488) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 8926462006) (lf 7674701321951836094524) (lf 7895918115861830975622)) (node (lf 12416516248) (lf 86867861782558) (lf 12416516248) (lf 12416516248)) (node (lf 66526963769429) (lf 113257751511118) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271870) (lf 828752500785184780) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805821584) (lf 1144040757645852679) (lf 10805821584) (lf 10805821584)) (node (lf 14161633475) (lf 9371909854331165917228) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1144052852273938522) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359023) (lf 101165808386068) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3424627) (lf 972874287273410608) (lf 1138699)) (node (lf 33538393350157) (lf 1026933971449659420) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 9371900851529957670964) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 12349341795) (lf 1958063) (lf 1958063))) (node (node (lf 11879587985) (lf 954857687928700972) (lf 990896382766727206) (lf 11879587985)) (node (lf 11879702673) (lf 7896017198347805163550) (lf 11879702673) (lf 11879702673)) (node (lf 48933972254741) (lf 7896161338824648720460) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 1044938474623098940) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 116557158809684) (lf 8560226106682844512324) (lf 14563942553)) (node (lf 104465551409306) (lf 1144001175227400222) (lf 104465551409306) (lf 104465551409306)) (node (lf 6107521051) (lf 116556286345300) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 1153024868095590412) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 86867861291036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1144008871808794668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 9372081023002843512934) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244351) (lf 140749837598740) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 548875) (lf 3473729) (lf 1153040261795479572) (lf 548875)) (node (lf 125905692565667) (lf 1144001175226662940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 95663551856686) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1022401787203895308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812062219) (lf 3408249) (lf 104465953980478) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 963886874261880860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 9371909858729212428340) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 124807321747518) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 1026915281966759980) (lf 846777896827060272) (lf 1543675923)) (node (lf 3691421747) (lf 9371756724247253647390) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 954875279242330188) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 1022431477776384068) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404098780955983101962) (lf 116557159006292) (lf 8560262142076933308496) (lf 10404098780955983101962)) (node (lf 4094009373) (lf 8412499018511429255212) (lf 4094009373) (lf 4094009373)) (node (lf 16913244372) (lf 116556286394452) (lf 16913244372) (lf 16913244372)) (node (lf 3195149) (lf 720657313769357326) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3457357) (lf 846777895082229782) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 927837185984806940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 954858784957300782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 1022399588314824718) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 936853186835775550) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 8053800988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 112156226453558) (lf 5436465223) (lf 5436465223)) (node (lf 1153052362330144976) (lf 1044959919126413348) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7748434236364146507923) (lf 95666438078510) (lf 1153035865627951152) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8486421095098641645598) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 112158239883340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 127558584336488) (lf 1024123) (lf 1024123))) (node (node (lf 2080595991) (lf 8926462042) (lf 2080595991) (lf 2080595991)) (node (lf 4228243487) (lf 1026915279751790636) (lf 4228243487) (lf 4228243487)) (node (lf 6107619359) (lf 1026938369496318038) (lf 6107619359) (lf 6107619359)) (node (lf 3227927) (lf 972865489972428814) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3359067) (lf 936836693758705690) (lf 1368199)) (node (lf 11342766245) (lf 1035926877187244060) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1026916379263762478) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022425976996937748) (lf 1941613) (lf 1941613))) (node (node (lf 81605370651179753903570950) (lf 9060483100) (lf 140753058922600) (lf 81605370651179753903570950)) (node (lf 105015240155307) (lf 6420241643651337650206) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 1035945568885194806) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 1022431476434206768) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1144013269854748677) (lf 972886383511928902) (lf 1237015)) (node (lf 34638307680295) (lf 8412670147600688250910) (lf 34638307680295) (lf 34638307680295)) (node (lf 972895731106496662) (lf 8486466157483194499150) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139544861982818492) (lf 720660612170072076) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014032031887) (lf 125353252028516) (lf 105014032031887) (lf 105014032031887)) (node (lf 21475344432) (lf 954857685043019820) (lf 21475344432) (lf 21475344432)) (node (lf 1859779) (lf 138546787385434) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 990896381156114446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3457383) (lf 140748495519780) (lf 1187973)) (node (lf 1417387) (lf 963882476215304220) (lf 1417387) (lf 1417387)) (node (lf 13893198019) (lf 7896125296833490157620) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 1044959918186889238) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957263) (lf 1035914784774340638) (lf 846777896155971622) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 7600842271570151194654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 125352379449398) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 17181376611) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 112159112249420) (lf 990900782289698876) (lf 1677910037)) (node (lf 12685041835) (lf 1026907583170740254) (lf 12685041835) (lf 12685041835)) (node (lf 66526963769369) (lf 1144027563506466894) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 6936768482219049484300) (lf 3227907) (lf 3227907))) (node (node (lf 3422855203) (lf 1144052852743716988) (lf 3422855203) (lf 3422855203)) (node (lf 97926090784102505085681668) (lf 1135001672419590188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 126451891093600) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 972865490375082004) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 792721505414152214) (lf 1138821)) (node (lf 125906229469349) (lf 918828887084204060) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 1144009971319881774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 1022413881831981068) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624254603) (lf 3506553) (lf 118759605141592) (lf 13624254603)) (node (lf 97318390292621) (lf 116556286296092) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1144013269855060020) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936145) (lf 124809066578008) (lf 17248936145) (lf 17248936145))) (node (node (lf 3422740499) (lf 1144008872278605868) (lf 1044936280431722544) (lf 3422740499)) (node (lf 12148170899) (lf 86867458834462) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 963882476886474828) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 140752723673156) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871821664394) (lf 1144030862041055239) (lf 86871821664394) (lf 86871821664394)) (node (lf 68723570810925) (lf 7822230229749414133804) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305367) (lf 9298185950421209350228) (lf 6510305367) (lf 6510305367)) (node (lf 3211535) (lf 6124994650483552600078) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3244369) (lf 140749837615126) (lf 303109)) (node (lf 783718705347707014) (lf 95663954444316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 963865983809404974) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 846754801915494414) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552835723) (lf 3506559) (lf 891820489096872004) (lf 112711552835723)) (node (lf 1433647) (lf 126450683084828) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 963883575726948406) (lf 5302181903) (lf 5302181903)) (node (lf 1153052362061512880) (lf 1022421580158320678) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 46732801187861) (lf 1144009971924451374) (lf 855787295641944124) (lf 46732801187861)) (node (lf 101716973625493) (lf 7822347315643144585246) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401623) (lf 9371981929517390020684) (lf 5973401623) (lf 5973401623)) (node (lf 1711436586065756268) (lf 720654015100207116) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696838159) (lf 139647037456474) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672799) (lf 7896125292435443646508) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523538511) (lf 1144031961552781398) (lf 8523538511) (lf 8523538511)) (node (lf 3244315) (lf 6936723447322287325198) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204805) (lf 3490139) (lf 828759098794573850) (lf 204805)) (node (lf 11879653541) (lf 112155286749212) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1144009971320225838) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 140752723279892) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198713999) (lf 774706006386376734) (lf 7010555471708161441828) (lf 113811198713999)) (node (lf 105015240155279) (lf 7822194193255813709854) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632502259728) (lf 6443188278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 103366441852988) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 112159112134710) (lf 120960776077400) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 963857187716382750) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108003719927611542) (lf 113256140849230) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953151) (lf 846764700271607820) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 855771900802187414) (lf 1144039658134208519) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5570601027) (lf 9371900847131911159852) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280644) (lf 1135032458745249882) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326247) (lf 990910674807488526) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253521) (lf 3359083) (lf 972868789715271718) (lf 1253521)) (node (lf 11745452171) (lf 112158239719452) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 927840485727911988) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 846761398985261082) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 1144001175697211422) (lf 972878685722574886) (lf 9731956877)) (node (lf 3288719405) (lf 783713203023888414) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 139646433427510) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 882808887701962812) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 1153040264479834172) (lf 10805780631)) (node (lf 12819259547) (lf 1144001175227203614) (lf 12819259547) (lf 12819259547)) (node (lf 119311441764505) (lf 8412679184486756958292) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 855785093665898508) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 810734797835190300) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 94566053838892) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563297027211302) (lf 139646433427552) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 828752501322055700) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 882793497961725974) (lf 1138823)) (node (lf 8412526037914533249156) (lf 94564442800156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497987) (lf 9371864819434403758126) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257865) (lf 1022421578413490188) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3375485) (lf 855787294031331388) (lf 11476885643)) (node (lf 97318390243469) (lf 1026938369496236060) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 1135006070466150452) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709713) (lf 1022408385884373028) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403094675) (lf 95666571755566) (lf 7969849220534656024624) (lf 10403094675)) (node (lf 33538661720085) (lf 86869472100382) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 9371909871923351961676) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654554501334) (lf 1044959921408114758) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 33537050976269) (lf 1026938371710943318) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 8486313016404165951532) (lf 16980091061) (lf 16980091061)) (node (lf 6510272591) (lf 1144030862041350228) (lf 6510272591) (lf 6510272591)) (node (lf 3326223) (lf 720660612304289806) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3473749) (lf 990900779739562006) (lf 1351813)) (node (lf 1035923583015338118) (lf 1135002771930857500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 963865985822670894) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 124809334865934) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 95666437472284) (lf 936857584882286662) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 125352379449372) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 963886874261880886) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 124809335062566) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371656237060) (lf 954862085975212084) (lf 120958897029180) (lf 83418980840616371656237060)) (node (lf 134702859460773) (lf 8412643126002923978782) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 954876376740692046) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719069) (lf 720657313635139596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357615255) (lf 8053850117) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 918828890037256236) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 9371972927815693402198) (lf 6510288977) (lf 6510288977)) (node (lf 3490077) (lf 7674638246268285353998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335897) (lf 3514795) (lf 120958628347930) (lf 335897)) (node (lf 15637815465) (lf 6040240156) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 9371972905825460846638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2072813) (lf 1022413882503069718) (lf 2072813) (lf 2072813))) (node (node (lf 6420178585566483398790) (lf 963857190736281630) (lf 120958628429860) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 8412490003615593103390) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 138546787336246) (lf 14027448465) (lf 14027448465)) (node (lf 1108019663920054450) (lf 124808529903696) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118208171548823) (lf 8926265398) (lf 17181671608) (lf 118208171548823)) (node (lf 12416614568) (lf 963857189729648670) (lf 12416614568) (lf 12416614568)) (node (lf 66526963769431) (lf 1144027563506221134) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061708850118846) (lf 120957017620492) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88521290481808) (lf 1135033558995271782) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 8486466138791496826924) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1144040757645852762) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 720660612706942996) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3482023) (lf 846773497706807344) (lf 1646745)) (node (lf 24741897609229) (lf 963883575726948380) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 954862083492184116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958119) (lf 124805576917028) (lf 1958119) (lf 1958119))) (node (node (lf 10805715085) (lf 94566925910060) (lf 7010609516003201613862) (lf 10805715085)) (node (lf 97318524526737) (lf 9371729702649489375262) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972369477) (lf 927853679867445324) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 972880880249536572) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 1144027563976278094) (lf 140752253861950) (lf 12416393365)) (node (lf 104466222563482) (lf 9371972897029367824414) (lf 104466222563482) (lf 104466222563482)) (node (lf 977398781112287384) (lf 116554675732564) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3383707) (lf 140749837533196) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 954849988058529820) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9298185928430976794668) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1144039658134372452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 846777894948012052) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 120957017702422) (lf 1335435)) (node (lf 30239724216359) (lf 1135001672419213340) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 8486430111093989425198) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 1022435872064864268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944059559947) (lf 3473789) (lf 972880884343177276) (lf 15944059559947)) (node (lf 103915460010125) (lf 1144031961552699420) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 1144013269855305780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248886993) (lf 1022420480512458788) (lf 17248886993) (lf 17248886993))) (node (node (lf 12013723795) (lf 95666437832750) (lf 8560172052492199690288) (lf 12013723795)) (node (lf 11363716799950764670996) (lf 7896125284738862252062) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9003002018649834406084) (lf 1135019264605634636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583272) (lf 120960775381080) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279055281468375052) (lf 1144031961552699399) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564735) (lf 927836086473244716) (lf 1564735) (lf 1564735)) (node (lf 6510207007) (lf 1035945568885227606) (lf 6510207007) (lf 6510207007)) (node (lf 3277077) (lf 101165808336910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3211609) (lf 792721505682587674) (lf 319495)) (node (lf 7046766631) (lf 963869282075574300) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1035923578652672046) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1022413882368851988) (lf 1859787) (lf 1859787))) (node (node (lf 25840603766799) (lf 113258757996572) (lf 120960775880792) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 1144040757645852700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 1135023662652096566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 1022420481317765168) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 140750240546878) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9371873817837565493278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 9371900865823608832078) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609204256988) (lf 7231790286609372577804) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 105014166282391) (lf 138547525812320) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021685296) (lf 927836087681400876) (lf 175926021685296) (lf 175926021685296)) (node (lf 811075) (lf 9372081014206750490710) (lf 811075) (lf 811075)) (node (lf 3227941) (lf 855785093800116238) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3506533) (lf 140752253567002) (lf 1187975)) (node (lf 3154485291) (lf 8053506076) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 9372080992216517935150) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 1022425977131155478) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574514024582) (lf 1026907583170199557) (lf 828759099599880230) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 9371720695450234617886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 8053850166) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 14765457507) (lf 8121131093) (lf 8121131093))) (node (node (lf 963853893275631750) (lf 138547391594550) (lf 990896384243122236) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1026907583170691102) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332377) (lf 1135020364117311566) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067261) (lf 6936714439023520940044) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521290481808) (lf 1144040758250029158) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 94564443177004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 1035953265466703968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 846764700808478740) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3506547) (lf 120958091526192) (lf 1006739467)) (node (lf 33538124849165) (lf 1035941170838618140) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 963869282344288308) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 15235219616) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 963864887183458348) (lf 1153025969352065062) (lf 14027071633)) (node (lf 11879686313) (lf 810734800385507358) (lf 11879686313) (lf 11879686313)) (node (lf 12544308436063486623812) (lf 954875277229064268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 1044959920737026108) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 116554675683335) (lf 8560262135479863541828) (lf 14564139161)) (node (lf 1548349) (lf 9372080983420424912926) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 1135023662652145748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 990896381021896716) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1026907583170199580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 7896017207143898185774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1144052852273938552) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 990895282047123476) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p41023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8842f652ed8dc61924398c7270e614bae13382a6a5d30c6414192e78fde1f6643b87d8a5cb1fdc44e52e39c76382493dc1911cd1465e1d283a912291f7693d87dca1d3465c1e150c9874a48e281ec3a1060e16ec337870d044243241a686050ff617b440588689fb3088487447338e4e1cca7a4d03d1e9206447ec52e19fda3d6c0c8904ca5bf19dc35452dd9e9e064482152398e4e48e439845378a6e1b5a96cc1f925b14b6e94392d4a5b319342dd86eb07020c1c2e8831910bb217443b87eea5af00cc01b82f904c60a9a961c2ef25854b56183834ca5a718f435652d1914e1f72967c1f91d3d4b3611d8eb8a56f4adc02d52cb85920b3c1be50eb8cf21d5a864c0370072432487985cd21d54b2633b85fca58f00dc01c9063258b424c2e69088a587097c15f52c190ee217295fc66b0bd51df6441877d00b54af6267929da53a016a42dc85b1116227295dc17100f54ae641e87a391261e8a950c17b254121ee44d887b0d811e6e44a879aa56f1e1c3bd47958fce214c3ca52b5820e05326a6d2b50b1e16442c98d4ca56b4ad46b085a31b5d4ad62d285a91a854ace6a785af1b354ac66d285971aad35062cc859d1a814abe0b9815aa55b37c4955cdc70b4a36b2954c34f11561fde44587f697370e0c1c38b9aa54f1bac43ec88b10fa1b023f5c89b0fd51e36449878ca54b20b43c3c8950f0d4a8e0be92a181fa01ea94fc0ff00f536762c98d9c936726c44d9807a8eff016c3bf8842a53b4a743be484190824a76441882ea537010c17447bf91061efa4e8c9cd13a201ea94cc0f500f54a5e0bf807aa52b0be4294c67d05c9148629086c70a514a4e1ed83d30a3d4a461c590a0a51f19441c48734a51b0c4c1889226a5171c4433f8756a51303f40ef5269a4d21d5a943c7f910cf21dc43352858e821b241ba520b8b7a482a941c0f301b14a0620585eaa4ff194c05291bea4fb09541af527b914e200293cc4d3097d49de1c4927585de0f12939c44f00f549c632b91928f5b224c3d6526f8efe016a936c3b50eb549ae32c86a6a4d31b3c1ba48738cfa1ab2317c8730c5d499e33c8754a4cb19f417048998e261d523b7c76f1131498e1368644a4c309b41da868724bf1d74367837ca4bb118492dc0d50981496636486d50a45495e13683b50d0e0dd4367875c908f229c423525580e601dc0ec52538cf21d6a928c7270ca20e241778735249f0f1442ac8991136200a3b9c77310a9493608e818ea49704740b152498cae19122bac5810cc6464a2b8c57100ee15d2923c4eb09da00a291ac3b70eb9322e12b830296072c0c6418c8b0b1e3252581cc8b246a2c0c2ca8c94a46b48d464f92458e26490e1db854d8cf21d722a3c54d0d9a151a3a5c6730e521c241d6874aa48319ec322523f8cf6131291ec46908ce00a291dc7290e5e48e63f292378e521c14335874aa46b322c2c98c948bdf16f42f752338b8a1a0421087150c0548c62309216a45f1d7c3ab522d849a091c2ee486f8b8a172411847778eee21bc31748718c5e0afc438889b0fbd48ae3178897114e21ba914c5c30d92467c8e6824d0bb9213e3b9884e9093226c424522788ca118c0145225804a063a911c6d7244302641ee81250051487e1cc86650549487643288aaa437171c2e48028904f21dc41352198316063401452178cce47a290ac7290e95484e2e186ef0cba1772908c0d504da0ecc172520784da0b92452c5c30cc247a23f2d20711491dd63ba87e4a41f0e64858520d8fc221964458864a417102c2f75209908e481e45388968fc721dc3f152058fc621dc4565203808e08bc34191cc8eff21d43bf520187a610921a2c037048e07ac10b433b86761b241a251ff81fa07828fec04704920b2c11740b380660a6405951fb8236046436b51f986160dd28fbc67d017602cc32c808f04de19128fac6cf0daa15128f9d075048a424a8f8c03502ee01ea8efc5f70892477a8f7c1eb042947b602483d908c2108a85bc5c30b8e0ffa858c249048e0a92857d0af086210bc85850afa16e10dc85751eb8886111424c51e984ce19128f3c68108c219128efc04723bd4796023824b00f5478e08b813ea3c3045c0bb813ea3bf08cc0138426a3bb0124224807aa3b7171438886d6a3b3045c197813ea3af474405a91d58cce0a928e9c0f703ad474601980b28f7b22543de51cd848e47328e7c17b03bd473602381eb0465472e0238249046920664498818a393099c15582a506f6022c07c80b4a38f07e41c68770a38b19743778740a387114c03d4825822a050a3b8c3e50dd202942dd85d310b61dc43eb8825235346a43168476a3831a2426251bf8992116c23a515d883600a28add15b1ef211c48ae51bd83720b928c8c2ef232146a632991a8a34f16ec375864d234d46ee18583428bb7170c2ed51b986ee0de436491b78c6e1d1a8dac7a711061e428d9c8b1078a20263ba8808a3630fc401451af842246b62e183fb0bc546ae3738651071e1cc28d4c0a50511469e0fc85d2a34b0d5c84a482b8f1a224c41551a38aba1c828d0c7290ce6097c3a583598c5e22a444d887086af0d6403a8356a33f0c44119519d8aae1c048cdc6e10e414666177867307520f043a591979002465645388a4a3271bc43a35191870e0f128c7c387014a3d3a0eec387014a066a0edc1db00de07728c6c3d90855) (ReplayFast.packedGroup 6 0x4ea60be857b00e6077a9d3c5230a421bd41ff53a589d2148a9d1c17b06b94e861c58734a73f0c2c19f539d82de056a9cdc2110cc2178a9ccc06f0af54e5e33782c08c4f189c3975395872e1d1a9c9c1db211d4e463448644a71f138427f538d84ce0dd29c5c30b0dad4e2613683baa53b4a7426653878c921b8c39753858126037a9c1c26723f14e06138937f84e6491a9bec08d23a14dee10282a4a6f322843db819aa6ef108425e537587ae0ff29b9c7110cfe1d529b8c65107121cc29b3c1db215918062fd86010c621a0c9169367045d4dbe3bd880d0c214db63f28730a6d704bc1c885030e624da641c88a0a6cf07ac2ee536587a6108a9b1c4e90a3d4d86126822ea6bf05dc1aa535d87221cc29adc3e70ffe016a9acc65d0dde1cfa9abc84511090fde32f83f70bb54d5613682e88f07213c3c153318cba4cc29a9c09101ad4d463b78886a69f09441ae534d823a4d2e0b8815aa6930094212534782fe15e29a2c17f0af54d0e36e86070e3d4d0617282e704d608ca99fc26d06e94cf604880dea67747ec09f51998c96466299cc21106794cde3288730a66b1d943c753338f461db2998c6ef0bb54cbe04880d8a65b1a1c3ad53278b9e4c9627f883910bd4c562c2873ea57f193c39752b58cbe1bd41fd85daa54303d406e528f8cc61d02940c685113148a633185810e7d483e07f81d8a3ef160420051d9823a056a8ebc6df0aba1c728ccc3e50b9d451e2ab871ca1ff03cc06e50efa1de17a48a348a787a6109a44dc7630ed9225602093269127010c992488b8b8643fa444c03323ed220e01991d691031ca48cc487f8e164a023b8c6530ee121e62de931490ef00f495a48758b7a4afa436c255254121ae393928e90c7011c91448598cca483a42bc17723b1173e2dd85ce826300b409845eb8b7a17aa100c02f040107f601781fc83ff00bc0ff41fb805e07ea1f4c03107d10f9e01883e687d700c41f540ab805602aa053c02b014d02a601580a8815b00ac056414f807a053a0a6c03d0299054e01e815282a300f40a8414b807a052a09ac02d0269031601d80c4819300ec06440c78076031a065c03b0195089601f8224844f00fc1134223807e088a09bc02d026d0fb601883ec826700b4099440f8082103a208c04108211036020840c882b010420a44138082104a2f6c5bd0bd91f5644d87d49067226c4194853913621623c0c8a70f01211645388628fe7229c3f9476990ea1da23e5c8750f951e2e43a878a903f21d4435479390ea1e4a40ec875103d1d9e44187669027220c40947c991061f223d3c8830f4d1e76441879c9017220c40e47fb90161fea3f8c80b0fe11ee640587b89073215c41c482990ae20a23dbc8570f6d18be43b862e87a321dc1e84835911622223f6c88b0fd9205e44588348fff1ffc40b48318ffe2112411c7ff106120463ff8822901b214c43647e790a61f9a3e6c8530f991f0642987c08ecb22543b247d1912a20423b1c8930ec51f1644987c48d832204360478390fe1b023c0c8790d810f4640683d084c31f44130405b8f06016a3bdc78100b51de63bd805a8edb1de402d400d8eda00323b4c76900191dae3b5800c8ecf1d9c00647658eca0032995c3e50c961ba423b809d055607dc2e9472f8e4e1cba39ac7270e6915fe395857e8ba316ec2e845d38b76174a8e3c653238d4c460249310a627012498952af808a4aba941c04325054b262e292c8a5f3134c97c52f38cb24bca94ac263252949b6343926ca407091c90140b381f202ca916c5c3245948060249200a43f099c90f52118d124842925c045249547be12391eea3c300d48f051df849a477a8f1c03523c508be023822e8463011c1184233808e08ca11bc047046d109e024842688570124215442580921092211c049084510a60248428a31b01248c64235808e08d210ac0370429467e023919e817300cc05c40b5806602d20fac5c903e90f7e2e383de828700d40a14141806a050209fc035027d036e02180da81bf010c06f46038b8a180a412c03510490576022815c82bf01140af4163808a058a0b0c04502c1037602180dc81af010c06b40d98086036205bc033016d02ee01980ba82b701140ad4145806a05122eec5c30bb917862e185e08c03171430045ff8b8a17fa2fec5c50bf917ee2e285fa842700dc109421b806e086a10bc037042d086601b821887ff00e41ff43fd80720ff2201c0390805100601c8400880b00e420251ab8e4e46aa2efc5c30bbd178e2e185e2a61f010c98753078e4e4c1a96bc65b25ad21be023886ea16f00e485b4f6184fa09e47b053298c921b8c91d47638ec60032993c0ed08624af2992c0d701264c8e04a8644a643016c098879b0ef54c7e21385c707b61b5a98ec6d7024e4c5a98dc64104e609c436b931989de13c401453178c8218fc04d921aa1f3459c2f490f8a62b19ac2f6530f81ea12cc987531389624c461ec8424a61f025406c530d8086011c171530b8c9a07e41415309a61216842c98b62a613371c2d68b6ca60f1cac3948ddca60b01242a350ff8b92190410b82a69f933f2415a90fea60713a429253018b3a164c6aa52ff88d2034c04d52fd82fa078297dc17f06a9130e33d84c2a5f319ec23084c0a5ef412c80f81a31f514bd600b8019031d4bce33d84d30d594bc633d84d70d594bbe2de866f0e1a)) (q (ReplayFast.packedGroup 6 0x1c72ab2c421282255742a78603255e0934ab1c023045d55860b88160aabf4d443904845908a225aaaec4210e2a1512aadc6610551479e2e291e6a35b1bd48d655598ebe1d02a8ec64d03f25472aabc8530ba128ce1d29214945b0e2432895312aae28e41d2923914661b5c38a8a2b0b4a28b2aabc3890ca254c436b86fb0e2628ac51a8731113a20d43908557145d55561278302aaa728bc3af9529aa5228e2aa8ca392a9f54a4517554d8e3a17ae9ab85eaaa971fb441a887d063613e439055498c2a19dc35355478cf22262aa2c7770fa5550ea359214aa83524418393b6aa7f4b04426553d88ee20a442f553b889e1012a9ac3070f0154c651795352a6154e642788a10e6954d6a9a8a34aa6f1d7c39f55358dc2288c1cb86dd146254a451c95338ebe4712a98ca370db628d2a97c605256954b61d28a24aa5707ac11755298b2628b2a93c70314494dfe36a94ff26fe0dea8d7c667235d5496367833caa470fec32f85e3066a149aa90c30b23760cf40bb8140aa3f1b3c1bd551d8ba2214c38f551b89d215e2429c853110d54660be920eaa2f465490a548d8b3252329eac66127a95456372872e82ab008c00e815528e15126213842323da5122a89c15f2a23048408f86d6aa1f022407791d1016a527406b950d88c21a24a6b550b881a54264088796aa0f03c40dc81d6aa0b144ca7e47c58f8a1db2a81c4fd2a03041c09a44a38c6218ec24e449b894618d424d4497892e120c32254ff862209c41bd54fd82ea0502a7dc7c1102953e62f48224a9ef19842ee47cf8bd2089420988110f9d1f163d187c50296088c0d082af01ad53d631b8643093d53ce0bd80f124e51a3634b868d0c8953c63c387d101560fb413a85cb043553be30f85e329db195430f54eb8dee178aa74c8110f551f9e33f875c8ef71dec3f382f495cf2b9c2cf8ae70b2e2baaa73c07900ea15e2a72c14b0012088a573cc190b362b9aa71c17b03c153862248428a9bf1b0c3668522a9bb05f4a6a94db80e60782a6cc68707721d6a5e6c6310c76127a5e2cbcd0aba155c5e24bcd979a154c5ec54d78cce4ffaa6ac17d0af1534e03b81e0a9a353442c785971835534661785911831533e0bf835ca99b047495754cb81ee4bf2a64c5130af5531e1c28730a98b18d432182a4a98719943798746891f11f42478644a983175c20054bf82461b5aa5ec107026552ee36b81ef83de085aa5cc53d0af152de123822ea96b14540a054b38262000c05354b18a7a057aa57c0710c3d52b608b8140a95704240c88132a953313c2d48c3ca94f022c05a54a5812e063aa51c07f018e02a43c3878ea943144c0a0549f80de15e2a4ec08901de0362a4dc08d01f602d2a4cd31928e215140ac915ca92f093c10b5495a47a5122a49c251042952461838318a4e700e4939548f89fe20cc443548d8b2630baa45c6f9248e1492a44c5990b4a3702a43c621242950fea1f83c0a90b216c2e7548381ca41eaa40c17706560d7aa3fc087018d51f60738f9c901b05dc1a146138ef62034309547b80ee01e41ae546f80e251baa3cc07100de0d7aa3bc4e509c23602a3ac6ff0db61c7c446888710ce1dbc2f586210e611f760b8835c85830bbc16087dd078151ce9a88732a8e34c642a4536b8dce4daa90ec705246e487443a546f80de0d72a36c07706b9229e22188a6a8d720d4455546983c607eaa33c297042936de72583171d4d36766db8d9d1b4d519616780f30605518e185938986f64e241bb54618726517e3288734a8bb099ca2b9422a8b705e40a2545984ce0de2a2bc6c906f551563f28734833f02940cf545386260deaa28c7e50e65513e07b80baa89b05bc0b0544b8f361e92a24c6810c89511e045818ea88b068c7d154438fda0c6aa20c6f3072e0c2c3a0863706f550fe3ea8802a87b0c1ca1dc12f063550e642a93eea86f1b6c399543587261b9499b54338c964fe2a18c26d06f950be22e8476a85b04bc28147b3908e1ecaa15c18306f550a609284f30042063a9d6c3b52759509e1ab9086a84b4c6c1ba54238cca0e643a052a5a54a02aaa10c64f0e69507e1c59406a83b04740ae540f8d12503aa0dc3a724a15066183834ea82f1bcca0ac6650e81504e37c86d6a7eb0c2c9fa54118d02503e38a84210bf550360fc86eb0ba1502e183887ca813192439754078dca1cca9d8c6f30e8149a69d892690e81501637f887ca807098c154540184c60b929ffc2630c894ff60fc8318a7f71a1c1da875ca7f30f942e953f784220d0a9fac21123914fce185931b23f14fc63b78730a7df0e141e153ed86d21b5a9f4d3e921594fae1c590a4a7d30d9482653e7a47a191299cc6f726714ebe98d837a8eb31d643ad86cf275d4f962e287150dad4f8e23093778d024dda9f0c6f70bb54f7e110834ca7bb022401453db8aae1c829aec6e726b94f660b6815aa7af0c2c1bd53d5842217729e9c221057d4f4638a85fca50f4a1c1a653cf8b7a1c3443e53cd86160dda9e5c27306f14f2630285fca35f1bd48d753c787221b9c39953c58f02225a9e1c07900ea15ea9e0c3d30a494efe36d92bea77b190c15453bb82e605829dcc0f709394ede3f886c0a76b092c11a53b380e201d40ec52698c6218dc93453b18d861b243ab93af8c7a0dd29d6c68704da49a287bc22121ed4eae03983fea4471d443a7922323d1) (q (ReplayFast.packedGroup 6 0x11c4055561993ea27ec2d48a06ac2f03bc8e8561589d2153a952c03301ee01ea266c43701ce11c403f92a50999584e25984b70c89584621783cd081a0f9c3e8881aac1f1a143ae54c38db61cc225dc709074a46cc90a44b98736530a169c4b909761912164c2c905a61912b06c5310299582e07d847d011e02dab04c4490bee4c422eac5d50689089e3e68226ac0f009c10b56058e7a1d82b01c02101b552860bc94a0ac0301bc03985768f07043408787830afd57fe04982c901b5470e08091c2abfb112c242851907f957ee04380c4abf30ccc28d95a4abef1bcc3778216abeb0a9415580f9016957ce048921aabe336dc77f54978c82525a720ce9b1da20c5c72054978556525c15455eb8a2657a2966c167020e052a85bd0b71e1a10dc78e4e979d2e4b347535469862e51a2aebc0ef0112035aaa9c03700660aaa63cc6410da6170c2e486c505520a94acc95ea9117020405340ad815a1994362888b18f21d1caeb86410da6554ca64833f292e0aac07c92fd1cfd525e2e185c9292d53260bc94c8abdf01dca6d55ed81da039471a4c798b8e170c33286c511161d1c63c91f72aa701dc03980ad2aa547de8fb83feabd70cfc10b55e982da04540a04c79815a1994362888b0da2190463c85251cfe57940ba91ff0551568e07e8edb82ea078263cd5d7015a1994362888b0e821b4c2e185c90d420bfc1808e7f03c205d419f82171da23b6c76a8e411dca3a6c27e95a3062e31e2aebc0ad0cca222c32082a92bae39fcaf2c17501ee0782af1c07504160512aebc6650c82222c15280ad0d8a1b4c2e185c9067e085c03880752aa7078473f40ad815a51b62e285c304b251b430f40ad8cca190444585c50b92575c056546b891a02d2056c6650c82222c36287470e82578c74280ad0c7239e4a3586a5091a03ec1528e7b294e02d4acf832f1cd2022471d8e2905c6064c15a9552a8d7199444586c5015a18e436986ab04aa0a5c406c357101a0d7274bc243047e3a5a95bc031005e3a8285bc43f08763c1a09bd46b246d02b633286c511161d0432095e30c7e0aac154959f065e1a94056849d2bc902b62e486651116190415582510b8a1b143a387412bc60aa417c82312b3e0c54352832f0b86171c13a813708da1604200842d089a3a147498e091c763a3473c8e8f0056065c07580ad007e08fc0b592b6826f170c2e390b7080610b422684f51d0a3a4c7048e3b1d1a39e4747802b032e03ac01f823f02d604dc3bc55e78efa1de43c494b38f3652ca09bc79b026d57962e185c51d0a3a4c7048e3b1d1a3a240cb847114de29ae536860714d5578e0bd81e101fa03dc1544d738a32124c2014d6f9ade35caaf0c01700be02d2aefc32f2b3d57760bb95db84aa0d72aecc08901b5575e8588232abab3a3c2db8e8c9c8f1ea40a64e399c8e14c471c55d380ee01e41af55d182de573e0df81d6ab9b05d40a255cb9a0e34143038d02ab9305a429795c7829a4ae42b455c5822e050aae1c0e324dd562e0b6958aab831cf477055bf8b86171412c861f00ee0d7aacfc5c30b92567aadec73d1e4d56ee00e80b4ab73173474455b78e7a3a526b8c041007a397a6b7c5c30b8a35c43038d6eab631b2c368854891170e6c33295b111163b8439e8ee8ab6b115430f55b3819a1302ad8ce950e7a3a42ad7c5c30b92094c10b53278c960f949934f259e1e13f479252db8b86171c287840091771c341d092ef04424b6a45cc8b9117601eaad6c4852b57112c1ff55a985fe096435453cf89ca4f3aaccc0352b31569e033806903c156960bb8144ab473a6c2e68ed49117222c0bd806703c1568607d84dcab3f094410b559d8dd6173418c52b38e923534959488b9116538aacdc2f90d510d5612c8354ab33045c045921a911701c407e80f71115565e03881e0ab2b144ca2d55938ebe499aac8c6ef0e8d4f5637b93d48eff1dfc2b4558f8c6218dc172558d8cc2176aa58c1732961562e08a813eab130f4c20055878a82150c36b5585849608caac1c11502da057aac0c1eb042548a63789228aaff03e48e850e185764382abec217068a094c2fe5551862209c41ba553182ea04faa94c60326c217ea9dcc5e304a6176a51bc667055528d60bc91e2945b03e4080849c945703fc9dc4a2581e24d4a511c69d0d2619124f6c9ed2aa1282607e92fc93db288c51595310cf228bc512870f13da48d41db86c30d9e1b343659253146a1d7c2ab8a370e4228b44438a090ede099c1ba952786fe1cca4f6ca2f13da166c5154a23944628baa04c259147305ec1af4a23944654a2518c46109a64dda511ca39146e54c433c8713246a1d740ed8a2f146a549cabe957f070a0e245118a090616099c1bd95810e42221c51c8a372afe0e14511838914121c4c33c875d145e48d451a957d0cb6099c1cf95272a62076c185837b2b021c844488809078e0bac152821114621dbca0455818aa2157451484e9282615249a68e7eaaff28e451b87130cf21d7491a957d073e076c74283c3210a200c1ab876f0616504ca038a28aafb0e7ca98837f2a9f0f0c401876f0e6528e6aa78a392af71d7caa3557984a2086aabbc5c50e2a504aabac5250926148aab9c7930f6155c632b956f872e4ec2a09c4e928251ac60fc95408d5f1ac431886ae90ff16f443f556d8d0a48d2ab5c7010aae55a63979567a6a2) (ReplayFast.packedGroup 6 0x3bcb2554b582f252d2b16c44f2c5959f6126967cae331c4c9fd54978c66525a43fc66d10fd552632a9548a8bb0e64a2e5467849e519aa41c0e7290551f6076947c90f31c1443c487782ce21da43ac70510e921661338858a45f19e49174857806a215ab0bc0892c2d5c560ba94acab13110cac455d981de576296dc44d25b51f9e38887e6a7371bdc9cd536588864d92989c4452625480e0f59202a403110c90051ef806e47bab87c68901aa0ba2b6dc7112a510d662de8359246d535e18796da946f08449cd8493146d4fd6a6b8481054d4ec617c940287ef186c1fb464787364ec2312c62515164fd46c5970f0cf2099cb8a8d890c92193c6c18d01114a5c6c323839504224e6c2408a368c8f5c549fa8d8b0cf218946c48a8b2e1e31dc6c386e70c92360c452864f1a02099c3239718ae3719246c188a50c9e340413386470db21bdc6c38c772e334f1c44e88a3101232ec41a87ed0e06524438f81f70c0a177c24082a72e2f0bac1e457158c4a099c54593f51b165c3c32383990ebe1d0494286f3076e5c4e1ab971183b64212b87c38b0706362463b970d8de65c263af9422a7eb2a2c31293f506fe0e2c1c18d8918ee099c05697090616191c4be8d012392192c1088d82ae1759ac2fd53f58c4a1884323897d2e1e3404327864b1b12360c1cc970d1b0e1bf490a88ab11621fb4404970b27ea31dab87c62504ce5c3c6c486491b06170cb84570f8c4a099c0569709adaa5c22b86c3a519755c2e13386470dc20f0417582a503ee524465d4625979219446c486250ebe361c6c586fd15160e1cb858881184d5c2e6bb8bc90ca23624312875f1b1619346c185c30ca6340413696d50b5234e2312cbc90c9a360c3288d890dde194c680864726b247146bb970d1b0a5c2c6c5970f090a18942ed570fae16362c33c86471792194c680864d1b0619446c486ef26b25c346c291c50b861a9c302970f08fe19141368c27072e31dc45d8cbaae1f2f243298d010ca236243268d8326b21bbc6bb91c50c8e5c346c2970b1b1619e435386258c0a361c2f181f70dfe0dfc3128623072e31dc65d86e11176550461384e5076a5b3c6b6570bae165c26b848d38ae1b1854aa484850bb55c2e5e486531a0219346c185c30c8e19ec97984d308c25b54353826d0c3a0c0c07984c0ae1316a46bb529784aa4a5ab83c24f04255c1629f815eae0721ec3fa834c866705dc0a283332c795a9e1fe96a7080153ee07d80ba87db10ec2e680b523a211b413a83ed29f657fab41c44f2d051476286851d0dad5c0601e81690ef94f8610993e1042957fe11f85cd03c607f2991c0f301b657fc99156ff8bee1092b7ec24d0bea187ab7dc67b0d565be631a84c0adef196c35556f581f25ad2b79c0f326a520ae41584caade318f432184c4addf03fc0f056ed81f61234a5356eb8116529c90b91d0add318c431e82a4adcf03fc97e56e581ea036ab54c0fb2d51470e12b91c2812f026404b8644adc71214287966aadc31bd4b5656df813211aab4cc0fb2d315b769168232adb70c3401456d9804e0852a5bc1eb296d5b5e07a84dcadab19ec23096d38cb21912a95d1ef03d654ac91394d6ada3193c22e8472a53f05bc94f56cf8e2643aab66c38525da4d449a156cb8cb2118497c82c92d9303cc44956c788b611cab62d35d060e4f12b61c44508495b060ba81d6a93f148428f86f923c50b9e039949e85bf0b9c31e82deab231974ac856bfa3f21bcc8db56bd840e07d2b5dc5c70b861002b5cc0f1265d5ade07b96b581164742b26c437079a129cb2654bd82ce52f2b59c1412aee04fab58d26f108615aab57c3fd2cd60f5425e56ad8caa1772b55c6550bbd5aa624480b6a97f036406b84a5055e1f3a092c125297d59eeb3d9076a35b197c8d6567bacf6565e03a9596ad4f197c2ee56a585221912b2fc3cd2cbd5a8e24780b4ad4314ac2bc569f888e01eab14c0872c515a760d49628acf759ec883569b9022016ab4cc48901695a5e0d081daa8d703eca355695895a031ab49c4f50af55a460bf8354ad1f12141fe42ad82fa15ea151c2a30c6e0ab2b46c4550af552e60b994b8a917007400c80110046522ab45c52b0ae1053e0a794e908215a2618a8134ad0f05f495245f18be219f41185685862a0d5ab41c5d70c3d5a060dc950eacff19542ed567d8bee08cab3dd3a320ed598e0c89662acf3113c20056778892109ab3ac4550af159ce109958d042d59c624980b48aef05fc22a8576acdf03dc05a566d81ee4742b35c3d308860ff2b34c48909b9599e2268572accb03ac23880a8acc7020405456618e26583ab2fc4310819597612c807aacb705f4b2cc0f103bd595e0718471095a528aa0ec1b72839595603f80e3018d594ea88815caca304740af564f811203bc05a564d8a6a1032b25d49d07665762b24c25323b923c647888ef00f5591e342875aac8b11442bc56438116220ab20c117294158fe008801900f558f68fd8140ac770cc419086d6a9671e1ca59563989d215eab1bd47925f958d61ea83fea6b701041e6935aac67096430f563186564782b17c08d011e1912b16c5d707fd530622794c0ac570aec0625581848e5602b14c4a9018d589e0d182b5018958960388079016e00841fe5623834651fab10c1bd2a1d587e1e685e9081d58760e39352a96b045ca5a561b80fe)))) (q (q (ReplayFast.packedGroup 6 0x1d72bd5c1a72f5561d63818720a68b574c9a25873860e5ddac38c05f005161be0f582a6b02f04bcc0b586d86ae44dabffc89d106a5e12bfec65126e20bbc12f97fd113d50162de9404a9d70844a7597ff27ed61ae40b86e50e4e16ec8cc83e510fa1c6427f58698fe2228ac33c3a124e9619633e83ba8163118433d8659097a4be4ac480b10939618e1c2838b14996186b0b84beb0bf1b142e1974e816302bc05880d6b0bb09ec83257d384be0bbcbe9585bac5e02e2906c897108e5e9c271889d102e227c413920d285d6166b3585dab0af2ee41778c16b0ab02947bd83651efd614eb8f83c10c0a0bac35558518dca0e2c399984f91462024c0e584d84ce0e72c25c3a112c561261be837906160e72c23c65f093961162e683e8b08733641d08c44b07f60fc855584183223d5ac1fc365214160f61dd9382b07709b41d98378b0730c2cbaa583783065faac1ac8970e6560ce22d862eb06319d4317582f808e012430147cb8c860a9a111c2230f961ea2c16c1f703e960ae40483c2a1ef0e8487b5829b04a2274399582787466072c12c703060e552ac11c18503315e26343926127f6060c3659788b043060cbd8581f83064982c0ec38b0785606e01680310a05606609797f4b02f0d5c7fd95cd2121605603795bab01747ec0a1426fb0165242135c26f04d600a2c09d465039960469138498b01f19dcb7b580d814a3deac05c85d0ba5602676f954a9fff04bc7ff58078b7a19b43175805804e0fc49dc57858dbe5e12bf8c6df2fe1600e200849ab00306ec0eb57ff87c204a428146bd8d7a0c6abfec7d9050d5feebd387b303395fe6a3c95a5239e3fa27ffd1372b4a3ffabfbd1072f2e3db2bfad0572b8a3feabf9d75f191d5dc613197712802480c152520d8322140a2f6c2bf241a17b2bf8c5bd0dfe5d7ab9bc30d2e6d5fbe33f87110bf95fb612e862eaa971b7caa543fd889a0ff2bf5c4e308be15fab9bc2652e6d5f9631a864305554fd613197990cce098c2e1939b04224fd2bccc5c30cc24e6cbcc97e4afd308b40fa57e7843a17f2bf1d4eb2fc61772bf2d39b27aa5f8e22783fcafc3118424f53f78dee4fdabefc22d2fad5f7631a86aaafb711642bf57d9afa249f2a05c70328155f5e38a92c8afab51e48e757d3814a194c14357d180ea01bc18157cf84aa5f36a378302af97194c31757c984aa0c0abe3c20505555f16433972aaf8740740d88fa6af833e840d89012af7f065c85043d587aa11aabc0c6ed025e0e0cbc057bd9f5206c480f57bba02206c47cf57b9a082069c80857b782ee52b2bdac38316095ece0c99040af63099c185839506f54e0e1ca9382af5f473c03893a2af5b0ed41368378a36301c43ee44958dee46c2240c481092a1912a18c3b528615eae3fa834eaf5316f438682212e0554fe37483e52a7e5e9e27197a2af4b4b04413932aaf4711742bf57a1ac5e02d2bcfd49114c55e76afa808b055554fea9f85d2af3713d42c5579987aa1912bcbc0f901755e564048890a36f46dc1bd578baf160e1c1c18b9ca363197c2ed91b10bb95e4e1048028a44b0084912579187aa0ff2bc7c3b32e915e3681f81951e955e2e526838114415e262bf84590c895e1e0c2904a8bc317742f0844307a6197c1fe57858e02155439057838c0a07dc2ee578186360f0c3f58802aeff3fec82b81911ee9107e024841f00515df607d96b4aef7155485f45eb8bd61c7abbcc17302b95dde7718edf0f015dd60a18ffaaee70264045849ea287453c7fd84fd22855dc6154964f05bd5dbe271857ea8030aa4b279400aedb011402181d2aed701bc06d43dd87ba13cabb4cddb1ace168c6de528385c24a0c1745767ab0217d42ee5765a3ea4abc2a7576386225c8c1be576195ee0e8458d56a7804a5a9abafc72b09c621eabaec35d06815d6e03a824b02820d028d8c20923614ee62f193b904255d6617c9210aeaf196433d846125f212f4b0b95890939496e344925aaeab09b41d9837caea7118432c92f92c2e127aba8c08b01715d3e185974f022e46eca49833eae9f0c2ca90821500ea09440a0833eae9b196c356574b869a0afc3f187f8aa4b1b0ca92537b84ca4deaba4c26d23f15d1e06684c2ae8b04540ae5743aac205840b6833eae8319f417c865b0d520a9430281f72e7f192437185d0ae7b1bf436d880310021dbc8ca94870e615cee01b806b006a01a41ae833aae73203419e56db804e0f6cb6d5737840a07d2b9ac65b2e67099c1525731ae4653fab97c38105de097c985572d874244ba943c221250e5cae30392eeae5319f413182f90cb60b841a282a4ae4f098c32d8644ae4b11242115723803e008c0c75721803e0994afa4f5f814a0e347af52858cca099c942536da6da4852b8fc7030e3d1e0e2738782a92b1714a4a43598e520d629adc42f26b531e63198c788f9f10d43e7551d8dd6547298fc049263d28de37b8a36a71f1b949c7569d81ce5a72b13c0872c4d05560348154a7b304549ec55238dee548ab6dc67f2db54a7e022929eac53039cb14561f8876587a2f8c24d0be158360b4960cac37039cb0d5469847651a2ad4c65b2b51528e07194a2ae3b05d490754f384b253caa81c1692a0553e611f94f8a6871bfc9a143d18b7e0f42b82c1732e095a0e1299682adff1124b7f56bf872e5afab8dc17d2c89522e09d948aac97) (q (ReplayFast.packedGroup 6 0xd1c1a48b6f220a40ec125815706b963e66f8981d156963de1cf83a12e92313ac7ac67b09a61aaa815c4e30dfa1ca436f975f2e06221c10e902b2e3d63ae37e98eb148563ce06a92f8b1e319cc90a586189a66184c5a58dd8ce66372a8bd517112d63be1c58732b1db290c5ca8c0131422202c75c9ed31ce285ac74c5ad1601639e1c08880a87f30f46448dc117be0e04b9782ef287d639691b97f11151638e1c38880b1ab6354c70d8e10b6a16b46a758e19b9216ac6b058df83a6073c04880dab1bb19c460e58db99123264c6cc5a918dd635ec6b8c9707022fc2c6bc38507122e52a28c67307520e2ca289214b1ab2dbc5ae85a91669634e33e9262b1a345bc8b284fd2001633e328838926d95c9e33e9726b19b11342bd58c98a92151c2778424b18f092418156cbad964bca135c5490a8e1b4427884ef009209aac5dc12f309b455cad29008afff325ca058ce09dbb2c04a058b10918b552c44e42c1918a19e416097ff1dba1cac2719547318213d42b883570dbe2d4458089fd162215541c1943d1db254d43f44edd86ae1b7c27a98bb1542322466785711b360e0ca1e84e10aaa1fa476c8edd2a695ffe160984d118a196433c956f31822db2815c60525910b06c2688c50cb219e40d098c7319a5ffcab78357319e0b04269846125e61a9c81598c9244a5bcc25f98d1251659dac68c65906e20d94b6a86c50e8140ae27a85710342060c0c2945d152a2964be885550292058481542c1aade1d543ad86c3073e1d041b298c9030a0b0453d58cf918a49b2bffc1db09ea5ffac66c1a103b613d42b88dc71b3655bc2aa98cb86ae423ac64c1a103b60d5c82058c7918a551a160c183030a51744f68a43142e0e0433a80c304be0b02aa7c38b0746553ac61c855078561364628679309a551cc6158c586ae455ac61c4f50ae21cb42c3918b0aaa2d44c60c3b70eb562f60ed90c4b1630e2c1c28a42b09b23140d081db09ea1cb4bc3c58721895dee7e281b120612316462875f0cf25dec5b698b71b5a155427a8571076e161c6e3917519c2168c1d08d5f24ba3132bbdc75f118a2acc27a81a12f0e325c09781db0b0e5deabc3c1a103b61d7c46284f52f0e5ffe2b88dad0aaa5fe62c390beaf0f231418587130342076c3af8ab3137e26f432c867909ea161c6e397871d225c8c04b9319031e4e2c08e81170dee3fa4bfc837f070e065cc448bf11eae02c4a4e97bcaff360fc1d18ce0af1361341be48c58dbe2314bc497f907161ccc44e87ed106a5e14640943d19895fe636f8a43152a0e14bff8732af13231433c9789316e1b7c4fe8b0107164f1c44e87ed287a2c42bc4c8c509ea1d7c2c386590cf21b7c0d081db2f12138cbfc838b030a1ccc8508e91112e0e748f488472fb55fe627a875f0b0e2314bc486590cf21b7c52183850e6622744519719106a20244f685ab074e29ec269985314b15e260d081db09ea3224550812f2ef75fe484848c589ea1d7c2c386590dbe2314bbd98b1317a227444b88a3106a211c40498c10716630c1db93832f1263142aa98752ea662cac62ccc517a6619c618578989c609b4bc458c38dbe2d442aa98751621630641a86df152a1554c3a8a58b1631b7c5508d9b07161554399889d106a61d4667577b918a13d43af85870cb219e40d081db3162138cc5e8897108e5dec1c581850afe412c8508e9108b262fe1b58644aef713d42b8875f0b0e5dec54a58b18342076c27a85712ef6366a462c679316e231433c98bb0ebe13d4c5e97191146202444e88350b0e196436f89fd15de0e2c58883a13162614c56a86a5072a099c77d848f055162eec5b8b5c918b1c4c27a875f0b0e19e40d081db317616ac3ae839f118a0614825838b307d231627a875f0b0e231453d975389a65d4ac5ec6df10d61ccc1c588c5142d62ee0d081db15420e2c850839517be62eca0d8c3cb17706840ed83b521560e8c6674fff89ea32247ff8aa0b173185435558b78e2648d2135c26b0c8962d632c84d32fc162ce66285a31965497633c84d324b962c632c86df30ce2bbc1d185ab30a6134c60e58afa6e21cbc3278bb2b15b32a45d98c1531570e24c33548f8dbe523cc3a48c58ebe2acc55098ab14d2231c462865b06160e549c197b1311229641db8183145e5cc4c568aad0b861bdc91158ada70e227c44e889710ce20d4423972b2f0a5fac5578a95146229eac55c6df0c9e1cbcc10c897108e6084bd340b189a602c2c54c4d3314f118424e58a58dbe3464327872f113a20d444f882725825c7c30293d51b824d0c6e194111a9e116c133932ab1471cbc9c3864f1a4520ee9a898748c4f138c424876f2f4e15fc3138d288d7b140441d88390fe2223c35e58a1870e0e0c5ca5333a6660532c4fc3b92c1d61fe1cb987e9e8f065c7a348018fe62002c4ed46f29c5626e20f9528b133125c15446bd8d7a1c82c4bd2fd02fa01cc2bd53b78e060c1c9db943cb12b0e649c658938dbe2e945ca9535060e0e0c3f4943ab123564489b8c9107062ab2c47d8752f2b5e541e4588bb11661d2c46c17d03bd622ea9a8884b1130ed499f55358e0654d2c43c67f0bf54ffe33280ad27fd62163899876b1071bbc32e85e2b10300e401b85e2afc70e8c1e34b098b2a2c22bc9d7932fc561fe1da9748b0fb1c4c2a2587b97d60e04648587987460f0ac3bc6870772) (ReplayFast.packedGroup 6 0x2ecc6949371113a228c41a880924ea62b2b81c349023234ac27a970318d2613cc7bc75f0b0a61cec5d8a68b09f0464b818c6906fe346427186df09ea160c6948733112e32a41ab870330e55c0e08c86df072a0e5c5d98a691a52613c9b85275af0a5c646874349823234ac1a4839f24ea4f263af9268a4eb04641a4927518d213d4c7b5275873e0464ba48c15074232a21a4c1191a32138c3958d2b0dbe13d493a8c6931f21d7c9d691c5182a348c65483570b761c0c183953506925c0c94388851a1e19e410e8d252e3e1c4c9e458f998d263de2c18d2931db0e14c365275823234ac27a98ed0ebe1bcc93a58ed8616622408c8d190dbe34a4c768bb32f62060c3138803303a29a2c76c27526e2228c40498acafdb209c96085bb0c965fb499558e98b0a5642bf2c61528215c2e30a970b0bb554f637986572fc94fe632583e50cae19f417c93ff04c61164a6282a903ee0274a9e93f8b1b313d42c258a18b66366a8b1cd2b09ea564489b8de52ba60f942029162b013195c08c84f50de65f962c28746a6b316149ac553b89ea15c436f940510fa36a42aa8ed89923336ca058c90a87b54ec202844b0d4d49d62c2874292b30f94906495784aa4e8a160d13728de538c85042bf81ee538a08cc11912ae0e041c182c1057e49d44ac8aa1142e099c05696d50b5229ea4abc2bf058249d408c8a433142099c056895692b33264334c3831569046693a8663057e0d5c160943d0e521bf408c83a512b2623cbf28ee91dce44fcc12836311564854334864508c263541d998dcafcb046415f835724ea50f437e83a512b2623c18383990e520b0439e98091156485491b86712ea6353c6a68d5b0e2a5f92c47c399191263a4c7683b331612566a1e8119074a1bf439482bf06ae0b047678959304a20141e149599da232244ac8c0111022e5413396d531b12566768826d12af5b54c6d4119a87a1bf493a82bf06ae13d46308ccf12ae2564c47839914b22e9409788810b5a3024588826d076663dc7fe81432b8a04641be58f784da198c39e867d1dc23fec32295c5251a0df2c58d13f0e7a44f2c47c2bf18c20d5c27a8a5930bf04bc7fb95cd210950f61608dc909c61cac1608ce30e060afc64c830724ea0d5c36f985f156a50f43f495352eee1cf4773585f8582338c15f8c9906ae1b7c76795350fd250f455a57e5860e54ac1d286fd0e521cf481598090c5222ac90a552b874a3b3c8155397b162325c1c18ab28ceb31841c28ce0869313d429585550ae2454a1a3c389070e2aca15fc3470dfa0b0436f84f506920e9493a86630de60e5cb9d8747057e4e5c1c386750b5a617cc4798f70dfa2e143399215115a22ac43388352f0a16a45e98bbf08c219ec2698a31097a2fb42038a37844217ba33ac2bf272e0e1c93a86630de60e5c3a3973b06920d1c1d286fd0dbe26945ef8267015a5ec451b96d51b82353c3389215115620d4b8f9785268618146cd8dc30cee1c5424b81250bfa19d41555397a4ea198c37983970e8e5cec1608349068e0e9437e86df09ea4e5c2d6952b30be623cbf298f784ce02b49c197b1146e5b540c5818d038a6374a909215040a22ac41a98752f0a16a42a88d431ab2151c9a1841f1ab55f961d286fd0dbe2e1433992150b522efc33d84d32fc9623ec1e8ad4b0bf198c37983970e8e5e3c136867d15aa4ffc17c8483055154ae27a82c1068e0d241d29275272e198c1cb86fd0dbe2204a95978f2fb6134cc2f867b2fc9617e91b85a5189228c461857e5915622c441a880930a55f6e2d48c1caa570d1c37e8349110209d493a839709ea0b041d293970b5a0c2cb98938915de617c136952aa72f198c37983970e8e1bf4bed8bdf04ce02b451b96d51b82353c3389215115622c441a880926860f049cb8dc2afb70c2c13a8881187a5e3c13697312712617ca95d6d531a90afe93a8349068e0e9437e86df154254ac4f68673242a22b445588a90fc620d4424971f2f0a5f6c3028a95142e0bbc12f82bf043a0884beb8aaeafb7099c05697b12daa060cbf58a7aaa5749d45508397068e5e3c2d689fca4eb0b0427a87610b0e455ca3794e321890d261a386fd199e29642d68b1106920e5cbc78c09075219cc90a88a9109249d4c718ba4a4eb099c05697b12daa060cbf58cb290b319cc90a88b1101249d21a4c347199e296416084f50ec2161c670838b0b5245c465983952ea50d1e1608ce3156a0d1c1cb885917e60e1cc7b834890b30d1c33186f3072e1d1c1608dc919c627044e186df04ce02b4bd88a372daa060c6f28d612fd6212c41a971f2f0a4d0c3028daf1bd619dc38a9217092e04942fe97e50ceb2164a95434985820d1c33183971b92138c67186df09ea5f6c5f983490cea5e3c6d78c4f0aaa0bbcc4757db868e198c37983970e8e0b046e48267015a5ec451b96d5030637946b097eb1096214441a880926860f046f5939785d619dcc4c467585820d1c33183970de637242718ce3061613d45f983492f1e313c177825f30ce201c40187e3109219d46b092f9146202f49cb8dea8ceb27044e197eb0cea060c15f93af04421c546f54349956a37241858b6f03b65cc49c4818530be0f0c84b880307762124bed98d2868f0b046e48ab509c61cac67187030dbe13d43b08df10b0e63bc8ab8f29113a228c41a887d10125e146d798f90746))) (q (ReplayFast.packedGroup 6 0x6352334c73b06920d641cc826706f20e7c1bd86cf2f620b04a7f86fd02321b7c6448ccf0cd230f4339921511561fdc41a92d50e3e087411086052592370a334c9a50d920e6413386652aa602b427a93f90cd2370239dc34906b20e641338379073e0dec36783050d920b04332811909ea346465498e51a4a40ac64885bb1a450d661a482c10dfa046427a8d2906ae0d642c28bb30e7630540c183652fea44f409783a514b11cee16086fd069234a41ab83591766046427a85851dbe0dfc39d84e30e521b7cc75989331c64edc6044c1589ea09b460a839f074a0df452c8313025e5dd260ad8b10766458a5d9cc61074a623a1accd2906ae1cec271834905821ca408c86df09ea2ecc2d6835903065e9c4258c15031a02e42c298912fea3dd489b864b2a7e065c18b8a42982b0d5c56a8b0107023b3c76e43599a521cec16094ff1ffe2e141ac85a50b522e545d28bd3177e0c1cc728bed1803108438a86812a512e161d283a918110d6616086fd069234a41ab873b176611747ff8653237253fc3a485a506b20c1436798e5170a639cc6d8c8119261a042109528970b0d5c6008c09182a31221acc357170a0dec12e8c0112420e041ac8737227546e676f913723720e041cf91a118013ffe160873b0b5a34a41ab826d06f60de418286cf073e0eccc728b1115aa2c045b48c15870254aa5d9cd2906ae1cec1608119176631a46548c1507020e9489783b30b5a2c8a7c0c3a931e1305637e8bb318d2639c60a4b8586ee0e7c37e8673242a22c440482ef078d0d661bb839f170a248c3298c311b36312433583588e770d2416086fd023213d45ef8d2919120e04c738c3d0b0a32245ef8d1909ea61b455080a5025e471cc268dc10e76170c775c67d06ae616c7ba4d298692046427a8627872e54f21a4c2c10e92046427a85830ec2189c1a4839531890d26313839d06920b043a4876109ea04642c18d2917e23bac5594d298c4e0c2c1bf83491a520b043a4876109ea04642c186fd0dbe193c95f8897108e5e9c0c198bd2eaa3e045d28b85074a19cc9b64f81a57e228c404837f1ffe3ca61d283c28c4f13d408c858305821d243b098c51a520d2427a81190b060b043a487611e521bf436f8f8104ce4e0cbd89275073e060c95f8627115216b490a8b6d0ce65e3c6264f81823213d42c182c10e921d848b88347868e5c0a694c34909ea04642c182c10e921d846e38d291f023224c5d8aa09f0345c41ca8aa117be3bae0528f85289e4312694c38b15410d2616087490ec213d408c85830dbe346469485ad16460d247759171072a61cc6344eeb871629a21a4cd290e921d84c5788a3101232a4c5683a5076645da160c11909ea0b047758349072e161455a981719310d261a48eeb1b921cac160837f02321b7c27a85830ec237c479492bf113e227444b87d9108e5e9c7c08c99304a338a7c0c18306fe0e541858bf3156a5f4c0c28c4f2eaa2dba775c2c1023213d477583970ebe1614c624eeb85820dfc1a481190dbe13d42c18eeb1f02099c1ab8edf1dc64eb433c84e328565e9c0c1926924bd50ae425884f2ffe228495f53ad8dbe371c6448ccf257e4836c12889c9f030b041a4839d1dd70dfc36f83951dd63e045d28bf1142e193c95f920d113a225c1f083e5106a211c5f5971f2f0a5e9c37b860517a606142ed871315aa18c491a4f8186fe04641ca8eeb0dbe194c7c081832f4e189c426884f110e209c45098af156633840529875285e13f4bfd4f8186fe046427a83950616160c36f94311ffe4eb41cf83a1074661244f68aef0c7a09cc05298b7017215c461885551f014eb608c84f50b064eb41859431072a51bcbe494e328560bbc83f542b989a61444f653ada27a49a61db916383b642427ffcce11812296405297fc9dd70c2c36f8dc717be2a8495f80a511425ff43db8c3d2862060c0cd4c918cee5c2a431c665243e1a842ee466986261b3c13382f931a619f4154923d2e16592c43182e285833ffc64882c1023213d42c28c99023219a48b14c919ffe0b041a486df0ebe49a49d691c5073e0d5c7738eeb227650ac271845d287a099c332945d03065e9c426884b2582209c9958c90a87b0d5c08c84f50cf2195ca1e914507ca61eaa15c357023213d4a1f8dc10cca0f9433c943d22893ffec0482c09b371c549d748718b7a19bc11088708ceb195c3a342c18692046436f84f50b060b04a158d9b1ffe0d5c76f913731ae0ef433a8267221a1c0c1d082f924ea4afc6264fff823213d42c182c11b8e32241c28ffea8571d846f88c99070a45c26cdc4f50232160c36f8d9b0e56138c1ab91371dbe44f4c6b8675076e099c3819275257e325cbff8b6d060e212cbaf97ab2f4d49d6271872b113a225c43e8847060a50acbd34d9b9b8e63b464442c189ea04642c183490dbe366c16087611be245c432783890e5e60845f942c19b360d2493a82c1023213d422e86df0cf25c0c13397b10cb65e640c197a7109a213c960882711424cacc518de2ae072fc41c58a16a4eb0d1c160c11909ea160c1604d9b861604641a486df1b92371cc44864f187a1cbc44e88a3106a202466797851b3662ac5ef865b31490d261a481191a5613d493a8c6931ee046469583492e060e7c1bf8d190dbe34a4399889d106a5e14687966119ee16ac9228b22a4eb046436f8395072e) (q (ReplayFast.packedGroup 6 0xd5c36f8ddd15564c1cc778ee7241904b6096876106ae44ecc748385325f0e0c56258e9825a618c650585f991e4dde2c88c70825b0464c2f86bf26ee04b423684f50aba523c1f298e91935617e9bb812d08da1b7c27a83570e060464c518885191e16142719776a6ef04b423686df09ea1c0c18381193146221c3f5894b31d22ae42dd93769db3088455f494b870650ea096c357025a252c76c8118aebf0e043584ed9b146221c18387031db14ddebaf8aaa9db3157436f84f515565d7cbf885910b763b6455f8a8515725f942b8494b825a29324a3c46109a61262096c6df06ae617c6358947129604642ae98a3111a221c447889110ce20cc3b988090b72131c64784e30b22163c2ca948f0a0231c46438b07086e04b4230925b26ee300c64e83a125de182c1e382f32539617e27a838330bd64b6185826d2f1e0dec04b818eb25702e4ba8827306f564a6037813eb24f099c05683990cae487cafa82ab324b1a44b175923877647e2c90c41d0e2d1da63b487b1030d647e32c97550da64a34c69591d84da479abd5d1ab071e07e4bd5889ca4d7134c33d926aa72309b49c8573fae7e216c9c358118cae16042ba9229256a46b41fd95230d3e08242769810b2374254c8cd0850e7a4242c8bcabf2fae2a7ac04c67d04c60be4c0482a88003571c000877eb22b1814c3959138aae61d2c88d2132b0217f2c87d35125d94c36326930cafa70e1cbe9584588766112c02c65f30095d8e1389762ad3b021cb4e562781ca589a0aac06102a961ee32a987aa8671ba4a19590d8dca4afac54c659315146663749198a50b0e6494254f3808653ca8eed1dd00f6010c26147c5807e1f12b62c6e72d8952fe11f94beb1af181cc6b9342b21719948c9540d8c2a4ad2429c64d0c0e50344299342a7eb19f417c93f4b21308e411259078d86564ac82c45109b9621e3889886b207585c45398a8b203134c25e58ff8aba462a2f0d4b70bc163f60f8823689c3138c2708da4b1cb63949c358818cba6202c7dc3e52d8d63e630a85deb1ef01bc26e58e58c0e63929ccc073273163b606a91c0ad8f1324b6358eb814a3dfac4cc6570cfa02b425c82f904c60e6cc4c58e5a6a2475a422d387108a5caa9abd35723ad606638a9818b1bb1104ae358db9a6e164c69c58d790a66132c62cd890b2635fac5dd8a3023162e66bb85571ad562be1e983feb15b1bd4ac658a58d9e1522c51c6df0aba61d2c49c6052b37196c33e959ab12319f435451a38e06363c36f91a2b11f0334081587b8cee62e29dbc887110a1dbc8ca93b6a7cf19ec9f355c782d2571ac28c6f90a3e148c1fa9850b067193cc1958738dc25c7ab90c2052e4161862268526b0b312d42a357758cee5dd2c28c13d00f550061319400b09f0f84293584d8dba192c2e846478cca191a0fec1e303f960c6131867d05f20b82c12c5490e2a48020fec7cd0f8208949a181fcb043157408c58198842153ac0bc6350c761aa2c04d64f05c55ffe38a86830bf917fe33b85fe8833185c38a8677083217ea184c5c106121e02bfdc6d503e9556e133955aafeb099c1814bb38caa1bdc5d9462389c6188aa1fc461287d4ffe34493feafcf1f949c357db86f61b4cb6a543d8e2a1854964487b823e058a397c65b0d5118a633b943c8c4721ec31186292a2e1cbabe5c67f0e225f9abd5c7ed06315e6620f8602a95f01cca57579386160d0c08b9520a78b16ec9e29386af03106c1ef57678d865d9abbac6550c2a5dd2a21d44311395dd6c2c85feaa7704bc3c0953aaeaf153c0b9968c9923195c3778c90ae8b54440b1574182ae5a32b85c2df049a4d02a1ec65528795c0e8e682e0aa7f57140a1831306ed54d67739534aa7b0e5c8fc86372add54ee3f4831aaa6f116cbe5552b8e2a1084aae94cd0a9d54a6126823490f71c9c43d887d115222749db428184ee0a0431754eb8de60e5c9f9549589a65d5aa43c08b2cdd50fe33d84d330c2562424c543d8c2a1aa2a15c45f30614fe631e82a8a7a7196c15353b7a90e1cba9d6c3f107bd4cae32d82a8a61b181ca0652758b4a2d42934c0f101b146e639e9132a2c70be4bb8514384c65d02815c6ef0bb93ffe38986d69dbb46d40634d298cae54da649c6fd31cd318601c803522852ecec4097929247153c2239310915f097c17793d28e7746543e946698dfa3e021acc037006a0d0a1a4c85531550b060b697448233046436f84f505821bf41a483590732099c332866903061cec5d9845d2f4e2134425884f2582209c41a88af2656324c1d2971f242a48dcbc286050ce6248cc6e8c49282230c2491c4f502320d241ac83990cd20b0439d8bb30b5a060cbd3884d104e1994133845d25824cac64983a5109e22bc425881709c61b7c6308922992763a466d492386ae1bf43949215124618a41d98edc98c30c2ca75978f16cd2ece6678d2919120c1c16083a52f022a82491c58522791cee334818306b20d2408c84f50b0a29a425c8357303231a2334c35906920e6413386652aa602b416086fd0e921ca408c86df09ea5ec4a7f837b06f20d5c36483050d9e1b54189839f0e7619a4271845d31ca16942d48bb3124619cc90a88ad11565fb441a87210aa2318433b8c912a5235642108d9c98c31fdc66e953b069e30560a385489247248cbed949518912ece13382f931a619f41d9930d247a) (ReplayFast.packedGroup 6 0x1bdc1788c550db237dcc1a8709074a1be437b82f11b1a1b2442391950e964854629862b1b9a5dbc2d681832eaa2dca2b0cc550db21cca178c6f705e21be436c8c550ac230a465e83490bca2f2a1a4c34926e1179637c82f10dee17946c88c55197a1b649c183b7168e553c54645e58df20bc437b8561185232f462a87030db2514454645618df21bdc1788cbd1af21bdc17886f90ac22d1c2b185ad1b21158e36193fa8ac30bc462a86f70df21b0c2b098771b211586bc7837f074a5cf41e082eb0b52484469d42f185e2046437e8dca85e30bc408c43c7a8225574ba0981885e30f1c178867f0d8648d41e382f10cfe1bdc36386c327f615842ca85910b1e2cdcab28b528ac32a8c17842f38d025592178c6f719d6223c1cf89cb139e0f1c2f28c550db22c4c1d98c57157263bc1c5889d114620d4404971f30ea0f042b0856305e60bc49b74b1398aa1bdc36c8b1296bf5e9c904990c911f315437b86d9111e2c4e5bb8ab931de228c404982719d5223e62a86f715721bcc37c86d90d921b149c18bf926e20e4c44b88470ec2223c19c8b132eaa09b40c18dd12f4e5fac69696d51ac52c4e55c8bf926e2225c423889f072619443938c572ffa02743ec8ab917f2315cbe98d2d04be37445898d632fd650ac0c88e4c9627161cc5a488f86ee45c40c1858b1ba25faca4a8d62878f04646728c5118aa1bdc3618aa30232157433c85950a9a0e7c9288b1331462234443888f1122219c3b78773101264342dc83c7176a131c17586ab0c0a4bbc91a8b70962748d45894aa38cf2315437b86d90d862a8c91a8b5e95473344aa78aa298a3314408c51a390aa609a6fcc4530c3d37d632c98d29b9f5cf41e14c5198a233966e78ce4976b196432d8bb49b9f1b6462a86ff0dee372c67598a3110e1dbcc778ab89b9731542c986f70db233446c7d8a3074a4eda672c6f71be6164c6e54c518dee373c6288ce531464d446c74dcf8db2157437f955f0db231546c798ef13d9363e62a86d90e660dfc364988898ab1bdc3798df50df2363c08c8c5516ea16546e74c558dee1bcc62a8df919d31b0c9214c558dee1bcc6fa86f91b1e046437e993918aa3e044558835234633a2c9cc6f70de637d437c8d8f023264e42d08b74b2731bdc379874919d20eccbc78761065a64de1d2913eb26b09dc23b5933888e109ac98c6f52f055976229965cb2171b8438f58e98aae466ac61c587093162ee0be807b088e114426147e58fca3e02519c7091465617e35586af0cae1d82162c24903e20b1411754e58f4e1f24a72582980fe0312bfbc2992de95b2607996c90cf60372bf9c44d0072010c0799296afe344a47fa84fd22415e0e37087ed106a5244bc19872aee30e64c85477188ba194c0528475086e50ba2edc7710ec2176a9bbc3a3160d4b660ba91e28bb71dc42ed83571299413e189837c929b16248ab47718bb631ac1ab8a4d129a0e645ce80a50ee23ddca2790948ee329346358b9d014a1dc27b1d797289e41fa3b8c73d2122513c3b8494d8bb60d5c7b1894d149a31ac5ce8387014a0bbc7688f6d180602e433e86572c5d25367b182eb0bb619944a6839f07425dc4601494d825a31f433291931932176c6478f6305d6487c13380ad0de225344a48357209e060ca7f837b06264f9c9bb504f9932099c154964f18d6413c843904106de529cb76806f211a478c2648c710cf61914b7b84672c5a4b6464382e72e2f155c84752d989d2149436b90558a76130a827cc99129a252407b92fd03c259bca53905500ee05bc00f801d2c5e0dec2ab93e70cee1b3cc648c869ec704b463e86f10bb60d5c96c9423149a04b463e85db18d61bc433a8c99191e0d5c96c82670e061ce4c9397171ec641d415495e501ee3fcca538193209d3d8e22e86a105f20a5c60194b707420f1c40288030fee21242c78c872fae3274110834d1ec61afc0ca857eae2f326488390850d4a282489985b722694b665268c6b173a0e1c05297f68bb704b463e8a4d0bb6328436d838b31de2274451883510125c7c30292b519364d0c64e86772e2e46f632c8ee78ec21aa24a5d8c325d9176e0968c7d06ae15d41cc8b9d0b021bc44a6894912964ad48aa8c9b0c0e327433b909103b63b9c2ed910c9dcf326450480fd229e07842ab8175274a321a4a5c57507322e749148581129a2524350868b212244340ed85db85de300c13683b3237a647a096c6df025a0dfc773894b07322e742ed86052e3e2244404986718060464c3c83c9160e0bac908985e8ee33ddc39e8f748bb7252c773812d06ae29341cc837f25b2176c35f81190aba523c1f09331193617343b890d8a5b3456439e91548bb729341cc837f25b243643b886ef0cba176c1f081190aba523c2718c8e8ee356045ce8c9b0c0e1dc464e8c6b0cae171410d821900f25f5c2ff802704e2512286cd0d90e7a435a96cc6df0e0607dc9098c9b0b760464c5197f3110d252e773812d06fe1b7c18392d90c0a0e64bf8894b292228840fb81f924262ae2bf8c7f1112262ea96cc6df06fe5c7c44387eb292207dc183894b0732288496c8ab90cba1bbc2ee8615157e5fc45555535a6a263ba773c6df1dce328452698ef260f2274906c83531753b9e9068307025a1d841bf86df06ae1cac2718ee7158a252ca9a87e89dcf1cac36f8ee7305148363b0812d06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x15841438a290c0a0cb405882f1066e50443418da4866f1dcc5148561050e0cb419b8d568ee70cb437c8d808b731a9c354810109b915861788a290c9202c43038605065a1bcc37c85611b02375c33b951511421dcc3b085b88bcb190c24c45618df20cb430285611a5a49ac6c585911a7d15861788a290162181c1968d310cf619dc33e8d6518b619249c38561112e097c42385e517f534c6058860514520bc49c388a10ee616e4696c6f30ec116e632c86a70232608426385b899f3173c9a898a299cf055c2a44a2981621be419686f31b32046417886071bfa18146ee8a290b2235a2514d4110b1e36fa4d4c0f3059a631a2aac1b92d710cde05882f10c924e1c44f882731f60462161c59f1aad0a1e37c86f301620a1c1968d331a12046468f86c30b2a2cacab6859119f10a1e4d4832d050e2cb436c8a732a9e32b2143c287065a26a437c8d0b05e21b6436283b3182e32b49c38349112e19dc5dc884705863482143c6f9065a26a468585550de64e0c5dc8a2914e6162c143943507265d44451915f1efe202419b90dd04f60f12514c9a9065a2cb419689a927062ee453986f9065a26a4685943511462024c138cac93531f9c51489a905e202c41db8b0899cb1b1c36182f296134e1c44e88350232628c5844a29935202c41788ca7136f4c1c9c349a98df233fc33f82f10df21b6436386c50fce0edc1da8b1d1822328c1a49387175a225c32d91e92f62211c22c81830afe13942d58cfd2a5633ca2aac32d0df20e7c2aa87e71a1515561cf85550fce0cb44d44555873e0cb405882f10db21b1c3f38d21165a4e1c44b876f108e221c14381832ede5fac22c8cfb0672345c2aa987519590ce634084213032070c26242878d920bc4196938317724e1c44f87d90c921bcc37c975506fa0ddc60b825d06fe0ce42c58a7305de1d84804905f03220a1a4d4c3a3195909864518809304e32920f2c827258219242dd83e508b660cc8cc943308ee07944db860f010607ec3df82608fcb227441a9342865b02c4514832d0b420462196c32d145202c437e86f30db233945878b631b1e0462341c55507ca64349b4938e878f181caa6432d8de61be436487e5078e3394621978f2eaa0cb41ca8be715521a0c68f97510b1602947ba4683816233941e386f30fca310cbc786c92eaa062c19b82f10db21a0c6ea860719ae04de1d281372e3d1a0e379826d135626a436486c50d065fa491396d299cb28a467280b0878f02c451483c719cb164c08c4cd190b664321e3c0b114521bf417886f90db21b1c08c859d0b32363c66198e519620f1c66947e5945202c437e82f10de61be436381190b2616643f285cf2602368c7c083c7115a3754be28cd68fcb1bf43f24cbda32a1d2a628c38b151528a637986f9318a31441788a2925d9314644e883501620bc437c86d90d8e32f42c985a90b5a16945a28d391ada0f1c65d8c511b0932f605882f10df21b643638d770b4216742cc8b4331b635ac1e38cb918a235ea514c6f906fe0e2c5148cbd1aee1684bc78b42997b164c5454a29871602c437e82f10df228a4bf38f8098ab181c90e4c518c0e5c7a4e5c41b0979223e1c58a648c1303e464540b18c1202c42cc85930b3a272c1789387112e465437c86c718a2354c6d083c71ba6223c91b4c518c1202c42c985a116c1173e32495148163272c37c80b11b2e0bc432495150162314469886590df2182437985cf07c2376c2c88d6709a61184c6145cf81621b6430489cb113e4b0417886490b9e18146288d310de61d849358c539ace16446ed4c518df202c46cb82f10c12272c36c8bb51bb52d1e5a38c4a9853529c5e5c267055126de31699348c130bc44e597e71b8a272c30482f10c921bdc37c86d90d8a26dc5e5867b0b5a2d249c38897108e0b0c5a48a03292a25645944bcb8b5a16a459d4b478e96337a4dbccdf1b8a182437c86c7074a16a491b85a51aba379c1e38daa8c1302c46f742c38cb65ec48f4818308b25dba058c609136e272c161867905e2192439386f70df21b1c36286c31afa354ca8a956d113e2d842cd8da12e323104058941b2aca34745f28dd30cb60e5433791e908b25fb24dbc2c31b8918261618dc5058619e4361859f246a2d82161c2c30cf21b0c2c885ab246a2daa161c9b70c120b0c37c89cb05e21bdc36c8b4716d62d245da80b116512ed69c3889d102e227c41384e307ca5b442db84fe968f1b0cab689b7858619e436192351675182616186091aba2cecc4288958b1e3522304c6c3313e0ed41618b6b2cc2163c5ab42c38df20b0c2ca8d8685871b0c5a3854d076a138c5b981a10df2272c33c82f10c921bdc36c86c70d8616544db8d5d1896337c0589565270e349c6f3889f113a0f945af866f0e1a088496088270fc6219c40b85cf2da2140c27f81ab0bde0b0c304816b11292d1e33c8b4696e716542d38daa93971bcc6ec89cb0b2a37b2058c0b12929272e5b986f3139637fc33c86f91b2a2dec6f683b7316e161c6dd85710aa645d25b9c6f3139637fc33c86c3168f0e7c3ae4b1387c262a2551c4e307ca140a546c65b2dd21ab24e5c6f31bb2164c6f6488f874a3352315c70919a91796c1b97b08ac31c9c2dd942b113e4e1a178c6f705e2339c37b82f118aa15841c58ab68ac31bdc17886c30bca158445188090cf248d4c3c8b728bcb) (q (ReplayFast.packedGroup 6 0x1d043a286f10b0925e63a59927115607dc3f6949092b3337c2e586f7192a0d5c55883832e220edcb969729189521fe4ac8ab10dee325443f85751bda0e443b083572275256655886f7192a21fc2ba8ded0722099c4dd89b906ae3b444ac928d06ea0edcb8849598cf2485a43fcab10dee32546c3812f10fe1b2436786d3301620ba43fc6f7192a2ac46c3812f04ce0decae2882f95621bdc64a838306ae3fda3b9c3952f620c2c9fb9339235e5eda392c08b00511bde9c187731bde0edc5b5830b072a62246258cdf0dee1c946e28d272f62060c5b988990e261d7c6f68b5f1b0e55dca098de70b92088411b85891d6d1dce4dd865b072a26e43928dc52f62099cbce82050b5216b46ae8b6b0316063490d93e68def371433c8def0cf61bda392c3952706099c5588dc50e4a37bc1db81db0ee602b4742838b1bd91dce5b596d50b563572392c7731bda02b43924773a7060e7c39285c50b86379c9948de08e4b371413396d50def16a46ae46f3804e01e420046d9b04237bc2a98dbc8c0302c401b8035068117866a692b0866702c40358037006a01a4bae42f181620cf41998342858b091cbad42778c2a18042f085fc8227060cbd140b181620b1413b81130b1e0462089c0b104ee0b1408986f305e22d8c2cd811885e302c413b82c502260bc408c8cf90b362c3a1e8c58f0b2e32c2196c58f0b2e3552162c27701620bc408c872519f20bc4058827702321c941e882c50db2044c1968bb50b22165437b8b08865b044c17880b104ee046439283d1058a0cb41578b0f0b3e334c6728cb0822733a4089476988c26402392c7250de6335c379811304ee02c408c87250d86490c2ca8b188e4b044c361924305e202c413b832d02321c943b3c7030c0e4d5cb954725816209dc08c86f30e4a1d9c59e85951aa91d9e058827702321bcc2cf859116c51c96058827702320b1419682af0de633945bc85951ba91be685882348b9f099c1ca91d4858b0b1417885cf016226dc13b45cf822609dc05886c30b9e55b408c86099986164465745cf84ee02c458681190663165466142c58de602c413b8ccb065a044c37c8119304215c4c5183a11122202416285cf076e2d64bf1987905de0dfc5ed973506624e4a2e7d383222e0bbc5ed42c58de6332c19680b105e2173c08982770232628c44688672e5636e4448880907421b2436182eb0d425f8c1e092c916b20dfc16283b706e9173e08986c324cd0cb630482f1065a09dc05885cf113a20d4c1081130db21b0cc3a93fb18091826304832c8def2c2c5188b148c13044c36193fb05e209dc05881190b9e227441a83d13042044c36c8679316e1824c3a8ae28c131b1c361859f0b2a306c1798c3e865b09dc08980b10de60cb461c8679023262dc57a85951885158e303887e8ac31c04205866d078d15669b8885524ed09de08986f90d8609dc33c832d184a309c2ca923515d109de13b811305e21bdc37986f90d8619e42c38559151248d40ed8b4325220e9c9288395178d156633c86490b764e1c44f85590ac255b4c5b8a750b462a1a2b0ca8b0b2a27da2acc679071648d40ed8559074e0614c1f904a8ab31f643939291072a4314567825f05de5f4ca15907f163a2cbc34d943e84ef1bcc37c832d04ee30aa196c563022509de08986f90de632fc1d08d7f0b0e362413b83b70b2a2d2a13bd13d313a42aa089c2770df20cb454886f31b32044c05882f10db20e2c976889d106a5c7c66044ff8e02451a255c44908490f8e32d93b087a31bfcc724337a3324b04446855d23ae1aec99343098c9252149c3428788f61a9a13bc0b1304209dc17886492a2a044c36c8285913a20d43924277865a1bcc0588cf10232377408982f10db2608427193271a661b143b09875110e09dc2c88d690cf65b54979926b246209b4304427789c620cc2c884ff162635a20fdc28f2afd079e668919882270cb437c86d9062a0bc40588a29066e15844ec82870956044c2c88d8a82270bc40f385cd0ac21b6437c80b1065a28a419b89d9050e4e1c44b8847113e1f6418a84ab08ba181432486c91a7e50446ba94770b4e15fc5a6818302265ec4baa8bcf185a097c177828482270cdc2b086d90df20bc4058832d14522764143845d270e225c423831509561814a088d7528ee15fc3938701278a044c2d381e707c6227441a898f1316183c306808103f6156466083090ed21d8c051876c83f702c438086d90e41079e19b8a290ac21b6437c82f101620cb44ec8287270e0c54255889d106a079cc3a8cc083cf0bc45148649066e158436c86f901620cb44ec8287270e227c413845d08ee5b44075889d0fee0c54255898f13161b0c33b86050bf6101c964821d0c1e183438c81e70d7e51dc6ba94111a7e13243bf816906a233020f3c649270e227c413845d08ee5b4407592c10ba6225c42387270b760f442bf93c50b6e020408981e70ed61d9c3e0882f03f609dc26744ab8c921c9c307860d0c0a16ec27183e5321a1a0c5af889f113a25649608827102e50ccc3596d1285e2a8c27f981b022603ac040816b0ee604c44cf879f28221e2c4bc80a704ef12ac13b953693b3183c303860d062a34bc4ee89d91b261dce1f284e30c9264345af889f113a25649608827102e61acb68942f154613fc08980eb02d64c8219bc2f10162181c1968dd70ee6) (ReplayFast.packedGroup 6 0x18fc36885c30c66171c362844b089a127c2918402a213129406e50dd823a57ca853cf6f057941962298af4a0570bf4c484c9b993e326c3038c9c9fb32b0c55c8607157d3f3631b863d0d510d66058835927e53dbe08c8d8a9c9b2fa46eb88531ba137fe228857a9bdf114494c4ded8db651426f3d06520fe09ec7ab4de1a0ce3d6c13d90829b9b046415e47df8ca2530a3eac7d50fbd372ebc483769b8b18c4b7c497d823225f26d5c38f072622e26cac44f2d5d363ec1087209b1b510c3984d879f9a12bc8c14d7b80c201942bc87132c7234ea6b4c67b0092010c23092789acf018403285788cff19fc388982e9acb00dcb244d63888e52c429e80250845357638483a525a935561c4865107525154c784d3b808a01242a74d33912e4654698c3a5246d34be10e982c9a5b1b3cbb24d278dce50ecc3498ee99d34cd40634ce5a372452a66fc5b7214d334e05a80bb0cb658ba668c4ad294532fe1919576997b0124b4f4cb199622d842d08dda9963164c2ca8b7c995f19943a34c95a8f2538a62dc383025e608a625d2010a8d30fe1ab913e98570e5cba44bef8e56138c376953a976b19941cc826728ae1d1a5bcc76f278d2dce37a980496d7225c42397a296bf18548154b47888a109a4acc70b12b12cbe4558f80962b11a406984c4961316ec324922b25d92bd62e285c30c3d2b8e65e88969563643442d94329547192c371873093bb1c4cbab987c93b3180c2fe83d92e491be612982148def0c44138837c857b1be44ec89dd07660af4baa830b06ae09b41bc86f731620e724eec6f717de312c1778aa313ba37bc33984bb19bd28a6b1780b293bb27746258a29072e37b437b8bef0df24942514cc9506ae337c4ec83b70dee2fbc62582ef0df2442451487111bce472c7ec4a29a45e37b4373834893bb312c55186f717de0bbc4ec82bd0df2337c4ee83b706ee444c18597d124fa5cb24eeccdf15461bdc5f782ef1bde19cc25d49d993ba0af437b8bef13b25eb462582ef03b628a4a3797c920ee2a8e37b8bef070e2ac24eecaa313b22dac15e830b072e50c46f68c4b0dee506c5f749d983b62dac37c89d915c632541cb8ab10ec227749f44ae3862a2a8e1ab8a2983b62dac15e8ab1208227760c28dc493b30af437b8bef27120c2c64a835707025c4215ec2bd1b8926ee9bc91aa936f0cf443fc24b10190ce60588343067e09449d142bd867237bc37b8bef15620e1c15e837106ca0edc1da8b6b03b6312c74282ef20ee5bd4b798f4f1f4202940618d272daa357215ec3391bde1be415e8ded0ebe195c9e4956f0c5b0d5cc5842bd95620ce46f781830e5a21fc693854d0dee2fbc32883872a721c4c6d584e519be1c446f3872d0df21bdc5f785a30afe35742d3862d16d626dc4358c4b25f2227c1778221017a1f8c15e487f88da1be437b8bef15625d442c498ea86731cac37b8bef0b5a16a42d28b6b1aba36ac558833910fe276469397510b0a194c052845d0de213a455889b91376062c0c6921b0df21bdc5f7838713ba0dbc1b48f7893bb337c37c86f717de1b5c38a8de710e2312c1d9933f072e0d5c7b7487184be0bbc43849d9937226ec0c5818d2436118433d96d509a609c48ae84bc90ff16a46ae8ab10dee2fbc4ec838710fd276637b9752867316b45b58ab10b4a36ac2d48d5d0dee2fbc6f6839306725d4c43fcab10df21bdc5f78d272ea2615219ccded0df21bdc2c4858708c213a419c8de70cd61c14a8b8ab128c22fba3d9c7b303b91be666f83a51bde1be462583a316d6371437b8bef10fe3254185987f2862060c4dbcded310a36ac272886b112e211c2d197a31aba4974693487f99be0e8c5b583a51bde1be4625887f0dee0c541ce898f8ebe53624acc66d241521fe37c8c4b19be0e9492b8dee8df30e8466f46f792b237b41cc86f719be21fc6f083a52a6637ba37bcab112b237b41cc86f7192a1be4417c357070644ba37ccab112b237b41cc86f7192a099c37c8d270aea361c097882f114b050cae294528df31bdc2368357156221fc6f089591bda0e648e286ef0cc21bdc64a826707065c441db83b319be37bc62586f9324e19cc33b8615296e12ec45293312eea5f5c2ff82eb07f20fcc21184b130bd25664ac8b6b0dee325466f8ab1072237140c2835703b60e8c4c79710933f193c9ae46f99896337c6f382210df2439a4accab119be37144ac8def0dee32541c886e70e66225c8ca85a90e963574bac8c4a92b31bdc64a830707221b9c39383b71b8a1ccc44e854d0e261c446d593cf1bcd21fe37b8c950b7621fc1cc8ab11bda1c9c32489590ec219e44cf8b6b316e37146d585a309ca3574ab68cdf0df65b124cfc87f06fe0e646f692ed1146202437b8c9519be25e61d193ee92b321fc1cc8ded0dee25e44ac8b6a931f421c1b2904092f321fc1cc8ded0c921bdc64a8ab11b8a1c9c2dd8979076e4a2cb678de71b561c2c27296c519bd25e643f83991bda192437b8c9515624d7444b919506fe1bac1338def12f2263c1d28cde931f37b46e285a91aba48e48bb8de70b12199c8f3497987662d1a4acc37f192a2564a1c92ec92b30e8c66f487f92b237bc43f8b6b0b5a371243fc9590b961bdc64a835712f221fc62583b32e5125e66f68761070a44ea43fc9590dee325443f86eb0cca337c6f786f7192a2ac41c189791317))) (q (ReplayFast.packedGroup 6 0x15f64b1896505620e7c32086d3074e0df4a218b1a856309bc77482b10b8633ac74b8cf10afa0dfc4a54e979d8202b42e185c90df20ac45d5857d0e7a33ac75281f9072e318a2becec10562170c675826f0da617243628e9719e202b45d586f9067a318c2be92ce9d2f18142e18ceb2e7e07dc3508e969d8317141588ced0b8633ac7578eb98c0e33ba757c26f1dc93a5e2e18ceb04de190436986330d8a3a5a751d2cf18c53a5e152833d175649e46314e6d86820e72158c2b104de3ba2727c5c50b9209241194df39be6011c31c864107664a6c6f942b185621d826fec7611d2937ce3698f02993f18044a44c5781e25b02601ce691ca2068c71447958c7218cc35445db806a17242e38091022e00a217acb8b0b86315c13785c9043238c460142b78f2a0bd2158c2f7072e02b417b82b104de18e432085c30b9208647698e9b0bb6327c15b8dfd1be6328417195c11d2a07040ed4dfd84de4d5c6f9c0ad04de49dc77242b78b8602b413785c904323a6c15885db193e3b4c17b8e311be637f41678e2d07660ada6fec26f0c7218ccae086a89be7170c2e480ad043209bc31c8641194237cc8ea93289be709bc9ab42b784de170c5bb83651cda068c73f82b71cb1327e62b81f91715176e2ed8c9e994317142e48c9d849a08ca17bc2f704de3b4217bc2f70afb15f4056978a8afb618cc978ca08abf395473385e91cbd0bde362826f0da60cf42e185c905ee018c10a80ad287d0bde369864106f609bc36986010c820bdc1ba944307750bde13786d30c021b1419f8117243602442e2833d239a18e432082e305d24e4c17b83b32d8239fa158c26f0c821b4c2e185c5056215f41bd837f0abe08846f98abf1c9e02b414c97b11bfa32743718649060e39b470881911b19393e2be82b10da619041bd915d0abe08842e285c31be609bc5fd8e31193a0e5c2e285c3044237cc6fe86e306922fea718c1f91d3524bebe891fe8afb17142e482af046e15f475783bb037639e22bec2af04de1714497822113b6510c1dd8ed2856f05bc94442b1855e17142af892f0442276c158944307763a1c7608a25056a38c2158c26f1d761b4c320837b06fe17142e182211be609bc15b82b105de2fec0568dfd0e4e39b42be8dd68abf17142e482af046e157a2bec57d1611157e755826f8abe393c13785c30b8e110c1ff91f70b8a4804056975284df393c2af911728da1b442e185c70d8a51ecb5d83ff23ee15d413789cf192a538c1958071299e148a137c55f2d76170c2e383ff0aea0dfc05683e10b8a33b46f98bfb0c9a3a5c64e86eb03f209ba74bc55f2d76170c2e383ff072e15d24e7c9cf1d15393e2af946d0ec246f49f9835c93bf170c2e395ac939f39e42f48e928c270944a67455f9d46157c194959e8abf3a8ca2b8ea31c9e157c0bf94cf0ec201e475c857a8abf393c2e18f2d139e445ca368e97256e3a8c4ef86d10d8a14946c88de524a250d42af96051e41157e27e855d0abe184c07094e31c7550d69288e451e1215740b5861301c2538c7445251887611047844f2d9d464944a408e4f1e5a1d82928cea328da18e431982550d520d5c1cb8760a22f17142e495849e5b3a8c4ef873d222d393e9288f2d1c9d4946751946d0c6618e4354915d0d4e040412a947b13be170c928817f28a62742928c6d10d8a14949284ea3a8da18e431994350d524fccaed4e3d9d4613f471e543593be1d84056927728de170c2e28fd9070e538c74252518b8617149288d90a3af05fc1ae80790af53cb60bf946d0c7218ccaed86a893bf51b436986330d8a3cb44ef817f06ae0d7403c82510ec215ec75c83430a261d1a75cc73d28c1277e75c89de9e07510cbaa4eb9a8da18e432086330b8a01c4128825504963a9c7668eb923ae3bfc152827917562fec1de82211d263c0c5c5942b05c5475ea36824b1d72095476682511d4e3c347918f2d0c7219042e295152a2e515472584fd179e50d413d91d71859545e36886c50a4a147c195873d07395456a368f2d015a1d82a3bd59906f550fea1f89e893bf51b44ef87611e59277ea368f2d0da6170c2e486c5015a0854ade880c925f25944ef8221125d518636886c50a4e515e1958356a8ab0cacad254539e5a3c3c2e68ea8a887062c0c6921aa87f0e2c466543b85c60eea8e2d1c51d9150d66c98221198150ae0e091ce95ef303c1d18af6a433190436985c90b8e24b4497921906f94fce0bd8e94a79f03fca7153c988aa4ec219bc6e9066d4f1612c9064a763095c57a52778b86171493b8bf8a727170c2e49146a37b18e42e185c700f209548de83fe9e4b170c2e282591e494e3eaba83fe9e4b113c30f4e4f9e4a393a9bcd2d7121d4dbe2e485c700ce61c29b4c6ff2d994d5e3508ee8a4f749ec71d533980d6019c181533580e601c457a53299d763a6c13d8e10a6432064206530787c21492980c48907fd4bbe1c497fca56317142e3853d084d460e28a9182a53305bc0eb4ee78c6618e47735279871e4b3a93bcbfd0c0e2fea928cd930c0e365a927d24f25d948aeadc8e76a417034c26052099e223c142388e1a81df03bc03d51d79c464756b0b82e2a38b38fc27e8ec2a373093443751af8d961b4436986c5037e06ec98e44ab8b8a171c2555183889a5aea8afc58f1ba145762e185c9052a451e1278214a22f3a942e68f0aa227) (q (ReplayFast.packedGroup 6 0x534c1ff4ea381ee4bf407b8ea303c200e4368807700ea0184b5d8eb1b0a21b4436283f50a4605d4b1f813e9d471b4407b85c30b8e1b1420183ff017602d42918077003a5ec409f4e6381ee124c70c80ba92df170c2e3844b26011c9605e80bf0c7218fc2e28ea31d6e398c04596990982480474486cb1cc61c9436885c5017e18e431f80bd01165a6426092010a9e3ac401c896f1e2a14d4732496f8c7218fc05e84c112de39940d894431661398e05f863f0da2170c31985c70d8a398c88996bb07fe148cb73849e9d8309bc36586d10b8a48042a78d4d1a8335049594e63817a02fc31c863f0b8a277c26092011d1202fc96d85c524021b4436585451d72397c2e18d451a8e350c75480bf25b61b4436585c5240215142e18d4513be171c731844f23ee352c184c6e30611398e78e85b71e45397e731852d0a5e397a731cf130a6a398a75cc16f28393ade05e80bf0d9618e431f86d10b8a3abc2608e8d240212b47458e9125b63a3caea85450a5a350a758c5c30b8e022c24993ab2ce11c96022811d0e493abe4ef8e909d53181c6a44ea58da2170c2e386c5089e4e3cb3c4ea3817e045c75185191d222d1c2f4c63f022e3a8c28c80bd0c72171426092011d1217a2751d6bb00ee05022f4d1830da21b2c2e292010a8a045c01c85c30c6617242e38f211e2a14b46a3896f24365dcc1ff8079089e3c9c2f482331d6d3a860db81d89d1312b42578f10922f0d2c48b4e7180864f72736c2a7073939760bc96449c8b045490d4a6b8b8617145354e338a26161a718c48d29f528ae51581e0817f02fc7854e19815a162241ec451299102fe41e80bf1c8a3a245a3c1752ddd176e02185da966b17142e38b4692cb12342c2483d9d122cd478380bf1c8a1b2c31c863f0da217142e3817503b607840d0807301e220f471984c11ce212b421289651e0a153c72e85351a852cd678380bf1c8a16dc7448e6d1e11259678380bf1c8a00d431c863f008a43740db8e33098212b459a483d817e39147838035030639b47848e191c6220f43c687a312ca397402281151d42486c044807d1c66039cb4a4965821a25940a64ea182ea00d40228115262e3a5e0de96589c3302fc72286410c6605a472e8ed52b16577c1958ea11de23a5c70c82ab032a09fc50b4e97817e57947224e6d8c7e18cc28995050b0e161400e80ad093a28ac8e84e319e0e02fc722843d1cb2259471881151cb939662b498210ad538c605f8e45006a18e431f85c50b8e14ac4b2852d1cba3c1402282c10856482c90d4cf18376076a05fc0bf1da91c962e485c700661c92675c249193f0b34437457d81fe4a6205fc0bf1d11029e03f80a6817f4f3c05f42f5859e587205fce8929c633c476191171d6202fc3de82f50f0e019c02f80f701e23864719857d00fe029c0c88e712886076a57bc17b3001244607891ce8afb170c2e4827504f6524c75042f59e0e170c2e480ed01ce03ac7618e331c3202cca3382f51de23a8413a9468817f445c3d2802d1d6200fc57b8e5d02ce15f464f8779017e38c478340bf99d63ac457b8e5d02ce15f4016803f0f4a327c3bc80e1020e244415780e10f4a206c228844508a63c247828f0d2c1a14c42f481a1017e104c8848e3299d73ac457b8e5d02ce15f4016803f0f4a327c3bc80e11c6233ac7834e3181da3b0c678c9571d1133ae3d28af7193e397475887c710362444228844508a63c247828f0d0a6253e42f4800b0821244657b8e5d0f4a041c36586d30b8a1b146758f092b624c7c782960d03422442675caf71cba1e940bf96a102fe21dc0d08cea993f39742e285c7085a327c9e28f0d086a3c142128427096a14ac71981b110ed327e2e185c5193d33ae0ef8e8895ef46c457b8f0102e2573c7444c9fac6642da57bc39f0c7218cc6318c9f15ee1aaa64fd3cf1d11318e0b895da95ef3c0436586391e1e3ac431f86d10c82170c2e2869f2c661a84783844908aa3b0c1708f05097a151478482b30a5a129c60c457d847a08fc761857d1e19259629585c50b8e14bc29a8f0932663c12488d1cf1d1123be01f823f0ef115f63508f0e85ef075c0e0837c85eb0224abf40b3811202ca172c3a512290ac68d9923684df0bd41378ca11c9e3b9a137c2b1073e18e432082f705ca2bdc17489110afa09bc36983a311de0df486e8e5906963aaa488c6390c82010c02382e885cb0bdc158839f24320b9417a86410da60dd46f992d707390bde2be83a105610b962be82b107420b94158839f24322bda172c2b1073e18e432085c505ca473417082f927250b9613786d30d8a0d04158839f0c72190417b80471c9e0b942ed837c85ef09bc36986c506820ac41cf86390c820b8417480431d490bd617b8397015a24442be82b107420bd2488c57d056209bc3698911193e37cc9bb49118b9202b42e182190c821b4c158839f06fa15f413783a312ca38c44888adf121e510a4b2c5c3139a37cc5bb457d98c633c4158839f0c72190474b8e4f0afa303c174896504de0be45d59393071239b42e18ceb04de1b4c362833d1d4539b69c986d30d8a39b43698ea58bb64b2a631ce971d4a1a843628e97015a4e4c5d585c319d609bc3698ea91d2a07e463195a306813a9675785c519da170c75c8cea9d2f171467685c319d609bc74b8eb91dc93a5e158839f0c72190465082e1181e) (ReplayFast.packedGroup 6 0x17142e396c29cc7398c0a64e89879a1032111c2230295398e3d4881d081939168da92cc8f2f03cc17a44cf8f2e208c2674e2d8d3e3caa712c25924e529ae5358a6e944f0114722484180ea2bd23e2c43d099621042b4430980c62bd2077cd850c0e360a064c11918ed02fe05f80ef01920c24758877981e20782184c0ef01920c2405f86cb0c72170c2e395ef23ee1d840ed85e983821d7217bc6410b8618cc2e4821704324ecc53a82a8819302fc06480ef05ee38dc4ef85e902f638b22f4c6390c66078407e86aa88070434ae342f7817e032417b8f251c590bde05f844f0b86171c1ff80ef007218fc31980f108060bdc2f492db02fa127c53a81de8bd302fc07784030d9618e431f8779276607040de875d144e17a23bcc0bf089e2bd22f4c4bd1d810bde07886410da605d42ed82f688071a7c18440ef819202fc71480ef1e4a39fa077ceaf11de03bcaee8e7e81df3a4c746843f1c7617a470480eb11de03bc0b58e7f2fe63a3a077c0ef1cee33ac73c81e3007e3a4c121802f0072170c2e387790f0e1e6c3e28e692cc6100ca5547c599d639e407980430b92171c04890dd0052394408287c506960bd4743440389ea11b42014c9f8da2190436981272fee0dd22f4c5e92c9d03be0778e7e91df18e431986aa81df3a4c7578e8d0b861724128959f2bbe085418a83291c7603bc747816b1d2223bc249964e91df00b47428275087e19043198e09055203ac0cb94b311de327c73c40ef808600e431f85c30c66171c22692db02fe0ffc077849e9ae709648f8496f866a56ba184c0bf1ae625bc1844d73817e277c7954a758b92171c021808900521b4436981bd0372049a4b7c44f12dd289e07886cb0da217144538549037a4a624b7c6390c6629d2184c6390c661a9a064c0bf01920c2405f896f2bde5aea4b7c0bf12de289a53ec6330c721a9c53ad3b10d59289e2e284a524023a224b7c0bf168e277c07f86d10d8a4bf429148bf894a1674c6a4725894a167495944bf895e386a184c5c5094a48042578e8a81931c9405f80c906123a2c25f85c5240202f43c2c6390c7e13022f4c4931d2112fe2e185c71d16110c1ff846d2b121b4436289df12de3824a5181b10342394495893d90a450c2605f85c30b8e0c2422589df01fe25bc1ff846d097e386c45f94a2897f170c2e3844b07fe17142699200861302f405f86390c7e1714761863f0c7202f425f85c3017e0c2422785c50c3e02f431c864104ae09347628eb305c60ad45134309817a18e431f8ed3097e3c5c2e185c514e9032639280bd017e18e431f85c30b8a101c18485e901921e1425f8f1d14eb29fc7518a7c8f0b1b442e185c70d8a112c4ef80ff2d760ffc23687852946068453a988d0a4529d60ba87850b86171c22583ff08da528c0d0920e8f0b25bc4ef8e208193101c06480e301ca1e144b786a31c1d22fe0d08e628f0b170c2e3844f07fe02f431c863f117d03262e185c7089e0ffc2368407017a18e431f80c90342528c3c288bf897e38742498eb1117e4a9412b824d1ae63b1c15a8eb48f0b25bc34f8e248193101c05e878514ea032403f8d7313be03fc73140c9817a101c53a87850b86171c22783ff08da1714064878f0f0e02a46b980ff03be01d430f4e639d6207626b9c5c30b8e113c1ff86390c7e190425f8e1d092622fc7588a271ae64a9253ac44f27611e1622782af23721e1475a82b527623b1a3c2c785055e46e4755878d81fe473a3c2c0ff056a1a8c8e78eba8bd3170c2e38e8d0896277c4b796bb07fe3824236802b00fe038c05494a30f121e140d0878d01920abc2f491b91cf20ad43518e7a8bd31e7440584f51d2617a474791831c7652f47288e7f222e3a4c21a8407139e104c29595608bd310d436886c50aa2148c73f95df1cee090cb8093d91ca10c262038725017a18e431f84c7097e17a405f8e91080e170c2e38a7d14ea181422791f706122a0a53ac5c514fe18e431989cf1c9e1aaa2f4c0bf0bd203dc7318eb103c117a605f87250c7e101c31c80bd098e12fc53a85e925b61b2c36885451d72397c53b4e738a325c522f4c63f0c66127c2f48ed494eb18fc2038639017a131c25f80bf117e00e4319931714ea39cc24f8ed49ce702fc203863f0c7202f426384bf117e00e498b8a750d961b4496d8f011ce6151453c8a77035616944fa826f235e1d72780c0bf25b6101c36586d10a8a14b453b4a75880e1b2c36885c30b8e460c08a854b14ee3bc428c96bb080629d453d925508da154c0d094a31c3d3bc679085311cc93b5636885c30b8e1b142018eb787fe11342914ea38c0e2a026b9c24d05c51c9605f87251d4639a475b8d731d213a9632486e3247135ce4b786390b86171c96d8d7309263a9471d83ff032601cc74280bb05325bda75bce691c1249ec0ca8e911d0a1464a2a8e7e9d471c9405f8ea31d6e3b5428c96bb00e63b6a76ac0bf017a18fc320809b00721b2c36886d30d8a3b54093931d26de3b9e03081e09dab02f401c80451d6e3b5432086d3289a46bc1be4ed59daa4b6c36586d10a893b564ef8ed38c7218fc2e28ec38982480275bceb129b618fc2e186330b8e0ffc24f80ff25fa1b44b5d86c50a4618cc31f85c30b8e0ffc5a3849e9d6300e436885c30b8e01dc03a806100de05f4b5d8eb107fd3a8e39280bf01ee170c2e38ea30926)))) (q (q (ReplayFast.packedGroup 6 0x174496b88c112060d740f080a51e991c760fc973e8ba30ccc437806900da25d44e0897712e615e427485510c961b7419986fd13261c744468887110a4b04433876f232a174495f89bd0de221d44da85c50e2a4b5c48281f9271624f243ac333246e21d443c85ad073e101c10e8cc711b5264e3028607282226d24b9c6dd066616a44b98e17257e16944c984e92aba1f944da4e17866600d401c85a5137a264c6b7c6f1260523ee96b88fa93830ccc4d3c2bd0b26269a4bac9751c1a271a4bac9751c1a26c24bace0d12e225ac034806700664b5c483897513921bc470b88c903c202941c38f5b0e7a3d3a4bad2d7120e0ccc9df88a3101225d4175838912b626b61d283c092eb0ccc2ce89750b42484447049778b260cca4b8c33312db00cc01c98a910dd0cce1998d6f006600e44b8896d315225dc4d685911381385e0348035007201b4290951b0a4d25c61998d6f26f201a40358e1713ce268c4a4835b12e1385e1998d6f1c2e268c4a44e17866635bc4f28e0d139a1b749bc89631c230c1cbd54e0d806e00e437a8e049c0f16ec9534e058caa178a701cfe71eaa06448244e01834e3e326d9c6d50a4d36c636186cd0a4d35be0348035007201b49fd86c30d9a1c4c2bc85249a8f1b542924d45a08a511480a4ceb9fd261048254cc781aa5bc4b874c9fa5ae242a4c6c95b0f8e257a0fec23b03f90cce4c683b5265a1d7c96b93fb24ae1b3c199839c8f7f0e643df4b358db655aa4c6c98d12c627944d1812c878f1b741e349a386160cca4b8c033006e1f1c4e688cb03f202947ae47778b761ddc3e9930a90df21bc4d1859d12e125a6374932692cf25a42c9896690df164c2d4897290830f948d347c78dde62023dfc2630cca554a392c0470086190c31d82e8815703a413d95ff0f861efc3ff8789308a001c05545e9888662ba2edc18b06265d522afc0f5088a12d4b018424897f00ac01d95c287db06a4afd42f781620d5a17ad45b016258f20f1c07500f205140a080b12d4d02ce28385170dad014e6e68a8a80970a3c9be40098012012c72880e103c201dc42040098096002407080bf07c218fc2e186330b92399c0298e6101ce03b47138e570112593cb0b8ceb28ce126472a8e5307da13d40f14053809639440048053091a3864a2740539cca012e00480b3009653ec24680531dc1012e02580e125fa0bd402980b30096002405f83e10da21b4c2e185c90d8a147cad88b35097e3c8478a8ef105ee519c351833d1e4e57346a38d6e85ef012c17a84bf00a602cc00480c10c66190415280330da61b145a3833f05ed12fe05995b1166a0bd405f83e10d8a1b4428f804b00120a647658f211e2a03947788e372c9e11b425f84fd168e392225fc0bf1ada35ac2c8961085eb02b40598009044f12342c440c19d96039471b40b3801202cc05f83e10c7e18cc24c964f1e36039c71b40b38182012c07080bf07c21b4436280b325fa1492059c04b01c207840598009009600cc0f181db1be65f42059c0090166585c0f1c0ad0b0d0306392804a816757b471580e71d8d014e02580e129c5012e00486410da60bd405982f51cd204341138e69001200cc07085c30b92053c71480e5010e39eca3386a31cee393c0258049166a1114ad892971cfd012e05f8e8b079a3a4c0258053006239e44e781e3001a1d9440887c72c3e030411242f580120bd425f8e8c85eb002407080e701da38a473d814f0bb60bd464f44bfadda3a42113c009003a51ac74840b39d1a039c0768e291cf602cc1bd414f806617242e38e70801312fc074886f1a8a56c459a80091d8a395c0748ec90a6202fc1e680e31c5639ec07086cb0c72053c2ed81751cd6076408681a1038217a4731414f81d2038c7158e7b01c202fc1f086d10d8a149471f91c5150e06440518e6b2c2206e4252932e8013351443795b1166a12fc07180e1017e0f842e185c50d4636cc0048e4f12ae39447148e8f1d2639e44e78e8b069614c47438db1059e48acb0e95df24f62a62004cdb3097e038c070800919d6538c71440099b663514351886f2b622cd4028805500a602fc2af89571d1e39e44e78e8b079a14c4208814f10420024113455f9a8a1a8c43795b1166a17142af8e5f198d36ce6a286a51dd1351e05f85c31c7a13f4c108e4b1c7217346d94d45897e038c07580e11d1a38d476b86410da605eca158d4503bd21be25f886f01d63a340748a091d8d21be07092fd097e03a473d84c58d4a3a5225fc4c5097e386c7028e090d961b4443785491a8e38040728a091c1d351e70486410da607046a2c1b906f921be36586390c7e1b4c2e285c70d8a2cd4215931f1c3a130492d8079088e07044378e1f1c2e383429785b706963312392c17501c20782262c4bf1c36382407086cb0da21314c468548898b1b2c36985c50d8a495498f44bf9c0a1b2c3688407098a380c083854f097e382407091cf1c2112fe29a80bf079a101c70486cb0c72068473184bf1c0207042f4c75d0e4a09ba262ce050a6a02fc1e68e05098a38740738e010bb6381c08684a7034e398a262c5e91c02039470786a31c46380420386cb0c7218fc36885c30b8a12bc2a784c51a8a3aa46a345e99c1205d405f83cd080e381407086cb0c721b442ed8e07021a3abc731854f0e4a07642f4826e9d5f176c0d38e069cc7014402a8e629d47) (q (ReplayFast.packedGroup 6 0x187c70685e30d8e2614a3a840713b90a16c108285280d177e19981e5006e00e44948777139219542e885df13aa181445d898c8eef0ccc035806906be079449484f9121a1ddc19981e5125213e4486865b006600dc01c8267054e1f1c35095a725891f1e19981e51252004c035822f12be40f49b989d48eef196c0348033006e099c15391ff20c513e60f2803704ea0bbc0fc933921950cce32b833309f21ddcc8387408f7f44547b5827f21a11dde3af84f88d6725f44dc4333872e0cca341c1e5002601ac311c22f2fdd0cce27c875f00d2019c0f081e507324ce4035835f0f8e1cb40198037007201b4311861f22b241d48318f4d211209ec2e683328c474dcc27c46018dd64ff227cc601006a232c034806703c213e40f2892d121e4ce4177838720ee1cf483f4601806a18044a4839b2e75180601a88cb07060c54034806703c213e4035835f323113e6034806700d613e41af81e1212913e601a8647121e07940348067006600dc99c81e11bc111be110895885cb0644828405d816246ea01ac05d006a01a4033806b00da0b941bf83872e7622e2172c875075200d44d386fd10b1017601a827503ca4ce443a82ef0752097c339805d0e5200dc1c08c9305ca1c144f087c70cae271c4e9864d03f2171433b8777219a433c22c83630c890b9643a8035192601747c088ad0fb25cbc4f087c7138d00d602e82e508de195c44682e500ba21d4237973b006a00e447a890b0dfa3e0445588352336154448298210aae23f46b788fe88df243432d888c85cb0174172890d13c2196c1bf8875006600dc37e8267054e0ea47c082eb23650b961cc82e4850f0a1c2dc42e5921621d41d4837f0dfa0a268748f8080bb188c32784f903ca1a0c02e88790512172c7068601130e246447e838f0dfa19cc9b683ad12a50a2602e86830c460794144891311e624940fc81e511e6244c3968033006e22dc1ce8f5e85131a0c02e8289120e23d43df92ed112e46543a588f68513017427c82890c0246ac44b91950e96256a144c06900ce01ac0368dab04be19cc311872900d2019c035806d25da2c2444f92c10512029423791a711710a269768897232a1d2c44f87d90c46097c327828903f224c202ec6830c4611b4172805d0022003c00a8e0d17650b960588035006e46ec1bf81e50d662494172894a8d6702c401a803723760dfc31188b5120e232444080a50d665ff245ac3a90ce60c2c0588035006e46ec1bf86230c9e13e43718ea5249e4db4177870711fa2424abb88fe8d0700d401b868301620e548dd46838cb61a0c1bf888d84ce554a341c4f910f221d433986830c46193c9b686fd0e12257243cc6e30dce180243ac1e5123e164c490468383ca465a311c96d12cd180649b8e0d127d174632a85d089f313e437281e5122a0ea44ae86fd31e222a43b798ef1179174601b803931f113ee1108d5c89f3268c27c893b070a0c1c69388c089f30e9438486e503ca01a4033806b00da188c183891328a222e227bc63709390d6e0af81d2866724343e3890683cf46ac42d91a683cb17441ad89c10db607940f3833312a6268c7088936866713dc0f381e506660d6c0198039134624c40fc8ab1129e62a44aa85a912a113de0f2835b00d2019c035806d09ee268c6d544f79382079c1ad833325da227441a87290dfa07942dd84fb0db61c7c9a187212f0a181427b887d060a13e430089411272504449d85a9126913e6034806b06b913de0348035007201ac27c84f706ba3fe227dd1ab071e0c1c46241e786660d6c4e081e50db64dc44518809113a20d41c486fd1e5200dc01c895b0caa177c302871e83cb4b5c199835b13821b6c01b803903ca079c48385df0c0a1854484813711ed079e1ad86490b764b5c43a833313821b6c37e872911ee268c47a8385060e231439841e5a5ae21d4199835b13821ca415786550cb213ec47c990d0d06079c44f889d11fe181430387f712125044bff88f711f608743388d5d03c921d62e892d711f91efe1c888b489f74b5c483435b86b613ec43a87bf11f213ec2e888fd006600e448198a911f616446e6487589f64b5c48644fb90ea13ec4d1894489f721d44f085d1131209d4034806b062a0e041af839d0dbe0ccc394803500723b3c8988ff712be13f427d988a90eb0d6c43a806b00d221e418a835f03f200dc446838121a5223601b90d890f3223443c8942911b1744446973b126e236c499488d911a0e5c499488d8ba222341cb88db86661bf4019803912620e94c5489350ce2485490688aa911b0e5c49b48758f8e0d6c4b58875127e21e61cb973a90eb1f1c4e383330ba2260c36f872900d200d401c806b062a0e041af88751d9e44c47fb84fd09f6622c4ad48758f8e00d40198037007223240978f3b1fde3ff413d873d1fe61a9424d435b90ea0d6c3e3806900d60d7443c89a3127e1efc48388c9006a00cc052812f1e7521e64468c9f111a0d6c1f2806b00d20d7401b8039134621e44a1488d86b60f94035806906ba174401c806d0af660848a0487983f243521adc7c70ba201a401b806b1306268c49b835b25ae23f41c081f921b2434a43ac5d1131211b4034806b13460d6c2e8806900da15ec2c68c6090df11c48a645d18ba225c44d1893300d601a41ad897500d2019c01b92d711f207840fc90628ba301a4033803300d6) (ReplayFast.packedGroup 6 0x4ae41994d2d86f653fc36983131389349eb17966e844704340d18188800b08f4a728791018a000c0028222998f05e428a9666819712b40654cbd849e0cf264fc445096a5b5a630c67724912ece26b95b2969346d4b2a4b418de21492391c6dd2aae1c8a584c5f523992b8e32987d9104e02948d44ab187e604ec0144a7588c60f7a513c13f0046084a512c025004e0f7c4b3814093cf00ac0188f7093cb197c322921704e660140144773874218b2330c66104ce0e54bd882110ee65e722e9c64925da216c01780310dc6174a4f0c235046e01e40138424801f003c51349dd801e37ba4edc00f1be52766007944293ab003c8d749d3801e29d24e8c00f19792736007991e9393003cc5d49c7801e47724e2c00f27cd27060079810937b003cc4d49bb801e5e624dcc00f1b3526d600794ea84d7003c135441f801e107a24ac00f092926ce007929e9363003ca6b49a7801e4a5a4d1c00f238526660079380932f003c9bf4993801e52624c6c00f275d26260079470930f003ca124985801e4c624c1c00f244525f6007931a92ef003c98e4975801e4c5a4b9c00f244121b6007886c92e3003c946496d801e48f24b5c00f244d259e007924692c7003c90d495f801e47924aec00f239100a6007802880f7003c03d495b98260bbc5d749599efa09ec86d49558cf261924a9c6d1309e02fa4a8c00f06260c4413393e6859309b494182e905c2024404a869b25961b4c164494f82ae074a4a5c6d10d9a1b1cba24405abee1d02106c07909125894106840483c7078c03a807902820514012820f080125261c889ba84ef19dc13b4037887a00da1acc30b06b1251636a8d2c8ac31b742b049438e060d3a4a0c6e72f5524fe32d9808858b02c4162493d82de3a8245fc749117d24ee31d89d890c71bbc431413182ce04c245cc0f5117124e62178e88850b02c414247df87121f7a49bc4ef2f0124d60719828926702c49cf493181624e2a19ec0b106790d0e0588342867f02c419f492d83722892494c6e13115249e058974e924b1c9cb624921886a52fa48fc70d250d24660589742922b03dcb7547838e561e0a179c71505e5244ec1098b8921f02c4bc9486390c6508a486c6e12815242e018935a921302c4a9047cf847e1f3a483c00f08aa095c9514905836e4f62098c1070261175605885d4920706c40b381070a6a001c72340378b6e00da47fd0ad036a3eb2063c38b018d23f657192be91f71c54c1748f9856a3f4247bc2f92c2d0b2616496c891eb49ac979825709a619ec23084bd2d96112457a48f3873a0da41a0c0b10681077ea3c81de91c32384c1082bd0aa62d5a470cb451682155c5a448258162146c41248db8c324b7a465c0892cdd024e98780dd01b21374049867d2da5232625288bf31aa16445b242f5801e5972059c17901660bd2063c3850712282a003c793103a031c003840c918b0f3421783ea918300ac071876c917b5a64a358520917312d406c48b78a2a05e4c6648b5a626288a446d4fb016a0a74b174879861655da43ac0d50d120ecc9aa486f801e1a2438a84210c0663b458a822d247a4c640ac854e90b31b6c3728d7c8a0f05e428382f48f8f20d43fb870330e60d3430297ca8eef0ae415a90fc8d673ee47d882b31f8d1a0e276818e8c47003c94692628bbf0c1c30043e788720f9a2e8c1c5269913e6058830f06850cce0b4814c850b0e5c8dd41e584da0b82036c66500d70a8c15481ed042d01a67cf9069056a41d2033d08d1f3e12a4845403782d614bc0d88e59257221da01ac00f008a4aea019d7d30fb2227ca10400f9346003a009cfab056a41c2008c6430939003e00789430666003c4a286db002200cc44e8835002500ce0078333128a4dc447a865b04ce549caa94013ae3e24c2008c00f1286003c3028011127e00d44a481e5002601ac30386231281003e199803503ca01a4033806b00da0d7c007892d13ce0e1401b86050022274427c890f0cb600cc175984b249d00e6272857e806f0ccc01a89e7070a27943738039139a174401b4039866600d44f383850dce4bb444e88352e3e258a01bc035066627944f389db0dfe51cc38f4033806600dc9754011806e00e4b55400f806e00e400896ab00d601a41af85df001e004434189d3002607941188927138e40f44ae401180d601a41af85df001e18141428011138d0a160f289270ba2274c45d895c802307940078927070a01ac03685cb09f2187c48592ed0cb600cc01b88a31012099c15382eb0d420efc1cf928a801f0e14035806d001e172c97688a31012004430f83c3002b0e7c3f34011801e0e14976889d106a4d0c03480670022077c96340118cf201a40368683136a62dc2bc89992b4e5c5a007c03700720a14b5582850cf207940348013002a01ac03689b1001e1a0c11889c5316e109c2bc89970aae43bc8a8400f83ca01a40338011001e035c0ef88e102b65eea142c06900ce01ac03682850d6638344d942858f8e18141c286e703ca0a143bb89251c1a24623e3c0330072196432a86950d2e25ac8a2886f1eed1dde37383850c0a0a143bb87c7132e51cc27f47778dce0e1433c98b70eed1f1e70685d112a622ec4c247778c0a0a140f2806900ce00cc007803901ae077c3bb85d111c20e9c84490951e9a15647cf869f0186133484647778c0a00dc01c806b00da))) (q (ReplayFast.packedGroup 6 0x446259acb3513d619445024b35940627f44fc8b351409149e1b3827304e2149a90dc49d0b11486683b8f4b032e3f6a906d4b7068102de04580b6802318dc008409b88ca026a905c30b325547dea67833ea3cb47348cf8340a3c309cc06d51dd8c6618fc24c51d58c6618fc250433b86760cfa525c0c7143e0e045254f0392d63c0c88b4f11aaa2389c7884ad784e600a227bc37712e213dc1bc433b95ae0cea871c2bb21c546ee09291baa19f1b4c36890ce9ee31b4c7b851c993620cfa8e2d4c50981432e883831721953e4e0bc94ac9ea700f47c94f47861a0d02700cfe5032e3d4a0d4c1a91c023d1c7eb51b181660c948d851c3a1423d5c0ca904a8eef1ddc35951c182fe574c2bc42498492467a155c6330c820aaa8decf53032a411a14ec28f053a19128ddc3b7031d46e631a93bca14718c49fc4fe99fd25efc7ab4feb876e074a7acd0a31fd6065c7ac51b7888e10a28d9c1911ea546c60bc933aa35f1f9c3439702a35312046d85197aca2074a8c1c6f529ed4576813912f0696439a150c2a12d491f2e31a87caa22f00a44b383dea0c705ccb284f3f805a00c40158f3e83df59cc0f7915c9f2701047c94f39a22e3f72766c239046a3c8a75fd089210a424c8318bf71e993a66016802f00563ce259cc4c3088e2ce2707c0bf0546383c75f8ecd17ee3a624a9c6c512a5447e1a590f0a0d30d2c83450dd857a2bbc5b68b11108a2da26d9c6c91b653e9686e8fa48bcb18dc2f250cf824e258a7c7d581315a0d126a2c03d1f1d2ce63428b378982130c233842695f72cf459c8b3b15f64da459b41a59a8a06947cb81af20153ede7db80ed219d443e88f910ea2bb172436b511f886e10fc88f51518b9a09e450c51458bd20f4ca244f8f807e00ec7c75141a1ae090c8aa511d807a4472892c047049201ea88ec03b1f19445e0b390109c73010c71c5113808e01ea887d12508764472884cbf720cd43ce4b691c09f3b3e740718f4aa1df43bc07580e71e5d43be7a980e31f4943a610183408a4f259c29381271e0543760d8901a87730ee40e94fb7a90651f47db50db849e09541a050d9a5da1b8ca4250d58c860f7a253c5b7094d433e0728fa4a19b04340d395c8a16f1c548e64ff9808e3fe27c9c03b1f252d9613d8b64a0e303940748f2ea0db0f6c293503d82e25942053c27d014d3fe64d8802903d60d0a7f7c16b02ce40727f0c5c90c661b4c7efd3e106813cc607280e91e613f461e98028928f19644a34fcb8b323f1e2c78aaa9c8f11b4b314e3d9c8e38f27dcc5790af614ac27a8fb190ee512ca5e4fab888e52e27cdc1730af10b0e2ca82c29ee319041bd4f618c6618fc24e4f5f895258a4a8489389ebb07149ec4f4fa13e3cee7aa819520913cde05883270dad3cb601f803b1f353c96886824121ad3c8e7918245047a43ca791d0df047e443a78ed0f5047a444278bd5871295104e298960d29d2104a789c249045d3c469e580289e1f37346bb85ad1689251618989449e1b280c0528ada9e170294a174e018326065479b41a9a5ba3f7a0d2cd45035206947c64005856a0012481c4af1205350e6a181ab1c01350e7cb81b12015129e29684a71a853c2621884a71205256625684a71f951efe3df8f6112b10b961728f6a9e0f164c5494f0581f6334a781c3ef00513c064b5849c9de30f4c8fa4ed782be072a76ac32323c13b4e2ab89289d93276c9c84ec78dda50b2762c96b242d3b0eab686850d9648c217ac17b01fe0bd2491c9231311188e36986229d8313a42b685249d6b045ca2349dd80862772148c2911d6707b41094eaf821a10f4201856bb04215aa754c16b1fb90a36146829b05a53a86254969d2a12103a745c02d2bcd3a262eb96d92c593a1e02484491ae539ee07d844b2cd10b3616693229cf305f42b94e7181624e52735cfa520da0ad483d4e698e9239847254e6780ee04fc6f74e4b9c962f7a732ca951cc716945504c3d9862169461e4e619cc2164c2cc8bd09cc32fa42c78bdc938f5d1c4e34e5783223f8271cc0f300f52d3e5a78e3916de36bc2d38dc88e871d0c729d28f0b09392e2d28bd29c8f38fc2c9859918fd38fe64485a5190138f664c8c87991e163c6434e399c7262845ae4e398b5a49d26a6d6190b5a16d453c4d419ea2425c0cb8fe097f30eb44f6485d8c0221748d34bf784fe2d962e68a18969f2d3c2d0859b0b2a36925a7cb4f16ca163c5ad4b4f8b32164c5a74bf58e120d325f5cd4d17d52efe2c985a9177d22fe45f85930b422cca5f5cd410bc237225f0c2d9261e19125eac6f906792e9e058830b072e46da5c3c38309752b5e186821494332fac50c8bf90b262f8250ccbeb15ae1d7c5fb8bd5170e28641c58bf50db663bc5d388a3074260aa5eacbd517c138de0ed908697ab4fec389858f17a92b5e5f5954724a62f541db859b15ad38d605883970ce938ae36b851f07c202fa714c2f1016201d4128963d067d389e189818b06ed28de3378a369c3f045c0c74e1d8b2a2cb26c7c6df1b1d386e0cb8f4c88e7138c22e83e52866386c42f85b7105211ca70dc3e5264a50ca70cd22d045d385e8f78e0d2399384612982590681383630a967e9be716642d28dc69bdf61842914de18652084a227c2652d79100622783d7080136ae07d82911b3758bcb51488b81c6222a6b7c02b01d249ba2b5c1690ad6) (q (ReplayFast.packedGroup 6 0x395e8228e571ea152e67ee8f4d03224102a44d75129123deaa59c51322e1465e8cb81d0a947418cc6f54698daa51a2a4cd675288552267e580a522bd521631a863b0d4d520eac78872a8fb25b488b542f8de21d02829cf6d1fee0644829506db266229c83650198a5e14b480c500ba85e41140d9900a9a6b34d42ae8d48a8e73fbc7f3547181625d12983c6c50da24c1c05f49df8d8a1b444ef85249ec302fc1f08f60a8d326641be4e2b8d8a1b4c3688e2a9a7b34f42ab8d34a8c30f4cb16542d8da64e4c1a14c7ba85a33f42ae8d1298e731cc2ae8553190531ce639855718f542f685e90c0a8af187430d807aa8a707b48a3537588964dd2a24c44b2f213cd604080871e695116a7f836d04e6049c01454438c6a18ec35553a78a42112c9d34bcd8cb22f32a1fd0a32ded50d631b863d0d5542f62db90bca85f069c0d69014a85b155c2a98d06877b0ef48424223844655ccb114085ac6a021261ecc3d189d50ae6b68d8b0b4a35daa12c7011b5d42e62ae855315350a76080829ca16705a4808504b8542223607d904b29f50a76446829d20974df42474531a09642fc80f8531217242cc086893929d20cca759c4d509ae47c2317d5811d665c3a042c5e9247d020e04280830c5d02de07d80b6a83b6494abf5415889611141ef53198ca24c62938c24b2445398631b82e28e8b1d1436286330e8e4f2a3a2c74524e23982a05c7070e123312730d0a71b9a35dc2d28d6c8e8b4f2c32b87451ce242849fe868f0d4a502c73083811c79502e13397351b560aa2a03c38722bd14c680f90b90a6242fa938d27127951b6636c8d750aae154c6cb540185f250029fed0bf0b6e42ea9fcc5ff0e2d4fce26d84d900f54f9e03b98f6877b421c1de907485e3081417853ddaea62faa9e5c76121894ef63b09170a75f27fc501860714014eb607a9904a6df1a3c9b752418cb649029d5c6350c761ab29cfd68306814e56b0b80b929f6023c260538f8b124e04b0b92f8a71703d423d8df501b543a618690e8a703161c2c4850f31510b3e16792a10d594dfe14995a108fa191294cc96d17654156a4e809309350a261d482889fe334ac0528bf29f173e2c15a8ff08bcb415494c44a18cb2190c13985e50942136c8e84ad7824e1bdc56b837c812703d4049537996022db45b3936916d14ddeb05936f8d3219129b6c5e930f648027d4d04b03563ea286cc67d2e161aa2811cdf121b2379230cc45508a21aaa2fdc6770c3217ea7cacf95056a408a9adc45508a21aba91ec44d24794c7632c931ca6af0e94604535580860124261535386220c4c1b389c4a69f0bec17e807aa69b2de453253398dce31da996c67b2fba12f2994c1d306ca0732993c47b0d592f365e686aaa64b1964c7a52f1976618d4978531d89461ab298dc3e103cd4c663248a18a5f74bec24f53178b124312985c41b00514c0623280daa5f7118cc0142d18c7618c424f84a30a1e161a163c2c705a219127d1c1ab1f453f260228159039225d260ed28918393ece7e482b305723eca8dad1b512693a862188ea085cb0b947fa52eb883e585296fc2bd0232340296ec3cd085e1042806cf8d056a403296dd6172d6a075296bc50f3199001e43b80070f514a8e96292a2a59f03dcc4652cb823a511a963d2c714f616ac55052c78b2a167c53c52c5a5762ad42d68aa0a57716542d08aaaa5730af408c8b4491932324c6a88bf167d2546369895093ab07044ea43c78dfe0f1a8d8c6c923613e269da8f88a1b3192486c4bb38cf62eca065c0e701954ade07e9554918300ec46052b382ce5402830c0f720c14ac60ba91d296bf195c5af4e8984a63a22630c5c518c14a9e23193ac8ed319ec3b44de184a23782283c6cd0a0d24de233893693070dbc4c1400182d200026c6c6e71b1921c61d08870937b1c544de49bb8e2a26ea951c9fb140e164c4fe42c3b1aa22fc16150cbac5e432a94fcf8520123f4c81d8b49969221da94dc345054d4a6626187850a6d4a5e29f81d2a51b61747ab528b86d2276436b5289a51216742c98c1aa51331142c88c20a50f4a1c9448a850b2629e2944c5910b3a2aaa943cab522ab29ec2d48aa0920740b47e08ffb22aa240c8a44223810e088a481c43512054a0e1cc96b4a197432c8e8527b8c8607d44b651b18da646c28afce691cc22fca6cecd9d2912457c6f25279a93a575cb27961708c24ffa93bd76924ee16a42d28d48a4ef354c2d78da09f9734ac68c85a51a1d3e66b8281cc9ccb399455a8fcb153d39967328fcb1e0d3e26a5b8237061a0cf210dc33b04353cce7c48f3303223e6293ac01f03e2220a939d04b034e407a840d04d034e408283cc0f526a54186add94fc9e973d2c830907920ee2fdc8405263a99e42526c3cdb10ae125664ac8d86a4b7039c0768fba9adf10d46b75255a04206c47d6525197c2224a838d07102fe0cfa838c33f269e0d0a7ced0711f39493e85c84af1f514926a8981cca48f417c80481911f0946ce82391b31fc948f6228849aa473095497d522d865e55e22ecceb30bb2191275bceb71b6148aeb6d84f2a44f0c44014522383e208ba865c667052619127f9d0cb1fe5433e021950f0112433a910c19103263df28d4c6cb092e46a287fd05f032a3e12167c2cf21fd4466a0a85888a2f145c8d850e38d9e049a3bbc2992f2d1ace3bb86b321c6) (ReplayFast.packedGroup 6 0x34ac6d78df10e0e2fcc1c98dc909ca1cec18589252eaa00cc62749259be22fcc1c98d2b03065e8c42788a128411cee2c48df117e60e4c695839d1ef62fcc6f88c99073a267cc1d889f189e1f64be94707816a162438381cb1b5e34ac05a8dc909ca16246f8865b0c9e270c64c899f113a225c5f587f7108e2544bd181831b96338c1cf870f060e24941a7852f1e3d11a64ed83b31bea1c944e641cb839611a439d8397170d1cee23481cb28162facc7992f9132a4e0c0e397b088d3072ca058d5f072e5e3c2348e691f9630f439d97d288d30e5c32b830b015a099cbd8895d031608142344df38bfe0f64630446997d611a44e24d5f816a072c2c487070616502c1a389952eaa060c9568e691f96517c45087b703b926569568e691aaa30f2383d3832f620e540dd874488d326542d289a48397072c23489db04da3a62234c707039611a41cc8b879b9a15d4a1541cb8e0e072c23486570766276cc6987250bb609b45f58e3d242221d44e282eb045a2e1c2d28cc5096636a25c3cccf1b8612ce3358b8688d338f47348d5f1879072e38386570732072c1d991628397072c1c18e3e83971c1c15e8267073202b432b8beb248211a4afa81f7096638f461e86e11f0222ac3f6949103951c1e764839d1d6e1c1c64bc9db0bb60ecc6fa95510e4a25aa383ceb71d92392c6f98dad192e313438398e69be719647258f3f04e22fac6f98e629d6f3b241ce93970b123adca44983a9e7f2fac71e8c3d23ce1b9ca5f94509d933b2475bceb725553b26bac8bea9d6f38f461e86e728165142731cc811b5a19649ee92f90b0e585c71598a92636369a715c3fb1c5537ce32c8df317d6169471e92f909a65d4c2309617093a161c1f083fb03ce3702715c6f5277120ae073882b28fd1cee39d8f809bc711847644d5f99260af2663d16f0a5e40c23ead7d30faa22ba3f2cc271a025f4c5e44777a73614649fb475b8c0a49aa372c65925f2640c3b446198d9638aa2b1d2ed0e62194450c41cb998a1694667419d8dca4ce205ac0b5076e072c0ce8a95016a2a84272872b0aa20af455986db076e1f9c52c8aaf30ea16f444389290ede290c3ef9383142d067605a819d09330edc0e5c75f24a5067605a82e729ce53740ce83b70ac619e424c98490c6e09b41398f5301b618647cd81ca8ac702d41db819d0dee0b9c6b394dd04ce51641be86cf0da60c4c8d886791d8a16246698cea8ac3334c32d829921964dfc9d544998ae2583c0e786c30d9a05cc7d595830af21da42c48dee889f02ec8e8888d092e120432c808f09310b8624b9090833b02d41db8d6729ce533c831857105ce53742a6844f033a4e3c848419da9ba539c6b382e70ae202d48318183076e153422783470cf21d6c15e87e7031a062c4ec855131be495c136839d033a11ac1708dad1b52369c3f2943685c30b846af8de90ac2378a235c0270caa082432291ad08d50b8636d98ef113e2274433883530ea336c659856319b906768db83470aa23c0c119858905c21a6c32283d51b6204a43bb819d1b591dde0ce84678eee371a0cec6db286e227445088350f6e61d40ce8ba5014a32a2227c6cd0d9e1b0c1db87e70cf2062c4ec865b04ce4e0c8f48a3510e618bcc6f82351d8625b42339381089e3ada439d1a9294d1dde2d18d5e8c5f196c17c8263235e0a9a147ca951cc62ad205ace650ae20b9ca6e828f0c5e1ddc32b942f016a464a3bbc62f051e537479f462f851e0b9c6b394e729ba21cc317865717d60e6418189db26a65d52317c5710c5e0b9c6b394e70eee0a644e6830290e70a3ca6e88730cae0e646638beb0cf618642bc817302f24b8c92486ad039e0d8cb0981cc998f195c2b882e71ace331a439d4dd10e53d6692492e0998f02ec8e8937d0b02007c00e8cc712a63d464e28bea9e7f1d84a6990a48c5f1d849708513218917e636d9567286d12ce37e9424851f15c41738d6729ce0af4a6e84b313b2062c317828f0de2195ca1791931ea21a9435085050a1e144c7ac93311e7e2fac2528f53138a418ca679551062224cc79c81c70dae130c87787171c7a36742fc83830c1e18346a292bd22653d4e13697f4851f18bca6e876129ae359c4ec82e7294e5ad41478e99adaa2faa317c18d0316359c4ec84b30ae2537431788730de2195c8c9850f0a2648645f5867b2422186474c83710552457c1778c3c9d33554401489c528fa10741b98717263d21ce3b093468c5f15c417394e729ba529c2ba876124c512ce2b882e71ace539ca6e94db0de2195c4ec818b07320e5c1b583652506470451a84b3060621cc39f8beb0d4a1a8425289c510ea035431790ef2176430c1168e99087e418c8368f391ea6450495e48738cae359c4ec94e705ce0e64181836b031615c4378850527da2fac4e28875045a1c5a259d4db072e47041b2836b1ace2764a6e90910cae15c417385810e7a4d6c2bc817310e619ec356864509664ca2439d90510e6637aa6dd4dd0ec24d1cbfb94d797d64e048625347a6b64d1c84a549988f64dba663ce5d198e05e4a4c8498816b1bc428985810e7a06a4b2780b502e60732a69d3972f620d1a91ed23d02f215e2a62c3b3145d52fe38387051b514926675873d03513e661cc9458995f0e646574f7b9fe25d447bd40b58b0202d405d964f003a02b47cc92489ea35fdc07c8575294d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c9f685090bc6163c7268dda9bc709bcc69872504da55444e285e09b3f26446e083b31bc202ec1ab858f176e3dd24a1c66f1285276e1338d2c932338f432b83830b2616645f584b3185e0a246d044b39322276c2ed826d242221d44e282eb045a330c2598d9e9bc319f432b839928010a2637e82889b8337045f54dd187420f0a6e0c6631bc536be0c8905c9a7b154c69e4da7844244126cec1f72dc1219e8db88669ad3155c6afc6e130e9216e9ee85930b0e368c6ac885b278d35665f78925315250341f091a71b39353e2698d690cf6099c91889d91ec20a64bed40bbaea2513c05d4bb7976e2fa2481d10d1e62240a397c65304be1cba65ac1cf2b164922641d5c51fd132066758365215531be90f91cd00d131a60dd9894987b117432985bd04be19bc3974bf1875263c490292c2935b0e1c4d64bef8cf6585c97c9394976f02946904b878e1235525b5c3a10781267e5b5899e93870ea41d28c06934b0eccbac921110ea0e7417d919f267d265633d92f9124a48c4b0b494384420e84183974a921b1b6c3738c828cd319a46d24867a52610aa423c38b286d20a61d0866f115d1fe61d093ee8fcb30ec68b97d317b91f6e1ce83748faf5c7cc6e89428fab517ca1b9421176d02d630280b48cd336843348c2e8f970074bb540bb817202ecb0b801d00de3b5a3e3d58b23c601bcc6f47b385f22eb2397d5452fa51c2e261844929091c1e36685248bdf0bac397435399aa168c65a40b5a56a3742019c0330bde0edcb23875f00722a5401985ef1542139439583b700a60af43f38aaf14b202d455986db06a628bc1d083492f52285c1839383148517be01c8a9514f6168c55040398066126401c428f874219bc3ea41cb87b25b7a089c2f9252a60c4b93964f239a1f2a01cc033016a19e438380391b5a0edc6e382bd023236240e5956d0d9e1b2c1a9811306fe0a3a1a9d56d0d9a1b0c1db964724ba035490885890d4a147c45384c2822733846f4870b189a0e8433782210226213442588670fee17bc29a8352822708841d084e50e161ecc3fc880725aa619c0898bf08f67088433783a109ca1cac2de870b0fc6219c45785ef17e214b44948112807300cc3d986cf00720dfc1db828fa71a0d1a01cc0330f660af436d81190d861c1c1db8733113e227441a80391b521f1c6b64039816a1ecc01982bd0db60a3c1db96470e66228c4048897108e227c3ec889d0e0e19e43eb84e50fb616f43f2926101aa48440c186a50072116426047e589ca20d415e86db02321b2c3938679105261d448681130dca1b3436185890fca537c28f9583114e14bc29690368227099c9c1923124be044c6344829857a1b6c33c8c0910522e9497797d3013a32a4492d8a9114e1da2414c6cb04ce48c492f811319511f6e1db86cb0cf21f6c624926124ba060cbd18d248fb733741d0986717da4e0c91883570b1244f23ebc83500660af408c86c30cf202d44d28d771b86333cb8f93430c0a3704b3f96ad0caa5e0c95a88a71912162458a82091562537a147c033076e1ecc15e86db02321b0c383873308ce227c44e8835051e36a43e3ccc52e3e4d0c3028da70caa59fc2ee9783256a0f840fb8c811a1e2b8c9c18bd2851f20d408c84670db61c9c14784e53166168cc3a971f1ab64d0c29686050b7a356448686552cfe177495a8c6f26ca473410482110b1245246f090f88f67490c019428f8232119c36d8dc3199e353c2059475051e181430385891b8263bc32a86f52cfe22742ee93652f06459c8a4832919111dc637a967e851f370c6a7840b28ea181c302828e8e771954c98470780661c44921465f860e1f1a23ac65f1c55119e6b68d770b4634e2147d2b51b81072e2338dac80670a3c0e5803308ea1c1c1cb8575214d1c1e0e58475006636bc38387710e76429a3b8cc9907060e64133857506f637246c588a519c60c140978e430e1e2fba383c1cb08ea00cc6d78707214e11d4019873b8b024f72383cdc919320e0c1cc85751b165714671812f1c861c3c1838bee88eb00cc0e58daf1be211d45f983930e0e0c2c6e4873b2eaa313c15e90a70ec21b6c2d192ef1ac2027493598a90c0a0f841fd90228e77072c019847504de270c0c5818d17d64f74b6a92f90b0e09c4b0b802907de62a2383c1cb1be211d45f98651006609bc6d78c991b924d742d18d612daa09c46718659113a36bc6e484e51be23264393870f060e381c9ee8de51c56161a23ac03304ce072c1378e988067072c019870717e63fc41c38475072e482cbc78c4f05de3d9cbe895db1ed911d60e5870717e60e1c6958daf19321cec6e4872b09ca11d4c1d82bd189e338c1ab97d31d9e24343eb4475839602d46d780330e0e2fcc39d865704de270c3d9847504da176c1d986f71ea111d615e81191a56372422e8daf09ca2fcc3298ff1189e5f4c3e987db108e20a4bd1877108ea2fac263867b272a1ab4be8927d23fe3dcca5c90cd2b163d0a3d9cff10cae09bc39e8eeb1fe22fcc62782ef1ec63da4bec8f748e7734ac0c18dc909ca1eccbd14707839600cc32b8d2b1b5e270c1cc8267214e50bcc938dc909ca1c1c6968bea8e0f07dc1cc8dc904ce338c15e89c30306062c0c697a3109a212c96088670fda1c1c64c86612f1e08146f28c4f296e00a4c26972b0c0a37cc6f5470787061b84a4840338396) (ReplayFast.packedGroup 6 0x3cea700c08b23a25d442ba93989be716dc83e4ccd9fde51cc0b48fd4991b33346469187087645ea634cc69207d1f1e3e3909c999b10f46664df19d52423a6f4d2011ab2127403993109bc75ba48e24de1930a264c87180289bb3009c011842500ee04fa4b8c011093a0dd44b886cf0daa34ea6e0c71525d536fe1bc90d51e213566c5393010939349e01680311fc5333621b843f22fd32dea5b9203240d323621c844122f92e561c18b94990f131c2db8f55032e3f9a5cac387173a2e542c98b92990b0e9438492a914652e6e0638b9a8db3380436c4c7f9c363f72636c2b91f5d31a60c98fda97bb46f436c4bb3a0863e8484c8f5f213528d60f59274932b32ec1d28d8a923702b417047e59d463d823e3d04703263f923a6d245017518be03882348193032415e45e1ab1656542a44369887a1dfa0aac1450286516c0aa41138b6e427205dc0bb033202ec3af811285c3099c33290a323721912089c2e1071600e40898c850b1e3232170c0bb0ebe00e408980bb05c20da41db85890fca15341ab909106ae537496c94df18e6453a1b4c2e106ae162489b42e18072044c05d8369073a0edc76182670cce1784bb6874d0a9a19e41ab89d90d861b348f482e10f8e161c6398571217d0b8633c82e10c5d1f1e3e3847f05ce528a2f0c3b70fce0e743338ec31b3e565c3a694dd0a9a19e40dc92d913b21b0c36691e9252a11fc11a858718e645d48808fcf057653421b4c4b306d23ae40dc8039022653742f04903a1c23ed21b4c357210a00e4a6e811306d207040df85e1a5f2178463f85e10b2231b21b4c113007253741b480bb0cf21d744d289030d861b34aba4903934a0d5c82948738a321272392c51b12350da6639858722d9012e07c804b092d044e05d81130e4a0e0c1b4925306ca12ca1b4c1bb24a5044e089836907060d5cc8c485b870612ca089c36900721c940898383017619e41ab84b306ca0e743f3976d0a9a0dac4ec8995242e1b0c36689a110b60b9c51a906310e618bcc6f485baeda27640c6847f211e562c2db81d3211a4e2c848436981761d7c39292d910b602ec75c8039192a565c0dd87e71b3e53740dc8113073a153432c867925f2062c1b4836b13b23b148f492950d861b348c6823503ea0a5414f847f0b0e240c34f866888ff148c23f852490b702ec3af80bb0e4a00e464a81bb0226153436186cd10b6537464a8383226a16dc8999137168e1214292472581761c940cc49af968e05d48ff86ac8e4b0d5c1c180bb0e4a42143af87e5873a19e41db826724bd1c9605d83b71b3e044c05d87250ebe1d362a6874d0fc91c964d28357022602ec392875f10b51c96a6e93070a9a1b0c3a68724934b562c0ba877903a91c9632c8d9f29ba0e0c39290529343161c84849919ffa41640c88f7692533ac48ee40059f7a409c00290e68e4b55d4b1787252cd9246e0ba933a90b70e0c2c3913680d7199c035472592ce099439286448fcb0e746e586f70da60c4c7624725a60e120c240c4810a41131e36c84c727fa1cf42db909e8e1f16dc8a646d9a1761cf484e4669a29e16dc8a545e186ae44d4297902689670d5c842435386ae4242089c0bb0932044a0ccc3b724a504ae9f396ee822700cc0cc812b0226368c2c88d4a822702ec1db80330b120664095838306ae44dc89e839d06a60e8477087e7022653421a9c58f19ad06660198589278e228c404889d0fda1b9c05d867902560e0c0cc83570c1252441e4913721223b840fb82eb073a196c1338d27054d06660198589278e225c44e88350dce04ac8ce835706a60c1c387977709ca165c6a9412b817604ac1ab868500660e0c2c491371dc6424476f839d076e099cbac913d24be3ae4816819919960e8461c41998b1e14bc2998cd712523762095c58900664f1c451880911421edc44e88350fda1b9c05d8383076e55b43f386c30d9e1b3437d89a51b96060c0cc819b005a04a4097812b096617843fc94910792246c61b824101d209ec8cd85650ef5178665b8cc90a4615448cd44b3a33a163c66a87f9188102ee01984b3190e12cc05d80330bc21b646df93c7113e4b0439286bd0cd2161c9ee4725896602ec01985e10db20e0c2c48d170e4a0e745ee8bef30191c9625986d9017600cc2f08dbf278e228c404975918761fe466646d9817600cc259858f1bba4f1c44e8835233a376a334c6bd1ab2457a259c4b31c791386076929c896702ec1c184b3073a138425980bb006616648af885b17d512ce05d80330b2616645f58da3278e225c8ca865b096619a235ecd4f0ec24bca270c589277909be5d981b925fa54c49e0923e817700e471e899107061c944d089af17ba138413785811a2e029405d8c3b0fca0bbc3ec8807079102ee32b85db0766378c05d873d1eee32547ad426f93221c941c189a1135e2f7413786571b82345c05286bd30b619ec5f546bd9eea32547ab44e19b7a1b846ba86d9025e138435e49af8cae0e641338357210a17844a88c691a59250e38689428e4b0e0c4c887251bc2195c1cc826706ae42142f0858f135e610c69681bb225d37862c78de09b833704bb893dc9bc3376c6228be90e0263a417797949b830e0c4c886d90ae24f741cc83572269367e02f8ee68e4b264413786570bb60ecc13698d30e4a37046f08d9f0b0a1bc46f185e110ea2714ac0822d0dee)) (q (ReplayFast.packedGroup 6 0x3c40e092fd134a38ac5a0406d80da01a42c4873d06ae02ae0559084804b021434f806d00d202ec0128d9f0b0a1624274873d0392562c0df82310a1e3eac6df423184620dda0e4c06900da0214012858501761a7caf785890522565439e94090d2a1a2c3a681c905410a4627485470a924db438a82911681009634a868b017600941ab94b8804b562caca81cd039e151c22484ab004a15240aac4e902a9009638a9311084a1914010802505b264a406d40ab81563d320e4d497237247a2042c06d00d21d3405d81c90b0a162432b873d05a219ec04280cd0d5606f497e9858810b504433d86570de213a4af795972df65b9c4d98b4713be2d042a3808526265ab48f485d885a3162464a95ef0256510ca1a943f18c20a44150cb9520a50a46ac595952a624d242a341c980d21624150806d00d202ec39e8cb5249216140e4959509d215242a386cf193e0a42150c06d00d20734ac592490b110a46a1a837a80db01b439e826b80d21622118c4e90d9247d49b685248437565caf780f715ea334a036c0690b0a02ec2c495e10e9a01b4acb95ef29965794952966f289e4c1c0ab808f011a318492088a480db01a4b2781cd2b160d5c842835700d75ecc7ee406980d601a40e281b71d4501a63a6960500d21a7c0368f6100d61a2c32c874d01761d842c080972b8a062c0a18d9f2bde06ec15689712aa23f442a3414386ae31ba036c74d2c0a120c03580690d1619643a680bb0ec21cdc03682a12d6901b6249807300e2017c57a849700da1c541684005a20e4574002406b80d21a7c3a680bb00d6367caf781430ec21cf42c082ad043606fc71584f6843701a40358d9f2b2e57bc0a180bb0e9a1d8439e8581055a086c2a385f72cfa54a401398f32dfd086eae694090d3e02ec2a3821b2b1261ec90092f9038208c210dc5470cb21274c54801108ca46e498887150c2a15244c4821b2ff508c630f83f11e21050e034806b2bde565c34586590e9a1d8439e8af52c5e125cb3682912e6501ae03582312b16050a118c74d1d31050e035874d0ec21cf42c092492a7e01ac05d874d00d21d8439b869f1ec21604924980b0e2a56545ee8605073e151c7038407214e373490e8d8481570654820406b80d21a2c32c848300d60934650864524460b5416b81d080d7120c034868b0cb202ec758873d0e6e01ac02281591ee21914b1794ff13760a84a7f937d13ca52ba035ceb10e7a120c034868b0cb201aa036c29129dd01ae0e682a12c2d01a632c874d017601a40359597028606ec0dc81b7015601b4347847b2dce56c49b7922326821c54135406d836e510ca1a8c7f18c201b20a1c06b2bde565c03480bb028611ecb7389b32b624dbc0f89597008e273411741438cb21aac33e8677046902aeacb865901ee1234355867d0cee1d84118873d146901b6754858680d71d34034806b00da1d8439e8581015611ec3a687610e7a02ec64b8737008e050c38a8c6105a30dcc4be4143b1fa08dc2e4936e81571964a2194350d56392ca1f8c610cfa560490982370de608d2036c659091a50d4355867d0cee1d84249873d26620d14317964280d701ac034865900da562c92481a90b0e0e7495a8267253501b603580690e9a02ec3b087370b024924aca8143028a008c03a95b130161c54119406b891a1d3432c86ab0ec21cf433e80690cee53fc11b40698e9a02ec035804502ae01a4acb81b7037e4fccb02943506f101a60358069038a3a8a034c06b008a273405d806b2b165f5c992874d0a5606843b0873d0e6e1604924848d09265764a1a87c726620dec36786d500d23eac9e181ef243e220c5d940699f6e0d5c7918df1191a01b41c3806880db1f1c84f811312f501a61ab8df11a4e3cb40348c6880d71d343b0806b0e7a325a035c0bb2fae4c94236874d05a2136c246848509b201acacb96e729c6151c70d84252cfe1d84b02802700da1604b3988831eda44c489c90e7220e02ac869406b85a24c9403584db31be11ec1ab83711cfe4dba441c383070e03245c68b81173228645c78767172d01ae1688485091a1d343b0873d0e6e1604998924902860514ad2802300ea59cc0358ebe85a302ecbeb93250e9a50d416895972bde31fc07b94cb09262294b5a85471c36022cac684252c0a581c4414c7fa64a392c900854702fa39a2452d5ef29966324b02951e85a302ecbeb86590d564c943a688a51c9648042a38ea92b2a0b4439e934518df31fc84242d185a2151a452c0bb2fae37a4992846d09263ac439e858106ae421405d83572bb21d34a1a873d114a5f5c75b8e010706032463792889d6f3ce479193311a8a3edc05d97d70e9a32348468d2721260e0c94e80c90b3a326a758c74d0ec137a632c86ab264a02ec0e695d91bd2392c2a387cb24920b42754c5810ec13a8e3a687610e7a0d5c1de47cb8a32050c3e581449d3349243b0406980d21dea734c6590d56392c33b8c4a98db0acc6364c4ba5ae312a150c2a12e65398e16f98312c2d044e089909e854356bc1504e4d8a921c542124e4b8cb2510c24e4c87990e1b62093c4f10626049a71fd3552616130a1b4c5b706d137862a380491311034e20d80d305a609946f04e2b86ee3bc47884e1b8d861b1c2a4497f81ce12b4a3f48f991f2440a000c03d000125ee15e811912f625fc1b445378a7614da703c4c70b6e) (q (ReplayFast.packedGroup 6 0x14ec726429b800a2642012c7371b3e09ec504959701fa02ec7a982d300490a3613d95a3017609ec3e2839d26520be4180835305360a64aca81550a8e1b2c38a828d0abe1f2c6ac85888f8b00148ab80bb000a09ecaca81550a8e1b2c38a90a517364e5c13388b521790a868a6925b20b240bc1508fc28e9b099c9be4561891259aa169c1bb031a55441ba86cf1bc10a8608684ad28fe1e443d3833310ee454c7fe959522ad09ee00280bb2a8e0a841ce82670e6e367cacb827b036e06ec0dc89d9252a0b4c97889c90562490420fc4b10a8d0b4e888913f05a63f0a13dc7372bde565c6cf82a1073a099c05d800504f60df44d286cf0daa2644a658ce7254909ee15080bb073a0014aa3827b0d7a253213dc27b05420ecc39b81c1037e57bc05d839d000a551c77491111f86264413782b501ee532c2b090f50a8e19dc4f0427b85420ecc39b81c1073a196c05d80052a8e26bc5a3867b04f643d48888fc3056a09ba150c0050e9a1cdc15081b9037602ec00295472b2e367c63c841f290e4bcc94a9735196e0f6220fc65b2372428c8f442a1800a1cdc20f82a10e9b2e6c89d441f800a57342c3841e854302ec002873709d244ec05d82a104ce5164a65837b037e629239bc00521291bceb7685e08c5f064c82645e1a14a3d6c0cb8fec8bb313a4222844b0a8a1b0c760453b89d2386c9e0854689ef0fec37a8524899b16742c98d52883f402482f819322e10b5616a912687b309bc1b9cfb32236439415d8fba85c3195ca1742d7b20a13742258b4085ab448c7dd91211ebe4142169c2b904dd07c60f8822e856f18dc969425b84b64fca158c67b1b8a1ab213dc6ad0d5e19dca9441f191b608da0a1cb8b175608845fd40d3886610e48bc400586ae02ec00280d3141207c40db92d9028609ac3508547009203f434d86a50d220bac3a6827b06fe062c0c689d9317e0f64014876107320784be897df0cd20af485381191b0a2654158427b817600140698a0903e206dc70d874d0d36050c3a38760828702ec00280d3141207c40db8547037606e407e869b0d4a1a443a696052bde565c024818b031a2764aa88f531c7e107c988864481a7424413d958b01a6050a13dc0d304f656540a1c74d0ec21cf40a1427b8e9a1d8439e80d3028602ec2a3874d0ec21cf406981f1000a1a6c35286912b8a478c0aa851900ee01d403786cf0d961c547a983750c8a071c1d993112fa2129413a908d1e9a3e7c266908881a707c4002869b0d221d34b7a8761015a034a0f8c1f1000a0b5c13d95a3056d07c600282d701fa02ec0f8815703c107c605d800504f60b5c3a680fd0d361a9434881e10ec20b5416981f085af0d4c13dc0bb000a09ec07e8a092b2e367caf7807b02ae1d343b0873d004b3d4ca8f802484f709ec3a68e990e9a001434d869101a658147b840d381f2034a0aac1550bc109ee002958b0e9a073413d87610e7a02aa13dc27b2c2e353cb2742d3925228a213dc8f72bb107c607c9797015a334a069c04b2f4101b60f8986e800f195c03640059d62001405d800704f6034c1698657036e0b540dc92d906ae14ac0d098b11ff63f04816910d1eea21dc15c91b481a709ec0038eb10cae00140dd81c7038a4ca4069427b800e00141a982b7134a0014003827b056f0d5cbbf427b9d62001400383530382565c1ab81a102ea2d1c09f81e101c22ed41d98a272ac63c9482b914b1f8244347ba90f121ae12b4a3f82b504f60ada16ad1930e8e625c70d40d3a386464c64140079d62195c002874d01760b4c07b94cb03c2055c70d87472506195c07b81e102ae532c70d87470a8e05d46cf82d503aa4b6c4e9829301a6001caec867d1cc65c9cb04985e85ab195c07b81e102ae532c70d87470a8e57bc5da836317de023eb368021011e318421242d3800a0d4a168d11f20590a865cd829184ce4caa137cc1d251252a2135ce1b274907269b0980f046d01b6347806981f6366a012c5491c361b544c640078d1e56c42478f04800b009403480bb04d61cf439b858509d201b40028007031606340a18d9f03765544014896d04dd001e27486572dda5d44af0964f2df6378c2619461168225442f2400580da02ec034826b0b0a13a439b873d0cae00940038143036e00142e287150cee049436b809706223702002c26b0e9a01b439e8007028602ec034812b0b0a00940db95ef05224bf407081b90376565c6cf835703422764170955104662e548138ff702ce0012003c0bb00d209ac2c284e90e6e1cf432b80252dda5d44a5380ad00e25ccc003871530f652ea003c26b0e7a01a401297510176529c03780ad2c9e521cb76806d0b0a0d5c1de8fb709d21cdc29581a1038a0dbc62586d7168214ec003406d817601a4135858509d213d41ab873d0cae0094295958b2b2a4b648f181170a3217842a3806100de05943658715294e01b4252867b126e025c014827105a619147ce9313010a072489a913119ca3db4118c4710f8907268468f4d1f3e41d4844827d0999021684685b7211d01b6012806923c601bca5380bb04d6161427485e10e2a1b2c03a80772b2a562c2a3851925b20d5c39b873d0cae376417082132772187c75f4067aafa649a003d08b1fba40447cf8067215e001a012c0850d2a1a7c3458069004a4d5403685850b121cf40e484c10c8634b20e4c0bb09d2) (ReplayFast.packedGroup 6 0x9e606485c305320a7c056827f081625bc7078b6504f21b4c05687e484ff18cc05686391c6209fa14fc299019219042e1863308ce0aa414f896f1c1e2d9413c86d30fcb25bc1a18bf714350a7e233829f0b9b1a7c514429f8c66032431c829f0d59119e31c8633044e1aac06482990da6307419f95af19690a6614c873d144e3ba214cc0c90d9618e414c840b0f2a58144ea81da88172bd4064429fab2e419214cc6390c66089c13fcaf50d55032614f82990816119c3f28963015a4e4ca1680c91c8203be2e185c5148a291c5248a0b0b9a181c13f40c9815a50b49c985c30b8a325c91c93072baa03bcaf880c892c70a7c14c8e950d4a28a246fc6410da60df494392a31cca4bfc7e4812712c5119e14f8467053256dc20586cb0c7225dc1b2875d1bf9102e05f83e10d9618e431f86d10b8a4f2435193b1260e57547b08449057a04646c292df0a8a12f49048d6d081634e2233c29f098a02b45148299853e170c2e4946705321b4c1a188de85330a7c07c85c30b92519c36586390da618cc14c8e312c2e1e1423386a70e7a1d841ce834127f65f22233c6cb0da24f2425593072baa151415e811908cd0a7e3208633053e2e645d982a912de2d4250dc5c3143217145058a1d1436181c6db4bb397320a7c31c863318f225bc0568bb298f32e6414f86390c8218cc1528e310d552e663658e950e7a1d842a6829f0c6618e435582270b8617141b2923525c616249928e93258e4eba14fc29f1d2a1a7c63c8f611732162263cc5c30b8a172465b86f904a602b430f845518f132de14f8cb58c821b4c99a964306f50a7e74a873d0d3e28a465a85c30b920a7a65ac6d328da0d04650d5bf1cfd325e31986c50d4a1d0213fcea704fe388a641c1011905325614c8872990711444d34977817e0f8432086d3073a612486d89771fc131a673f95df16a1312e22a94c8983b170c2e294e300e658ca601d6e70d5525be36985c30b9225bc10c4bb3844e1aaa57ad5ef2b2e2bd25ccc0ad1cfe1b4c2e185c90df20d0cadf497784aa1b2c36886d30d8a1f74a32897692df31a419f4823837a4f622c5d5db0679134631c86aa80132ecc0048f61183a02fc018858b09ea25bc3508c7f1c9e2e64601805b10463a34704847109a125d64ba813b11bd25be60e86390c6631b435586d10d9615245d98009017e00c42e285c712de59dc6258d711cbe1dfc7474c7f84aa5202636c32b18d929f603b8a7c8b9b02fc74f85cd1dfd300e772823f1d5505760d0815d180509e613c827d1c152d4615580bf0b862d425b2c0bf0b86385474f8b651dfd31e6983858698db1904319959f1cd931a605f83e10c66172412893e098973aec1208e9a983b02fc21b84391e312fde00281da853f0a7c37c4bd584a60cf25e2c6d30b861724056873d17a92d4673b8e851c122fdc749400f8d961b445a8800f058202242a2878509552d46aea86cb0c7218fc36885c50b8e1524b3b84bd1cbe52746a18b5093ab27543ae4bb589fa04d25d9ce8f02d239425ccc03f007a39525cbc00503ad2e56102828b13892e3e14b955481df0af408c80ee971b03e40258cd2946b02c451a4b818cae55625a4c35d21292ca68fc946f1ea52c6e7c381971e5d2c5ea5291f8946b19d49e5423380f610641194a278c7218cc51386a8861301941844a29817e0f8431f86332435289e9e286ac93cb3e0c6d7900693c308d411780232d65277ea5b8f47045d2766ac790d8939b12142c449c9a17e379c5e249a5b0920c2cbaa91e093234f649704989a8964aca4bdc67912e31964993864492a71474b1e494d8a2615c2494c519090a1632481cd3d1a6923de0bf94e706b921ce2c485870cce21ca475c47b0b11237e1ab8e7e8a371bf46f64145828a146c99d48dbaf1a41da452c6552771220e44187030e122df2441cb170dfa2c6a3f2ce091d0a065c71d47cb891611ecc5f4269803e005c00e82691389001ea4d80068c5f42943178fec8f8b1234ad047438d5e53b43564737a1ba2d9a383d0b3211d174e46f85d311d50a6e2c3829b0b111af67868b288a531b0c3834481a3d610921ecc95309010a862c39307092d0a6ec548519316904ae788818d005102ee6368902811f1bf4aa18720800b0d5c002406b99820e84616402580d64212002c737000a02ec04784a50a5214ac0d08025036e4b640dc96b70f89009639b808f0a520094ae68bef0535009605d8737000a14a4012852b034248a4a27829b2b160a82047c737011e06dc05d87cb312e151c70d800503765b3c29496b70372009435e852b03421d0c09595970cc61f94947873f06d611ec5118df518c208d41ec47cb800a02ec39b808f0a525adc0dc81b7004a1af429581a1245204ac3a1cffd205e3f0c7bb914d10ee12b403f80e71db9023e05d80050e6e1af46cf95ef2b2e14a4047829b01ee4a940ab92da811f1cdc00280250a5202ec35e87cb312e57bc0df8e1b0a8e1d0c1b1808f05351f2e914944f13211af629581a12b164b64150c175168e1af48ff81c1054114a600280250a524a123e2cffd1eee40bc5a48fc28d7b4b644d2455f805a00c48024529800a009439b81bb28b90b4e1d9828d84da14a213dc6af0d5a112433b8424804b02ec002827b004a055c8ff9094804b02ec002954704f60a3439b8a092bde00941ce91570a8e16242c386bd09d2)))) (q (q (ReplayFast.packedGroup 6 0x5f448a3858a98db187c35349cb92da272c014491992324c3c94a4c698ca2193c5d84c4b98ca19846814c298e06506204ac0950c892e760c297a710a21ee40ee8b9c983b2a44096c12d158510161cc8404980752b44994bf792ee0eea202d7310cca099ca2e979d080a01c41278c28973b316c5ce46f38de618ba5f8c0912dc92f8691296de978b40647014bb39ea61f9216ed2a105ba273a3e5c0f5265d002600487ca800f00240034269801209a2346c0090d192e360048b8c80d300240344971801225c24bdc00912f505160048144972b00245ca49538012254a5ccc00929312d9600498be8a6f002429b472580121c92025c009009511ae004846a889f00242274b5180123cda58dc00928e10a76004829c95eb0024a0e42f180120bc2446c009111929f6004936e94db00249204a6b8012412a524c009271529160049054858f00241634a3b80124dda28bc0090a2d28a600490ca944f00249f64a258012594a511c0092f41286e004925094170024c2d4a09801245124edc009237527560048f1693a7002476249cf80122f82166c009059927160048e28933700246d548b5801222d24c1c0092d0125de004939092eb00246fa40938012024a4b7c0091ffd141e00485068167002405949638012334a4a8c0093259253600489c4928f002491849318012634a04bc009012d248e004950c92330024b93451d8012147248ac0092645242e00496d491df002448a48df801224c2457c0092c5d224e004961291130024b1041258012049243dc0092c7921ce004963a8fcb002451147958012561a3c2c00928251cde00495108dff0024a8744978012125a247c009091d1ba600489828daf002444946d3801247ea368c00911111b2e00491e88c8b002432246c580121b5a320c6611af118fe11090728c7302c41048e048c670e1430cc6552f05182e1d4952c8bb31bf43848a5e8b9b18dc31e86a68b9306cc80845c787e608522e2d92b0351104e2098d408b870bbc5b58a628b5f29b452784fb147504aeaa8812a8a9f195435545278dfe182c38f44d187160e1c5ed44c58cb6276a255c177065e49f20c0c13d030112867a0901b08e2405a240c481153e169c55544818b5a16cc5494473952204b60968a6288cf27bc1c28a04882706d458d8fa088172b442d78acc86130c240d681b51f2d0c267d1904485935ec490542ab87165ed2151d64f1a860584c0a816283e33c4c0f841c99e26072214fc67317e10a6602f92988517099c2504287874222ba064c021019109fe43d891884f311442ec425b8cb62542113c4792891086e1459452843304a40d441ef86d6149a0cac2a31e95057669d8922829f19f416440ef8c6a0a1a064c01b144903063748472817f10cc209400fab461aaa004c15d001218e4319800f1412300a007c00902ba4cd497e40098012057405f83e1019247740778b4700123c9c05f83e123aa47742368f2102ba18fc31985c50b8e392427e816b128e120478a800f0d4a053c06089d3011249a2077c0bf07c2002407740c9801218640ae80bf03de3c9c06490611c4206542388b471e3503260048f27017e3c8430c815d1c9213f4064821b1c4211c478d80ff0431086e004815d01ee0866a718ee083df002430c815d266a07bc72494fd2b9a04e40f041ef801207bc71080bf043211c47168f1a8433002479080bf09fa07bc71093350c32057436586d11a02299463d81911cea24f42a441ef82ba18e410d4195801218640ae97151cea29ac0ca8efb28aa3b820aec0091d21053e00480bf12161a941228eca81df38b48ee40c98b861714ae540ad9a063a94682400f9e5600260078d9f0011003e00483090092011c02286cb0da2171469d8d671cbe273c4cd4009801e0324ad1800f1d2a1a9400780ef015a4e4c00481ef01921b2c36995d5029e0cf40aa80332b262d3a0a7c00f2bba0322077ce95001e1a9400481ef001e0324aea95dd01de0d1c76840ef801e032431f85c30b9203bca33887281df002406486410da651dc1554009801e0324ad1800f098a003c0648c7f03de1b2c31c86d10b861714aea8ee90e7a1d843ae80ef073a0d9491a93fb0b0e4f64be8813b0a9200240a7815d0e6d03be00780c918fe3ba439e863f1929003e064800f168e18cc2688af5001f003c12d873d015a089c71880ef0431096e0778794844f03bc47741ef81921b2c368894d2992111caf5854e81df032462580c9001e18cc36280ef0e821a7c3659593266a18e431f86d119422f147438545097a2faa077d5b7001f03240778b47001e28a2077c00f03de03bc10ccc69019107be06486330c7203bc3ca86ab001e02fc1f086cb0da2170c2e486c50ec21d741138335043207bc1b295e3246a4fec14d92a112e9089e3658639001e032463686330d5619042e285c9054e0e749fd8587046e162409e825a81df003c2e68e94801f0324af280c91c66161c11386390c661aacaea80c92b321b2c368800f006605542a2813b0956053c3c240c9819209e413f8299015a4e4c369895715ea0d0414f8e4117ee03ba14fc27904fe02b49c986d30192255c1a082990d9618e436886c50e7a076c3aa80052516237a14cc0ad0c821b4c71896f506f647fc39e8a7c84ff09fc0648279017e0f8431f86330b12127435289571dd109fe06482790c7219042c48a090541) (q (ReplayFast.packedGroup 6 0x2c442ef86b1074a1fa43f887f3112250648cd85330222571a1e6c3e103ee2b8c5914369af062272193c2bd07022db43ef889d0fda177c39d8b6685cb1bd401483f311490b7e01989fc85ab175c1938b510a3a100213eca6b0c6a288a0cbc27d032e3a2a11dcd4d2c322aac2d58a8484470cbcac04037a10600dc0ed41afaa1651fa01bc0372105054e2428584815300144f6403799a240945da81a1006e44a40be80a920a204340d78fbb008603c44ee81c113a201ec893911b2246113429a91212c9a20443d5887702a644ac8888ff50696541428995f921ca008c36995850e2a15c20d7c0a920a200dc894817d19a240945da81af0a5614d48918049088e2744b438e7901c200cc2c785972256088c28982e4835f02f40548037225206840d78451089a111c16a41af99a240940549051006e44a40be8bb5034206bc03d96e701c2449c256947f0f2244ac3d388770a5906be02f891c815300dc89480a91fea590489540a983723eec0549127095a496c01b912902fa33448128bb50342059c0838f092246012422389d12d0e3dacb2a87910f3a1e9c0a6852b22225804a3c84f52d1102a60dd911b03723eec01b912902fa33448128bb501fe1144889807b21ca0b7c15d8916806f334481281a10a5e276482881b903763eec11d817502f63fd443b80370f4a1ea489387870f2602a43e28f6a81533fd488d9025176a068403f80e32caa24d40d784a5055e43949f3846d0152277c002423babde367c4ec905119a240942978169007a2ed41e6823b03c24a94b8a8b4701c23dac27a912700560da24ecccd1204a0684121912701fe2476a719110848714bc2db8eae847744441e692d92e2a06ec0dc8bb510ae3b548688243047644b4872804705ea449c2db8033197e27644f043cd8376446c0dc8fbb19a240942978551176a3fd40838037224e03fc1e6807b222626d487282df057624725dad597210514b6a648ff4879b3fd421684510896111489491212fe2448c0b583cd095e14b4206881b0f3604cc5da8cf5862a0012647c595191d334667c8fbb02de076c0f08cf51fea06dc82881a101c203dc07f8f6b05ca449c256965719a251fc895912108da16143c884f50a1e1e74894816b295533e60b78e9699eb2414828811502de44aca8294fd0a3244a49ec9121034206f421c8fbb03c22d1c07b91271ed612b423885b71055339e4e1984299cb04740db939c994b5c146524cbb8efe6084b584ca58a721b123e2c077225609a6a358e310f8a196c13448c9a7065ada385c4d50e150b0e16188c898ef33e42c88b6098a3188495c4c278cae24c2609c22105de097cba54bc9877625541714b8f8b5233ca07cc0f9171d06be0d7834b1c8a58aa5c3c1170cae2d1604b818e8bdb19bc11085ec95174ebc59a4a678e6e4aba310c2bd023218824c4c98910ed0e3e1c78600936b01149824995932a166c2d38dc6932b2db42c78b62930363546008b4e92b71cdc0b1490989d21bc44b7485b9b9a18964c082831b1606743108b4515160edc00289b5007118861418d8b033a1f4c310839718ed188665d82831b162a2c3128bc9070e256c61382ef04be0e9c4a183bf1b0a0af431088048fa7641c5c046e387025cbc97386008c4b06741cc866504ce06841418d8b13022a2c0ed8625016247e4bd886472e621ba2312c19d0732216c63b419d8506362c312819d168918969228032833b067445188091b12256c61383a7303a2a2a0cec625179236240ce86611b06314497646259b120e244ad8c2705de0af43ef88a310122dac65d4283932a2d140198a8b000a1b8c6c4830b072e35dc2d48d3914ce2f244ad8c270ce60bbc1c3828312120cf448782851c4e0454b3d895704aa604a141c95b184e0bbc12f8cbb0c4a07dca5b828324661f4c6c292d1050d299e13384b912161612371c995168a32ec3848a8b000a256c6138a67179219846c186e328a1299e4ad8c27170e32ea0cec62518ee0674a6349958b5a35da4adc995151600144ad8f0f1b15256e4ca895b168a076c1da899519760e8ca1349958c4a0c2c15e8a671b1226546c5988906fe2a2ca6188a327f620243898cbb0066609c5a2499594ce1d243b08d770b0e16b45a283b3132a45da533d87f1b160e5cbc78f0e936b1c4c4da495b800a2a2a310c3a30cbd0ebe37383850e660ebca1c44bb870a1b9c25d83c10c424fc4401482f874e156206fc0df1a25098622c8a6c81bf037c68b8d0f0b26343206fc0df04c220bc862959726e653646888235194a369c6094261963e343c2ca8d0c81bf299c1308b1f03b6037a130c589105e256ca6c8c1281bf037c1308d1512b6304c65283a3076a42b206fc0df1a2a098636d826131dd037e4ad873d18260ed406f4c678de234a25d7c1bb2f61256e4ad875f2ae232941ab83a1227e0edc0ed495b8ebe55c48d2482f8ebe3454533838b286e228c4048d0f079200141db93831a1a0bac4ad92110b2233d206fc82f01be299c1c39383175d037e06f81a1212e5ebc897482f81be319c4178a6681bf0e8c6524095a70a025406f4bbb8cee1854c88421b843650d22dac3a51591102e20585b30b6a2eea669c3a514ad07be13881ef042a017265bcf8703563f5a243c48708f2191265ac6db2ad1328633d84c0992f4cf4be04c95824a063a63fc0b12e7131e632d86ca8b17) (ReplayFast.packedGroup 6 0x1a8434284bd0c6a130c36b800503d6178c10e87612c9e01b44f68c1d09ce176414f8a19141e284419b8a1c8f8b13a4363941114621a7c34b8755a62a160c862473b8c2a5fba397d4e705ce0c0a342c0cd0ebe1a14c604277a81a09da334c0b113621b12268c65f11390b165238a5d1ad22a6214ac58f188108d6553858f1535067e1d08a4e819b033476183b70fa503360668685316e00ca066c0cd033e02a40cf92572eb20e72066c589055e0edc342819f06ae591cab686cf0fce0334133938d24be29b40c58235058a0a54352935524f50b1615786b3125a424211ac2352b2e4242066c2af076e067cab686cf0d0a591c3f398b7019a63f43ed40cd86ae0abc878913d05760acc7e0910d019a1a9418194e70cd1067e1db956d0d9a1b3c36186850fce62dc9c1872f0fae4e5401985890f8a0b143aa87e9033e134439d838b0faa227c44e87e3106a163c3f580a517ca2e8c36d99128fd7346c5d88829194d1cee7bf8f6905663d92268c4d101be1f5444f87d92fa62f5c39d8ba0833f1bec1c587d5113e22744508827106a1edc3f580df185e301461b8b830c9e3c2cc51819f07c2308c0948db08fd7163c62086db27b51fa63e287e913d91d563e283b727065f448ff87548f8b1f5c3e247e98d0a62dc1db872f0fae00cc9c185892ada1b3436187e70fd642ac1d087e88eab1f5c1db96470b121a14c5b803327061a943aa93fd019a539c18147eb80665374acb95ef27461fac3f9851f0a46229c5a3813d2b46271c99647f3951e284452986db06911fae85c914e8fd3295c2c78a548faf0edc9c187d38fce1a14c5b86e48e5f0edc9c186850fce62dc372872f15521cac1db9383143e1f9c55e8a6114e21174329887113da1f1690880d50eab0edcb2387e70d0a62dc35280330b122cdc59c95ef27f91cbe1db93832ada1b3436786c30d0a1f9cc5b803317de24942c4872f0eaa1f140528bdb0b1e2f9a3e2c0331a3e163c06f475580661f142c7875518851f1661c8755a4223d5c4ab8f748e5f16241578755058a16f4337873b19ae32ac5d4872b08ba1cba39dc2210e751d566ea858f1b710b16c7e94b7046e08d4a949849004e008c03a82c52b2e539cb56949f2b564ff239dc3a121f91cde0ed93ea8e53164c15e46bf8aa24d8a35bc5471c3613a4c1293628d6314642499060823f047c957462daf724f64012462186ae18360ed90948beb32c415e436192121cf41b096ce875b2a841d68a950b4e0b7a1d6c4e72546139c1938621075a2424378871317020d8487544e7875a551c1d68dcd0c4a1bc455a9423142e55c415e8a59074a290c1ab8c93298a44fa1d6c0530d621d7c55a85f5006618b44f68a590e9622a442488ab106a1fdc45687e30c1a15d45348aa108ba0eb427a86730a56068415e8729030615fc35b86bf09ce1f5c047472994b2231c26294ff142e30044148aae8d631d7c943462d8ebe2ad48aa85f50066183446380d50766176caa8812b083643ca306c5f5006618349228ab48c1b0e5c52185f514b20e6450b83a50e12639c51783b30c5917d63af92c5064d17be32b894c8bbf0e5ca314533a31e3462296cd4327b232da28ecd19014a2f7a151c2a3064e18841e6c6f1072e2e02151c75f064e188491483570fa6494c0ed832706ca0d8448482a329724f64bdc43c1a73a51341c9c7130e6d0da6533853f27750d1639b85392ef10c9e4fe834516de0da456a8387057a3144588870307262db419387df0db62c0444f889d069202c441a8aef0e3e0ed430287e716d2181c5b396ad0ee24ad41e64393868a2dbc628836915aa27f43af922926e649b45ae8b2316d22bbc1c8c72b18790da61a28b6f07262c4438886c3057a196c4fe83910ebe1d3c5b69383071650dc580836926f10e461c986c328460e421c9c9fd057a196c1a28b6f0cf2564c3aa875d16da0e7c36d838b286e227445187ed106a202458898530d4a099c034932b054e0e540fb949116010e465b689fd057a1b6cc7788a31012227441a838b068a2dbc33c9253073e2c44b8f83c10c0a17ba1a2c393068a198458089fd0a3a2db41c882bd0dc21ccc44e88350dfa1d243b0851b3216624c577451d857a0d143308b010dc2099c37e865b0732218c0fb851d110e22a4c858f810c0a2bbc33e82f9280601a4b7b451d93fa0e0c3f5949116211006324838b29850d165b3826718a20af432d874911ba2c442008b6d0de25dc4a1183990b022c8cc93973103ee635c5b4867713020be4a01893f00d222bc1a296f712ce17d446f440188022bbcbf3874a880327f41c5872d057a1d24976889f113a4b0441a8401160261cc30287612b35100639683950ec2450a1c9c9fd15aa0af42008b6d07261b6c99b88a310123ca458844019b9a314415e8ad50cae1bc4200851d15de09b433e852d0a662c8c9148581256a0fec1fb91ad12162914350958105c514ce56a89fd070e11b40528a0b0a66076c3a483571eee5814848453386ae3db2296c67d15aa27f41c381db0cae1d2446e831506160e5c4e09389241625445918b8716ba047405285a52026262479e451d8dfa27f446e8c931f022c0445689c10fb25f4c591440195aa27f41c386fd08022204577440196ce195c56a87490cfa1004185839727122544b988b8709f2524c49944018dba16ec4fe83870dfa1ca4580951d0c1a))) (q (ReplayFast.packedGroup 6 0x1c4c372805f0616196433c8513027a14640258027003e5544138846b08560cac19a81f500ca1aac22b934f23950196b7e95ef211a423c253908a8097005c09d86590136012c45786ab29c23c0a031c061001e017c021874f0e26196433c8033064e076cbb180632b0604ec04d900b294a125a031c06100861d3c38980332ec6076c19393830ebe0d1c38886e50d9a02c432c867900c6558447b9585201611fc0a78b65192d018e030800f00861d3c38980332ec6076c19393830e221b9437d86cd061619e403180648137005c28c813b1e010196058865908fe24cc4ba864506d64e14184406380660af43af83470cb21544a7385130a1e0d049f086050bf226546d6400f80861d3c9c187110e260184372805f0d9a1d7c18580b10cf2219c00794e7299e0b9c03291f9089e018ca91923d00660d04bb1821480cb1d34a7a406380c2010c38986790ebe1d3c02f93830e221b940588867001e539ca6782e725fa1b3418586590e9247e4c24844f2a46418c91e95b523ca0d04355821506065d8c15781a11e7242ac16883b10ffa1e9c1e88151203d003e00b93830d9a0c2c05886590a3e148c1fd83f50276026c8fc864530920cd4232896b031e07d401996fd001e4ff2030c01700be010c3a793830e221c4c3af830b0cb219e42b8804500c61914c24858708ca4ff4030959703b657bcb8a92fb09364e8c0c5939f0929018e0218713008a15c402f874f0ebe19642c382730c86127c9fe8061a70659b202fc0430e9e4e0c38887130d9a1d7c33c84d30d3e1a9426c842900c2017cb8d80ef00ca136c35284d327066124acb8b4729c615549a091e500c503be05892b50a3e026c2434061802e1a7c1858659090a11ec5cc83df04e609c401485870276522ca7394cf1fbd017e26c87130e22134c21480430d3e1d3c9c186cd016219e402f92b50136121c030851e8137005c058827304e23c0c09d852329ce3e6c0f7405f80861a9426987110e9e1c4c02f806584e609b4c7e96e500c7011435994d080bf1c4c021857109b2134c26d875f0d4a1d3c9c18679309228ec022805f00c6637c81e909080c746bc4e4405f8ae2024c9258049af7a238485f404580663142021c6590cf2010c022804900be494a030ce5d1b0d017e1b1864508f64312024c19903b5011602183950cf2196435686a704ae011407e926d06050116aa386790cb21a9c02284550d5a010c1ca9253076a5f442bc4045a17a0112023c7130f0a161a022c6590cf21ab4353825700860e5492983b7064e551c1da836528ca5f440b08d428087010caa39253002e19e497986590d521ab422984db0616622405883b704fe0b3c02291db29c2011c12c93a31ae658cc95390c512f60dc4a224047802e114c1858659067e0cf4129968327e6187c9cd8a7502720824014888d012e09cc04d40458d9a499a021c0170616622433c8659008653fcbd8837b03e25f442c586432bb61cec19e824f06064fcc51696830d4d010e92980b10cb219e404b80430e22276a021c0170cf219641b8864508c6242c04b830b31123e2402186612e6e274c17f8301022e4724a3d8af70c3e03bc8624043802e1964be895db067e0cf408b824f00520c0c9f9820900e631b200dcdf320f5006637990c4802f367c00d8047066e005c00c818f09ce1cb4021804526521d849f54047808601143eb80471a860c9a023c7d709ce006c19b806100be010c022806300ca011c024839f1a8623c447492370db622a491d876f0ca24f1c46797b111a101263eb8043008a0694030806300be019427388f1009215144a2837d2de222fa2a2c59911ad011e00d87d709ce018402f8049008e010c022806300ca15140d288f111ce234c2ff87550cee23ec38488e90c0a239446b86490fa5151600d87d709ce018402f8049008e010c022806300ca0e7c6a1888311e2239c47485ff0cee23ec36d860511ae4edc27f44e780c2017c0f08d7b136a010c0228545039a350c27383270b1e23622a2c019002e010c0228feb031d0ee601c83268037010c022801b1b3e0ee42a288ec8773006c4df83b913d2164c4d543b98036367c0238043008a19fc1dc8d7b136a1a043e2906e8faf011402181cc804b19e4322401b8cae0cdc03080490032006c021804500c6009400280b1072e39c4ab88b811b3e0734bb6837106ba24cc0a094a10aea142c4da88df0e2e31843eb87e789865b7a012c025072e02c45c08019002e063c2ef4025a5ea00940308019066e04fc02f81d7002e3e648e88f5886bf0e641bd402580c601841af8019066e04fc02f81d70cae255497a94b9004a4244af084831451139e021804509cd1f6e16383ba8faf0124023869f0bfd1d5602480470ea91f4e2ab8cb48f8b26fc4ce855713c51d5630a85fe8d0324ac4eb822112c1139e0e68d4311ad0cde19b88cd09ce231a2a2d2f51a85139e2c988c2866f0cdc030805f03c2010c0228fea866f018402f81e111664bd402180451a850a7e4c89080845b537c9d285210a8a1bd42f440cf8246489a036d41108aa48cc12687150d0260bc036981902e601ec11684c32e8e033c179422d80da60640b994110e2a1a04c1784552466093426b807a80db5044274968d09d213c436394110c0a48cc12687150d0260bc037817f02f205f43e284bd09864f8c6ca863512da08b436b89df0eaa) (q (ReplayFast.packedGroup 6 0x33c1c28ae5064e0c1c025889d0fda20d46af9873233a15443028b1f09d2017c38a97ff043a010a067c703163a012c9a88d8e802f005c067448f802e19a2172c01705c9121e00b85ee88d7005c4e54465802e1312095c0170255118e00b8c8285eb005c17a445b802e2e52119c0170465115e00b947c88ab005ca22442b802e51a2214c01728ad0fd600b8eb287df005c9f943d9802e49ea1ebc01723910f3e00b91168763005c7814359802e274a19bc01715610c0600b8e2484b7005c12d42ff802e188a173c01710dd0b4600b8906859f005c6b942a7802e2532150c01713710a2e00b84948503005c4d8427f802e269a13bc0172549095e00b89a2845b005c1ac422b802e266210dc017132d07f600b899283df005c4c641e9802e261a0d2c0171309060600b86e882a3005c4be414f802e25ca090c01710d9042e00b896c81df005c4b54083802e259a03dc01723e100a600b802880c7005c03d4045862a0d5c18387030dc24efc44e8897106a357c2a8804511c20e14041858d22ae1d843898043043a018a041c4df0b065dda022c327277e227441a8d5f0aae0114575808301de2d4a041c327277e227441a98730c0a357c2ab830712824d0c5688b550cfa196cacd82f90ec21aac32f839f123101169df889d106a61cc3028d5f0aa21fb432783070dc213a407783851b1a0c6409481f7008a5044041894126862bcc56c86890cb6098c17c86ab054e09e4134822c81074efc44e883530e61814a0883850c9e1b845b880830e2643245bb4083a77e227441a98730c0a50445b883851abe154444b91950fee010c2f38a3316ee59842a4839f028e30a2022c327060e193c27480ef070a363409493bf113a1fb437083190ba620d46af855130e6227c4138727062a048457d845b237e5b1c1f0959d2606238c5b886c30b7a50143369807008a042c1e78281010607a40fe876a82434efc44e883530e6181438a8045043a5f5a077c6f5277e18cc44e4063860e491438197190242018c32a873b029e03bc59383a104420d343fa8b7913e5053e39383070e062b945798385277e16f444e97832a961bd4574412182422b949b493bf15e62274beb883532290486077838526d20e8497684d1164d03be9df8065914620243fc4063860e1c0c5928af1277e0e8444e865f0fee4f7c5b8405f8dc22c9c1c29343063236745924045808a15446af88870ede012e1c29436808b0e14021c6e1060e1c0c399889d0fee30541a8400f802e0c2c05886590cf2003c91a93fb0096017ca37947b239e1b5c97c804512fa1e1462891d73192018c00b804300be003c46f804506161e1405893fb04ee13c433c865912fa19144b5923518a21d74a3786d725f2473c025875f00ca180cbeb81f52e6e14dc302869f03ee0ca408980ef2f8616dc7d240ef81de2c645bd8add16962dd438198210c9a1c8a077c3892e7e2862032c01718a251bc8e7947b073e0c2c05894b7045620348f88365008e350c64089ff13ee27c44fa8c771409011600b8679001e1d7491a865927f6010c02f946f0dae4be48e7947b0096237c3af830b016223dc02296db0846180c2fd988724e252dc8f886050d3e1a842e7880d06ca113c6a18327166a018670185b72365011632c88df28de473c9da804500c223dc36b806504ce0dc41b197c91a8623847a7858713da41fc7e782b52201019647b865928de1b5c8e788df0162053c09280ee80c3005c185899909da19144b581f506525cc2022c0170cb251bc36b92f928f610a49da88f7061622bc022899909da3c0c24b846b03ea5cdc91683d8808b23dca3791cf008a0184031c497091e4ff2030d46f0e99017e025800f27f619e43ae923500861d7c02f806100c64be4aeb892480c7019446f80b10cb2025409086d3029e018c1eb85870515053e32c83dd0c8904862b8893303b60d94077cd4311c25fe2032c01711be0c2c32c899909d613b4485864512d6076c04a842b08ca11acb9197311a865ec45458065068243a48e680ef05ce14142278cea81df005c32c890b012a350c193818127e64ff41508bc51e922b9c586822116a901960ed85170a1a142c6a1924f0a61018600b805f0096003c9fd86790eba237c91a830b01621964b6d80631216191404a806108ca24ec4b389db296e08ac0ed97310682350c28b813d0a160c9c9f993fc80c7005c18580b104e609c41b180290da60cfa030c0b10cb219e4322922b12761b4c906405f801e19e491a80430ebe0c2c3c281db1341012e00b800f27f619e43ae88df246a010c3af830b016219649ec895b024227541e0897d0f0a056c9a587690c8a01dc03a806f12660d0404a846512d6277c1ca83650b0e474410486032fa233ac30f907f13da23e47d493ae801f010c3af830b016219e436687130e9e1c449c1805f00c21b94007804b00ca0d0407782e725fa0da4831817300c503be32c852508fe13dcb41821b0c8901969c1946f2ac205c481e94e300c726948cb404b801e018402f80430e9e4e0c38887130d9a0c2c05886590cf2018ca3d88f708fe13dc02589750c8a58ccaa8858b2869018e00780430e2619e432c86cd0e9e0184499804b05ce4bf4388830b0682473403193830dca01941e8860880cb404483490868097005c18580b10a4a11fc1f78b6515ad003e00b8061001e010c3a793830e22) (ReplayFast.packedGroup 6 0x19e0028a4d13da2aac1d68ac314c62ae4183858f123e1b8c54f8abf14421c5433b8066893736cc28b851e85431c24c734283833a0a0c131c19d093615641cb978f0162195c5c087470c4a365c660806b04c60a840c5818d0b0a164469f867b1216134c138846a85431c0cbc78c2d061602c4bd894ff06f60a845e7825d1b260bbc33788290bda16343f086050c0e1ae443288351b22164451b98750bba083c69f84070aa2127a131c49b072e02c45c0819d04c618922acc19d093618941cb80b1170215642ca8b4c8ab314340ce449b89360674141c5930505126e2ac8a91033a001424d8b4c8b1b0e845e78c131b2515663af81990c41155e0028a908a8b11844bb4531831a0a2c493450d8b2616b419344f780ee05145a040ad815a2d3a273d8830a320a12268c36d02a1129e36d91a3257d11be36d955f26e1081e103802888cf576ca9242a584ca5f1a131c58f1ae909267c491cd04c60a94858824918fd108608593fe8803164c2d48cf6875f4ea4bea914e850f03d450d40ad800a399200ac0ad075e304400a8d05194608841d0870d050e1d7c6838d090db60d245d6884518964b5440093ee850f00546828ca3075e304431280ad0cf20a1c67984011132037a200c70d0742088423788690eea1fec414859f25aa2eb458e8c65076e4e0a143cca3015a1a149408b1d19fa0524940858509cd02b600a8d05075e30443378d0b0e0a0ea490a88ab0fee100400a83af1822342c2108d0907520a1c0568bac850f00541d78c111a16341433787050752485445687e3050e328a056c661111e02b2210c3af1822342c1d480151a0a48dc45587f70c4e100663284fb19450ebe1d78cfd033a1394395840118ca005468285bd1946341c769862488030ebc67e819d0802342cc3f85a319e6169c0668b1c88030ebc67e85a503390ebe68383af2e32342c00a8d050cd618946518a33115622a441a876f2686340c9fa8bad0fbe34241cb978f0b422c721d7c3af2e32342a1d7cc65080219f400a8d05163a0eac65183af1a12195c6138d070dc204dc91b86050c0e22ac68193310dde089cbc186ab07021eca00ac421002a342c20084a716390056233871518ca564c6838d09070a134468192ed113a328c00a865e874f0e9c1e144d18c4a5f9467985910339119e6328d0719fa1344685871108ce340c6488d090c4a46749a6888688cf13446858c651a0e33f423383570c4a15c463d915288cf1d7c68484670c49134667e84010b662c72210c4210c4e3422210cd070842134427b92451a1513de532819d171e146c1738c1089a32c740ce849b8b2a1892210ccfd033a163c3124401800a299218dc9230b0906760ce8a8885130adc17a8fcc843b19e410e422d8cf231e20cec42109a230946be819d1b021bf47c088a90ede08b46bf8d55080219045e3422d9afa06746c086fd09a230947c088b110120ea41169191178d08b624d8420833b10840588289170235f4210830b01620a246bf831b1ad61c4c116819d03dd10861448c75000a0e0cb89428989a230941bf84211b020a246be442189a2309421084f71afe21649228b43074e15645e3839518ea2a2424ac495303913deabd84219ad635f42b884210636244c6bf839703b6632a273d0c5289a40ea268c4d11b02139c5a18687076a18943ae87130b3635aa273c4d11b02263cc428d7f1ad60c6c6be44d19512129c5a183b30bb60014bc79839072e2d0c65c84d11ad613662cc803289a30e945a18a890a56001418a8587215653f40db9003131240ca253c5a10c490d4633e9749061602c4136865b18f20be41f1973326f6042c0a7964b0d8a42dc171431b894e360418d85b316850c6e253852b0e5a0d446c0831b0065129e2958421094d13169c18c3e894f2d0c2cd862488cf0e14c87919c884312644898d7f0db632e4c3a88870ede4dc42338421178d127e33d8547162a055c0ac846b05321354031449b897210842c2431b9afe1b6c3a487610dfa126c612831b0b0e43140ed859d034260e42cc96b7037206dcb8a929e893735fc33983a9319e0c6c5e3446799fe216495f44219972119c2108d7f07325c3463a8357151200141c197108843003c63a8421151212565bc880288cf18946c082671216167469b4421951231d4002838330f22d0a18dcd7f0636161c54497b1072a4e0c0dd929086a30014544431b8c4a16845a1419d823206740ed83650b0e4a440258595151106761db81bb0b0e4f2a08cc119033901b6210806c80cb18f431b80f50dad017e1dd8f9880970c9c4fd804b0b26281a025c04b00ca017c502838908ce0c6c4f5404b86a2012c9fd89ec8097012c4f5805f140a280c3ef88a310120bbc5b589f086a30c9c02589eb00be28143898a0313f227c436d855710764cda025c06500960c6e9c1874f0ea208769c197b10162196c067c09713b5012e50189ef00be2814373821d113a20d406798210095033e4f7821d019e0c1c4f8421d80be50dc50240cf93ee27bc02f8a050dce22743f687f7106a0c6c18c81f7064e46747d880cf0c0a460c9d797ef043a27c43818350819f5c7c4f8406580ca551c4fc406593f6163c193405fab261c4450085bd13e21c4c4fc8a03064e1d7c4fd872b09ca3b4cab889ee809761d44f8404586ae51bc25c839b0b02288c1544043808601940254043808a))))) (q (q (q (ReplayFast.packedGroup 6 0x148e38b9d15bd04be3758d0b17722cb4097838d03f2316c3da87ed063d034605586eb01a2005432581cf1b320e14398889d106a2a440028b4d030a267c35d990b1b2d073e14180d181a234ac53980051c390346055919910be20e41f284e31d8e3072055cc7d015631ac64c859118e2138c2e589691c7a1814a088c9a815731f4c108b0280cf0a0c00380ab00ce0e5c00289ed075a0e642c980d081b707540e780f101b5051627683130d8903465208a1519262a9a055c3970732195c378826d0cfa0ecc2ed97550dee1b3c06882e517765b7405540d1aeaa1b3c1d9842b08d2176c61383970de2034439e8e672c6a126a068d7550d9e0ecc37b826d0bb6121c2158469184e19f432b86f10e7e03442dc9485205601dc0a282d681a3195c378873f04da309c1d9846908561bdc2ed84872eaa1b3c33e81f10c2e58d4109824f0c060ba449d94b101a23702127c469076619f412782d305fa44941688173039d093e9d682cd0d59084e5a0958b0e4a073a0f8c67d193a499417482fb01a2187cada83d509ed019e1cb8005075a019c4f6826d0766176cbaa86f7090e1b3c9178a85000a067e2c88aaa815703441744067872e00141cc837f00ce0edc5108a4d14c60bbc12f830712861b8c55f8ab916be503456181f714e61b8432992e880cf0e5c002839906fe1bdc033922908ea1d7c55c8a21149a2b0c36e81f905de097c32692e9060e298a033c6f7055e0e5c00283ad0cae019c33c875f0d0a48bc0f883570d9e0df413980ab033e62c2055c357055e62c487a80ab07420acc48a96e5059102aec5890f505763f0a033c397000a1dcc531400785061bc4a7f983b1702001c7cc93cd06f2389c1bb800504e60c144f683ad05ca019c5108a4d0dc62ae2033c5d907520a82003c2830cae1bc45c0983b29fe02ac70c80070426019c30a97d71cc9019e1418067000e084cc1d83ad058a27b4177824f2f620972127c2ef073e1764c7888ab0fee0b8412784fb14190b861cf85d931e222ac3fb84650b3a294427d8a3c858b0a0c033800704260eb414cc5931549084e0558067073e195c8c982e10de22e04c1d94ff0436001418597b111be139c1bd820f0c7a190c13983d70ee238342c586050d3e1c5c19f813b079e11ac203921d05320bbc1098bec853331242ce8c1e800f0a0c0558067073e195c8c982e10de22e04c1d94ff0436001c002830b2f62237c273837b0df6083c31e864304e60f5c3b88e0d0b16181434f8717067e04ec1e7846b080e487413798f1116220241098bed135a3372109c59d0b263542003c2830de2195ca7f983b0156386403391931702086c4f680070616139c10783d70ee2162c19f813d027610a414c9286800f0e7c14182e10cae0eb48c986f129fe086c00386a10bba1dc4b8383f907e6143c133846506f60c1436792c9084a084c2ce8a5084271764c7888ab106a1fdc5fa834f0442051c55d854b0589001e14182e10cae1764c7888ab0fee0eb48c994ff0aea1bc4109826708ca246c1bd8007060a61ec2d7835705922fd48858221099229fa164c35714a21324885421386ae229412785191fe6084cacb9074842f164c52b40ab80ce60ec0558005042d02ae20e80aa842f0e7c4f685d9075a1bc45c082170543093cc7888ad0fb20974b9782a114b509762c98a14849f164c520421788ca4a1a055c65723261bc45c094ff043615d418597b111be09741bd82730a2e50d410a807900e2094426e833f0a3204ec22b849f0051019e3788b81307653fc10d82e10aea019c175824f042e001418597b111be0b241bd8517042a0944acb80aa842f0baca7f89ed075a29cc1778a212f621194c93891b150a085ca5b964b000e1324acb8e6a84bb53fc10d830b2f62237c1bd86f90a2d093e03386f11702195c8c9983b29fe086c17085751c32093c345869f0c2a187412e800506165ec446f84e707ae0dec38b858b04e60cfc09d846b07220bbc9448c4e87232fcc5f485911785093e378865729fe60ec70c8b812326086c17085750bba1dc41f98519049e0974002820f07ad097617589ed075a298c5398abf05de088451097b108ca246c1ab8a85000e1324876424f85d660ec33b987b0bfa001c367955b06f611540df85c513da0bbc51040678cae1bc45c0983b29fe019c70c824f04ba00141ab89ed15560eb453190df0b1e088454f943d157d0976378865717020e7c8c9821b0aea0c2cbd888df09ce0dec37d820f04ba0f5c3b88e0d0c0a162c2c6859f19b2303c5d58cad072233b22cfd107070e2fec2f68b8a8b1b27b453185ed157d162e19794cf16810f5e185837b04e6086c1f9851907ae1f7422a424f8de2195ca7f983b1c32464c5c082e10aea1a8435285dd0ee2093c28c858b2f625f34499458bb07653fc00283572e0e27b41d68a6314e6099c232837b150a1b3c26492c91db243b2033c39f0de22e04c1d94ff05c2019c35091fd083a001452689ed15560eb45618a6315720c1c48f858f322d1076a7f830b2f62162a033c6f117020b8432b9193307653fc10d857500ce0c2cbd888df05920dec32182730a2e07dc37c8215286a01e403882512b2e137419f88db0a3204ec5618a7315720f3c01498d7083a2afa28bc2730c860c2c32b91930de22e042ba833d050a51bca3d82cf0a3204eca1a83cf0052137424fc9373241) (q (ReplayFast.packedGroup 6 0xec74140419d06003472195830a56045401f8eef0b7a16ec96e881b0fa2231401dc4f529f900367418ce51cde05bc01f8eef006217042df8109008206840de8e2f0076021c3b18765101e1e3c0f18ef700a213d40068e79035e111c77a96291de5003601f8eef0b7e00c47418ce51cde042402081bd1c5e00ec2e080870ec6203c0f18ef7001a20442de852b0a7a4b7477940419d0605bc01f8eef009a16f4a26852b0082206c41f92dd1de614f477b843909fa15a42db920f1de901067418ce51cde042401f8eef006217042df85bb0fa2078c77b853d1de60104217876507d2021c040846d1c5e232c709403f9d06032c9ec816f289a4e7411280cb289a05cc9ec8e43005a07c475e803f1dea03b412280590b6e3bda0b9c0cb27b200fc77a81f11d7a16f42dd8e8302de51349ce8173103e084c77e8245087e18420b9c0cb1d064e74a26816f27b205cc112cefd04273b3c278835509f221cc38a968282e7210c0658e83289a14ac9ec8e43005a07c475e803f1dea03b40268245087e016472c8ef6819700fc77a81731dee10f40d081f11d7a03b42db8e83037e06f47768e2f057212b426780ca82e73a0c0d0803f1dea07c475e85c10b7e16f467281bf037a39bc7768e2f1d420ae401d80871de6032ca58878f020a04543b2802d1c8500fe01f8ef702e64b5c77c4211adc63be201fce83089607c475e804d0b8216fc0b789b319ca03fc11c8e6f042251349ce93d90a5600740828e43005a3b3c180895f1dfa3ab4220803f042638bc07280871135084e2e088b912423bca108cce51cde08e40f88ebd0b8216f40df81bd1dda38bc07282b907da1e443e482251d5a092c76741ff8a323be20f8cc631d9d078e21c85bf0b7613f41f541af88a215ca02cc53d1de601040268059086a5a6a02cc5bf0b7a14ac29e8ef3086a104202bc23d047e3af41688efc80a316fc2dd83eb118a10b4779853d29a90136741805900ae16fc2dd804d19ca396c0b38e431d9e5c540f884f50f861ffc109404d809a3b3a027c4af035d013673781e31c860d5c0b38e5b02d63bdc0848051009e013402b85c10b7e16ec18a80b106d206840df81bd1dda38bc04387650ed61e3c3e083ed2c5607fc1578ead296e3a720f1c0590b7e16f411d881b03c6396cac1958b0a5602c419184110f2a3bca0f1c04f009a016402b81650b8216fc2dd8169021a3bdcb1b82110f761f0c3b187ff010e02047178e1301e2593c23683e91dde145422694f303c6018a11dc05900ae16fc2dd87bd0fa20844ac595a51cb613d4109c16907d63bdc28a8eee842317042dd8315065e079a0f8c5c10b764b6442b831503cf07fc74e41d583623efa0cfc3ab0746338a059c0b301871c4c2a640b3a48a314427480c3055e0c9c3898053033e237c0ed83570c5a0dbc0598c6f2bae073e045924d2f7502ce9ec80b30a91067e922836500a6314427482a3064e1c4c0ed88df06c60d5cbdc93d9297242442c484970ea24252061d719018649141938053057a211c4518809304e3022061d24500a65c641518c4c80a704dc0d092a300a627b4061971915290346c44865905fd014e09b92c500a62a54061c1370b4e2a82029c2bd0e26014c27488df1486034436d8679026e0abc0d08a5906ae0d2450b865b0186096c179896f155e1bd49b48aac81870abc09b81a103b629ec04a80c31f3d0616058967f04120cda09bc2df01a2061455a8a590e120e9402982bd0db6067c43c8aaf0cd604dcc6786050c0e285c9ea8aac833f0c9c52c82bd01a21b6c0c283ad0ec22ad41d28a4306ae12ecc9b82eb250e0ecc97989ed11fa29a20c2c2df248a0c9a097d71f14c504b6c42804a8257163c53c4129874a297a068c3ad156502ae713812a813b0e5cbc7401595862ad45318703002a28840558a4d013a3074183838115721bc42c0885d0c020f843f88891233a466c35f8a9e815700545618a63156a0c2c71a83970b022aac54884e30dbe6084c51948f110e0f8441985910a022a14094890b31520cfca37937c802b2b0c5318ab5002a0e6433b867d0d2215d4b748abf13da2a4460e82110ece2ae200ac659002a2934185839b0972626436598952f62120c1dd818b054a0d6200ac0150de216046574015862a027455c8315002a2aaa04ec09d2b2202ac542819f156902ae32c84d312165f841498bee813b2b0c2c0847280d723d4161401580d604b405580150b96525404e40ab802a099c485809d800a0b0a035c06b18fa005404e82631b322f3c0f3871d07c218142d58d3f0cb262a49928af524d5027600a8267152200145a685ab121634fa035c557169900560c28015025e03440558cc1060e098c6cc864b08ba1bac1c28aa3113e227445188270fda202418c959d03ee11dc04e826727a60bac17c806b077d06160ea83e508ba138c09780ab0dd6099c0c2884d1096213c9608817114250cc0e78503062e2a8c0f88ac4830b04bc0ea845d09c6034405597a7030a084c002812c8427099c1f2864b00963b1c9b5883716fe07c61cc86652f49061630285cb0342061411d848128223f620eac4e3025e02ac1338a73000a2cb40c281d50b5615fc1308cfa83ab21443dc8c5a839f138c763412f81561bac0978a9114e628840fc884110c21fc41c0979e825f0014055812f039e2f3c2ac8b4d014a36640c28948839f) (ReplayFast.packedGroup 6 0x45bc2a383d322e257f4739916b20b6069c121411980660c9a065c09f01625712050c1190579027e729858680174294050916b0016027c25688231f89027e00593d90016241482d8115014245ac065852b034206f47e280e728fe1e44405917129fa2094a98851922ca597c8b4913b06461e52005c00b22de02848b5843d0b6e40040b58121013e3f1407384ad029606840db800520b645c418a8109244220aca3f846d0f22513c3ce86472f3604d204fc1212002222404f414b824240040b781d701ee027e910809e8243002c8b780a122d616dc02940a18196002c8b780ff0242416c0a591710afa06f40ac94fd200202fc0b581090c4a05cc099879d014225947be4173a44200142c394171c610536225968e82972d1c06584f50242416c005916f200209e40b5810922e2052c09980530f3a05320afc4b522d102860d081bd01410536090905b02de483c13481a1037a3df4050c0a11f89052e1349220824303fc49e40cba89a3ae482d800b22de06f47e29583200245c4027916b01fe02fc0659221000a123471880b12231032e800810922de05ac04381a102661e643d68186817f13d4c6882270896121426e966b247d028604387910f5e59542c88188809f16dc019400b82de02fc065800b02b2483a005c0cb08a226cc672905b017e14f4295816f02b606f40df8fc522c202847e281a122d2013c01b80e5001610d48b980ed85ea44ea027c2552275002e7e2804f001644ec12c8255049645cc05d87cf21f5032e672905b017e14f48b4852b22d610c406581a1037a05647e280e72c523d7c027878f22ca0f2c3c391712a0a532c28790011efa391c1fe40cb86d202c4bea913a817f05bc0af93bb037e389a050c4a5095e358c8b4409f99ca416a040d64f1efa12d48b48535007a04340d3814d0f5244ec17a812122e600dc1228d6e80fb03bcc23405b888e0ab202cc32f26bd015e187833c80a30fec026cbef3151010629f8784807f05d4031403b84a6175cb6c94c08063009c2e3402f8d1a5ab2006ce8303b606842df85c1001a396c01f8e43020e00bc01e803b1dee016419987a50eca01f40188eef008216f402684a5017e3bcc1e984b5096238bc02b80871c2639bc24496a90ac25bb49d38a6d04ca020a026c5bf0b82003472d803f1c86041c017803d0eca00c47778041089639ec709807f1df238bc24296d680770104026803b1c5e00c477793ad090a3be2026c041007638bc07a805b1de60144709800d1cb600fc7218107005e00c4777844b007a17042df85bd094a14d420a881b104220443b287cd0f56020443b8e6f034206cc74190791dda05f415782db00c66424756403b8b7e17040068e5b007e390c083802f007a0144709807f0eca1e943c7876300b63bcc020804d013e028443b92cd126a14ac20482af118208e410f8ead045e007c01d8ebd08c63b3a050c04103425464741409f8b7e17040068e5b007e390c083802f007a0144709807f0eca206c02d8ef3008216f420a852b2e363a0a02dc0311dde08440204057801a396c01f8e43020e00bc020803d094a12d471780e300fe06c402b403f808200c4777803f02a63be2017c0311dde00b472181ff00623bbc020802d1c8600bc74e802b1c2603ec225820d00f63b3a020ce8300823bdc0188eef00b6143c77c405b80623bbc0208ef702fa6332020ce832d2e3a0c77a80311dde003472d803d009a17042df80411c863be473985190d6253f47378e13020a00ac04087650f4a053402cc00d0a5e396a02bc5c10b7e33a2020c00d1cb6041c21e852f0b6e15acae3403f806207fc7774031806200fc77b85bb0b7e10e4020403f806216fc2dd80571dea1144741817d007e5a4c1f540578b7e16ec018843707d211c47098051a9963a0a020c3eb09ea0fa423685851df100fe0208e82806300c4741403b847a09141208ecf1d5a3bf474e969103d617542bb8b090642020c36240318062010401d84f500a23bdc27e8e4302ea52b4ae6803f1cdd014602088130f121ffc4078031001a396c01e804d0b8216fc0288ef500b2038407e80f101ee016c75e8e2f1c26015c120961b00fe3ab47678e9d04ea1d8c11181071c8501660288ef502fa010440788190062003472d80592c9a3bca02cc7ff001a396c01e804d088e274411c805b01da3af413f8ece80a305f4020803b09ea37fa020c43708763bd477e82f51d9d00ee3ff87a10fa220b440788190062003472d803d0b8216fc2de803b1c86041ca5e92b30ec60c5403e8005008239bc0288e1300fe028404f8e2f0aaa03c4252840f1de622e477a84cb0b6e623477b405180761ffc3d0800d1cb6390ca5e92b3062a00148e9817b1d9d0106721800d030606440438e13219e38ba01dc80f0f4600c40068e5b007a01342e085bf02ea00ec08281170ec639bc04380811c5e384c07886ff034207040a6814b1dda14d41a5852f1de63b3c7568ef70496274201dc03b1dee541477c403f862a203c40a87c1001a396c01e85c10b7e16ec0868763010e02047178e132c2e09d41008e9d065e3b3a01dc7d1107e003472d804d0a5e15a42db8b471de9003602685c10b7e16ec01f8eef1d06003472181152b0614ac0208ef32962150c2a08ef7087200ec1f588150fa21f0441f85690b6e3bd4222953113660c545a8823903cd00ee0068e43022a))) (q (ReplayFast.packedGroup 6 0x19e406841a380a605f4063819102d246ac44e87ed106a228c4048a5b025b05a43738307071e0c640fb91ad156e46744bc98ab025a2a5a0c8c581073a05f40638761001505f62c08051158a05f40c4c04b0b2a014a0bec17d248a2a720bec0cd0b462a0a096c12d13d905ce339866b0ce227b45528a790cb26472028c05102d7085c029405180a60974384816b0ca205cc4f68bf90e9622a43b7938726e21ad436d91a1154e2adc22f8051150105ce3a4928731e64a8a0b5c0530b02164c55441699482057c52681678b26014a0afc05302be28fc2c78a4082bf014c0af8a3d0b2229020afc7132b26014c52080cd02bb1654025415b8c065c942fe41598372076a0a9c69b058d034e0699181085e461206ec0dd0cf61b5a0a6d00d201d052e07d827c826b32047f440eb86c603aa099c4d3149104860168f3281c31bd4070410d876e1d62027c6c7009d041e00282aa8183192c060406d80da5572078c1a502b903b626390bc81d70dc422a40e788862822071c99b111903861fc84292cfd02fe9be844e80af1b246a3402386760504011914700ad024e0ad839302c102269c1800481030a04247878505e20692016c02d2c2e1bfc03fd7b10009016e2698bea80ab12dc4e78065112500b6016805502ea1de202ac02d00aa470c195909080ab0d4c016817501e22e5a027c6cd09d221ea016cceb01e2538cbbf400ba14a00b4070800b1f8a039c07180e522d63df488a869312c611f414e400b805a0154070805b22de002c818804f00fe260c04486ff2c9e416c0d08cc722e21234b38916b31a216dc201407f805a016c0059031009e40047be80eb22d6331c0ed81a10372416c91091711f6213d40a998d0805b016c8b780ed005a16dc8b5402d805a016c0059031009e4004663977b214a45c407f80bf1f62262418a8005239e44ea016c0ed00b645bc2db916b00fe00b4216843302be024a016c07f00b645bc07685b722d603d48b890a50016331c818804f2002059c016803d010213d4c68844b090a053409080932cd60f2c3b684a5264245a2040c05b22de03b42db916b00fe03d48b890a50016331c818804f2002041c0b3802d007a04cc25284b522d204d42068939079645942258485024256ac040876d0caa416c3d1810d066504d602d800b198e45bc818804f2002041c40887ab0666052c89d4133809e400400590310aaa527482d9221034e3ec203fc05b22de03b42db916b01ea42940058cc72062013c800810702ce00b401e81a106661e943d4879b00fe49bc090916531a2540c67a81328243112c090407f80b645bc0059031009e400408381670ab601fc0994121847244ec0bd806281db016c0058cc700a6016c8b7800b2062013c800810702ce01fc89d8121047203b42b4883f0f3604d418a8a392149052e0d08911214903b689d805300fe016c8b7800b2062013c80081070ad6429400580ed20610486029807f00b645bc0059031009e40040b3802d007a32ea076d77b034e06cc078905b15ee458203fc05b22de013c21e844122d645cc076801880b7002c818804f2002041c0b3815900b6416c09090a500fe04cc967922080ff002c818805b20b6069c852817d009e40043cc87a300fe21da090c00b2062016c82d81a702b2013c80090a502fa0484002807f1f6104860be800b2062016c82d81a702b2013c8008315131201fe295853522d2111c2bc405b82b2052c8b5804f2002002c818805b034242940be81b91f8a039c7849169088e01fc00283152d42262203fc04f2002002c818814b22d6016c85281b91f8a039c7849169088e05f4090405ba14a596c0ac814b22d6002c818804f2002041c0b38fc52ef6039c78484ad22d242948b8817d23a662347be93b301fa01fcb2a805b0f221e3c287879d0f0e459409a961b086e11c418a94f10f7d0566852969709ea052c0059031009e40040ac844d088e45a40b4968b10ed05a68b2916b001640c43d4881d2c99056627a82ad2149052eb7390a4824306847dc410d8342002c8188555125a12dc4e781b322c1013e8528159024242940059031009e416c0b580e101fa03c407b80371f8a3df40d1802b029645bc0b4843d02e61294254916926ca459408687a50f521e1c3c984bf2c360bb4afd410d8242013c82d816b01c2429407e803701e23f1407b8f7d0056052c8b7843d02e6129403984a922d2108c013800b2062068c038810d06660624afd9627055e08bc87d4189a14a05ac07b8f7d0242013c82d80e101fa00dc0788fc50056052c8b7843d02e61294254916926ca4594238807308460f2c005903103463cd43c8878f10261e1c1f396650aa60ee20b9c00b2062068c08696230f221e9cb80960d048a08f48b4917323be43ea0b5cedb2149013e8b88117214a0484a82916f009e429408b95050016331c852817503b203c47e297150a3245949588f7d001640c408b950522de05a427a8188824342940ed90a502d604840a5971502e63df427a800b206245bc0b491650a5606e47e281590313038c2db84ad046105ce08b92d9288e06ec464416b824245940a5916f0872002c81881690a56416c08681a706661eac4188e59029645bc85285b702b1052ea59814a82b32d1c8b5414ba14a05d40a5807906ba44ea0a5c14b2149048685281210a2a11340a5c1750af50486852800b2062) (q (ReplayFast.packedGroup 6 0xd618580b10d8a00d410d822b23f201a4933407b97024c5a034c0b10cf21a64067403581620c2c3628679001e4dd401a83b7270647e49e695510eae271448786370d3e4f8201ac0b106161b1401180350c6e50a41bd4049842a31fa01ac023016200d402481711449012601a80b11702003c2c18679004603243c6854d050e012201ac0b106161b1400780231266046c27983dd07b6009401a93e7028100d6c4480652de1008e064830b0162008c5c0800f0cf26224922896f03b21c4c277858302a207bc83c802f016e243c01a893327b201a4012841f2dbd01a618580b1004625bc00781d90e2607bc33c9245005e243c5c08583311241e405b803512665c5434c9094806b51bc128947b006a4e8c03d8fe9034d00be18580b118f2053c10289b72e6d008e011830b02da0dec06c802f0fca5cd4995820b01f60fbca53402f805e008c330830b02da0dec8fc80d9019218ec04c806912660cf408b820b06a20eec0e2814b040a52dc4dd8df880d356a41ae402f8046196c0b6868f0d4a01a49954023861605b41bd91f901b2032401184d709b600bc53e81cb0a8e07148ec402f804603fc03880d92ae20d7410f402381b20c2c111802f01d6008c19e8c7f2bb60964c0b4023844600bc07580c9061605b41bd80d923b204e401195770449008e8fc83bb12aa0c2c05882271c2e0b8c12b81ff2bb6008a075c16d0fca0c2c1bd91f901b203244aa83bb23b2191409c81bd040203ac63f402f844655c4185816d06f647e406c80c9016207140dd977d2f0e151cabb8445001607c4989806304a209648628f5b068600bc49490b52212431a111c30b02da0dec8fc80c90d1e1a7c53e82232f1e07142a3814b262621e4487422382da0c2c1bd80d90d3229f405887610e8e2e645f084d500c6080410883d90406121a0b6c22f02da09b41dd816d01b20c2c9e6822304222c5a111d20f06ba0ef2108c11709f2094419f416d81b25bbc0b68e2701564f3418580d904461d841178fcd04220fbc98b422f861604040ff8f52844709cc13881a50c86505418580b102a2099c31b95710e8e1a9434f817b0b0a145c018807104a213744998519126d00c601893e082f702c431b874704e2099c2c0853082db02c4139863706e205ec4998b47043e1d1c03384f502d9049e0938584843f1d8484a41ed97fa0bbc62e417ba79e02c406c95db0c6e18f41ae82590d520c2c128834306e2054413882730ec21d1c28b816d8b0a57a4093c1330399036618580b1024e054438a826d04ce0364ab8806f00ea03240b6817702f62034be48fcd2d064c0cbc3416d81b224cc0ba9094824f05b4185837b23f20364ab880c9024e06ecbc3813d04d61e144e68528824f049cc91416d86160dec8fc85d102da24ca093c30b06f6036403a80c90cfa5e3c63f80eb024e087c0b681ec843f049c33e833f02e207b609c82e3116a151a09cc0911172151a093c67d24665ffc3e586a305c503ae185837b23f202c416581eb239a18a438a8215024a0d4206cc06f01920c2c058868f0d4a1a7c34c813902ee05c41a180eb024e0dec53e809702965e3c06c82e303d647340d293e4829752dc9e88224824f01d4133827127c24f9c3b084850e8d03ae058869902721d843a3830b02ee0d0c34f9411239a134c0b8817b0d4a1a3c03a80c90296246c0f6930309d200c4ad58209043e049c0c580eb23f2224ca1d40eb84da03ac032822300963504673850d2ec1088e20992a2843f0a9c139802883db134c2c241398d3e01d4064830b12660cf40b6813d0272087c9f39411044607b453e8225a626151a111c6990d3e1a3c03a810b18f24f84b358546843f1a6434780e30d3e1a9405887610e8e246c5cc848504e24f82097d48d025d032618580c920e1084e01883de83d3190c1398271079d0326185817901620324321827304e207a40bf8dfe842309645ea417f827614541e740c9861605e422880b1019208342bc40c9819205fcc91420d83b215ea0bfc30b019262240bf42018496091c19e417faa3220f451a40c9861602c410091f9279a02ac321817f02f252d406481e98a6e59120bfc20108a20c2c058833f068605fc128806313ba03fc2bc929703d108061859071040259040bc837103165b9c1068e5d076e5e3c18580b12d663e2433a81f50ec20cbc84a420d840252d418585072c82062c0c683b7016200a472e8537126e29d433a99050ec251bc8ab420188a20c2c058837b29fe190c139907102f215ec09d8515079e14dc2bc41ff84aa32f20f8c933168e42520f3c9ed0c160e8453141e3ab4643120efc0050a190766274896e836305ec0d841d7800a05a20eac98919ea3ec20dec6311cc106c600281de835f1c3c8a941a7af7a012a0d1c1d106120c9a0c8c6590939008eb3f802282fb337c854412f988a163c61d412d83aa40a2063c00f073901460638a150b022aa40298aa70db64dc44518809113a20d43f680511556295c1c4800f02590346342804a818f031c028817d14422b0c2c086db26e2227441a88a310121d841c480d112ea170c4f640d188f65214302812e818f003c0be858102d21b9c063819103461ccc44e88a3106a20241ce816900a628748ce867901a2284c4f698b7074e012a0d1c17d02d246ac44f87d9032216041ce80d113da506cb97804b03460edc5b980aa81a3) (ReplayFast.packedGroup 6 0x2ec0628b85243a370c2d48d5a81770e441c3915d225e02ec60740c58b3a164c94498e3177901f6493858507e201f2060c1f9018102de8bb82b91fa5029e15e84cd18a502862cb812a813f16dc7f340838bd2242c900407b8d161a5432240019f6e068401a908f0002053203ac519027607a48fc8f5d0a8d01ce33d83bb30be071cc478d65098500fe15e832f00320212017c32f005e146409d830b2aee47343c286fb0162076429584f50046006434d86a10d222e3401f967f0c8a47e41bd845901320e7c3cb8f5d031e25443b08d4521de1c1c2a38575080e072c252845b010a068464682bd00a6279c01a80790b7601cc03a866f0c0e0f1c81a8f45046240e203cca1919b6377c1478d2280e716ec36e807300ea19bc2f5407597da37ac6928653234101ce36e85bb0c0e183c6e18783266500d66278c4918aa311a017c02300320c2c058802f274a4d8c0ec9577027600d48e69683007e47e41bd8f5d00e601d434d8e710ec101d603a81c7031d01d6b7d86b680e702440c6809912aa0eec0a982e280b7083c0708062807f099c01f403581624e9409e830b0f0a4d8c233830b067a0064058803d28de5ab4a1a91f906f6590c2e88bcd0bd2151a017c02300320c2c0588035005e0cf41a196ad18fe21fca37813d2b0607fca1a91f906f607d4b218bcd00b6254c2f4874f27f1016e28f8083012206349fe807a805f00d4011801901621d145c0867900b6147c10d802f27fa0d1c850405b8616622433c800f003202c402d813d12a61d3c9c1803f23f1016e00c830b01620cfc291825106ba51ec10d84eb005e5f442a783fe807f09cc1389435030a451a01ac02300320c2c058868b0d2a00f401a851f0436025c34193fd006500f619e825918fd00d601186950d165a0c2eb803505aa1c443a240358162537c2918145043608ac275809701ce3fe4301402380320c2c05880230d5e00f401f807500e6016c09e8343006a4e942908745001e3a2201ac019007a00fc01182b700e60c2c09e834323f21abc0588079006a19dc4aa9683260600ca01ac03f007a006401182b700e601d403b957112e21d0c9b98879006901e600c803d217901ce01e80192ae242f4050405b8616006415b837b0d5e4eac330865b2e9a2a34851937b0cee5a0c045861f291611241e7403f8616006401186af169201e4038803f1c2100f6185801900461abc9ad803d02f200fc0389262807f018c1678bd4807b0c2c00c80230d5e38448fb402380460c2c0ff80b1007e05e402d96410a265ec41bd803d1ea601ccb00820d03de14fc0e6938880b7078c011403fa18a008c18581ff007e12ac63f403f803255c4011830b067a00fcbd8865b040a0a5c065809b0b1100fe00c9571001642f41a3403d861607fc07994651ea647e2011c30b067e07fc01197b106f609b4be6402386160cfc0ff8023165100d62c487448047006401a830b067e17443cb90bd004600d400c90bd06160d0c0d0978f026e03e42f0403586160cfc0ff94ce804749541934019861603240118035000655c40668019020207fc5d988eb0e890066066803f000655c401a802301920c2c058909500323f341bd803d065e5cd4b56805b001600dc863906722a242d202dc9290e8900f684a9561062a33343a2800b006e5bb486390c11fda40847ad8245088200f407481968033000c0669095007e00d401180c90d2e037402d832f212a0c2c18a8745001600dc00c8fed1f5a558481081310f3e1e2c04f8f5b2dda4e2204fc0e5014d016e01f869701ba000c066909504b2114c01a802306160d0cb9a82c1059e0fd407d92550f7e102c05b403f80060c2c02d822f1f9a114c04f80ff05120ce401f833c813f016c11780031f9a114c138826704e600d401180c9061602c484a946f059e09641a182150c521c5c36280830e8a02c404f405b800655c401a802301920c2c8fc837b03761d1402d8588800f13d40034003819a1a6434f86a5006a008c06480cf1266036416080dd2f76038c383911d23e6423c8088e7d1f3e3a0484984410a5e039446a8b5716b64ccc3be871b0e32000c088810f0f2221f459780c481c71a9406680cf20e9037698780f51262037206cc0cd006a008c06480d909a61d843a280e331b2019a071c0350192033401180d90e8a135426984d70616033c19e89330d321a940c58585027a018c10182a706e20ef206cc03500462faa067c6990d1e00d418580cf01b2038c09d895107762c5c9e640e382ee52b49c440d9806a1d8406780c9019a008c3a2830b01b20dec033827309ea560c09340d9819e0cbc01a80c9019a008c3a287610d4a0c2c0588117121e036428586c501c609c428b40e3861602c453e946f28f621fc1ec84dc819f00d406680230ec21a64352868f06160d0c071891b019e5e3c0198e65243203ae8af82ef025d03660c580350192033401187450ec21a7c0bd8b98819f00d40118b4e819b0c2c0344031806200a205bc7bf15bd00fe129803e806b0c2c01a8069968e0ce201ac03500d21d3c8fc82730c8655449e693830d321a7c18598890e221b3400780b11702008c05b8065019a1354b789225084d03369f380cd0052045c108835d067d0336a0a84dd00e251bc63f80310b06424205bc0cd1c4e2fc49f3835a80f75ef4193406980d2003c058807a80d30c2c086971d0671)))) (q (q (ReplayFast.packedGroup 6 0xc0028c5106ae0b0c6588399271a0a0cc1083bb0636039a00dc003000a006c27886f10d8a1c54161867b07324e3403c80f9128e0eec8e6893e8103014c0b4801500f72b0c2c98aa68037000c00d800503ae0054553800303ae00540028ac3000600140b3401b803601e6133835e803719940c7809907324e3404587db1795000e1cd801b07c6191c3af80033079006e03c830b003501e61cd84b90d9a13c427484ef010200a405785848037000c93c86470ebe0e6c05886650d8a1c5412485df1d6a4e0c1338285052e2f22001c0ef0c8e0e6c25c86652e1a0c2c04e938304ce5ec436580c9031606340e381bb000629b403d81c90d2200a40d2943f01e2160442d828300f2029c137982120de006c15a8fa681e31614a53946f126614641ef8001250d03be1cd84b90c7602749c197b10192062c0c681c5021603bc4de80f10b0a01140e5851300e9011625c839b0d9e16143bb863b0c86199419f804528f60954a6796350a510206013801f010104362ee85e30c365e42036c6ef0cba01b2081cb07002a2df207dcbf3231e34aa061c0c30ec103d61cf90c519ca455c1ab832b279903a6058938303025ec2072c5911b4101b65dd97672ee9005600a849901c9005618a80e5000a014c00a806d0cd619cc4f680e9250e0b9c14c40e9862a02b2036c315015a0c540728005002a014c07a9821062a0394002801500a603d42a880670506063437884e900da03a4362831103f903a603680e500ce062c0c6852b062a001400a805301ea15440d086e10d9e03a420d802904e205ac1838a33190a22ac0ea87ed0fee0c746978d5c81eb1b84047821681d31b3c002835700a6151c0e281c32de20dd4c58859319a501b60728315000a4a1a00ac31501ca0014239831501ca0014555805309ea1bc42c78a9f09d20054302835714c6019c0c5928700da2afc45d89ed04da21d490880d50cae0a9c0f986a10d4617940d740158de213d418a80e5000a2aac39586e106ae298c183870300ce03d49098ab90b76005455f80f914420e040fc80e92ebe434c54f84df0e2a289a07cc6652ee20e6413385812f39005618a80e5000a484c55c860710a645645108015324d03d618a80e5000a298c27a80670316063418386e103ee03d455f91cd01f228841c083190fde1f8c41489ed10ea4a1a07cc1f72ee2160453998d715724cc41f9820681eb13d40728315000a019c555805301ea5dc4133858118c2163c54f80f91f1e5f5a07cc18d0a1201b41ea40f583ee0c1c3708315144256041c083190fda1fc4402889130ce46744f697ff153d03a639586e10e02139436087810fe22214300919d1bc90396b4280e50ebe1832073c3af2121039695181db062a0e0c1ab991a81c70e1c1c0816881c348dc56c40dd875616d206cc38730f1033e35784490bee0934b7f8743004e17c2066c1df16c1032e0d99020811f0e94047402b805602943bd40c9861a5cdc102833d049631fa062c329276a07d205dc06f23b1027e0d58f9e80ef0c2c19c4071822a3294ac140598b1201442c3404982261f1c04f81930b6e412201fd0bd1e9e16dc5ee402f8aea1ce4b90848717d50006203857509ea012439c81c7038a06340c583b7073e0014bc7830b016200ec295957709d214dc7c4801900e21984b90895d0bd200a41058525082e016430f803f005e32347668085000101c6002801901620c2c29b8575038e00ec009975100e601dc0388103005e31fa03bc03b038a004c2ba975100e61464002813d038e0064877978f061655dc7c48d45016214dc29584f500ee0cf4383802f1aca279c847910f010a3b343bf40778076004c2ba975100e61464002978f065e3a1cbe484e7032901ce002978f12665f3c90c405b806a0714002830b00b601cc2a3405b800a00640e384c3076e2faa01ac005038a0dc41db830b0b0a242c03c80bb000a012402d83b70b0a0dc40c6818b0069004e0028049038a0dc40c6818b076e0c2c00985851216016c03c80bb006b00d403b91ed18c102ee2a38bea80f33e4c83840778b0a242c42d8283000a00640c6818b061602c401d8537006a19dc24b8c872f6e423c2ae80a6806b242c01a8425004e249a02dc07728f6300a01ac90b01620fdc145931100f5004e17580050032071c0e2818d03160edc1cf978f0616068401d85752ea2040c00982bd077255dc0398547080e00d4273805b041204f429d8028806b00d4177807917e631545f640738a2641c2009c57505d6001400c80490e72071c1b883b7061600ec009807311be1c5c33b8c6130f61aac01e86f90be6009c3f340738a0a501c08940138aea5d4427a82eb000a006402481c7038a0dc40c6818b076e5e3c185803b0a5655dc7c480bb027a590428c807500e6044c0e5807b0ee24a240538387002628643038bc10b222f8a05dc0050342017449986d904a2533c2db809f03aa4072039ce3f00e607d2034d40720ed0126ab880048077076c0028049007651040dd953c80935afc0dd8ba68077076c002830b00d25e3cacb8739009206ec1bd97b1000e190c13985852cda127463f803b256e50d2024c1db000a0c2cacb9551270601240ed800523f20c2c0349383279a190c31e8e2711de5544055807d0456237c37d8159098206dcbc7959724461ce427383f327c2084c30284070be6627419c95a30ebe) (q (ReplayFast.packedGroup 6 0x2e8200ad3832f620e540dd80228027350c184874f1635001e00084e92f0d000e19a8de680030144000875f2ae20014310400180260144001801b17de005400280b10cae01343a0803b0032000402e89330c26321a000c04d00a2005400280190616004c001801b17de02c432b87470076000401f8007019a0dea000c04d00a2005400280190026000c05886570e8e00ecb208113280e00540c68051000a02c432b804d0e8e000c00d8bef006a045cb2080190cf60002009c01b0cf6014400a80050162195c0268747002e00ec42d80390032001c0099641022e0634000c07508d60004aa8401b80a2005400280b10cae01343a380170076006c02d806700d2004e2ba8051000a000c04e920b000e2e1403980131a8101a637e807d00a201ec002406780a2001437e885b00f60144034885a80b7014400a804d002e006c00180670aea216c02d805110b6001437e807b8b3a164c04e807a80cf014400b8015000a02c432b804d0e8e2fac2c284f50a26023c05383870a32000c04e80192416019c03a8b8500023de48ad84010a39029e0018bbf17bd023e0288015000a013400b803b00fa0064089407d80a201a6001805b870e16742c98bbc809b014400a8397000900d608b8051002a001400180350032554403e80aa802b005c01d801b002a195c0288003009a216c19382c30b5a2fbc6448bdf1ce20e5c2c08532809b006c00b86fd0076005432b805100061684161859317de2bfc569838711022bb40018ad300a20e5c2a2918f1641005e047804d0036005432b80171ce2016a00bc01b011e013400a801700b7323c081401780a2000c026808f0076016c1c382c317de129400b80b106160e5c00c918f022614dc3b48e1d00d1016e047804d00062fa42ca8ade809b029c0288005002e00ec32b8003013a39c41cb8bab17160e84026858510f2001c7c4814320d6000402d404d814e000c5d58051000a195c738808f17d2006c2c0828309c660842c8948f17860f8402640a7811e0144002803b0cae0e1c7389571072e006408980a70b02475cc8c40a780a200141cb809d0006482c2c2918f0a26615c03940698076000c6ab8bef0ed2029a00bc08f007602b41cb8019169e02741cb80510006501c0288003022603ac00b8068814f01440018d21176e463c39e8f5a811f000c00d8f6f002a326401d865700a239c41cb8581241603ea01dc05103b600ec002407b80062ef44408c1a8037006c03d803b80a20e5c01d407b81820af402880af0ebe01ec1c3801b0cae000c0538bef011e060c924830b1ce20e5c00c800706f6044c066c585116e0042047c0af0ebe023c15e805100f60e1c00180a717de030400d86571ce20e5c00c809d0226410c0f6964100e5030615e80af0ebe32c2057d5710035026604088951aa5023e028807b070e1d2400d85f50e520274620862b1101006e0288005011e03340288005011e0c9c0818b612af6163c00d408f80a2001415e8cb12af6017a03dc07b00a2001400182bd17ca165456d407b800655c43af8bfd00061ca45f2406d8b26216a028c06d00a2000c50e801502be195c3af956e80db014c03d859300d901ee0288003142901b6028800314410146036828300a205a400a8099153601ec3788c6706c22e0203dc05102d2005403d8ac280a3000c047866300a239c2047c3cd00f6026454f8a6315561cac539845d0ca60c2cabb8abf10e227b404e92a280f701ec0b4801502ce2a9a03dc05301323c1c0b5808f06161d2403d957700a6059c5529237115a1f8c41489ed013a1684025408f850601b60578053011e138c0368593002a05a4c108003001e4a1c5318bef1626523a057c0991536023cabd81671585023e0368aa7002a05a40078aa70dbe60840368aab02e6023c52b406d80da2a9c00a80d080db01b418a80d080db014c2c98169015e014c06086ed002a194c22e84e30e5613d40368ab70ebe13d49ac406d8cae0e0400a80031bee33bc377806d1bf616f438688712a8231740fb810d126102be05780d189ea189c0b440af802a29ba04cc0530a563994050859b01a101ee1cf81e700f60054615816880f704a456140558b1e2a9a022c05505b900be2cd804a802f1cbc001c0170cca000c1cc875f1315000e01780031cc900be022801700f60e6c25c85850c8e000cb8682672f62062c0174045802e01ec33280b127065ec44aa86cb012e325470f804480f7005c002807b000602b203dc75f0809005e1cc801680372d5c00a8afc802f005c01d800300f6005400d970d04ce242c5f5407b800615d42b8801700f602645818383213d0266001970d04ce242c93b407b802e15d403d885b000615c4076808109a6240a040c59701c901ee42d8383160601ec2a9828280f7216c0018da12e1a164c6de405f8b3616546d0401b83ae076c001857518a215c463998ca802f005c00a81690006191c3af805300362aac2cc8a928037005c00a81690c8e1d7c029859300361644542401b8cca118433d86ca802f2a9c0018a9b0b1e014a001c003002e075c00a800500a6006c3428a810b222a9a00dc0170006075c00a800500f6014a00bc01b0daa1b3c364866500be48940918a2704ce508c00b8b4501161a44154405f80360204189831100be1084161408180361b24b844079876e4e3200dd57b0036000c040401b8036) (ReplayFast.packedGroup 6 0x6cc809401d80261c4c36786c30782024c0b1924b00de0074a1880d70345010e00980ab00561c4c0298033077205240ed83a302965584028402f808600ac2d3802e80a340843a790148087004c6678043002603ba021c02f00260af437d86db0e422244404982700a500be00987130231004e009802b0b36163c587802b0d0a0f42009c02b00260154009802f0055004e01580430026014403cd5353225015634280a08087014438887130d9e01e40218055071601ec3a78089018e003cc44837506ee0d5c00298fd24964572044c04d00f101ee00580c70099010e009805100560154021838b31de228c4049879011d01e603c805500a2010c1c581db016a0d4a03cc02b00f2163c5f2407980a2015400998ef11462024c55802b0d9e01e40c19431052901e60288055002663bc45087b700561b3c2c781dd18823474063988880ab1c4c11a401380a200ac36d805500a21b6c3738b03001e01ec03c802b00265d4404481db0b361af47ab408980a21b6c38980988027014436d86e71606022403c802b0e2600b400980998d0a0262009c1db0026023e2c78b60811301e492983b7317901ee02886db0dce2c0c0159383072a1d3c1db8737005d01e602886db0dce2c0c033c00f00990146015859b0b1e0304342813680870edc044402b80561c4c0218bd300660c9c662805107461d3c9c183571c6d01460158713198a010c5e987111b520c9c1d184c50ea60ed4618822118f2014487a835728de0e548e7802280a354a48e59816808700ac38887130086014400780df00a633146d4828f1861014613a802b0e26038c01a80332e25010e01587130086037c029808f198a0af401984a7064d010e367988904ea031a015c7110e2600ac07c811500f6010c03c81110746076c0a5947b0146019c330938300a258cc3a78607218d028e389802b01f20454021807902220e8c38881db029623dc072807b0d9e1b0c06c8807100a1f8c41a88292686043c02883b531124d9c194817d0d3e5ab203cc685015e164408640438e2600ac021800501c9010e1ab8713005604540a6811080571c4438986c300f22434051815f005605ac1c2816d00962d5c5aa804331de4da4333889d2f062d4a0b6c71300f21a140028a930b2229da0b5c1d715f900ae051871300f22434015816b17220d245ff416b8e2601e40b5802b0146243438886c3060e05b49b88349113e227461a8c3725824c3430c8c3282db1c4c03c816b0056028c48687110df62f5c5c183a104420d34972873282d70e241c28b9082bf068403c8357014605361d181db029742543a7908681471c4c03c8a55000a0cc4586407982961c4438986cf02be62247c4814d01464e0c03c874f13da2a640ed863e81470534367815f31121c4c0b5838910d6228c40480a282d71c4c509414d8e221b3c0af98891f121c4c1c580b5001605343a78bd721ee2e0a0afc71306fe0e54015800f0faa228c40480a302be37445c140a393da619c509402b8d9e622406386cf311200d4367988902960dfc38980df0faa228c40488a10f6e227441a943103060abc388816b02be066c5ec8bd71202028c36d98750a4e0f242b38565005505ae367988902960dfc38987d51146202444e883528621c4437d8a9b15321b6cc51934330f21c7c5438a97009618143b886550d0a06341ea893082bf1c4c435803511421edc0a692610306003c0ee80de829b21ac4518809113e1f644138713001e037cbe9927f18321a14c138aea82971c4c664811514aa1b6c1c598ef113e22843ec87b7016a005c0a587132fa60774c0f8c048297003c06f40b5a7060e543a7800a80eb2aac091815f000a02d403a838b029605345f4415f816a055c035c04d024601aa0abc123218902d609180b5313a455a0a9cbaf270502d603a838b03b6001405a814d872a002a05ac04d019a076c00280751b922fa44358ddb113a1b6c05a414b84ea01d46e4886b27d6376c0a290c5113a00d436d80cd016b20d405a8da517d61d6c27f40b580ea1b6c43c8cd91bae5c7c9a180b4828b013486240f58246002a052cc17014a2e2a061d03b018645dc0df90c48187030c0a280050162216c27480f50a45051602980c382ae462c86285b72dde4622000c001018501660008058818f000406341438002292a09ec0012f0d010e0008042808f000402341078002041a09dc001053504e60008b9a826f000419641318002372a095c00111e504a60009848824f0004984412380021d8208dc00119ad04560008cca82270004621411180022d62087c001187104360008d4a8217000459e410380022c6207dc001158103e60008dba81e300045bd40ef8002371a076c001155103ae0008a1e81cf000453040e580022a72068c001150503360008586818300045b140af8002368a056c001169502ae0008ce0814f00045bf409d80022b12047c0011b5902360008c4c80fb000462f407b800236e203ac0011bb901ce0008b0480d30004595406780022f6a02ec00115b9016e0008b7480a300046da404d8002162201fc04d279a00fa026d097035a410a01fc30903421bfc80593d903520004a2c8a4a807713546504039856e02340fd403580020e7200dc02d25ed005e5d28ba3006a2e7c00d8679002e16acc5b8ac8806b006c3428ac90b2a2e8a00dcba30b262eaa00bcba30b1e))) (q (ReplayFast.packedGroup 6 0x9494a404b806601a400e80050096079c06a9286809700cc034801d008f00941ab8123227d00ce012801d06ae000402381db0065011e133801d06ae0094023800119f2012c0d6806d2081012e133801d06ae00940238cf9210d011e00080470096421c0da8f9e80973394827939c808f04b40da81b31f2100ce2e49086804b00741ab80252b16011c000804b18ae00ccbdc404b808e000400e80252b160d5c0ed97ba808f0074012958b06ae0684002806900a2012c0dd8175027e041409190591f8640bc04381870f5e1ec43d3879301824534b7391530a5e0cca012c025008e01460e0804b80d200741ab805c808f0094025805b003a0d5c13a80690342048c82c8ffd1f86042404381870f621e4c3c580c1111645347bb90952bde09a48ab402580b600741ab800103b6011c00e835704ce076c84a812312aa196c0128051012a1184026909080b7016c0e3803280b70074025835700b601a40dd805d8246425202dc001003a0d941ab805303b65eeca66808525960a443529094809700741ab80050002076c02583650066073c637404b800252e437f8047813e4102021c04d22ad00ce1b286ff0101007600e865b072a00cc9bd80e9024500ce00e8267072a47e417c8033076e048a019c267072a47e406483ba803b00740a981da803b0e540114003815e01ea000c003003a0004583850d15fd0006001801d1606000402a8af900a22b841d083c310aa016a00ec01d00260004025854d073e125200ec00306ae048c3064003803a000402a804b03b64a44862839500ba21ac45088a30f6e202401982c30006060c1b581dd12162c842868b2c8067012c000801d03b64a441ca805d10d6228c4048055002600cc2a64003872a076c161867b2ea6000c31a8643141604a4675839f066a4a341e24003805a076c16197530cf64e542608ceb0d4a000a00ec01d00d60c2c023401d809a003c5a74001824e000200bc07d13da001400b806918ba048c36d98ef1146202400a8043003a09bc5f784d3009a02947c2404380fa0154019c39f078500764f6807d002e01a46278c5d0db663bc45087b700aa03d409180a91716311400e8129030607742c88c171216308200ec6370c7a1ab400e892f06d6074200bc01726ae164c4e14017811a27b4002830b00fa068400b8b890ca230340658033008655dc9d08d3318b1032e2c98c40802f01f404680cb00f2005a065c07d13da1b6c328923b0e92001403e81a10086032c0978032819721e403c8c0a811b1d244f680050246005203ec08d00d2043c26c807c811b4914046807d0b26044a054d3830151001e09888df0856001a064c013043900ee385803a818306ac4bf40b583420752057c139028502b60d0852c814f04045d940a38a220da2050c05926c5026615b867712e1024e245804481031e5c14840738a7a4eea034c0132485007600e80f3056d000600080a680bb00ac02e405b80aa50da000c0c1064e004c04980ad09c6020403980b1001e237c03481030b22163c2a68001022203c427884d13042523c1f083e500b6195431c82a681030c54040409381820c9c04080b1061607642c781108103012c0ed80130a9a0304193867906ae041c259858f21220d941b18111009a125c0aa94b880032c2c040810b00aa1ccc451880901260f0c1cf83a500025b3c59f409396620c9c2c78b328103042c36d8b3a80f30e94040407591fe02440c7811d019642b2036c0912499010e021885b0e92164c09180cd218a0674c4b98fe808701b40ce8b61283e225c8ca807500661664021407599aa34c4519874b1ba619c462082e71aa500ae015807500f216542d380b317a501d601580930b42024c015859500e9024e015809300a62fcc1d58055057a5cf4c1380168127024c03c802b0132169c5e9409980f216540154093805602cc2ca8078811f237c01a402b80aa00ac327931915962b6c19386db0e66227441a801731465c7ca978ace8057015439a88a3101200ac1e140898e2613a446f402b81122b7c1cf8679005502260258ad30b4a2b442d48acd00aa2b6c36d94370a36227444b8ac7106a465400b80dd2e3e0384302940e810301546e74079802e01e45c98be501022b4c5ef86e700aa61e44028803106a1dbcc51971f2986158c0ce8605256a31a2040c079000a285203dc035001501e600b8a1500f62f9436d8bdf248a01e45e8407b942a2b4c5f284a7001e2ec202ac38507120e2c02a816900a6013403d8a150b1e284c040924502b9020602a8385071605a4029804d00f60e2450a8593144101ee1bf807b02460054c5e407baf62004c46f80c9029e08b202ac38b00aa01ec0078123002a4a8a03dc05507120e2c0298a150b26003c510405f8032007202ac385071605a2003c0b103420c2c0ed80cd10b6015493992bb0026256c7d4801303b625bc0a88539000e4ff49878a7c80ab06840ed802d1f51010e15e804300aa1a140408d4880ab0af402f8b5680a3004c9fd40439b7a164c6d0402f862a0014073402b80261d7200ec2b719161732009c713002604640d080430026014c0ed838b003a0e7c3a7800b27d20d940d5829f0dfe3eb200ec0430026014c1c581a103b600bc015801d00a2402c1b581a103b6402c38887130a5e40541d181b50b6240647c68cb3114e024437f88b9121612846544051a12e) (q (ReplayFast.packedGroup 6 0x5c8c9128125009a00a4048854d00323d74bde4011800633c40018011002a006c00f802101fa05640ed9597000a054c7a9830306160d0433e82e9239a55248f74021802a006c00f8011000605640ed95972906008200fc01b002a00440d8830b007e4e8a00dc0ff29c603fc00a80110006009435186930d3a025c00e815903b6565c4978005003e006c0538f53016204ac1138e1705d1009600a8011000605640ed9597051a008600289df0049007e07e8011000600140a9818b03720c2c499804b0682436c1b582e903d600c200ac01503b5004600181752a0e076c034801f23fe048c1468011006d007e0ed80690246007c31a863b135d007e001811702ea050428c804d0cb228aa00dd3832f1e017c8fc40178246005a00cc003073e000409a97bd011602ec8e84017803a000c00b83650091005e00180750001001e001964127060c2c0119617007e533c71c812b0d5e0264b41931c8007000c03f8006800700b40018019003600d4094830b0056005cb0b944f01ee59b405f86d108da196448595d10096008400f8677046e351401796051c62124c13d82bf299607842af80d3229a00dc78e895902ca1382017c2bf005d005e016802b006a0c2c001812900360064003803902466274af795972eaa06fc0e089df125e005c01b8f8b1f2a00f44f294dd055a14ac019403d8a5e0334019c4f50169006e00c802b003600ac0ab9617005a00d4003932917de001c034830b01620064026849317d603340209302805b000c9eb8005000d000e00e802d0066000c01cc019000e01a40919246800700e41368273005a000c01e80428097436c1814043800e07844978069009a05bcb0292f301b500f601680fd01fe0adc00a8006807300b40ed8003279a0012019c0f726f900b60018019003a00b40d4961703a2001a016c01d0c7a09cc01680b9111a031c0918038805b006400380690037048c970400380560064091800306c601dc3174019800e006c0668519000a00b4191832f065605dcaed803d0032510c3579435009a06440918679092d00b60198123005a4252019c00500ce006a016c005003605d4af79597168e47fc13b802d009a033432c809b0a161464013801f0c724c742518e4b091e187cb7e81230e2a00ca016c13b0037006caf28157005701a4003401b80564f6400081db003500ae01591c3005a001419280b1039a051caf4958300e2030c0ec8122805700ac0ba804f313a010c922812321fe03d2021c00501620c944b7802f8246455a015c02d02ea47fc5a3802b00d22faa015c2b10d0a048a012c373002d004605b8016801b146400881f50135002e00580ed001600340b3809c801b002c00e80eb00a603b4395802502d2038c01a800d0056491407280fb09ca3b4c017402b804a007401a800b01d6038cb894025803a0164005802501ca004c46f80430002076c01581491296407a021c00b01da014c342859101a10096922800b031203b2005c00b004a295c03c8aa6804b059c005c04b00164a8c0ed8001019200ac02c80250746506c85583b513d9002e025800b001e298c32c8053016201540918fc7003a2b0c54f8a210db650dc381889d069211bc41a89ed0aa26084b8f89311522181405084792909002e005801580d2048a005c19900161b6c561400b8332012c00a8a2110d6227441a8a6300aa002c0cc801500a62aac02c858f153e2b0c02980b1314661d4548855100860cac9d2404b803a015401a805930d901260058023015d011e0018365004500fe86d8e110d5d00ae01580010b2a011a015c03f0092000466a86db003a5c64015882f180d012600080470092166c66140498b2a0002023c001199e011c2d38cc4808f216c044803f06ae0154022c1db003a00d4842403f800202ac2ca811a80671c440ad4025805603aa001c01d0005001e02380010092014401f811f06d201cc003803305b2009201fc04727b2012437f81db009633ac0298051007e000492c8045000d012e023803f0146011c9ec8049007e012c02888df009a015c37f81db00ba018402d4057890a024c02b813080bb014402580490dfe076c02393d900a606a400e808e80a300fc02580490dfe076c02393d90002004c028804d014614a4248848500ba0184161819f0a8a0eec72b405d808e4f64025803f00a20134051852909221b0c23f86cf00b25ec436589550261014636194df1bde14fc7cd403f80921bfc05e804727b200040668121007e004c962403f808e4f6402480bd0dfe033409080530096076c00088df00a24ff48628045261e04c401f836714f9014602380cd0096076c08f86c505ee4242025c0490dfe02f40ed804727b2000436386d50d9a001c02580cd0242014c1a28045a7fa431434c80448097014402340498096012402dc01d00b10146274894a8093012c00081db015a0c24023804902c2252c037805106c61d3410c4049809603340ed8001061213a4028804b019a011c051800103b602b418493d906c60db41399389043222f402480b280a3033402380a3009a076c9ec800100661494aba847f0922121432280610cf22fdcc7040338d9202c4019837a8097076c7d48000808f00040ed804b008e003c1ab97b880970134939404782464202019c01d0069009631e8643270a019425e401d803a00cc0028069004a079c02340258096) (ReplayFast.packedGroup 4 0x2c000801d015e000400283570089000600e800100d2001c00180110246008c1b5806900222fac4858144800f000c008800100d2048c011836b016200240e18007027a151c2748879001a4314292804d07f6020a006c0110025001e0048003000200440348123008e06348628011019a01342b7856d0266001a004c003002200040348123008e008c0e980090a724a5c0474009861602c40008011000601a4091804703a61e540a3894f0012008c1b5818b031a04f443c800f0762005406290e907de003200ac00100d2004409180138006008cb189094801f0134061400d89860032004c00300220004034812300460dac023830b016219f400782fd05f600244a781d305d2018c119835d0f2a00ec20c802723ca01c400687e507de5b7a006c011024642f44ac8cb3326e3582004c00f00065bd433e8011000201a4091802306d6011c18580b1038603544d48009027a151c35b8879116a480402693030cb20cd4006400980224314008802300060334026856f0ada0024003400f8cfa000c008800100d2048c023818d061602c416981e52422070c007853700264f0c125824d0452091cc0b817f0681004e008812324c5003e008813d0a8e1adc0678133193d000605880110006000400b8013001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41023 : (runProg 6 (evenMask 217) (s41023,get4 s41023 0) p41023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h28 h32 h46 h47 h64 h78 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s41023 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7136 u64 64),(R u1 Z5 1)⟩,⟨Z889,(R Z4746 u78 78),Z889,Z889⟩,⟨Z1762,(R Z5201 u112 112),Z1762,Z1762⟩,⟨Z2663,Z5954,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),Z3841,(R Z7432 u16 16),(R u1 Z180 1)⟩,⟨Z1095,(R (R Z4856 u78 78) u124 124),Z1095,Z1095⟩,⟨Z1957,(R Z5383 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2844 117),(R (R Z6307 u16 16) u28 28),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4155,(R Z7623 u46 46),(R u68 Z379 68)⟩,⟨(R u120 Z1224 120),(R Z4945 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2159 u46 46),(R Z5665 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3002 57),Z6570,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,(R Z4564 u112 112),(R Z7811 u64 64),Z595⟩,⟨(R u32 Z1511 32),Z5057,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2391,(R Z5767 u109 109),Z2391,Z2391⟩,⟨Z3357,(R Z6874 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7201 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z935,(R Z4767 u78 78),Z935,Z935⟩,⟨Z1808,Z5267,Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z6014 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z237,Z3878,(R (R Z7449 u16 16) u46 46),Z237⟩,⟨Z1121,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1121,Z1121⟩,⟨Z1975,Z5417,Z1975,Z1975⟩,⟨(R u120 Z2903 120),Z6370,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4226 u112 112),(R Z7666 u64 64),(R u65 Z428 65)⟩,⟨Z1316,(R Z4994 u109 109),Z1316,Z1316⟩,⟨Z2184,(R Z5686 u109 109),Z2184,Z2184⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6674 u46 46),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z705,Z4620,Z705,Z705⟩,⟨(R u32 Z1558 32),(R Z5093 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2411 47),(R (R Z5793 u109 109) u124 124),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3420,(R Z6936 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R (R Z7296 u16 16) u28 28),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4791 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R (R Z5289 u109 109) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z6126 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,(R (R Z4018 u78 78) u109 109),(R (R Z7482 u16 16) u64 64),Z291⟩,⟨Z1153,(R (R Z4901 u78 78) u124 124),Z1153,Z1153⟩,⟨(R Z2027 u111 111),(R Z5472 u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2929 57),Z6458,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4294,(R Z7707 u28 28),(R Z488 u78 78)⟩,⟨Z1338,Z5012,Z1338,Z1338⟩,⟨Z2230,(R Z5717 u109 109),Z2230,Z2230⟩,⟨(R Z3206 u125 125),(R Z6749 u16 16),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z739,(R Z4670 u112 112),Z739,Z739⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5143,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5817 u109 109) u112 112),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R (R Z6988 u28 28) u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,(R Z7399 u16 16),(R u68 Z161 68)⟩,⟨(R Z1044 u29 29),(R (R Z4811 u78 78) u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u117 Z1900 117),(R (R Z5320 u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),Z6210,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,Z4098,Z7568,Z334⟩,⟨Z1177,Z4921,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z5492 u91 91) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),(R (R Z6518 u28 28) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4364 u91 91),(R Z7740 u64 64),(R Z544 u91 91)⟩,⟨(R u93 Z1474 93),(R (R Z5033 u109 109) u124 124),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2256,(R Z5737 u112 112),Z2256,Z2256⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6805 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4722 u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1712,(R Z5166 u109 109),Z1712,Z1712⟩,⟨Z2610,(R (R Z5840 u112 112) u124 124),Z2610,Z2610⟩,⟨Z3539,(R Z7073 u16 16),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7169 u46 46) u64 64),(R u1 Z15 1)⟩,⟨Z899,(R Z4751 u78 78),Z899,Z899⟩,⟨Z1770,(R (R Z5215 u91 91) u112 112),Z1770,Z1770⟩,⟨Z2670,(R Z5970 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R (R Z7436 u16 16) u28 28),(R u65 Z202 65)⟩,⟨Z1101,(R (R Z4860 u78 78) u109 109),Z1101,Z1101⟩,⟨Z1963,(R (R Z5390 u109 109) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2848 117),(R Z6318 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R Z7634 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z4954 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2167,Z5670,Z2167,Z2167⟩,⟨(R u57 Z3012 57),Z6610,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z621,Z4582,(R (R Z7839 u46 46) u64 64),Z621⟩,⟨(R u32 Z1515 32),(R Z5070 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5772 u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3375,(R Z6897 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7239 u28 28),(R u65 Z34 65)⟩,⟨Z944,(R Z4774 u78 78),Z944,Z944⟩,⟨Z1816,Z5271,Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R Z6042 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,Z3882,(R Z7456 u16 16),Z250⟩,⟨Z1126,(R (R Z4881 u78 78) u109 109),Z1126,Z1126⟩,⟨Z1984,(R (R Z5447 u91 91) u112 112),Z1984,Z1984⟩,⟨(R u120 Z2907 120),(R Z6398 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z440,Z4246,(R Z7681 u64 64),Z440⟩,⟨Z1325,(R Z4999 u124 124),Z1325,Z1325⟩,⟨Z2188,(R Z5691 u112 112),Z2188,Z2188⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6697 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z719,(R Z4642 u109 109),Z719,Z719⟩,⟨(R u32 Z1562 32),(R Z5100 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2415 47),(R Z5797 u112 112),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3427,(R (R Z6942 u16 16) u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R Z7302 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4796 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z5293 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z6154 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,(R Z4026 u78 78),(R Z7490 u28 28),Z304⟩,⟨Z1158,(R Z4906 u91 91),Z1158,Z1158⟩,⟨Z2032,(R (R Z5478 u91 91) u124 124),Z2032,Z2032⟩,⟨(R u121 Z2934 121),Z6474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,Z4310,(R (R Z7714 u28 28) u46 46),Z512⟩,⟨Z1353,(R Z5018 u124 124),Z1353,Z1353⟩,⟨(R Z2238 u111 111),(R Z5722 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,(R Z6780 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z748,Z4686,Z748,Z748⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z5150 u112 112),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5822 u109 109) u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z7008 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3792,(R (R Z7412 u16 16) u28 28),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z5356 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R Z6234 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),(R Z4112 u124 124),(R Z7579 u28 28),(R u4 Z346 4)⟩,⟨Z1181,Z4927,Z1181,Z1181⟩,⟨(R u121 Z2112 121),(R Z5497 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2954 57),(R (R Z6530 u28 28) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4486 u112 112),(R Z7753 u64 64),(R u4 Z555 4)⟩,⟨(R u93 Z1479 93),(R Z5037 u112 112),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2264,Z5752,Z2264,Z2264⟩,⟨Z3323,(R Z6825 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),Z4732,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,(R Z5171 u109 109),Z1735,Z1735⟩,⟨Z2623,(R Z5845 u112 112),Z2623,Z2623⟩,⟨Z3563,(R (R Z7078 u16 16) u46 46),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z7191 u16 16) u28 28),(R u65 Z21 65)⟩,⟨Z908,(R Z4758 u78 78),Z908,Z908⟩,⟨Z1789,Z5248,Z1789,Z1789⟩,⟨(R Z2689 u56 56),(R Z5986 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),Z3864,(R (R (R Z7440 u16 16) u28 28) u46 46),(R u65 Z212 65)⟩,⟨Z1108,(R Z4867 u78 78),Z1108,Z1108⟩,⟨Z1967,(R Z5397 u112 112),Z1967,Z1967⟩,⟨(R u120 Z2894 120),(R (R Z6334 u16 16) u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4188,(R (R Z7642 u28 28) u64 64),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4959 u91 91) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2174,Z5675,Z2174,Z2174⟩,⟨(R u121 Z3036 121),Z6630,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z657,(R Z4592 u109 109),Z657,Z657⟩,⟨Z1519,Z5079,Z1519,Z1519⟩,⟨(R u47 Z2403 47),Z5778,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3385,(R Z6906 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R Z7256 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R Z4778 u78 78),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5278 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z6066,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z270,Z3886,(R Z7462 u16 16),Z270⟩,⟨Z1130,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1130,Z1130⟩,⟨Z2004,(R (R Z5456 u91 91) u109 109),Z2004,Z2004⟩,⟨(R u120 Z2911 120),Z6418,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z461,(R Z4254 u91 91),(R Z7689 u28 28),Z461⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨Z2198,(R Z5706 u124 124),Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z6720 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4650 u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R Z1579 u29 29),(R Z5130 u109 109),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u47 Z2419 47),Z5802,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3446,(R Z6967 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,(R Z7342 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z4802 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z5298,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6174 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z321,Z4060,(R Z7511 u64 64),Z321⟩,⟨Z1164,Z4912,Z1164,Z1164⟩,⟨(R Z2056 u56 56),(R (R Z5482 u91 91) u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2942 121),(R Z6494 u28 28),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z518,(R Z4326 u91 91),(R Z7725 u28 28),Z518⟩,⟨(R Z1365 u28 28),(R Z5022 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R Z5727 u109 109),Z2242,Z2242⟩,⟨Z3246,(R Z6784 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R Z755 u111 111),Z4692,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1680,(R Z5157 u109 109),Z1680,Z1680⟩,⟨Z2582,(R Z5827 u109 109),Z2582,Z2582⟩,⟨Z3521,(R Z7032 u46 46),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R Z7421 u16 16),(R u68 Z169 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z4847 u78 78),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1937,Z5372,Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z6262,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4120,(R (R Z7584 u28 28) u46 46),(R u68 Z365 68)⟩,⟨(R u32 Z1187 32),Z4931,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2125 121),(R Z5508 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2978 121),Z6538,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4522 u109 109),(R (R Z7765 u46 46) u64 64),(R u68 Z580 68)⟩,⟨(R u93 Z1487 93),Z5042,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5756,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3333,(R Z6831 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4736 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5176 u112 112),Z1744,Z1744⟩,⟨Z2646,(R Z5852 u112 112),Z2646,Z2646⟩,⟨Z3570,(R Z7106 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7195 u16 16),(R u65 Z25 65)⟩,⟨Z915,(R Z4762 u78 78),Z915,Z915⟩,⟨Z1799,Z5259,Z1799,Z1799⟩,⟨(R u120 Z2699 120),Z5998,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R Z7445 u16 16),(R u65 Z219 65)⟩,⟨Z1116,(R Z4871 u78 78),Z1116,Z1116⟩,⟨Z1971,(R Z5402 u112 112),Z1971,Z1971⟩,⟨(R u120 Z2899 120),Z6354,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4214,(R Z7656 u46 46),(R u65 Z421 65)⟩,⟨(R Z1310 u28 28),(R Z4964 u91 91),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2180,(R (R Z5680 u109 109) u112 112),Z2180,Z2180⟩,⟨Z3060,Z6654,Z3060,Z3060⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4602,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u93 Z1535 93),(R Z5085 u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u47 Z2407 47),Z5788,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3412,(R Z6928 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,Z7281,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z4783 u78 78),Z970,Z970⟩,⟨(R u4 Z1833 4),Z5283,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6102,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3986 u78 78),(R (R Z7470 u16 16) u46 46),(R Z279 u78 78)⟩,⟨Z1137,(R Z4893 u78 78),Z1137,Z1137⟩,⟨Z2016,(R (R Z5465 u91 91) u109 109),Z2016,Z2016⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z469,Z4278,(R Z7695 u28 28),Z469⟩,⟨Z1333,Z5007,Z1333,Z1333⟩,⟨Z2219,(R Z5710 u112 112),Z2219,Z2219⟩,⟨Z3198,Z6734,Z3198,Z3198⟩⟩,⟨⟨Z733,(R (R Z4662 u112 112) u124 124),Z733,Z733⟩,⟨Z1599,Z5137,Z1599,Z1599⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5809,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R Z6978 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,(R (R Z7352 u28 28) u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z5304 u124 124),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6190 u28 28),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z329,(R Z4092 u109 109),(R (R Z7521 u28 28) u64 64),Z329⟩,⟨Z1169,Z4916,Z1169,Z1169⟩,⟨(R u120 Z2068 120),(R (R Z5487 u91 91) u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2946,(R Z6513 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z532,(R (R Z4344 u91 91) u112 112),(R (R Z7732 u28 28) u64 64),Z532⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5027,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2252,(R Z5732 u112 112),Z2252,Z2252⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6791 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4705,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1698 65),(R Z5162 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,(R (R Z5835 u109 109) u124 124),Z2605,Z2605⟩,⟨Z3531,(R Z7069 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3833,(R Z7426 u16 16),(R u68 Z173 68)⟩,⟨Z1087,(R (R Z4851 u78 78) u109 109),Z1087,Z1087⟩,⟨Z1951,Z5376,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6298 u16 16),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4142,(R Z7593 u46 46),(R u68 Z372 68)⟩,⟨(R u120 Z1212 120),(R Z4937 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2140,Z5661,Z2140,Z2140⟩,⟨(R u121 Z2982 121),(R Z6553 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4551,(R Z7802 u64 64),(R u68 Z587 68)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5049,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5762 u109 109),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3351,Z6839,Z3351,Z3351⟩⟩,⟨⟨Z882,(R Z4742 u78 78),Z882,Z882⟩,⟨Z1752,Z5182,Z1752,Z1752⟩,⟨Z2659,Z5862,Z2659,Z2659⟩,⟨Z3577,(R Z7120 u28 28),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7141 u46 46),(R u1 Z12 1)⟩,⟨Z892,(R (R Z4748 u78 78) u124 124),Z892,Z892⟩,⟨Z1763,Z5207,Z1763,Z1763⟩,⟨Z2665,Z5958,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z181 1),Z3854,(R (R Z7433 u16 16) u64 64),(R u1 Z181 1)⟩,⟨Z1098,(R Z4857 u78 78),Z1098,Z1098⟩,⟨Z1959,(R Z5387 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R Z6309 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,(R Z4158 u109 109),(R Z7628 u46 46),Z384⟩,⟨(R Z1229 u96 96),(R Z4949 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2161 u46 46),Z5666,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3003 57),Z6594,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,Z4566,(R Z7822 u64 64),Z599⟩,⟨(R u32 Z1512 32),Z5064,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z5768 u112 112),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3359,(R Z6877 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7226 u64 64),(R u65 Z31 65)⟩,⟨Z938,(R Z4768 u78 78),Z938,Z938⟩,⟨Z1813,Z5268,Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z6022,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z243,Z3879,(R Z7451 u16 16),Z243⟩,⟨Z1123,(R (R Z4877 u78 78) u109 109),Z1123,Z1123⟩,⟨Z1976,(R Z5444 u91 91),Z1976,Z1976⟩,⟨(R u120 Z2904 120),Z6382,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4228 u112 112),(R Z7672 u64 64),(R u65 Z430 65)⟩,⟨Z1317,(R Z4995 u112 112),Z1317,Z1317⟩,⟨Z2185,(R Z5687 u112 112),Z2185,Z2185⟩,⟨(R Z3076 u28 28),Z6682,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z716,(R (R Z4622 u109 109) u112 112),Z716,Z716⟩,⟨(R u32 Z1559 32),(R (R Z5094 u91 91) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2412 47),(R Z5794 u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3422,(R Z6937 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z7297 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4792 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z5290 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6129,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,(R (R Z4020 u78 78) u109 109),(R (R Z7484 u16 16) u46 46),Z301⟩,⟨Z1154,(R (R Z4902 u78 78) u124 124),Z1154,Z1154⟩,⟨(R Z2028 u111 111),(R (R Z5473 u91 91) u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2930 121),Z6462,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4302 u124 124),(R (R Z7708 u28 28) u46 46),(R Z491 u78 78)⟩,⟨Z1339,(R Z5013 u109 109),Z1339,Z1339⟩,⟨Z2235,(R Z5718 u112 112),Z2235,Z2235⟩,⟨(R Z3207 u125 125),(R Z6753 u28 28),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z742,(R Z4672 u112 112),Z742,Z742⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z5147,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5818 u109 109) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3496,(R (R Z6991 u28 28) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R (R Z7400 u16 16) u28 28),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R Z5326 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z6214,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4099,(R Z7574 u46 46),(R u4 Z335 4)⟩,⟨Z1178,(R Z4922 u91 91),Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R (R Z5493 u91 91) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R (R Z6519 u28 28) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4366 u91 91),(R Z7744 u46 46),(R Z545 u91 91)⟩,⟨(R u93 Z1475 93),(R Z5034 u109 109),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2258,Z5742,Z2258,Z2258⟩,⟨Z3317,(R Z6807 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4724 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,(R Z5167 u109 109),Z1718,Z1718⟩,⟨Z2611,(R Z5841 u112 112),Z2611,Z2611⟩,⟨Z3540,(R Z7074 u16 16),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7173 u16 16),(R u1 Z17 1)⟩,⟨Z901,(R Z4752 u78 78),Z901,Z901⟩,⟨Z1782,(R Z5217 u91 91),Z1782,Z1782⟩,⟨Z2675,Z5974,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R (R Z7437 u16 16) u28 28),(R u65 Z206 65)⟩,⟨Z1103,(R (R Z4861 u78 78) u112 112),Z1103,Z1103⟩,⟨Z1964,(R (R Z5394 u109 109) u124 124),Z1964,Z1964⟩,⟨(R u120 Z2890 120),(R Z6322 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4178 u124 124),(R Z7637 u28 28),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4955 u91 91),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2169,Z5671,Z2169,Z2169⟩,⟨(R u57 Z3013 57),(R Z6614 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4585,(R (R Z7845 u46 46) u64 64),(R u93 Z637 93)⟩,⟨(R u32 Z1516 32),Z5072,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z5773 u112 112),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3376,(R Z6900 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3689,(R Z7243 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z947,(R Z4775 u78 78),Z947,Z947⟩,⟨Z1817,Z5275,Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6054,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3883,(R (R Z7457 u16 16) u46 46),Z251⟩,⟨Z1127,(R (R Z4882 u78 78) u109 109),Z1127,Z1127⟩,⟨(R u47 Z1985 47),(R Z5452 u91 91),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u120 Z2908 120),(R Z6406 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z452,Z4248,(R (R Z7684 u46 46) u64 64),Z452⟩,⟨Z1326,Z5000,Z1326,Z1326⟩,⟨Z2189,(R Z5692 u112 112),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4644 u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u32 Z1563 32),(R Z5101 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2416 47),(R (R Z5799 u112 112) u124 124),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3430,(R Z6944 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3737,(R (R Z7303 u16 16) u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),(R Z4797 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R (R Z5295 u112 112) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z6162,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z306,(R Z4046 u78 78),(R Z7501 u28 28),Z306⟩,⟨Z1160,Z4909,Z1160,Z1160⟩,⟨Z2052,(R Z5479 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2936 121),(R Z6478 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z514,Z4311,(R (R Z7719 u28 28) u46 46),Z514⟩,⟨Z1358,Z5019,Z1358,Z1358⟩,⟨Z2239,Z5723,Z2239,Z2239⟩,⟨(R Z3233 u64 64),(R Z6781 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z752,Z4689,Z752,Z752⟩,⟨Z1659,Z5151,Z1659,Z1659⟩,⟨Z2560,(R Z5823 u109 109),Z2560,Z2560⟩,⟨Z3503,(R Z7021 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3797,(R Z7414 u16 16),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z4843 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u109 109),Z5362,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2817 53),Z6246,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4113,(R Z7580 u28 28),(R u4 Z347 4)⟩,⟨Z1182,Z4928,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5498 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2955 57),(R (R Z6531 u28 28) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4490,(R Z7758 u64 64),(R u4 Z561 4)⟩,⟨(R u93 Z1481 93),(R (R Z5039 u112 112) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2267,(R Z5753 u109 109),Z2267,Z2267⟩,⟨Z3325,(R Z6828 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),(R Z4733 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R Z5172 u112 112),Z1736,Z1736⟩,⟨Z2634,(R Z5846 u112 112),Z2634,Z2634⟩,⟨Z3564,(R Z7080 u16 16),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7192 u16 16),(R u65 Z22 65)⟩,⟨Z911,(R Z4759 u78 78),Z911,Z911⟩,⟨Z1790,Z5249,Z1790,Z1790⟩,⟨(R Z2692 u56 56),Z5989,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R (R Z7442 u16 16) u28 28),(R u65 Z213 65)⟩,⟨Z1110,(R (R Z4868 u78 78) u109 109),Z1110,Z1110⟩,⟨Z1968,(R Z5398 u112 112),Z1968,Z1968⟩,⟨(R u120 Z2895 120),(R Z6342 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4190,Z7643,(R u1 Z404 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4960 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2175,(R Z5677 u124 124),Z2175,Z2175⟩,⟨(R u121 Z3037 121),Z6634,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z658,(R Z4594 u112 112),Z658,Z658⟩,⟨Z1520,(R Z5080 u109 109),Z1520,Z1520⟩,⟨(R u47 Z2404 47),Z5782,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3386,Z6910,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R Z7261 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R Z4779 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z5279,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6070,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3976 u78 78),(R (R Z7464 u16 16) u46 46),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z4887 u78 78) u112 112),Z1134,Z1134⟩,⟨Z2007,(R (R Z5457 u91 91) u112 112),Z2007,Z2007⟩,⟨(R u57 Z2914 57),Z6422,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z462,Z4266,(R Z7691 u28 28),Z462⟩,⟨Z1330,(R Z5004 u109 109),Z1330,Z1330⟩,⟨(R u47 Z2202 47),Z5707,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6727 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4652 u112 112),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u93 Z1593 93),(R Z5131 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u47 Z2420 47),(R Z5804 u124 124),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3451,(R Z6970 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R Z7343 u28 28),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z4803 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),(R Z5300 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z6178,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z322,(R Z4064 u91 91),(R Z7512 u28 28),Z322⟩,⟨Z1165,(R Z4913 u109 109),Z1165,Z1165⟩,⟨(R u120 Z2059 120),(R (R Z5483 u91 91) u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2943 121),(R Z6498 u28 28),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z519,(R Z4330 u91 91),(R (R Z7726 u28 28) u64 64),Z519⟩,⟨(R Z1366 u28 28),Z5023,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2243,(R (R Z5729 u109 109) u124 124),Z2243,Z2243⟩,⟨Z3255,(R Z6787 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z756 u111 111),(R Z4698 u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1689 65),(R Z5158 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R (R Z5829 u109 109) u124 124),Z2585,Z2585⟩,⟨Z3527,(R (R Z7033 u46 46) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R (R Z7422 u16 16) u64 64),(R u68 Z170 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R Z4848 u78 78),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R Z1945 u46 46),Z5373,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),Z6274,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4122,(R Z7586 u28 28),(R u68 Z366 68)⟩,⟨(R u32 Z1190 32),Z4932,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2131 u109 109),Z5653,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2979 121),Z6541,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4526 u112 112),(R Z7768 u64 64),(R u68 Z581 68)⟩,⟨(R u93 Z1490 93),(R Z5044 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2290 u112 112),(R Z5758 u124 124),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3337,(R Z6834 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R Z4739 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z5177 u112 112),Z1746,Z1746⟩,⟨Z2647,Z5856,Z2647,Z2647⟩,⟨Z3572,(R Z7107 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7196 u16 16),(R u65 Z27 65)⟩,⟨Z916,(R Z4763 u78 78),Z916,Z916⟩,⟨Z1802,(R Z5260 u109 109),Z1802,Z1802⟩,⟨(R u120 Z2704 120),Z6002,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z225,Z3875,(R Z7446 u16 16),Z225⟩,⟨Z1117,(R (R Z4873 u78 78) u124 124),Z1117,Z1117⟩,⟨Z1972,Z5407,Z1972,Z1972⟩,⟨(R u120 Z2900 120),(R Z6358 u28 28),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4219,(R Z7659 u64 64),(R u65 Z422 65)⟩,⟨(R Z1311 u28 28),(R Z4965 u91 91),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2181,(R Z5682 u109 109),Z2181,Z2181⟩,⟨Z3066,(R Z6658 u46 46),Z3066,Z3066⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4604,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1544,Z5086,Z1544,Z1544⟩,⟨(R u47 Z2408 47),(R (R Z5789 u109 109) u112 112),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3413,(R Z6933 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3715,(R (R Z7289 u46 46) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4787 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z5284,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z6110 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3988 u78 78),(R (R Z7475 u16 16) u46 46),(R Z280 u78 78)⟩,⟨Z1146,(R (R Z4895 u78 78) u124 124),Z1146,Z1146⟩,⟨Z2022,(R (R Z5466 u91 91) u112 112),Z2022,Z2022⟩,⟨(R u57 Z2921 57),(R Z6450 u28 28),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z476,(R Z4282 u109 109),(R (R Z7696 u28 28) u64 64),Z476⟩,⟨Z1335,(R Z5009 u124 124),Z1335,Z1335⟩,⟨Z2223,Z5711,Z2223,Z2223⟩,⟨Z3199,(R Z6737 u28 28),Z3199,Z3199⟩⟩,⟨⟨Z734,(R (R Z4664 u112 112) u124 124),Z734,Z734⟩,⟨(R (R Z1604 u91 91) u96 96),Z5139,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5814 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z6981 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R Z7361 u64 64),(R u4 Z158 4)⟩,⟨Z1018,(R (R Z4807 u78 78) u91 91),Z1018,Z1018⟩,⟨(R u53 Z1874 53),Z5306,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6193,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z330,(R Z4094 u112 112),(R Z7530 u64 64),Z330⟩,⟨Z1172,(R Z4918 u124 124),Z1172,Z1172⟩,⟨(R u120 Z2072 120),(R (R Z5488 u91 91) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2947 57),(R Z6514 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4346 u91 91),Z7733,(R Z540 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5028,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2253,(R Z5733 u112 112),Z2253,Z2253⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z6792 u16 16) u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4706,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1700 65),Z5163,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,(R (R Z5836 u109 109) u124 124),Z2607,Z2607⟩,⟨Z3533,(R Z7070 u16 16),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3835,(R Z7428 u16 16),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z4852 u78 78) u112 112),Z1088,Z1088⟩,⟨Z1952,(R Z5379 u124 124),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6302 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4146,(R Z7596 u64 64),(R u68 Z373 68)⟩,⟨(R u120 Z1215 120),Z4941,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2145,Z5662,Z2145,Z2145⟩,⟨Z2999,(R Z6554 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4561 u112 112),Z7803,(R u68 Z589 68)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5054 u124 124),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5763 u109 109),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3352,(R Z6844 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z885,(R (R Z4743 u78 78) u109 109),Z885,Z885⟩,⟨Z1755,Z5186,Z1755,Z1755⟩,⟨Z2660,(R Z5867 u124 124),Z2660,Z2660⟩,⟨Z3579,(R (R Z7124 u28 28) u46 46),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7151 u64 64),(R u1 Z13 1)⟩,⟨Z895,(R Z4749 u78 78),Z895,Z895⟩,⟨Z1764,(R Z5213 u91 91),Z1764,Z1764⟩,⟨Z2666,Z5962,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z182 1),Z3858,(R (R Z7434 u16 16) u28 28),(R u1 Z182 1)⟩,⟨Z1099,(R Z4858 u78 78),Z1099,Z1099⟩,⟨Z1961,Z5388,Z1961,Z1961⟩,⟨(R u117 Z2846 117),(R Z6310 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,(R Z4162 u112 112),(R (R Z7629 u46 46) u64 64),Z387⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨Z2163,Z5667,Z2163,Z2163⟩,⟨(R u57 Z3010 57),Z6602,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z603,Z4570,(R Z7826 u64 64),Z603⟩,⟨(R u32 Z1513 32),(R Z5066 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z5769 u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3372,(R (R Z6880 u46 46) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R Z7237 u64 64),(R u65 Z32 65)⟩,⟨Z940,(R (R Z4769 u78 78) u91 91),Z940,Z940⟩,⟨Z1814,(R Z5269 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2723 53),(R Z6026 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z248,Z3880,(R (R Z7452 u16 16) u64 64),Z248⟩,⟨Z1124,(R (R Z4878 u78 78) u109 109),Z1124,Z1124⟩,⟨Z1977,(R Z5445 u91 91),Z1977,Z1977⟩,⟨(R u120 Z2905 120),(R Z6386 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4230,Z7676,(R u65 Z431 65)⟩,⟨Z1320,Z4996,Z1320,Z1320⟩,⟨Z2186,(R Z5688 u112 112),Z2186,Z2186⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6686 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z717,(R (R Z4624 u109 109) u112 112),Z717,Z717⟩,⟨(R u32 Z1560 32),(R (R Z5095 u91 91) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2413 47),(R Z5795 u109 109),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3424,(R Z6940 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R Z7298 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z4793 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z5291 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6138,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z302,(R (R Z4022 u78 78) u112 112),(R (R (R Z7485 u16 16) u46 46) u64 64),Z302⟩,⟨Z1156,(R Z4903 u78 78),Z1156,Z1156⟩,⟨(R Z2029 u111 111),(R (R Z5474 u91 91) u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2932 121),Z6466,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4306,(R (R Z7711 u28 28) u64 64),(R Z492 u78 78)⟩,⟨Z1340,(R Z5014 u112 112),Z1340,Z1340⟩,⟨(R Z2236 u111 111),Z5719,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3208 u125 125),Z6762,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z743,Z4674,Z743,Z743⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5148,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z7000 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R (R Z7407 u16 16) u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z4839 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z5353,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),(R Z6218 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4100,(R Z7577 u64 64),(R u4 Z340 4)⟩,⟨Z1179,Z4925,Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z5494 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R Z6526 u28 28),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,(R Z4368 u91 91),(R Z7747 u64 64),Z546⟩,⟨(R u93 Z1476 93),(R Z5035 u109 109),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2259,Z5746,Z2259,Z2259⟩,⟨Z3319,(R Z6814 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R Z4726 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R (R Z5169 u109 109) u124 124),Z1729,Z1729⟩,⟨Z2613,(R Z5842 u112 112),Z2613,Z2613⟩,⟨Z3543,(R Z7076 u16 16),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3627,(R Z7189 u16 16),(R u1 Z18 1)⟩,⟨Z903,(R (R Z4753 u78 78) u91 91),Z903,Z903⟩,⟨Z1787,(R (R Z5219 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2680,Z5978,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R (R Z7438 u16 16) u28 28),(R u65 Z207 65)⟩,⟨Z1104,(R Z4862 u78 78),Z1104,Z1104⟩,⟨Z1965,(R Z5395 u109 109),Z1965,Z1965⟩,⟨(R u120 Z2891 120),(R Z6326 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4182,(R (R Z7639 u28 28) u46 46),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z4957 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,(R Z5672 u109 109),Z2171,Z2171⟩,⟨(R u57 Z3014 57),Z6622,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u93 Z639 93),Z4586,(R u93 Z639 93),(R u93 Z639 93)⟩,⟨Z1517,(R Z5073 u91 91),Z1517,Z1517⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5776 u124 124),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3382,(R Z6902 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R (R Z7244 u28 28) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R (R Z4776 u78 78) u109 109),Z956,Z956⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R Z6058 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z254,Z3884,(R (R Z7460 u16 16) u64 64),Z254⟩,⟨Z1128,(R (R Z4883 u78 78) u112 112),Z1128,Z1128⟩,⟨(R u47 Z1986 47),(R Z5453 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2909 120),Z6409,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z453,Z4250,(R Z7687 u64 64),Z453⟩,⟨Z1327,Z5001,Z1327,Z1327⟩,⟨(R u47 Z2194 47),Z5697,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3158,(R Z6710 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u47 Z721 47),(R Z4646 u109 109),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1571,Z5128,Z1571,Z1571⟩,⟨(R u47 Z2417 47),(R Z5800 u112 112),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3441,(R (R Z6945 u16 16) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3738,(R (R Z7306 u16 16) u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R Z4798 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5296 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z6165 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z316,(R Z4048 u78 78),Z7502,Z316⟩,⟨Z1161,Z4910,Z1161,Z1161⟩,⟨(R Z2053 u56 56),(R Z5480 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2937 121),Z6486,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z515,Z4312,(R (R Z7722 u28 28) u64 64),Z515⟩,⟨(R Z1363 u28 28),Z5020,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2240 u111 111),Z5724,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3242,(R (R Z6782 u16 16) u28 28),Z3242,Z3242⟩⟩,⟨⟨(R Z753 u111 111),Z4690,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5154 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z5825 u109 109) u124 124),Z2576,Z2576⟩,⟨Z3505,(R Z7026 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R Z7417 u16 16),(R u68 Z167 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z4844 u78 78),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1924,Z5364,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R Z6250 u28 28),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4116,(R Z7582 u28 28),(R u4 Z353 4)⟩,⟨Z1183,(R Z4929 u109 109),Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R Z5502 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2956 57),Z6533,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4510,(R Z7759 u46 46),(R u68 Z574 68)⟩,⟨(R u93 Z1484 93),(R Z5040 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,(R Z5754 u112 112),Z2270,Z2270⟩,⟨Z3327,(R Z6829 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z843 65),(R Z4734 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,(R Z5173 u112 112),Z1738,Z1738⟩,⟨Z2635,(R (R Z5850 u112 112) u124 124),Z2635,Z2635⟩,⟨Z3566,(R (R Z7081 u16 16) u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7193 u16 16),(R u65 Z23 65)⟩,⟨Z913,(R (R Z4760 u78 78) u109 109),Z913,Z913⟩,⟨Z1791,(R Z5251 u112 112),Z1791,Z1791⟩,⟨(R u120 Z2693 120),Z5990,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R (R (R Z7443 u16 16) u28 28) u64 64),(R u65 Z214 65)⟩,⟨Z1113,(R (R Z4869 u78 78) u112 112),Z1113,Z1113⟩,⟨Z1969,(R (R Z5400 u112 112) u124 124),Z1969,Z1969⟩,⟨(R u120 Z2896 120),(R (R Z6346 u16 16) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u91 91),(R Z7651 u64 64),(R u65 Z415 65)⟩,⟨Z1288,(R Z4961 u91 91),Z1288,Z1288⟩,⟨Z2177,Z5678,Z2177,Z2177⟩,⟨(R u121 Z3039 121),(R Z6638 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z660,(R Z4596 u112 112),Z660,Z660⟩,⟨(R u93 Z1531 93),(R Z5081 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u47 Z2405 47),(R Z5786 u124 124),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3388,(R Z6916 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,Z7270,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4781 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),Z5280,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6078,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3978 u78 78),(R (R Z7467 u16 16) u64 64),(R Z276 u78 78)⟩,⟨Z1135,(R (R Z4888 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2010,(R (R Z5461 u91 91) u124 124),Z2010,Z2010⟩,⟨(R u57 Z2916 57),Z6426,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,Z4270,(R Z7692 u28 28),Z464⟩,⟨Z1331,(R Z5005 u112 112),Z1331,Z1331⟩,⟨(R u47 Z2207 47),Z5708,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6730 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4654 u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u93 Z1594 93),Z5132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u47 Z2421 47),Z5805,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3762,(R Z7348 u28 28),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5301,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6182,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z327,Z4085,(R Z7514 u28 28),Z327⟩,⟨Z1166,(R Z4914 u112 112),Z1166,Z1166⟩,⟨(R u120 Z2062 120),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2944 121),(R Z6502 u28 28),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R (R Z4338 u91 91) u109 109),(R (R Z7728 u28 28) u46 46),Z523⟩,⟨(R (R Z1441 u91 91) u96 96),Z5024,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2245,(R Z5730 u109 109),Z2245,Z2245⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z6788 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R Z757 u111 111),Z4702,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1692 65),Z5159,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,(R Z5830 u109 109),Z2601,Z2601⟩,⟨Z3528,(R Z7038 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R (R Z7423 u16 16) u28 28),(R u68 Z171 68)⟩,⟨Z1076,(R Z4849 u78 78),Z1076,Z1076⟩,⟨(R Z1948 u46 46),(R Z5374 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),(R Z6278 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4126,(R (R Z7587 u28 28) u64 64),(R u68 Z367 68)⟩,⟨(R Z1205 u56 56),Z4935,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,Z5654,Z2136,Z2136⟩,⟨(R u121 Z2980 121),Z6545,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4530,(R Z7787 u46 46),(R u68 Z583 68)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5045,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2291 u112 112) u124 124),Z5760,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3339,(R (R Z6835 u28 28) u46 46),Z3339,Z3339⟩⟩,⟨⟨Z859,(R Z4740 u78 78),Z859,Z859⟩,⟨Z1749,(R Z5180 u124 124),Z1749,Z1749⟩,⟨Z2648,(R Z5860 u124 124),Z2648,Z2648⟩,⟨Z3574,(R Z7117 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7197 u16 16),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4765 u78 78) u124 124),Z917,Z917⟩,⟨Z1803,(R Z5261 u112 112),Z1803,Z1803⟩,⟨(R u120 Z2705 120),Z6006,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z228,Z3876,(R Z7447 u16 16),Z228⟩,⟨Z1118,(R Z4874 u78 78),Z1118,Z1118⟩,⟨Z1973,Z5411,Z1973,Z1973⟩,⟨(R u120 Z2901 120),Z6361,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4220,Z7661,(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),Z4992,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2182,(R (R Z5684 u109 109) u124 124),Z2182,Z2182⟩,⟨(R Z3073 u64 64),Z6666,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4616,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5087,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2409 47),(R Z5790 u109 109),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3415,(R Z6934 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7294 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4788 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R (R Z5285 u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6114,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R (R Z3990 u78 78) u91 91),(R (R Z7478 u16 16) u64 64),Z281⟩,⟨Z1150,(R Z4896 u78 78),Z1150,Z1150⟩,⟨(R Z2024 u111 111),(R Z5467 u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2922 57),Z6453,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z482,(R Z4286 u112 112),(R (R Z7701 u28 28) u46 46),Z482⟩,⟨Z1336,Z5010,Z1336,Z1336⟩,⟨Z2224,(R Z5714 u124 124),Z2224,Z2224⟩,⟨Z3200,Z6738,Z3200,Z3200⟩⟩,⟨⟨Z736,(R Z4666 u112 112),Z736,Z736⟩,⟨(R u32 Z1608 32),(R Z5140 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5815 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z6982 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,(R Z7391 u64 64),(R u68 Z159 68)⟩,⟨Z1023,(R (R Z4808 u78 78) u91 91),Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R Z5311 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),Z6202,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z332,(R Z4096 u112 112),(R Z7535 u46 46),Z332⟩,⟨Z1175,Z4919,Z1175,Z1175⟩,⟨(R Z2078 u112 112),(R (R Z5489 u91 91) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2948 57),(R Z6515 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z541,(R (R Z4358 u91 91) u124 124),Z7735,Z541⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5029 u109 109) u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2254,(R (R Z5735 u112 112) u124 124),Z2254,Z2254⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z6795 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4707,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),Z5164,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,(R Z5837 u109 109),Z2608,Z2608⟩,⟨Z3536,(R (R Z7071 u16 16) u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z175,Z3837,(R Z7429 u16 16),Z175⟩,⟨Z1090,(R Z4853 u78 78),Z1090,Z1090⟩,⟨Z1954,Z5381,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6305 u16 16) u28 28),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4150,(R Z7601 u46 46),(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),Z4943,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2151,Z5663,Z2151,Z2151⟩,⟨(R u57 Z3000 57),Z6561,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4562 u112 112),Z7806,(R u68 Z590 68)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5055 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u47 Z2310 47),(R (R Z5765 u109 109) u124 124),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3353,(R Z6847 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z887,(R (R Z4744 u78 78) u112 112),Z887,Z887⟩,⟨Z1760,(R Z5191 u124 124),Z1760,Z1760⟩,⟨Z2661,Z5868,Z2661,Z2661⟩,⟨Z3609,(R (R Z7127 u28 28) u64 64),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7166 u64 64),(R u1 Z14 1)⟩,⟨Z897,(R Z4750 u78 78),Z897,Z897⟩,⟨Z1765,(R (R Z5214 u91 91) u109 109),Z1765,Z1765⟩,⟨Z2668,Z5966,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R (R Z7435 u16 16) u28 28),(R u1 Z186 1)⟩,⟨Z1100,(R Z4859 u78 78),Z1100,Z1100⟩,⟨Z1962,Z5389,Z1962,Z1962⟩,⟨(R u117 Z2847 117),(R Z6314 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4166,(R Z7633 u28 28),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z4951,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,(R Z5669 u124 124),Z2166,Z2166⟩,⟨(R u57 Z3011 57),Z6606,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4578 u124 124),Z7835,(R Z620 u29 29)⟩,⟨(R u32 Z1514 32),Z5067,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z5771 u112 112) u124 124),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3373,(R Z6886 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7238 u28 28),(R u65 Z33 65)⟩,⟨Z941,(R Z4773 u78 78),Z941,Z941⟩,⟨Z1815,(R Z5270 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z6034,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3881,(R Z7455 u16 16),Z249⟩,⟨Z1125,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1125,Z1125⟩,⟨(R u47 Z1982 47),(R (R Z5446 u91 91) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2906 120),Z6394,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z436,(R Z4242 u124 124),(R Z7677 u64 64),Z436⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨Z2187,(R (R Z5690 u112 112) u124 124),Z2187,Z2187⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6694 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4638 u109 109) u124 124),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u32 Z1561 32),(R Z5096 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2414 47),(R Z5796 u112 112),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3425,(R Z6941 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R Z7301 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4794 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z5292 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6142,Z2753,Z2753⟩⟩,⟨⟨Z303,(R (R Z4024 u78 78) u112 112),(R (R Z7488 u16 16) u64 64),Z303⟩,⟨Z1157,Z4904,Z1157,Z1157⟩,⟨Z2030,(R Z5476 u91 91),Z2030,Z2030⟩,⟨(R u121 Z2933 121),Z6470,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4309,(R Z7713 u28 28),Z493⟩,⟨Z1352,Z5015,Z1352,Z1352⟩,⟨(R Z2237 u111 111),Z5720,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3209 u125 125),(R Z6764 u16 16),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z745,(R Z4682 u124 124),Z745,Z745⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z5149 u109 109),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5821 u109 109) u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R Z7005 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R (R Z7410 u16 16) u64 64),(R u68 Z164 68)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z4840 u78 78),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u117 Z1909 117),Z5354,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),Z6226,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4104,(R Z7578 u28 28),(R u4 Z341 4)⟩,⟨Z1180,Z4926,Z1180,Z1180⟩,⟨(R u57 Z2102 57),(R (R Z5496 u91 91) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2953 57),(R (R Z6529 u28 28) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4482 u109 109),(R Z7750 u46 46),(R u4 Z548 4)⟩,⟨(R u93 Z1478 93),(R Z5036 u112 112),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2261,(R Z5751 u124 124),Z2261,Z2261⟩,⟨Z3321,Z6819,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z819 1),Z4730,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1734,(R Z5170 u109 109),Z1734,Z1734⟩,⟨Z2620,(R (R Z5844 u112 112) u124 124),Z2620,Z2620⟩,⟨Z3550,(R Z7077 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7190 u16 16),(R u65 Z20 65)⟩,⟨Z905,(R Z4756 u78 78),Z905,Z905⟩,⟨Z1788,(R Z5221 u91 91),Z1788,Z1788⟩,⟨Z2681,Z5982,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z208 65),Z3863,(R (R Z7439 u16 16) u28 28),(R u65 Z208 65)⟩,⟨Z1105,(R (R Z4865 u78 78) u124 124),Z1105,Z1105⟩,⟨Z1966,(R Z5396 u109 109),Z1966,Z1966⟩,⟨(R u120 Z2893 120),(R Z6330 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4186,(R Z7641 u28 28),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R (R Z4958 u91 91) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2173,(R Z5673 u112 112),Z2173,Z2173⟩,⟨(R u57 Z3015 57),(R Z6626 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4587,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1518,Z5078,Z1518,Z1518⟩,⟨(R u47 Z2402 47),Z5777,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3384,Z6904,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R (R Z7247 u28 28) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4777 u78 78) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5277 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6061,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z264,Z3885,(R Z7461 u16 16),Z264⟩,⟨Z1129,(R (R Z4884 u78 78) u112 112),Z1129,Z1129⟩,⟨(R u47 Z1995 47),(R Z5455 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2910 120),Z6414,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z459,Z4252,(R Z7688 u28 28),Z459⟩,⟨Z1328,Z5002,Z1328,Z1328⟩,⟨(R u47 Z2196 47),Z5701,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6716 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z722,(R Z4648 u109 109),Z722,Z722⟩,⟨Z1572,Z5129,Z1572,Z1572⟩,⟨(R u47 Z2418 47),(R Z5801 u112 112),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3445,Z6961,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R Z7332 u28 28),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R Z4801 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5297 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z6166 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z317,Z4052,Z7503,Z317⟩,⟨Z1163,Z4911,Z1163,Z1163⟩,⟨(R Z2055 u56 56),(R (R (R Z5481 u91 91) u109 109) u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2938 121),(R Z6493 u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R Z4322 u91 91),(R (R Z7723 u28 28) u46 46),Z517⟩,⟨(R Z1364 u28 28),(R Z5021 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2241 u111 111),(R (R Z5725 u109 109) u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3244,(R Z6783 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R Z754 u111 111),Z4691,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1668 1),Z5156,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2581,(R Z5826 u109 109),Z2581,Z2581⟩,⟨Z3506,(R Z7027 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7418 u16 16),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z4846 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,(R Z5366 u112 112),Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z6253,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4118,(R Z7583 u28 28),(R u68 Z361 68)⟩,⟨(R u32 Z1184 32),(R Z4930 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),(R (R Z5507 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),Z6537,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R Z7762 u64 64),(R u68 Z577 68)⟩,⟨(R u93 Z1485 93),(R Z5041 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2272,Z5755,Z2272,Z2272⟩,⟨Z3331,(R Z6830 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z4735 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R (R Z5175 u112 112) u124 124),Z1743,Z1743⟩,⟨Z2639,(R (R Z5851 u112 112) u124 124),Z2639,Z2639⟩,⟨Z3568,(R Z7084 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7194 u16 16),(R u65 Z24 65)⟩,⟨Z914,(R (R Z4761 u78 78) u112 112),Z914,Z914⟩,⟨Z1793,Z5257,Z1793,Z1793⟩,⟨(R u120 Z2698 120),Z5994,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R Z7444 u16 16),(R u65 Z218 65)⟩,⟨Z1114,(R Z4870 u78 78),Z1114,Z1114⟩,⟨Z1970,(R Z5401 u112 112),Z1970,Z1970⟩,⟨(R u120 Z2897 120),Z6350,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u91 91),Z7655,(R u65 Z418 65)⟩,⟨Z1305,(R (R Z4963 u91 91) u124 124),Z1305,Z1305⟩,⟨Z2178,Z5679,Z2178,Z2178⟩,⟨(R (R Z3050 u91 91) u124 124),Z6646,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z669,Z4598,Z669,Z669⟩,⟨(R u93 Z1533 93),Z5083,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u47 Z2406 47),(R Z5787 u124 124),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3390,(R Z6917 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R Z7274 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R Z4782 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5282 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6086 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,(R Z3982 u78 78),(R Z7468 u16 16),Z277⟩,⟨Z1136,(R (R Z4891 u78 78) u124 124),Z1136,Z1136⟩,⟨Z2013,(R Z5464 u91 91),Z2013,Z2013⟩,⟨(R u57 Z2917 57),(R Z6434 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z466,Z4274,(R (R Z7693 u28 28) u46 46),Z466⟩,⟨Z1332,Z5006,Z1332,Z1332⟩,⟨Z2217,(R Z5709 u109 109),Z2217,Z2217⟩,⟨Z3196,(R Z6733 u16 16),Z3196,Z3196⟩⟩,⟨⟨Z732,(R (R Z4661 u112 112) u124 124),Z732,Z732⟩,⟨(R u93 Z1595 93),(R Z5135 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u47 Z2459 47),Z5806,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R (R Z7349 u28 28) u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,Z5302,Z1865,Z1865⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6186,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z328,Z4088,(R (R Z7518 u28 28) u46 46),Z328⟩,⟨Z1167,Z4915,Z1167,Z1167⟩,⟨(R u120 Z2066 120),(R (R Z5486 u91 91) u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6510 u28 28),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z526,(R (R Z4342 u91 91) u112 112),(R (R (R Z7729 u28 28) u46 46) u64 64),Z526⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5026 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2248,(R Z5731 u109 109),Z2248,Z2248⟩,⟨(R Z3259 u125 125),(R (R Z6789 u16 16) u46 46),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4704,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1694 65),Z5160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z5831 u109 109),Z2602,Z2602⟩,⟨Z3530,(R Z7053 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R Z7424 u16 16),(R u68 Z172 68)⟩,⟨Z1082,(R Z4850 u78 78),Z1082,Z1082⟩,⟨(R Z1949 u46 46),(R Z5375 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6294 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4130 u91 91),Z7588,(R u68 Z371 68)⟩,⟨Z1211,Z4936,Z1211,Z1211⟩,⟨Z2138,(R Z5656 u112 112),Z2138,Z2138⟩,⟨(R u121 Z2981 121),Z6549,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4550,(R (R Z7793 u46 46) u64 64),(R u68 Z586 68)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5046,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2292 u124 124),(R (R Z5761 u109 109) u112 112),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3341,(R (R Z6838 u28 28) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z864,(R Z4741 u78 78),Z864,Z864⟩,⟨Z1750,Z5181,Z1750,Z1750⟩,⟨Z2649,(R Z5861 u124 124),Z2649,Z2649⟩,⟨Z3575,(R Z7118 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7198 u16 16) u46 46),(R u65 Z29 65)⟩,⟨Z922,(R Z4766 u78 78),Z922,Z922⟩,⟨Z1805,Z5263,Z1805,Z1805⟩,⟨(R Z2716 u124 124),Z6010,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z230,Z3877,(R Z7448 u16 16),Z230⟩,⟨Z1119,(R Z4875 u78 78),Z1119,Z1119⟩,⟨Z1974,(R Z5416 u124 124),Z1974,Z1974⟩,⟨(R u120 Z2902 120),Z6362,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4222 u109 109),Z7665,(R u65 Z427 65)⟩,⟨(R Z1314 u28 28),Z4993,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2183,(R Z5685 u109 109),Z2183,Z2183⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6673 u46 46),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4619,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1553,(R Z5091 u91 91),Z1553,Z1553⟩,⟨(R u47 Z2410 47),(R Z5791 u109 109),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3417,(R (R Z6935 u16 16) u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R Z7295 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z4790 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5287 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z289,(R Z4008 u78 78),(R (R Z7479 u16 16) u46 46),Z289⟩,⟨Z1151,(R Z4897 u78 78),Z1151,Z1151⟩,⟨Z2026,(R Z5471 u91 91),Z2026,Z2026⟩,⟨(R u57 Z2928 57),Z6454,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4290,(R (R Z7704 u28 28) u64 64),(R Z487 u78 78)⟩,⟨Z1337,Z5011,Z1337,Z1337⟩,⟨Z2225,Z5716,Z2225,Z2225⟩,⟨(R Z3205 u125 125),Z6740,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z737,(R Z4668 u112 112),Z737,Z737⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z5141 u112 112),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5816,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3491,(R Z6983 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R (R Z7394 u46 46) u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z5312,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z6206,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z333,Z4097,(R Z7567 u28 28),Z333⟩,⟨Z1176,Z4920,Z1176,Z1176⟩,⟨Z2083,(R (R (R Z5491 u91 91) u112 112) u124 124),Z2083,Z2083⟩,⟨(R u57 Z2949 57),(R (R Z6517 u28 28) u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4362 u91 91),(R Z7737 u46 46),(R Z543 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5030 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2255,(R Z5736 u112 112),Z2255,Z2255⟩,⟨(R u120 Z3292 120),Z6796,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4708,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1706,(R (R Z5165 u109 109) u112 112),Z1706,Z1706⟩,⟨Z2609,(R Z5838 u112 112),Z2609,Z2609⟩,⟨Z3538,(R Z7072 u16 16),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3840,(R (R Z7430 u16 16) u46 46),(R u1 Z176 1)⟩,⟨Z1093,(R Z4854 u78 78),Z1093,Z1093⟩,⟨Z1955,(R Z5382 u109 109),Z1955,Z1955⟩,⟨(R u117 Z2843 117),(R (R Z6306 u16 16) u28 28),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4154,(R Z7604 u64 64),(R u68 Z378 68)⟩,⟨(R u120 Z1221 120),(R Z4944 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2157 u46 46),(R Z5664 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3001 57),Z6562,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4563 u112 112),Z7810,(R u68 Z592 68)⟩,⟨Z1500,Z5056,Z1500,Z1500⟩,⟨(R Z2320 u46 46),(R Z5766 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R Z6852 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z888,(R Z4745 u78 78),Z888,Z888⟩,⟨Z1761,Z5199,Z1761,Z1761⟩,⟨Z2662,(R Z5872 u124 124),Z2662,Z2662⟩,⟨Z3613,(R Z7133 u46 46),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41023 ok41023)
