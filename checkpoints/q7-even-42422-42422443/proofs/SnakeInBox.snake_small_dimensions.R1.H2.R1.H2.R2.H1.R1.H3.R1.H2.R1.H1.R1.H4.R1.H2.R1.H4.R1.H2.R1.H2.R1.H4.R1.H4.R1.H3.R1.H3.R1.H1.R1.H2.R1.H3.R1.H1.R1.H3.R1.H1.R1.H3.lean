import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 1144052852877934716) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504349) (lf 126458199326806) (lf 33539064504349) (lf 33539064504349)) (node (lf 119311240331416) (lf 792714902438805524) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 7379454317793767374980) (lf 3178821) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288670245) (lf 1134993975837900830) (lf 3288670245) (lf 3288670245)) (node (lf 14295834821) (lf 120960775381080) (lf 14295834821) (lf 14295834821)) (node (lf 13282196222757367775272) (lf 6789122479731647971354) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 34637904994319) (lf 981880382318624814) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301387) (lf 792710504392294412) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129722499121) (lf 936836688792502304) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393367) (lf 12080021511) (lf 12416393367) (lf 12416393367)) (node (lf 101716973740181) (lf 14362001462) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 8560009904213916385294) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654554501334) (lf 120958090723376) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 88521290481808) (lf 11677319196) (lf 88521290481808) (lf 88521290481808)) (node (lf 16980091061) (lf 139653412798566) (lf 16980091061) (lf 16980091061)) (node (lf 121510666338508) (lf 1044916484390240276) (lf 121510666338508) (lf 121510666338508))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123428) (lf 138549069316126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575462789254) (lf 6124985642184786214924) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811051) (lf 7674638252865355120666) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 1071952929991475342) (lf 117659421818926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132620) (lf 120955674804236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 1044956070567280672) (lf 974965) (lf 974965))) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772796967) (lf 954865383637680186) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 7674674275065304383502) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756268) (lf 882808885621538876) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1351813) (lf 3522863) (lf 1351813) (lf 1351813)) (node (lf 10773132748219717271556) (lf 1135009369000722460) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11732696719070564040734) (lf 120956211978260) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906709669) (lf 7674566193072293806102) (lf 15906709669) (lf 15906709669))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 6862972516324592599178) (lf 98967589650476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 7674521151578461880332) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 6493992592248802672672) (lf 7584194637) (lf 7584194637))) (node (node (lf 954846693886673028) (lf 86870479274014) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 12396576851988690042896) (lf 6124985643284297842702) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 6936768496512700645414) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 8926462030) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279136297) (lf 117661435084876) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106488855) (lf 675621312126959636) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089201) (lf 1044949469739221054) (lf 2089201) (lf 2089201)))) (node (node (node (lf 79791760605869320014184452) (lf 3227961) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 6641602572536254922782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 936845486160740400) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7305739397988488773654) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 720652910354235404) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 7969786161343779700768) (lf 8523751535) (lf 8523751535))) (node (node (lf 963853893275631750) (lf 837765197128482862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170899) (lf 12080578612) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 990874390923231246) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 990906278371524646) (lf 2007221) (lf 2007221))) (node (node (lf 34636831121431) (lf 15435874309) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576050203) (lf 983118) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108003719927611542) (lf 6936696429023057936404) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217)))) (node (node (node (node (lf 548871) (lf 3277079) (lf 548871) (lf 548871)) (node (lf 720663361889681550) (lf 10603446300) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860061) (lf 139652339056726) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 828743699457835028) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 5033271307) (lf 3342661) (lf 5033271307) (lf 5033271307)) (node (lf 7046832169) (lf 10603839518) (lf 7046832169) (lf 7046832169)) (node (lf 56630151028807) (lf 6124958620587021942796) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404873) (lf 7305631313796454940698) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91277957943850287122169870) (lf 1135002771930923054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 8560081960708442816524) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 7674728328156437577760) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877013) (lf 116557158711350) (lf 14563877013) (lf 14563877013)) (node (lf 103916265447573) (lf 16107044918) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623764) (lf 6936723447322287325198) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164280) (lf 8560172052492199690288) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3260709) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 12080021532) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 16912449656) (lf 34638576148527) (lf 34638576148527)) (node (lf 6107619407) (lf 5903651740395191353366) (lf 6107619407) (lf 6107619407))) (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468899) (lf 6862972516317008347180) (lf 3154468899) (lf 3154468899)) (node (lf 5973286983) (lf 666609714825691148) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 846761396502233114) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 95666437472284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 126455514972206) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 7674737324360576057356) (lf 44535523106831) (lf 44535523106831)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 1080966174076698682) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 9298140900131284402234) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206549) (lf 990895281644470286) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050675347516) (lf 120958896029756) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 14227767324) (lf 11611185315) (lf 11611185315)) (node (lf 1548465) (lf 137999044558874) (lf 1548465) (lf 1548465)) (node (lf 16443285669) (lf 6789140491931134230550) (lf 16443285669) (lf 16443285669))) (node (node (lf 81605370651179753903570950) (lf 3408231) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 918828887084285996) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 6125012663782550487052) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 8560027928508030550048) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447049751) (lf 837764097616855084) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686377) (lf 9371783757939645825076) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 7674512145478718750734) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 6936804525309719674918) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 14227767303) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511025036863824265240) (lf 131955086458956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 5903651739295679725588) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 990900782826569796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384583) (lf 3391803) (lf 1384583) (lf 1384583)) (node (lf 127005338443943) (lf 783713200205316126) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 138003474677808) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 7305757412386998288406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3482023) (lf 5435957263) (lf 5435957263)) (node (lf 130304812884109) (lf 131952938975276) (lf 130304812884109) (lf 130304812884109)) (node (lf 981896882577490058) (lf 8560009903114404757516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 828750296527601696) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677910037) (lf 11677319173) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 981886979388424246) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 6789095451536813932558) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7674674293757002055728) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 1089656) (lf 4228128799) (lf 4228128799)) (node (lf 94905178115550791936065562) (lf 117661971955796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865689) (lf 990879888884105236) (lf 66526426865689) (lf 66526426865689)) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3375389) (lf 286739) (lf 286739)) (node (lf 87421510402190) (lf 1144001175226662940) (lf 87421510402190) (lf 87421510402190)) (node (lf 68723570745373) (lf 138553095848026) (lf 68723570745373) (lf 68723570745373)) (node (lf 1126020867820175514) (lf 8560117993903508357140) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 11476770955) (lf 3260743) (lf 11476770955) (lf 11476770955)) (node (lf 12416524455) (lf 8855392005370522796062) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 639588117061419020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 8560009910810986151962) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 990893082486964236) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194289) (lf 7969885240535582031904) (lf 16175194289) (lf 16175194289))) (node (node (lf 7969822190145161576596) (lf 1105974) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 1144040757645852726) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237843) (lf 990883187016384526) (lf 121510599237843) (lf 121510599237843)) (node (lf 1040507) (lf 1044956071641022512) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1135006070465789980) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705583) (lf 120955675107340) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107553823) (lf 7674539171474529533974) (lf 6107553823) (lf 6107553823))) (node (node (lf 81000834017453136398098436) (lf 3277145) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611234467) (lf 783720901215895596) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 990873291277369356) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 972862187813453850) (lf 1958091) (lf 1958091))) (node (node (lf 83417800140907063963435012) (lf 131950321729564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 139649654702126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100949364581849158054887438) (lf 990906276626694156) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 846766894060372004) (lf 811059) (lf 811059))) (node (node (lf 981871590588432522) (lf 954875280114745420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638307581975) (lf 138550948364346) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 120955809021966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980484285) (lf 7969885255928744820796) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 12148088997) (lf 15435874332) (lf 12148088997) (lf 12148088997)) (node (lf 1515681) (lf 138003474546720) (lf 1515681) (lf 1515681)) (node (lf 134155989450916) (lf 747680005676646422) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 96216999387275) (lf 3309929) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651620) (lf 102266124582956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 693631312589963276) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 7674593220167616217120) (lf 2072813) (lf 2072813))) (node (node (lf 84023517546408279848181766) (lf 981879285692973100) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 1080962874132250676) (lf 3691421747) (lf 3691421747)) (node (lf 131955422757008) (lf 5903633721598635327502) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121131061) (lf 846767993571999782) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020865789331144716) (lf 116557159006292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416622761) (lf 9372026965513663807564) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 6936669407425293664276) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 990906280519008326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3522875) (lf 1384581) (lf 1384581)) (node (lf 1035920284480454790) (lf 783713204634501150) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953868503918762827780) (lf 936852083230507068) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108016365787996326) (lf 936831191234363414) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 810743594062610478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 7969732107153134878732) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 8560118000500578123808) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797333) (lf 1035923580733145134) (lf 2214797333) (lf 2214797333)) (node (lf 31339638464533) (lf 1135009369000722486) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 6125039686479826386958) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7231970450385677025328) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870927) (lf 16912539772) (lf 34636696870927) (lf 34636696870927)) (node (lf 102816351084699) (lf 126458065109076) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900403601361141784) (lf 7231862348601457147924) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 1297054836638023696) (lf 11543085084) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 103916399665325) (lf 9372081016405773746266) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103053766869) (lf 990895282047123476) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 15637749925) (lf 9371927861033094037534) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 990869992742436876) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 747682204699901978) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082866342) (lf 116559910174766) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 130306960629901) (lf 7969840193544191967244) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145169) (lf 990906277968871456) (lf 16175145169) (lf 16175145169))) (node (node (lf 32437539397643) (lf 138547525812278) (lf 32437539397643) (lf 32437539397643)) (node (lf 9002839869819446395028) (lf 12482887738) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237829) (lf 7674638246268285353998) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 936849882932035640) (lf 2089211) (lf 2089211)))) (node (node (node (lf 303109) (lf 3457325) (lf 303109) (lf 303109)) (node (lf 29140078338083) (lf 442396) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216672799) (lf 846758100450377748) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523538463) (lf 6493974572352735019030) (lf 8523538463) (lf 8523538463))) (node (node (lf 918813498284261508) (lf 3391835) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550791339) (lf 6862999537914772619308) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 6493929530858903093260) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 990900780007997466) (lf 1663147) (lf 1663147))) (node (node (lf 99516071190675) (lf 810734803405406238) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 12080037940) (lf 11879702701) (lf 11879702701)) (node (lf 44535523155985) (lf 1044956069225103372) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056437) (lf 120957285416996) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 1135019265209892940) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730988573316399126) (lf 1144016568390189114) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 8560226076996030562318) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902529086) (lf 8560226102284798001212) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3424567) (lf 598033) (lf 598033)) (node (lf 56628540153895) (lf 17046683676) (lf 56628540153895) (lf 56628540153895)) (node (lf 97322144410151951708749891) (lf 846773493613166640) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798918) (lf 7674638250666331865110) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 711647915559436422) (lf 3457387) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915460059301) (lf 918828890037256236) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214723) (lf 6125039685380314759180) (lf 5302214723) (lf 5302214723)) (node (lf 16980484269) (lf 6936768493214165762080) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171548823) (lf 1080958477495304236) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 117659824472116) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 6936651389728249266190) (lf 5839167571) (lf 5839167571)) (node (lf 2072821) (lf 8560136018197622521894) (lf 2072821) (lf 2072821))) (node (node (lf 18144022454287) (lf 14362402902) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638710399003) (lf 14630469710) (lf 34638710399003) (lf 34638710399003)) (node (lf 972895731106496662) (lf 990876590349172756) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211529))) (node (node (node (lf 1646737) (lf 3309887) (lf 1646737) (lf 1646737)) (node (lf 2751782949) (lf 963857187447685150) (lf 2751782949) (lf 2751782949)) (node (lf 13758931139) (lf 118753900298302) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 7674737329858134196246) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 26941189349415) (lf 9371756733043346669614) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386380) (lf 747674508118507532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 990895282852429856) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 1144026463994478646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 720654009865863182) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 990895283926171696) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563215) (lf 17046757502) (lf 2080563215) (lf 2080563215)) (node (lf 9224218816401005428890) (lf 139652204838996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 977398781112287384) (lf 747678906165018644) (lf 977398781112287384) (lf 977398781112287384)) (lf 3195157))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 88521357582479) (lf 86865042718748) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 131955757547606) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 7674638249566820237332) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 3825541157) (lf 102265185058846) (lf 3825541157) (lf 3825541157)) (node (lf 14295867589) (lf 5460875833932270125068) (lf 14295867589) (lf 14295867589)) (node (lf 13282196226605859799080) (lf 6936696432321592819738) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14026940557) (lf 3473785) (lf 14026940557) (lf 14026940557)) (node (lf 34637770743823) (lf 11677384750) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082829) (lf 7231916387398939181068) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 972865486348337184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 12080701492) (lf 14563877015) (lf 14563877015)) (node (lf 103915996995749) (lf 14630469686) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 6493992582353198022670) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440164409) (lf 7674728336952530599984) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1135002771930857500) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 16107110512) (lf 16980091053) (lf 16980091053)) (node (lf 138553297944788) (lf 990906277163565076) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 42333143932939) (lf 3342673) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 6493920523659648335884) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 990888685379911706) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 119858445107246) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1044912086343729164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 6936768495413189017636) (lf 958563) (lf 958563))) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772796951) (lf 117660227125306) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771093) (lf 846754799432466446) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347516) (lf 891816085010497596) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 13690830876) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685090993) (lf 138003474448404) (lf 12685090993) (lf 12685090993)) (node (lf 16443580613) (lf 7969714098252183502870) (lf 16443580613) (lf 16443580613))) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 990874390789013516) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 738678303980027936) (lf 7584194605) (lf 7584194605))) (node (node (lf 954862087049461892) (lf 1134993976576671774) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11879686313) (lf 102266661453876) (lf 11879686313) (lf 11879686313)) (node (lf 12396716465226540187664) (lf 6493920524759159963662) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 7674638259462424887334) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 138547525812302) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279136281) (lf 119860458373196) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839151175) (lf 7674521155976508391444) (lf 5839151175) (lf 5839151175)) (node (lf 2072817) (lf 120960775290942) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 774706000950558750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 936845487771353136) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7674674279463350894614) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3408241) (lf 1140973581) (lf 1140973581)) (node (lf 103915460010125) (lf 117659287601196) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 7674566187574735667212) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 990888685782564896) (lf 7584211023) (lf 7584211023))) (node (node (lf 963857191877664902) (lf 95666437734446) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550824099) (lf 138550545711156) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 5903651735997144842254) (lf 5839151171) (lf 5839151171)) (node (lf 16443416757) (lf 990910676418101286) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665770) (lf 16912449614) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 720657308400746516) (lf 1777753) (lf 1777753)) (lf 3195149)))) (node (node (node (node (lf 155659) (lf 3293463) (lf 155659) (lf 155659)) (node (lf 87971601793174) (lf 1035914782559158300) (lf 87971601793174) (lf 87971601793174)) (node (lf 33538661785629) (lf 126458467762266) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733373595) (lf 7674674278363839266836) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1812062219) (lf 3162439) (lf 1812062219) (lf 1812062219)) (node (lf 7046897705) (lf 1144001175227056158) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 6493893502061884063756) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 7674566195271317061658) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 6936804511016068513804) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194345) (lf 7969876233336327274528) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416458905) (lf 442373) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 983094) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 7305658328797149446158) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466033208) (lf 7674737344151785357360) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1035926877187244060) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148511) (lf 17046683768) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523571287) (lf 6493947550754970746902) (lf 8523571287) (lf 8523571287))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959808043) (lf 7527055302971760164908) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 7231790286609372577804) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 7674692296060883664922) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 229381) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 131953073193006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465167) (lf 7969885229540465754124) (lf 5436465167) (lf 5436465167)) (node (lf 974931) (lf 828752495550857252) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 102263507845178) (lf 120409073868947) (lf 120409073868947)) (node (lf 65424767508503) (lf 126456320278586) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 882783596854099982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549853) (lf 7305793462074738245692) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 116556286296092) (lf 12148056227) (lf 12148056227)) (node (lf 1548449) (lf 138003474497562) (lf 1548449) (lf 1548449)) (node (lf 134156258181316) (lf 6936714444521079078934) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 81605370723237347941498886) (lf 3424615) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 11543167020) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 6493947545257412608012) (lf 15638143177) (lf 15638143177)) (node (lf 1974509) (lf 6494001599448057430048) (lf 1974509) (lf 1974509))) (node (node (lf 84022336846697872777953286) (lf 918828890909671468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 112162266251316) (lf 16174686353) (lf 16174686353)) (node (lf 131955422757064) (lf 7969660050658608447502) (lf 131955422757064) (lf 131955422757064)) (node (lf 1126035163149123762) (lf 7674674288259443916838) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 33537050976269) (lf 14228185172) (lf 33537050976269) (lf 33537050976269)) (node (lf 94300641405253634983526424) (lf 13691191372) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748119) (lf 6125012668180596998164) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7969930296323065118788) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3440955) (lf 1646727) (lf 1646727)) (node (lf 127005338427555) (lf 6862972508620426952734) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926090784102505085681668) (lf 972878681226281016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 7674692293861860409366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 3539313) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 11543707692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 6936714439023520940044) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7674674284960909033504) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797335) (lf 11678031918) (lf 2214797335) (lf 2214797335)) (node (lf 29140480991253) (lf 12482723894) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 6936669404126758780942) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 990893084902883376) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 1106040) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124557991190806554) (lf 8855401042256591503444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 8560009907512451268628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3391773) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 810742494416699420) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 139652607492186) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 846758097967349780) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624254603) (lf 3293511) (lf 13624254603) (lf 13624254603)) (node (lf 15637749927) (lf 117658348077086) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 7305550241306580729868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 6936714446720102334490) (lf 909421) (lf 909421))) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (node (lf 96218744414351) (lf 9371864819434403758126) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 846753699920838668) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177961) (lf 990900780410650656) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269787) (lf 131950321729590) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 139646433427510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 6936768483318561112078) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 846777889176649784) (lf 1007707) (lf 1007707)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 5234933788) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705567) (lf 138003474382860) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523571231) (lf 990876590483390486) (lf 8523571231) (lf 8523571231))) (node (node (lf 112711552835723) (lf 3293529) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550774955) (lf 9297942734051098345516) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 8559955859918876213260) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 120956614328346) (lf 1958059) (lf 1958059))) (node (node (lf 83418980732527781374738436) (lf 138547391594524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795094032) (lf 1144009971320422446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 8560226075896518934540) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674692301558441803812) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 13691297868) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123407855654) (lf 139650460008506) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 7305793436785970806798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980353213) (lf 990900782289698876) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 16107044892) (lf 12148121765) (lf 12148121765)) (node (lf 1450145) (lf 936838889090973732) (lf 1450145) (lf 1450145)) (node (lf 134156257886372) (lf 7674593214670058078230) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 96217938927759) (lf 3359083) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421184014633310388236) (lf 9297996777246626889772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5167996995) (lf 7674539165976971395084) (lf 5167996995) (lf 5167996995)) (node (lf 1941709) (lf 990883188224344096) (lf 1941709) (lf 1941709))) (node (node (lf 84023517546408279781031942) (lf 11543085061) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 1135006070466002996) (lf 3959857203) (lf 3959857203)) (node (lf 131955422724240) (lf 6124994650483552600078) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566549) (lf 7674692302657953431590) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478020867438799912972) (lf 14362001413) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12416622745) (lf 14227767374) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 693635710636474388) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 1044956073117417542) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3162431) (lf 1646725) (lf 1646725)) (node (lf 1035923583082487942) (lf 810734797969588254) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342723) (lf 972880880249536572) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071984270166769830) (lf 972859988790198294) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5436088337) (lf 3473779) (lf 5436088337) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 6862999539014284247086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 990882087370522636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194343) (lf 846764695037116448) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 1080959577006932014) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 1144016568389681206) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 6493974567954688507918) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 7305757426680649449520) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595983) (lf 17046683653) (lf 2080595983) (lf 2080595983)) (node (lf 1126003273486450858) (lf 131955623329876) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 119311441764553) (lf 7674584206371291693076) (lf 119311441764553) (lf 119311441764553)) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 1297054836503805968) (lf 1135001672419213340) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 139100906021045) (lf 131956831289446) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053766861) (lf 8560136008302017871892) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 11476885643) (lf 3490125) (lf 11476885643) (lf 11476885643)) (node (lf 12416589993) (lf 126454441230366) (lf 12416589993) (lf 12416589993)) (node (lf 963880284776317062) (lf 5682263784414951669772) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909411) (lf 990883187821690906) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 8486457132691753697326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 990895281510252556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145137) (lf 8560226086891635212320) (lf 16175145137) (lf 16175145137))) (node (node (lf 50031738724379) (lf 102263507501114) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 1135009369000886330) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007239381) (lf 990888684574605326) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056411) (lf 120958627594296) (lf 2056411) (lf 2056411)))) (node (node (node (lf 565253) (lf 3522861) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 12482723868) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216607263) (lf 846758102060990484) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523472927) (lf 6789122477532624715798) (lf 8523472927) (lf 8523472927))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 6789077436038792790028) (lf 14027399367) (lf 14027399367)) (node (lf 1126030764565676202) (lf 990906277566218266) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 117110136283283) (lf 86870478733342) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526737) (lf 1135006070465806388) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434513) (lf 5534689832924518449166) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007251) (lf 990906278237306916) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 1144026464598868044) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 9372080998813587701818) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 5903633724897170210836) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783983) (lf 990910677894496316) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 335897) (lf 3522871) (lf 335897) (lf 335897)) (node (lf 56628540137507) (lf 1135039055815114780) (lf 56628540137507) (lf 56628540137507)) (node (lf 13356277955) (lf 846773495223779376) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 990888685111476246) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 783705509597364358) (lf 3506539) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 95119232770189) (lf 9298077842039919706156) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 6493974566855176880140) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 792721499508572192) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532435) (lf 94566926450732) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840787) (lf 119858847760436) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 675618013592076302) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 936839987327385638) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636831121435) (lf 14630821978) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064487963) (lf 1144034160575987790) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108004270019068054) (lf 6125039689778361270292) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227913))) (node (node (node (lf 1384601) (lf 3350935) (lf 1384601) (lf 1384601)) (node (lf 3288670247) (lf 10603642910) (lf 3288670247) (lf 3288670247)) (node (lf 14295802051) (lf 14764761150) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 990906277297782806) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456911) (lf 3375481) (lf 11879456911) (lf 11879456911)) (node (lf 26941189349391) (lf 837765192095285294) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124496039062568972) (lf 7674593209172499939340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 8560136014899087638560) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 954862085975212084) (lf 5973155865) (lf 5973155865)) (node (lf 93091568007182266614972436) (lf 639030) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8043744303020015894674) (lf 7674566188674247294990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783975) (lf 8560136023695180660784) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 1135039056419192944) (lf 4228112407) (lf 4228112407)) (node (lf 1126002723126591642) (lf 9298239993616737894484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 119311374647448) (lf 990883187419037716) (lf 119311374647448) (lf 119311374647448)) (lf 3227925))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 90119) (lf 90119)) (node (lf 87421577519247) (lf 86866653331484) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 14362280022) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388194831515674) (lf 990888684977258516) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1006739467) (lf 3227973) (lf 1006739467) (lf 1006739467)) (node (lf 7046766629) (lf 112160789856286) (lf 7046766629) (lf 7046766629)) (node (lf 7822338331541218279556) (lf 5903597691702104670220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145191) (lf 720660606935629850) (lf 16175145191) (lf 16175145191))) (node (node (lf 14027071633) (lf 3539321) (lf 14027071633) (lf 14027071633)) (node (lf 34637770711055) (lf 1035923578652377134) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849541) (lf 7674638245168773726220) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 120957016981536) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780629) (lf 102263507337270) (lf 10805780629) (lf 10805780629)) (node (lf 103915996995733) (lf 1080983764853276726) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610133) (lf 6936714440123032567822) (lf 64327403610133) (lf 64327403610133)) (node (lf 66527500640313) (lf 7969876242132420296752) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 98959670804508) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 138554572243056) (lf 139100905971885) (lf 139100905971885)) (node (lf 138553297944780) (lf 990910675210141716) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 24740957921293) (lf 3375445) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 9372026940224896368670) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 6789068428839538032652) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 828746997992718362) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 981880384332185646) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898083468) (lf 7674728317161321299980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 7674638258362913259556) (lf 958547) (lf 958547))) (node (node (lf 102815008776331) (lf 12482723847) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638441930791) (lf 119859250413626) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 7305757407988951777294) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711436586065756220) (lf 936852081955291196) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 122887) (lf 3244337) (lf 122887) (lf 122887)) (node (lf 11342749859) (lf 639004) (lf 11342749859) (lf 11342749859)) (node (lf 12685090977) (lf 138003474464790) (lf 12685090977) (lf 12685090977)) (node (lf 16443580581) (lf 990879889018322966) (lf 16443580581) (lf 16443580581))) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 24741897609229) (lf 9297969755648862617644) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 8559964867118130970636) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 7674584212968361459744) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087250813060) (lf 810742499852582956) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879686289) (lf 8855274923874838855732) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226405969936) (lf 6789068429939049660430) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056403) (lf 990888686185218086) (lf 2056403) (lf 2056403))) (node (node (lf 18143888187405) (lf 14227767301) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279119913) (lf 9371927886321861476428) (lf 66524279119913) (lf 66524279119913)) (node (lf 5839052823) (lf 990874391325884436) (lf 5839052823) (lf 5839052823)) (node (lf 17047716080) (lf 127558113624126) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1187975) (lf 3309881) (lf 1187975) (lf 1187975)) (node (lf 88859811120685952419553286) (lf 94568603549726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 945866985711370435) (lf 972874283179769904) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805324288199) (lf 7969822184643240591382) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731791) (lf 3441009) (lf 2214731791) (lf 2214731791)) (node (lf 130304812884133) (lf 119858310889516) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504387) (lf 7969714092754625363980) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 8560081971703559094304) (lf 7584210991) (lf 7584210991))) (node (node (lf 963857191810515078) (lf 954858787440328750) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824083) (lf 139650057355316) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 6125012664882062114830) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 1044956070969933862) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121423) (lf 16107217008) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 17046683726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 7674566191972782178324) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)))) (node (node (node (node (lf 286731) (lf 3326231) (lf 286731) (lf 286731)) (node (lf 87971601793166) (lf 86869471903772) (lf 87971601793166) (lf 87971601793166)) (node (lf 68723570810925) (lf 131956025983066) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126020867820241098) (lf 7969822183543728963604) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 9597722763) (lf 3211591) (lf 9597722763) (lf 9597722763)) (node (lf 11342766245) (lf 116558836432926) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 6789041407241773760524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145161) (lf 7969714100451206758426) (lf 16175145161) (lf 16175145161))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510375) (lf 837765196256067630) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 828739301411323916) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074449) (lf 8560172043696106668064) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942553) (lf 1089590) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025317) (lf 16912449590) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 7674593210272011567118) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496542763149099064) (lf 990906279042613296) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 1080962874132037660) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 139654889193596) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107619359) (lf 6936669408524805292054) (lf 6107619359) (lf 6107619359))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468875) (lf 95669054717996) (lf 3154468875) (lf 3154468875)) (node (lf 5436416069) (lf 7674512144379207122956) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 990895282449776666) (lf 1941675) (lf 1941675))) (node (node (lf 46731190542357) (lf 229383) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126824) (lf 11677925422) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302214727) (lf 990900779068473356) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7674674287159932289060) (lf 974899) (lf 974899))) (node (node (lf 120409073868939) (lf 1135009369605242938) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638307680295) (lf 131953878499386) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 891790796243058702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549821) (lf 990899682778054716) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1171591) (lf 3375413) (lf 1171591) (lf 1171591)) (node (lf 99517413531813) (lf 14362001436) (lf 99517413531813) (lf 99517413531813)) (node (lf 12416589985) (lf 137999447212064) (lf 12416589985) (lf 12416589985)) (node (lf 134156258181284) (lf 738672806421889046) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 81605370723245044590043142) (lf 3457383) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538124849165) (lf 1135001672419295276) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 6789095450437302304780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177933) (lf 6789149504627947126816) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517438318590189256710) (lf 94566926106668) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 954862082686828596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912656949392) (lf 990873291411587086) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389599349) (lf 990893084231794726) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020867438799962132) (lf 1035944471454072916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11511308765289750265880) (lf 138552156323916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804250415303) (lf 6493947549655459119124) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187973) (lf 3473723) (lf 1187973) (lf 1187973)) (node (lf 783718705347707014) (lf 8043564129339985739806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953832472922519257092) (lf 120958627897400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 7969840199041750106134) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 3359091) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 138550008840236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 7305649320498383061004) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 7969822190140798730272) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410071) (lf 11677319175) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286629) (lf 1080966172666970166) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 693632412101591054) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8560118009296671146032) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696870935) (lf 16912523388) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648923) (lf 119860995244116) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048106303450790821912) (lf 6936714443421567451156) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 94561624227868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685107373) (lf 9372026973210245202010) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 7674692292762348781588) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 10403045515) (lf 3342663) (lf 10403045515) (lf 10403045515)) (node (lf 11879653541) (lf 9371909846634584522782) (lf 11879653541) (lf 11879653541)) (node (lf 118210990497987) (lf 7674485122781442850828) (lf 118210990497987) (lf 118210990497987)) (node (lf 893027) (lf 990882088310046746) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 11677581358) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 7305757406889440149516) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177937) (lf 8560181050895361425440) (lf 16175177937) (lf 16175177937))) (node (node (lf 32437673631771) (lf 8926462006) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 1144052852273938486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 792711603903922190) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 7674692312553558081592) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3309863) (lf 106501) (lf 106501)) (node (lf 801734203301724323) (lf 117653515976732) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 34638307647519) (lf 936826794463068174) (lf 34638307647519) (lf 34638307647519)) (node (lf 8523538511) (lf 6051252714582900473878) (lf 8523538511) (lf 8523538511))) (node (node (lf 112711552868493) (lf 3342681) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234443) (lf 9371729710346070769708) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 5903633720499123699724) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 1044919782925123610) (lf 2056395) (lf 2056395))) (node (node (lf 83418980840614172431630340) (lf 774706006386376734) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914660876304) (lf 9372080992216517935150) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523156041) (lf 990910674673270796) (lf 44535523156041) (lf 44535523156041)) (node (lf 111830139851395718072385586) (lf 990895283120865316) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621706) (lf 1080976069681348684) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 93696104730989123407855638) (lf 9298239979323086733370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 7674728318260832927758) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9335178535360133824700) (lf 7969930291925018607676) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204817) (lf 3522869) (lf 204817) (lf 204817)) (node (lf 6641602578041397330052) (lf 983068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103366442483872) (lf 936838890701586468) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892455) (lf 6936768487716607623190) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3391851) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 9371783753541599313964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 7969687071156861091852) (lf 6107537483) (lf 6107537483)) (node (lf 1941677) (lf 8560036935707285307424) (lf 1941677) (lf 1941677))) (node (node (lf 87421443301523) (lf 11543085063) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823225868432) (lf 6493929531958414721038) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566517) (lf 7969840207837843128358) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (node (lf 101716906541208) (lf 14362001486) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804116066455) (lf 7674539170375017906196) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 8560262142076933308496) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3244351) (lf 1253521) (lf 1253521)) (node (lf 1035923583015338118) (lf 98966650126366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495683) (lf 120958896332860) (lf 13490495683) (lf 13490495683)) (node (lf 1108013067185733798) (lf 120956345892886) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 5436219409) (lf 3506547) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 6789149493632830849036) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194287) (lf 7674692299359418548256) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 95666438078510) (lf 5972893717) (lf 5972893717)) (node (lf 64324987297813) (lf 13690830902) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 6789122473134578204686) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7674692308155511570480) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (node (lf 1126003273486450842) (lf 14228062292) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 119311441764505) (lf 6494001592850987663380) (lf 119311441764505) (lf 119311441764505)) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 10805829785) (lf 1144008871808172060) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021037) (lf 15436021862) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717709) (lf 936830091722735636) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13624369291) (lf 3539277) (lf 13624369291) (lf 13624369291)) (node (lf 15637815465) (lf 131951999451166) (lf 15637815465) (lf 15637815465)) (node (lf 1035937878814244998) (lf 5903624713299868942348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 6936768489915630878746) (lf 909355) (lf 909355))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082866318) (lf 8855392014166615818286) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8117504253868195217548) (lf 8560136003903971360780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 990910676015448096) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738740763) (lf 954865384510095418) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 116560715481146) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237781) (lf 6936804512115580141582) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 7969885253729721565240) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1155205) (lf 3359023) (lf 1155205) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 1080966172666970140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11732412989545260630046) (lf 936830092997951508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 843875) (lf 6936696430122569564182) (lf 843875) (lf 843875))) (node (node (lf 918828891447050372) (lf 3473755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550758563) (lf 7822230229749414133804) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 6936651388628737638412) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 990910675612794906) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 837756401169678366) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 1144013269854765108) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 5903624714399380570126) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 1044956070835716132) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 1089614) (lf 33537319477275) (lf 33537319477275)) (node (lf 31339772813353) (lf 13690847308) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401671) (lf 6789077440436839301140) (lf 5973401671) (lf 5973401671)) (node (lf 140204511772910) (lf 936857579513495614) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 598041) (lf 3178809) (lf 598041) (lf 598041)) (node (lf 56628540203047) (lf 1144046255204073500) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1130506872374657072) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 6936804516513626652694) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 783713206245908614) (lf 3539307) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103915460059277) (lf 11543363628) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214667) (lf 6789122472035066576908) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 7231916398394055458848) (lf 1957999) (lf 1957999))) (node (node (lf 711652314142883974) (lf 1135001673023848492) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 7674521152677973508110) (lf 5704933443) (lf 5704933443)) (node (lf 16980549813) (lf 972868784883220518) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115755) (lf 15435874382) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076770979996205891734) (lf 6493974571253223391252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681))) (node (node (node (lf 1646745) (lf 3547567) (lf 1646745) (lf 1646745)) (node (lf 3825541159) (lf 1035914782559354910) (lf 3825541159) (lf 3825541159)) (node (lf 117111747322053) (lf 16846127166) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 6125039693076896153626) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940559) (lf 3408249) (lf 14026940559) (lf 14026940559)) (node (lf 34637904994343) (lf 918829986595913774) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531337228) (lf 990883186882166796) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144046262788341934) (lf 882793492458749984) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10268893333) (lf 12080021509) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025196665124454420) (lf 14227767350) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 7969714093854136991758) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 936845484885524528) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112399) (lf 138547525812344) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (node (lf 977398781112287384) (lf 6789194534027151147028) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3227927) (lf 155655) (lf 155655)) (node (lf 720663361889681550) (lf 981871586225405980) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439179) (lf 6936804515414115024916) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1812045835) (lf 3260741) (lf 1812045835) (lf 1812045835)) (node (lf 3825606697) (lf 9371864810638310735902) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 6051171644292049518604) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 7231844337501482516506) (lf 15638257833) (lf 15638257833))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 91277957943850287122169894) (lf 95665565122606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 990888684440387596) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 1044923081460006944) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393365) (lf 8926117942) (lf 12416393365) (lf 12416393365)) (node (lf 99517816152213) (lf 15435874358) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623812) (lf 7674584203072756809742) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 990899681972748336) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 3422855203) (lf 837768490630152220) (lf 3422855203) (lf 3422855203)) (node (lf 1135011022429913260) (lf 139654083887216) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553297895628) (lf 1044956069761974292) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959791659) (lf 783720896786710572) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 6936642381429482881036) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 990893083426488346) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 94566925828124) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 9371927869829187059758) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465223) (lf 8560172032700990390284) (lf 5436465223) (lf 5436465223)) (node (lf 958515) (lf 990888686051000356) (lf 958515) (lf 958515))) (node (node (lf 120407194820747) (lf 12483354682) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638441930775) (lf 8855419042361449857082) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 7674692289463813898254) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065690684) (lf 972880879511126076) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 188423) (lf 3260721) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 131948912164892) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548473) (lf 1130491477735243802) (lf 1548473) (lf 1548473)) (node (lf 15637979301) (lf 8560009908611962896406) (lf 15637979301) (lf 15637979301))) (node (node (lf 81604190059559036492267526) (lf 3359079) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 837764092583657516) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 5903651734897633214476) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 990882088712699936) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 94566925910060) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 9297996781644673400884) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 666610814337318926) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056371) (lf 8560081975002093977638) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477269) (lf 14228168788) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524279119897) (lf 126457528238156) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511405016791359471638) (lf 8559964871516177481748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253511) (lf 3359035) (lf 1253511) (lf 1253511)) (node (lf 96218610196643) (lf 6641611579735509680158) (lf 96218610196643) (lf 96218610196643)) (node (lf 1613893) (lf 120958091026480) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 846759197478977558) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3457393) (lf 3288473615) (lf 3288473615)) (node (lf 130303739076749) (lf 126455380754476) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 990879888347234316) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 6936804522011184791584) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 981880385204600878) (lf 1253401) (lf 1253401)) (node (lf 837768498751226002) (lf 9298239976024551850036) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586579) (lf 6493947546356924235790) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 6936804530807277813808) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846479) (lf 16107233392) (lf 2214846479) (lf 2214846479)) (node (lf 94905178124558541550600218) (lf 1144046255204073550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 7969714097152671875092) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)))) (node (node (node (node (lf 548875) (lf 3162395) (lf 548875) (lf 548875)) (node (lf 87971601760398) (lf 1134993975837704220) (lf 87971601760398) (lf 87971601760398)) (node (lf 68723570810909) (lf 14630715482) (lf 68723570810909) (lf 68723570810909)) (node (lf 1126020867820241050) (lf 990893083023835156) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 10403029131) (lf 3227975) (lf 10403029131) (lf 10403029131)) (node (lf 11879653543) (lf 8486457123895660675102) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 6936615359831718608908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145129) (lf 990879889286758426) (lf 16175145129) (lf 16175145129))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 97318524510351) (lf 9297996778346138517550) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 7674674273965792755724) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 7674737335355692335136) (lf 16175194321) (lf 16175194321))) (node (node (lf 14564139161) (lf 442375) (lf 14564139161) (lf 14564139161)) (node (lf 134702591025301) (lf 17046683702) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486509076) (lf 7969741115451901263886) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1024123) (lf 8560226095687728234544) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 98964099989532) (lf 11476983971) (lf 11476983971)) (node (lf 34638576082975) (lf 76972458229772) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523571279) (lf 693636810148102166) (lf 8523571279) (lf 8523571279))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 8486285994806401679404) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 7969660049559096819724) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 936833390257618970) (lf 2056431) (lf 2056431))) (node (node (lf 46732801187861) (lf 1105948) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 138550143057966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5302181903) (lf 7969930265536739541004) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 990893084097576996) (lf 811091) (lf 811091))) (node (node (lf 837756402512576650) (lf 1135009369739460666) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 30239992635415) (lf 12483231802) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 936826793187852302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980484317) (lf 7674737350748855124028) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (node (lf 11611218085) (lf 14630469660) (lf 11611218085) (lf 11611218085)) (node (lf 1515697) (lf 972865487086747680) (lf 1515697) (lf 1515697)) (node (lf 129757942939812) (lf 6936723451720333836310) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 81605370723245044522893318) (lf 3539303) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926403915789) (lf 1144008871808253996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 6936669403027247153164) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 747685503234785312) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546404981246148614) (lf 954857687928700972) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 12080234548) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 5682272792713718054926) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131093) (lf 8560118003799113007142) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020867438799962124) (lf 1080980467727859796) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11511308765289616048152) (lf 139651667968076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 6789095454835348815892) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253509) (lf 3506491) (lf 1253509) (lf 1253509)) (node (lf 8486285992611741450374) (lf 95668115193886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 138003474743352) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996358) (lf 990895282181341206) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 7674584201973245181964) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 990893083829141536) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 11678048302) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286613) (lf 102262634922038) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 990876589946519566) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 846773491130138672) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595991) (lf 16912449543) (lf 2080595991) (lf 2080595991)) (node (lf 103916399583387) (lf 981901275053113428) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601495359512) (lf 738671706910261268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244303)))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1138821) (lf 1138821)) (node (lf 10625473221738958618640) (lf 837764092583575580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16980091067) (lf 1144034160576233562) (lf 16980091067) (lf 16980091067)) (node (lf 121510733455565) (lf 7969840197942238478356) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 11476787339) (lf 3440973) (lf 11476787339) (lf 11476787339)) (node (lf 12416524453) (lf 119857371365406) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 7969633027961332547596) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 6494001596149522546714) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 792729753094504590) (lf 1035923578652573742) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130305886822541) (lf 7674692288364302270476) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177905) (lf 7969930276531855818784) (lf 16175177905) (lf 16175177905))) (node (node (lf 50029859676187) (lf 138547391594550) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857885867424759956) (lf 112162668904506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 7305703364793423233038) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072827) (lf 990895284463042616) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3375405) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 119852807667740) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 138003474399246) (lf 69823216672815) (lf 69823216672815)) (node (lf 5839118367) (lf 6125039690877872898070) (lf 5839118367) (lf 5839118367))) (node (node (lf 774698310208405636) (lf 3359067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452195) (lf 810742494550982700) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 6051207673089068548108) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 990899680496353306) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840616371656237060) (lf 783713205641134110) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526761) (lf 837768490630168628) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434573) (lf 8560262104693537964044) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 936838887815757860) (lf 2023669) (lf 2023669))) (node (node (lf 981886983751221386) (lf 112159112495180) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 93696104703966975552176150) (lf 1135009369001230394) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 990906276760911886) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 990906279847919676) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335889) (lf 3408183) (lf 335889) (lf 335889)) (node (lf 1368103) (lf 16912449564) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 936839988602601510) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 792716001950433302) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6420178585566483398790) (lf 3441003) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 990876589812301836) (lf 5167996939) (lf 5167996939)) (node (lf 16980484301) (lf 6789194540624220913696) (lf 16980484301) (lf 16980484301))) (node (node (lf 118207768879251) (lf 11543830572) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 954862085102796852) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 6789077437138304417806) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 990895283255083046) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022454295) (lf 14362001415) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 1144031961552699470) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 7969687075554907602964) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178761) (lf 1044956073788506192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384593) (lf 3277119) (lf 1384593) (lf 1384593)) (node (lf 1384489) (lf 918821190502891550) (lf 1384489) (lf 1384489)) (node (lf 117111747289283) (lf 138003474776124) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 1044917583901868054) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731956877) (lf 3539315) (lf 9731956877) (lf 9731956877)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 6936723446222775697420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 7969840204539308245024) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 1135002772535476270) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 1035940071326974006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 6936696425724523053070) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969840213335401267248) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696838159) (lf 17046683655) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126003273486385306) (lf 138552693194836) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 119311374647496) (lf 6936723450620822208532) (lf 119311374647496) (lf 119311374647496)) (lf 3178773)))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 1138823) (lf 1138823)) (node (lf 10805829777) (lf 95661135872028) (lf 10805829777) (lf 10805829777)) (node (lf 12685058221) (lf 138553901154406) (lf 12685058221) (lf 12685058221)) (node (lf 1135028616763703500) (lf 120956211675156) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 10604183582) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 6051198665889813790732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 792718200973688858) (lf 811083) (lf 811083))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082833550) (lf 9298113871936450363438) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707800064226900869260) (lf 936825693676224524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 8560262115688654241824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85232590957988797898440714) (lf 981886982274367546) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638441930803) (lf 8855392020763685584954) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771141) (lf 828740400922951694) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 1044956072177893432) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 10773096719422698307588) (lf 102262634922012) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11732696719070832476190) (lf 972858890016981012) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15906709701) (lf 720658407912374294) (lf 15906709701) (lf 15906709701))) (node (node (lf 918828891648401540) (lf 3490139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550758539) (lf 8043591158634331406380) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 675616914080448524) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1044956070164627482) (lf 8389533805) (lf 8389533805))) (node (node (lf 810731505810817156) (lf 10604306462) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702697) (lf 837768491972378676) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 6051198666989325418510) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 6789194543922755797030) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1105998) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136309) (lf 116561923440716) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401623) (lf 6936651393026784149524) (lf 5973401623) (lf 5973401623)) (node (lf 2089213) (lf 120960238354494) (lf 2089213) (lf 2089213)))) (node (node (node (lf 598057) (lf 3211577) (lf 598057) (lf 598057)) (node (lf 88858040197222780681601030) (lf 138546787581980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 96763667529776) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 828744798969462806) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915728511141) (lf 94566053691436) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 6936696424625011425292) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7674638256163890004000) (lf 7584211047) (lf 7584211047))) (node (node (lf 7895918115861830975622) (lf 810743599364210734) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 5704933395) (lf 7969669057857863204878) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 120957419634726) (lf 2007253) (lf 2007253))) (node (node (lf 18144022421519) (lf 119855693889626) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638576115739) (lf 16107044942) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108004270018969750) (lf 6789122476433113088020) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3293449))) (node (node (node (lf 1646761) (lf 3424579) (lf 1646761) (lf 1646761)) (node (lf 7046766631) (lf 86869472100382) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 138003474939984) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642281) (lf 6493974574551758274586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 26941189316623) (lf 954858784151748654) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 6936768482219049484300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 891800691847708704) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 12080685108) (lf 10805780631) (lf 10805780631)) (node (lf 101716973740197) (lf 1144030862041055286) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 990879888481452046) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 972874282441359408) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615255) (lf 1144052852743716988) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 9371927891819419615318) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311374549144) (lf 6936768486617095995412) (lf 119311374549144) (lf 119311374549144)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p37971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10344a45065868e0bd2710c78f1c41219e0b988628fab1f5443347a98f1e1ea23d1c78f0f453fbe1a382b305dd20e647488389cfb39fc6ee81bf19b51e963c787a49bb70aac7f74cd99cfa33640df8dda9c431e8c3dcd0650f71227e474889e9a47388469181c51e0d337e6678cdf037e3a0a667c1b9038a333a80dd01b10cd445e2e4874aa22b095c18c511386ce1d2a888c795055610a41f15101a2020182887c061220202c2886c6f30ce1438e37386588fb723e43ed80608a87150c8718060a2170d5c5c751098b9e083a883c8ab1007241c4015105875e23be48788ef0e6943c610b90f1100d440e45687f992121fe2880c7e30fb143fe40f821a8fe7212446187f2a1fb04340a650fba1f22f943148c08a1f318ac3178bd4a1ef2f6431a8bfca1eb060c0ae50e996e243a45ca4b3b86a60d5c59d485992022162478c90111e21cd2427c90f109d22be47c88ae8fd7241c3f550f3915e43c647c881ea1df233443650ed88522e523f1c9090fc543ae21690e988622c224a2c40708062512873c105010143962338586914b22942c4485790d2215a3eec0610fba22c2871c7db11f22282413c045006a021407180c704821fbc47c8826836b03f404041b3836a009c0d950e186960d2404050df854e101c1f350dd867a16d637a831c8b5b16b439d85b4a1b7118c22d85aaa1b30d941b19092a19f1de486748a9920222a280cc79503364062438c87d10e1435e19c8318919b23a446650718f2a10b483849198f2a0d5c21583e28f732464433872d8f221ee439683e2a1ab402448550d38f2a1aac35486a71fce064c30a87410f7941ce31e9072a1a303ec06c50cf82920ee2866c48b0cb1432e39e83630b5611dc01950c988223ea2863c4c501013f7e270856b0c2e184a7eec79d1fba0fe47ef836306ca4262407c907101d431641090c38fba01827eec79d0d720af415f8fdc90c323e443050c185321a42432c8c310c91f563ea883691b3236435250958dea0c62486c79d0e920d8c1b290950c290fee3ce860f0e920fea3e7c7cf121942fe29b8708a17b1e7415c83f6a1770ae435d50b986c60d9484986baa16f1e7415c86fb0f7a1d0c1fd50b58906146a859c73d0e9216ba858c79d05721bec1f987430f7942be2f185ae916f246c45b50ad80f201f411050ab823e0592854c7b70f89429e3ad85ae8bf70eec19184548bef17dc03e85faa14b15b42b78032a1471e743de50778f3a0fea41ed065107939460a4843504ba39422efc79d20ed17662ef87410bb1428637787910ee610dc3dc47a18f221e8484fc841213b1e443b786e70f71197631e865ca1370a4c146864c91a71f5446986a4917f1cf47f2844d052619323e8c7d1117d22e648788b8a133139c84a5097813a06ac84ac4e50065424e27184df0065424601781b0a11f107436c82eca11b232c48f489991d22262845c6c30a6e134405484f8a1131c1c843c90d121e238a842c6c3060e1c1c41e891b11c1410e36d9042a1071b84840c7910f7141fe3ac86d10c9941f61188274a0f70ae418e50798daa410a83bc1a91fd5210683289188fa71f4c42048cb9202232a183c2a5064a0c1a83ac6b30d5e105c1f948d591aa1a92839c48b0cb941c61ab83e2a0df0aac1ab83eaa0db1afc835c78f0f4141a635390689fb315ac7ec50698eb21932833c8b720cb246c485483f91d220fa831c26d0df209c2830c05104da1be42264863879a018443187dd91be1f721cec45b09390e4e1c9873d0739417e3fc8909103941762b8860ea0b703ac10a5059823a046c3a5505786ba0fca05bc6f5017e02dc366809305761aea829c7430e92175a788d0531e22129c78b5055a0aa3b5c1458ee4a0ab0a1c1448ef0a0a712a42598f0ea06719a425f90328cd719ac35d505184520954827c761072d41260299048a09b3bfc2558f06a0970a3c14682eca08f411c78684ad1e354126230849aa08f12d42588f08a08b12e425d851aa0871e7415986baa08309ec1448ed4a0670144819503f823204fa81ec287079140ee08c8187027d40e615786db206f138435d503580f201dc032903384e200c424f50318976154a817c7190aa940b602984bf010140ae3cc877b0e9540a61719020a04f04641c5813ea04b408405c86db05d9408e2278edaa04300f405b482592122092226c28d2041111622684451edd4086028822904e1407e028829104e2006c040501d801e00140008061091a1f5c445c9071115406e3ea87a992161ea280cc3e90e66181280bc7530f221dc42ac9015a02a1ea448587d510ce23b41f186a10e69405634a869920271cd41f188f1120221aa808c1a92009403e7f886a309f5236e44d86a50fa2236a806c1a3034e00ca805c5710f361854272849ca013246c43345518f220d5c3b983eb1fe61ee22a5c54b00f21542803c4d109f13f6e7ed86149f433e8468984f11f4940163ce82b3082a0fda7f8c6c91fe1400e36c842305e140061ae839a9fff1e442198195080a0a9c1f34ffd8f4e1a641f14ffb88f200ca7fcc2531fef120c3294ff58eaa1b1c20687a29fe72474434c90f10d13fc605482d69fdf0d4c1f14fed898a1a427f5c5710c29235648788d49fd31d3436287a29fcf0d5c1f44fe586c609c27f1c91b12313f863ad87b49fbf184c3a483f89fbb184c7edc5770af200ca7ecc6190c19) (ReplayFast.packedGroup 6 0x476e20787550f4947660a48e72a3af03143788308a3ab0594855812107e9474e3f0890aa18b431410a51d18fb61fba8e7c357219d473603f91cb80f618028e4c45b0b61471e35c82f0976b0d5c1f24b678306058a5a2cb4516ce10045da4b45881e10245a251c5852209ca8e1c07700f608828e0c6790c9946fe12e8f50a37b15a42d751bb80ea15528dcc19507c946de1ae8396a36b1df43de5165a2ca1ef28d9c449063146c617286baa35f05fc0ae51ad84a646ae36a8652a35301d430051a78d2e41aa8d2c2b307e5468e1ae874aa343025c06f519f8566465a8cec2bd057e42928cdc0912041466612382eca32f104c82b445f88be12128cac02906cd464e48e91918f9e41aa8c4c66f0cea1a9c37c909b231209b28c7c56b0b55210642087a2a31b1be4337518b845a09528c4c2290c99461e22d849aa30b1bdc3bd84bd099619ba8c1c5690b55034615d80d1063946060ae802701bd45fe149826ca2fb103c3d1517b88d621ec0305179920e1e1c8bbc89111f545d6369847f0c9545ce477891ca28b1b448a25171812a035a8b7c7cf11f945b608f916b830205728b4c18f0c01459e14f8690a2cb1acc1fb5163863a0c7c15b8270a2c321243ec515f85720fca8aec35307c9456e1b38029035d456620088f6a2af025406f5155890616c48a9d059027d45463ec914f90920cca8a6c6c70f45452e2b58617090616aa8a4c14f10061f2a8a3c75f0c9545163ac864aa16b1b4c85a5143812a03628a0c11f035d44fe30b913d8ad61832899c6c520d5443e369875f0906192a87ec2ab08121e8c871d0d507cd437e082822090c70a1c43150cd868a0d0c04050cb823e0572842c6c70f4141be3ec8849066941962ec85d70aea0572828c5710c19409e14e8690a04b03ec06e5023854a236280cc7c70f9540562f28786a0170d948654ffd806a443a7f7c78f20293f9e3c78ffc9fb7013489e4ddb89aa4062667c325210902de01e80b692371e6c7ed490f80824142484c03d2049241e3ba90cc9203014c8054551885a154247fc63d226523e60e38cce91ef1e546ed48f5808e43f2479c63d21c523b6367906491d31b3c7f748e78f2a437a45fc051117d0c1e372830691bf10a483748dd88a2408a463c187204d0f9e3ca83e6826300dc09846598c7a196211fc039047d090601c8240847b00e411e446d807611b2235c03b08d511be01d846e815f00d405740ab806a02aa056c035015902c601a80b0829f011c0a7414d808e05320a9c04702a5054602381508297011c0a54135806e04d2063c045018d032e02280ca8193011406440cf808a033a066c04501990986024826084c70124131425f8092097a09bc037026d11c601d847084cb01241324133806e04ca462c7951fcd123e025848e8923012c248448d80961232249c04b0925196e31e865a9027243c40947e192361f82448c91b118d005646f8014910f237c443483391be20ca414c8df10511f9e46f87e6908f237c42347f191be1fc2447c8df1121221647c8884906323e4418480791f2201a3fdc8f90ff521f647c888e90b721f442d485590fa215241dc87d1075206643e88189137231444d4817918a205a46cc8e911b1234647488e688b3240422c48a7920223fa428c90110a1222648088a690f721ec44448b590f622d2451c87b1145225643d88949187230c4684879918621e2424c8c3109120d646188349057230c41547c992121f22441c90911051f1e48387c690e7241c439482d920e20b239ac8f70e69235e47a873490ff23cc39a47e191da1cd2352c8dd0d491f7e46b86a488b321fc22c40618fc201823ecc7df00c11f5e3ec80608f971f5c03040158f9600523e6c7cd00291f263e4801487c71e541f143eb8f2a0faa1f2c79507c90fa63ca83e88f4f1e3c3d34fe98f1e3fa2302c7930c0944b6029912ca257013489550f5809e43d2868c04d21a1437615790dca0fb014483e5061851a4182831c05120c53f863cb8fe0873b014c1ce508f8566423a855c04f21553fae3cd8feaa0bb1e6c82e50578f3a415a81dc03f207540ce1499032a07f00fc81f5029811e40a2136c05104d909be028826e84e30144138427580a209d224fc053093d1276029849c8937014c24d44a180a612823dec7990f7909ce02882729fcb01447f246118f361842307c79b0c1d18563cd86148c1b1e6c30646138f36184a7ecc79b1fb102f601e80bc817300f405c4143807e050a0a0c03f028104fe01f813e81b7013406d40df809a037a0afc04f02bd0586027816082cb013c0b24163809e058a06ec04d01b9035e02680d681b3013406c40bb807a02ea05fc03d017d0576027815c828b00fc0a2425580820952242c04309090fce3ce83f287eb1e741fa43f78f3a0fda1fcc79d07f13fd63c78ff48f6b1e5c3da5131809a44c25d4c78f17513f7e3cd8fde8f8f1f1c00a513d81ae025c89dc0990d7544e615f82bd0e9644de2b98575006544d67a08f6707523952899c6e70cb544c607e912aa25f1134177512d88c21272895c09901b144a6026805106352ea63c987951751449e60886331541449602985d8a2472f8c31a8c06a2432f8c3178c10a23f348470f81c51e09447625e84c308c9446e0dc81c519ad446600f80210361406e3c7901a92f318f4375877704ba196a4a2c03d00820ff4832894512f2)) (q (ReplayFast.packedGroup 6 0x6a435c9076a64f18747f05325811e0fda991c1a907e94c8630c8fe08c930ac415a8648924b21c44929080a63f13847f54ff78ebe3fda98ec1491ccd4c6e840869d07c54c6642888a711e20de42c0878aa62f1e2445388e4a62b1dfc337531391b221fa988c45f090a116c2eb530f86a21f82986c9150f4d486644c883909e64864168530b854e0f8a984c67906461c1a983c2ed05e60d1405c4ff98db63fe2982c47708c94c0e3a18394a6031afc3d352ff86ba40041ca818702814bf632385b0a5f7094c36a82eca4cf499c48f52f98b4e0e4a475c83b11d54bde17a82f1048e0ad401952f588121e9a979c75508061e8a978c4830b6547ae36a91eaa4071e74901485b92f20974467885b07714bbe016802702ae495296ad05925a94bb6182825ea5d70584974c12302421d2a973c48d0feb22543fa52e581d202b43f2887d0a521232971c2b725c309ac37c8318a5bf160c08681348a4b1a9c358851e8a3b1494355851ca5bb146428486baa5b70d8c15e83f8a5b30f2496bc8650ffd4aae252845702664aac23552d5830a0502969c65704c14b4636a864ca59f075493a52cd83020a441ea52cb8762195c13152c9806a03bc3e552c78cc2127224fc6650b9a127a962c0eb006a011c08687d70ff24b0e0e28132a583043c0dc8132a57f1d84329528d897e4a3295ec89510194aee2c1845708d54ae603a80b8a56f1bdc3de432f8fb2212419752b58d224ace03d85fea563040c2a952af8296004412f513f89c244fa956c6a70d621482955c87b10014aa60c685fea54f01fc03b8552a54b047c87a50898d7e4222951c4ab0fb54a861e88454a53f1b6494ec75d0f69144e28185130d754a6e0ba810d0b82053a1e5c05500ae1e141e552998b26167c3a55297824a023c1f681b6a52b0d841ea529383f238fa948c1250e954a3e017849aa4f704340994eff8b9e17fa1c3c387027d3bf632290588e1b0a3413643138b420502186cf050e1a3bf41898f030b320c32386c70d06263c0c25184a5095a3bfc780871924f54a36334849c8fd3017402c805f047a20ac3ff87e90262002c055528780ba01640068011250d1c36783830d06261c34781528b8b9e0582944c11902810c361898f03061a128c3005287815648a40994313895e3bf42548eff08b612cc78084b71e0e128c782850b062635e407e9280862712bc77e84b31e023c1428584b71e0e12bc77e84a91dfe116c25186471d8612cc780805f093a4a0432a86690206041c7678ce11db6089417f83129047043c0df813286270b241308823047d0c361868f03095e3bf42598f01094601d425b8f0706260c3478184af1dfa128c254839d1dfd49de24e86850aa50c4e1899276a50b023c05c5283813606c2940c49d24ef1a142a74823905a208a3f6c085019202b43f187ec8e1b12c493b8efc8a1b48a4056430d861a01d4251870d1e02143477e84b125023c1a826c0750a991436186870d1e0201d4251854d061a1434386c4a3094e12b477f91871df90c3603a84a30bea0c342a68f01094e12b477f8efd08b61212286cf010627142c782430da5063bf42db81831c7e06246f1810d031e3ba402e805f09460c3478084a7096a3bfc783839d0cd2191c7678ec3075208941b8814f048220ac405430da5063bf40c48de3031e060c03a807b094613fc286850f0aa6338438c904d0b92173422d839d0e1a1bcc338822f250a0c4c136830d1db54a16117807b0e7a19341368a6180ce01bc03d82af05760954324c36100650c4e1178ee91c7e31343a5826d0c921d8415783131d8635e41078371059207e4530528380ea128c25884ad1e0e3c04940c7190aa549fe04280caa4fb16740a0527b8aa601dc03a80fd020e1a4476d8d790cd21984767831f05fe17fc2e78e3f041e07e4537527980ea17fa386c4a3189a154c2a686cd0d761c34379849d209949de2cc8f04a4eb023407b80d88e5b1e5493988d910da248439652738e521cc4938d08124df3fcc1f1526d812249ae08180b8a113422483550c78086431a934c5710bb5499e4538788a4cb1d8c85285b0a4c71a4c84052618fc223ea92fc3571fdd497607380e51dbd496e04580c8a4b303cc0748d729f0b12cc2568f849be300dc01d80391be1495e4618682a4ab44dc2ed508d8ede427484688f2a4a71d0c3a485daa4a3229c48f524f844a08f2926c043007a147a925c41124931b1c3d3524783120512922c2b307ed0d561aa823906f9490e12e8c1aa48303fc05f523f82fe058a91ec0f901b948ee09892398ff2201291bc465006548d611b8ff0a46721441bc5231825e0de2917c74d0f4948b6208922b8ea64532914c7e70ff9489e15c9076a44b135427d5223a2720fca910c6c50f4d487e08f815ea43b0d441da521b854a475a90cc23708ce194a90bc7630e95485609583bb072d484e1a888f0a423100c47b520f882a4692906c76911e1482e15782f0a4130abc18e5207855e1aea902c2530735480e1ae913920ad48061f6874aa3ff1d5489951fd85e6145432951fb8efe1d2a8fcc7610c9547de33c8978a3eb1b145e451f3908e0cc28f8c6fb0f7947be363906aa2fb1d548be51ed82fa05728f5c2530c9947a68468978a3cf1dfc33851e58c7a1ddc47851e386ba0fd2811c6f12045478615f83f6a3bf112c7544ff98ebe3fe28eec2b9232d) (q (ReplayFast.packedGroup 6 0x50e402d8057038a4dc410d450d805a2984a1e82771ef609fc7a08271050a3c8ca30825328161dfc32a838b1bfe0da47b994371caa017c02d8057021600bc2fe84851eee13ac2288ed90a1a519667f945d8a2a3de2286c5c128ba07142488131001e1432a05c02d14c209dc7bd827f1e8209c432a9461286e0a14791838b1bfe0da47b98e5500be016c02b810b005e01f403a818f031612147bb8ed909d61704a328cff038a04c43fb87fd11161f9ca058490a8cb009c810546194c25182a31c18707a95186a1b8e551ee609dca2b8f7700b6015c085802707aa01d40c3818b1bfe3b64a2a881b10064f84a2fc1d5285650eaa2ec895101a4f840f08f6ea8af063c1ea543d84ee3dec13f8f4104e2418c33753a98cd209c29b9c5b709352986a2b93731bfe2984a1c537384ee00b462e818720b20f54a0493731e812986a2b93a91eee09dc0138021003200b40178c5d28ba44dca1e945f1e8209c413686690efe3dec3a58285252a0d8479182552896298436a848505e2141c335545fa7523ddca2e85b7286e395402f805b00ae09fc13c8f7b1e46191c7b8858321e743cca2a543d84ee12fc24b943ca8bb50dc72a805b00ae09dca2a881d0ff24a3c03e84b907aa3dc41b492dea8b73dd425d849aa8af4ea413b876107aa01f4a2b928ea8b309b47a054578e761cdca1b85daa8ab086c10c81c5283233faa29c51519fe51460df9420a89f063ca26c4cb0bfd512e9bb8254a89306fc67f80ff288f145405c5443a88e33faa1bc27728863d9c0c09436a1cf008400c84c121cd511e275944581fe02e2a21c2831e460a2c7bd8c5d04ee00b413e8f4104e2199ca17544183723b62a1bd43707a950fe07c80d8a87b3dec13f942ca86f3174a1b876125d150ee06c8d92a86f0da408b8dff023e3a74090810b0e6e0e5ca1b943988a23b62a1bc05b00ae06e409887f9286b20740ee8214a86713ac2789431817233faa17c64525d150b61388f40a857077c0ec8e55023e3a72a14c57d0b0612147b8542788b612e424245f9898617e2a12c0ef09e202b2a11c785283d508604380aca83f11447b3541d894e1232878c16b03ae43c40a6541b89e23de42cc8f70a77f2194405523982d248e49df541983aa077ca0bd2751b25505608f8160a827023407b80b8a823045c0b0540f8ad6183aa06c4c70bfd502e00780aca81309f413c8f6707163c8aa03c08f1211501608c927ca547012c9515403803200840405401845a0d9a9ffc017003e02021c6d05902810dfe1c6837f0e954b5e96b8136a7fb01d403c85ff0ad218029fdc04703ae43129fcc4c7020a15329fbc8ef119219729fac5150b3212129f9c04b08ae45ea817c4c9205d4fc60f1939ca58305c496053ef824e15ac0db53ed8122024c35d4007806e086c40e881f0ff21f6c0038132a7d714ac0f380c8a6d70a349b553e98a5203229ddc0372775487e01b817509664eea508c20324e90c4e08c8312815f021427880ae940f060c90f4a05940a281c3178a10a7cf03dc81053e58ad217829f1c03d01fe020294fc4c70aa91096212929ea577128c03c8881257613ac05c53e18b8205329efc10f06e204c29dec27d277943ce87985eaa7bb1f6443283c8a7b704cc9ecd1030bd54f5e14183a707914f5601580daa4fb062493e53d384f2089412053d1853e0a5c3265239a47204ca9e7c0f1271d4f362a9854d27971b34291430f812e0c3c06d53c9842e417c09951878972461a9e3c4c90a9e13ac23653c5807612bc8614c9b8982142c2d3848491f323e464d81bd194d4f0e2ce93b0a78305a49dfc10d02954ef61d283c8a777430c3fe8132a77303dc04680d6a76f0fcc0db53b5808200f417953b38312167430053b182fa045c0a053af8a2202e29d6c7d70ff204da9d5c08d01b54ea60c78bef897a18025d0c8090299292e5258bef03362e829d3c18502894e960a691070bd54e8e08c8142a6eb05f49ba53a18fd6031a9cfc02701714e760b5814ca737221c40453998d461812197c2ff065d4e5e0c38144a72b018443d8470a7271304081850f0aa94e4648e886907c94e3e3ed936ea71b4584195538b820615329c4c63515114e1e31d8bd4a70b247c84e50f78f6e43ec87b53838b3a491a083c1070aa54e063ac87b4a6ff1b843b39080a3d71d848f5537d8c562e8a3eec7dd0bd54dee35386ad06394de625484570b0612442f6888f11614dde36a864aa517060c9455375822e04fa9b9c66d04e1174e2e985d50e954dc640e87f902614dbe40f8218a6db045c0be8160a6d708a412a5369820240829b3c3051e814d9667b83b119794d8e1b182bd07e54d860c2813ea6bf19dc8bf866ea6bb194c14c864a9d2705742ef81609bdb3a4c67581bf1bd94d6e36d82f2a6b306b48f05357831240fa9aac6cd0a8e11cc28f53538e3a11529a8c0f922e14d3e58a863b14dd4d36027804d04214d2e0d4890d268d4d269a283f8a68f06a49a29076921b1d2448653458d720af415f891aa6871dcc84053418efe485a99fc5b10a2a16ba90bc569242d241e31e8906a67b07dc6bb533b82fe057a833d0670c094ce68359337a2de1e1a99ac6590f0e121c2f185d6a56f1dec95b51798dc618f433d9178a66706040b153319122242a997c91311a21c12486c61509ce2432996c5710bad4cae3e787a2a1ff1f6c87f53298bbe) (ReplayFast.packedGroup 6 0x3a740dc817108d2016c0858021003200b4940887b1eea1324040818302aa3ddc2c19437277603ac072941719fd50de02580491ee64ea47a0487ba50211a402c8e55023e3a746ff80f325863ddc0c184cb10f54b0e07981b902e2016c08580270b064eec9e4804526e14a066ff80591caa047c74e81b902e2042c03c807501c221ec7bb858324ef07749e4487b9bfe016472a811f1d3a06e40b8846900b6042c43d857d277617fc02585cf1ee521ee02c8e5518ba17f42e8942e8c83160c3008f7688d3016472a802f094619047b986471ee212bc061cf77015f173c24d40599bfe030c7b986471ee202bc2578f77021612b47ba84bf01763b6402c84bf005e49da02cc1e3095a3dd402c816901fa040c6c98cff038a0214234881d042d11a60e280590fc61fe40568469258502ee0c68105280502be0618f730c8e3dc425f8dff02d2011c01b805b004200b401780bb093e21ec03a80e10f961f6c40187e52502220476c93e3020a03e467f8f751b2602bc161929504a94a060138021003200b462e944f226e0dfc1ea487b82d2011c01b805b003200bc8169265101221ec8615265831a3b640c788818216051c0f193f1029616dc819913490f7063476c84bf01e649dc7ba40bb81863dcc3238f71097e37fc7bb8583017649947b392810b0612fc0b4810b005e50dc2388881110621ec40188ad10024b7c24d85b7029e0efc2f65437804e13ac05c8cff09e240bc7ba52818b0605a4023803700b6042c01080e10f96018486193bb100622d443d87fd08e24b7c9638ed9038a33fca0c814b077e17c2932c02d04aa05a4023803700b64994030887b08e213ac940940b80ea0f52963c07527c6041467f84f11ee94a060b4805b004e006481680b9031633fc9628ed8a4cb12fc00c802f18ba0384816818b1db203ac0798cff1eea0b6c9638513250102ee3228dff01863dcc3238f710b0605a4023803700b6009c00c836906c2094c96f83970ffa221c861847101c213ac81680bb031633fc0758ed8877b009c0108019005a4992061cdff0c820ef47bb80c304354f1e0778f74818717040b48047006e016c085802708ae160c23788811106222c40180c30fad4e6e2e0804700b6042c01387f70ffa222c40190c3018712349f080e101864dc60ea943a877b19041de8dff0996191c7b892b926e14de62db85f6a573008400c80e1257202029b8c457099605a4023803700b6018443d846f0afa180495cc18f21e73d9c77ec3a71edd1906252821a877b37fc0b48037077a3ddc3238f710b8a1902530c5111ef1190622b84cb008e016c08580210032053c40288091106430c0708081031a3b640798f750e324f1a1dec6410437191c7b8405f82d2011c02d8027099213147ba8f7125924aec67f405b80be50dc72a821b1ece0a2c7bd805b097e132c2628f731eee3dc45308dff26e20ef43204a6184363d9c1458f7b05063c8c13e8f4104ee00b462e8a6080b7086c7b3828b1ef60a0c791827d1e8209dc0168c5d00b62986a058efc80b7086c7b3827d1e8209dc016805b04e119062c1845725364e6c237405b84363d9c1418f2305163dec3238f711bfe09f47a094371caa016c32a86691ee619047bb93710b820f149bc464184363d9c1418f2305163dec87986471ee209f47a086691ee6115c95c86670caa17dc10d8f6705163dec1418f23005a09dc320864504aa09f47a094371caa017c02d810b004e008400c8c5d0b6e44dc2488a610e9622541788125101a3a740a681d71db250260c693e2a573086c94ac361209d43ce0108019005a009c8528dff04363d9c1458f7b05063c8c13e8f4104ee191432385b104e2086c7b382831e460a2c7bd86471ee2008400c802d004e42942be827d1e82017c62e86550cd2199c7b9874b08ae04942378e9d110221ec445880109224b042db92a91db1298601682af04d919b6331826f0dea1a4210dca611ef60a14791802d04ee19b412a86d504fe3d0413682af05e2086c887802720c61d7ca2584812572500c07b92088cdb09dc0168a611ef609fc7a08271050a3c8c0108019004e086c852857d00be016c0858c5d06d20d8409d837f268237fc33681351ee61ff44008887116a43cc7bb818f0bfe01e426184c71ee23dd422b846b09d6506ca1850f3a86e395402f805b281129860108019005a009c10d90a504ee00bc62e90f31bfe29847b984bf27523d0413c8f23252a1d8c1bf849f25f94a56a2b864525f943ce09d946294c350dc72a827714c20da4a2b8f770b8209dc10d857d286e395402f805b00ae515c7bb83d5031643cc76c4a618256086c2be94371caa017c02d8277021604d440088b514c23dc494a8f77281317042f55295831e190ca2b92950c8e0e6a530c10b00b6086c2be81350ffa221c02f845708dd086ea1b8e5514c23dcca30836906c2086ca048dff28d60e6c3239468a8d71d84a3054699ee24dc47bb818f28cf132c3005409843651841b08277005a317408e838f28121d2ca1ecf412817199c13853718b82017c02d92df0b064f625f5d2090a1b080493a421b805a2984a1e82771ef609fc7a082710efe1954a309437050a3c8c1c58dff0e6e3dcc72a821b1ee2192c365850d0bee3dda286c05b0b824de42c1867f17d5086e7bd82851e465184129838b1bfe0da408580270a1a01e423f80bb19fe)))) (q (q (ReplayFast.packedGroup 6 0x1ffc432836a833f005402f8dff021600bc04481330ffa221c0cf84eb28ba3dc42578470859f05fc0c59134833f37fc02f821b002a00bc044939f00b6042c0708103243e3dd2044c57d0b063dc47bc84c50a2a121200acdff00be086c67f8089002a0b3c7bb81750a82042c099873700b600bc17a8459033e4eec25482c589363dca0cfd4031eee05d407580e31db2364c0bf819f058a3dca2a0c05b0216128c26493c7277511662db8cff0112017c0858dff002a0b3c7bb817502661fdc401873d0e761cdc17a940302ae3954094814d029e17740ea802d22864ea46c991352856062c76c42f5821605d409987fd0436016c07093c50c863dc2167c21b00b6042c01080190996190c7b882cf1caa05a409987f710060bd404085ff01c216dc9dd84ad1eea02ec9f88ed885eb05a402d818d24ca3b647b984a525890b3e265821b00b6042c01080190306020407082cf2776129477f8f72859f047c74e80870032132c0108183010201740b881731db23d9c05d92c701f2513c7ba8d930b6e173c7b9845725c900566ff8c5d002a05a40ba81731caa3ddc7b3887b25d1005667f808900be37fc0858021003200bc099801501c203ac07780e31db23dd46c984c9017602047bb817f058a3dcc052819e858b39543fb88030216009c9f081d501b1067e0108019005e4bbc24d401599fe022402f810b1bfe04cc3fe87e70fee203c401821b00b23c8c01b805b004e008400c802d005e316462e93bb09460bd42758541243e12bc2548f711ee61214852863f014a4ba43a58e55024a3a749d480871e8202ac11282cf058a005426984f32432225c43684590ac615940a6814f1232067a2a0cdff00b23c8c02f8cff01120bd4275821b0216016c9dd84a302661fdc401802f1eee15047b884850b323de22a0c4a3021600bc62e84a5095a3dcc7ba849f01764ba476c8e5511024fc42db944e85eb086c085805b2776128c09987ff10ca1ff43f38021003200bc62e80ad001e021c0428e9d1b26047c09381251caa1d2c17a8f77093e3dcc2538f7501fa02040c78f6706e20dae9eb8f6e85eb042c02d93bb094604cc01b802f05ea3dcc052c6650939022610d805f00b23c8c6ff803700b6042c0178c5b18b231742be80a51eee05d42c185850b023dc47bc84c5090a190c275850b1eea03bc25990c30fae1f6c7fe87fd0fc6228416782c5026202b41b5808701123a7409381250e961d9498985450dc61502052c57d00be01647918dff1ef2132c0528e5503061802052c169099600dc08593791db203ac052813106e245a47b340a5808e132c02d810b005e1fdc3fe8803218602949328f73094a129c7b88f75025b142c24240a5a6f23b642fe85b727e1017e02c8f231bfe02942be812d025e49b496f8cff037e3a747bc811f024e049472a805f26e24e6e7bb9379831a18029b8c05f008e00dc02d802d005e31742c194291ee2142c7ba864301de12cc3a587d7104a4f4ca1e52df804e008407f80b925023ddc2c1945d1ee14a062659408a4db04b42be803700b6042c013802f1db206e40e28e9d19fe3de408f8f851caa011c02f9419047a3ddc9fa8f7124d63dd425690c310124de49ce526b820614449368908847b160ca1485151ee1029602c8f231bfe009c94092ab1caa029476c81b9038a3a7467f8f79024e049411e8f771f0a4b7c25984af1eea3dc4285926aa5bf05a4023803700b6430c41094549f0b038407992850a223dd211eced9283205a4023803700b6042c013802f27ea3dc411e8f73094a3e1405c807501c2430c40485ff0b6e4e727c2c4a509d614449f980f31ee908f662e8169021600bc24f874b0b361804932818f100a3d9c3fc8371026902966ff9281255639540b480591e4600dc02d8c5d1f0a3a74093812525be33fc7bc80a5280603840828f75047a3ddc30085ff0b36506c2cc874b1ee2173425693f31ee508f60828f7501c205a4023803700b6042c25990c30ffa04d41b8941e814b37fc02c92812556395496f8cff1ef205a40238f23006e016c085802d031a062c7bb8f6707260dc409a87fd1052029411e924f00263d0417a93a91ee50bd6254939a814b016c05280a921864f142598f711eea142c5a542eb85d61ab417a52df82d23c8c02d810b004e008401693e301fe40840c5890905863d9c1578371026a1ff4414924f28b13e169558e5502d2016c0138021037e33fc7bc93e301fe408405c8511289206340c582c309d63dd47b88f771ece3e141b892df0ffa20a4443823d002611aa955c021023e3a740dc81bf1db233fc0bf93e2a50301e425184bf0992132c2628f731eea3ddc7b8817500be395408f815528823a7202fc4cb1eee05d42628f71097e3dcc22b84c91eea128c03c810b004e170402f888b10065074234d3e10a524dc20aac03700b6009c08f8e9d037e33fc50880b91b2613aca1740599bfe00dc02d80270042016472a811f1d3a11a40aa8ed902fe4a04a0b92ab037e33fc7bc93e301fe284405c8511289212fc6c984eb1eea3dc47b9942f81d24fcaa0bc17f0afa191c7b8858328ce3dda955cdff00b23954940821b02aa3b640bf846900b6042c01380210032191c9dd8f7101c2020481684c91ee63dd495580ef09d650c2940cc5d02ea05cc7bb8f67285e21ee2e8944e843700b4a1b4155843637fc02c8e55023e) (q (ReplayFast.packedGroup 6 0x17bc007867b092116167bc84b7008e00dc02d802f1ee612e411e8cff01d643fa266c02f0b6e17047b984b909350e8e01383a319fe03fc77e43a391023dcc25c82cf1caa011c00a8f7b01623ddc25b80591bfe00dc02d810b005e0e8c7b3818b2806038407c87d72776364c3f184cc87473dcc25c84b7006e016c085802f18b631643c285ed0b0a1604a1483a31eea0eae2858f788747011c07792c90fb2200c461814f0d021a0c1d183a907561b7c9fb45ed8266440c2f64881859e395402380151ef602c47bb84b700b237fc02d810b004e00bc44088ad2536201440187f902663de4a238cff25923dd4260850b285122b688088ad19fd2fae44a8060915b39544568dff002a3dec02c80b11eee395402382cf1102121c013802d20c609c4136866f0e861d040948beb2041440600a8f7b059e39540588f7700b237fc88080ef1eea439c0c590f2a203011c44084b7006e016c01387cb1006407647a81d503f250ea456cf41226a0ec422248978caa195ca164881896e00dc02d810b005e01e407080ff01f24a8c9dd8cff1b261f94266d429010a13ac05642cf9caa011c00a8f7b01623ddc25b80591bfe00dc02d802d059e3dcc2e084cd1db2225c7b8888101c203fc07c810525461f2c67f8d931eea1fbc445852924fe124c17b865728b1225e0588f770b8200547bd84b700b237fc2c1845708de220c45694230bd9220600a8f7b01623ddc25b80591bfe016c01788811eea439c260818b1ece1e147bc850b285215542f686ff24ae22ca287c50f0171220600a8f7b01623ddc02c8dff004e220444b8ffd99fe3bf6a238f78912f00547bd80b11eee062c7b38047096e016402d810b2592200c77e814e9103011c25b805b004e3de4a238cff2592200c44088f48ac7508c2f744cd9ef63ddc25b8027038a18fc44b8cff1ef2133403c9446859f395400a8f7b01623ddc25b80591bfe016c16784bb09723dd47b885830b7e011c01b85eb0fba22ac07780e91006158a7c2c0f30fb922060ea8220859f395402380151ef602c47bb84b700b237fc01b805b004e008400c802d251e16dc44b8ed924aa1dfc1388881101620244068865218622d4070808103160b3c7b383cb0f0a04bc2f6488180b237fc44088f4912f00dc02d802f0372071474e8cff1ef23e1411e87dc910307ec7b7436b99fe298405c42f59eea04b60748d928163016400a8f7b1bfe00dc02d810b005e0bd476c80b11ee612f40968f7501e612d41b592ab038a395467f8047283221ee3e5880f90061ffe9b9814c86d700547bd812d1eea12d417a8ed901623dcc25e80591bfe00dc02d802f093603cc2e78e55008e078c862412d81623dcc25e82f50042006409680fd0102063c9a98552825b0bd40588f7300b200547bd8ed91b260394a158045005e009c6ff863f097a016c7bc836b09623dc42cc812c86d700dc862421b8dfe152a058c2f51db2016400a8f7b1bfe00dc02d80b11eea131c10d8e55023e060c74e940301c203f49518d930fde50ac297925a8437009c6ff82f51db202c47ba863f098e016400a8f7b00b6042c0108019005a31742a0821b01c203ac95c80e5010233fc0a58d93031e202c4028f67106a1fe4098836906e23c8c12a82db27560bdc3ff831506d51ffe26385130a99086e17a8ed901623dd42a080271bfe18fc10d454183aa150231fc1c519fe3de42fec103275d1506013942b1b26116607e80d886d73d0432b82648437012c02d80151ef612ac02c8dff006e0bd48628ed88163012c02d80151ef612ac02c8dff006e0bd476c80f321861ff495187e5021600bc1b5807d00ea063c7b384591ee215049dd80b10afa086a2a0c1c50a8102c617a8ed901e601646ff810b005a00bc098836906e23c8c12a82c30162150667f93f51ef111666ff8037009600547bd84ab00b6016407987d71106009c22c436b9bfe00dc02580151ef612ac02d805905ea3b6407987d71106009c1b5940309863dc422cc457286611b21b5c0790096016c00a8f7b095601646ff82f51db203cc08584591caa4aac1b593ba88b3012c02d80151ef612ac02c8dff006e0bd476c80f30f96200c08585c527e10bd622c8f7305ea395402380151ef602ec7ba84b5031a01646ff803700b61714293854109863dc422b848d111622543e592c9101a03a42b1ccff11ea4b3c6c945418a4e1714023805b004200649f1808119fe038407c92c9203a364c3f581f927d1116617a8e55008e00547bd80bb1eea12d40c6805900b6008400c84bd27c6020467f80e101f24b246c987eb010a07e429580c885eb063417a805f1ee50bd608f8e9d002a3dec05d8f75096a063402c8dff006e016c0858021003200bc025819f1ee2130c95593e3010233fc070808725464eec3f2857d015a086e2758484833f012c08f8e9d096a00dc02d819f19fe06fc04380ef220250920cfc11f1d3a063401b805b01fe149c1108a1103aa364c07492a30fde496a05dc4c70175017e25e8efe80b337fc0b98f6702e250e200acdff0042005402c817102ea3b649408f7680b3005410d805f00b23c8c6ff803700b6042c0108019033e3ddc26592811db20bd404085ff01c203dc08185b71b263dd4a15845911ea395408f85cf1d3a3dcc04584a723a24fa222cc8050ff204cc1b5c57d0c010bd60858183031e39547b383710262) (ReplayFast.packedGroup 6 0x39540b581191d3a075c023805b02164f8440493c5025a3dc210bc0151db207ac6c980e500063dd400381171caa05ac08c8e9d03ae011c02d810b0976131c2608f731eee3dc49f093c5101107ae0018f7501fa07ac67f8a61282507ae00381171caa005476c816b02323a740eb80eb037607ac10b423d804200640c484c7010107ae0968f710076001c08b8e55002a3b640b5804700b6207c41087db278a128c7bb8189280504b60018f75000e00bc043cc9b1ef1000e00a8ed9000e045c72a81191d3a047408d805b004e00bc02c808719fe08f401d8f71000603dc77e4003847a000c0968f7b005e001c08d811d00b2005476c80f3022e395408c8e9d03ae00b46c982cf1ee607ac29487ef10fa225c24742cf847a00ec7b88007005e12e416784850b4e3de2167c23d00763dc402d800702323a7408b8e55002a3b64017811b023a01640439464847b00bc003811b023a016400a8ed901e6045c72a816b02323a740eb804700b64e3a11cc4bd010107ae04593e8825b00bc003811b023a016400a8ed901e6045c72a816b02323a740eb804700b6042c0f587cb100604b40a68f730b6e4f847bb8189289907ae01d80391ee2191c791412d897e042c00381191d3a045c72a80151db200bc0b581d7101d016625184b5094e3dec02c8f72810f06ec01a80f302d64fea02ccc5d095a12cc7b8812d1eed0056003811d023600840178c5d030a00547ba805928064f8c67f8087096a12b425984a71ef63dc47bb8f73025b190c24f874a810f046474e81171caa03e46c981eb010e00d4070804700b604b47b993e90fde3de43ed816f27663dda096c1191d3a045c72a81eb006a011c02d810b005e02ec7bb816f10f502ee9d98f7880b301647bb84bd1ee6132c7bd8007022e39540168897017605b4a0f40bb80b23ddc25e8f7309863dc422b84a300f2001c0c281171caa088408581d50b8a124495e814c80b3128c03c8007022e395408c8e9d004e01647b984bf1ef602c42df81171caa05bc085814d101a22d42b14059800e045c72a816f00f200547ba81191d3a042c013805910064f84058c1d503d650ea02cc0591ee2045c72a816f094601e4023805b004e4b247fe4059822e39542e0816f094601e4085802708ae0164445880308d2123202cc4570076045c72a85c102de011c02d810b0f964b240748cff1b2649d40ea852727c24af4a0e4015800e061408b8e550216008400c802d017604148738f7701023dc40b784a3099212ec7bd8f730b82115c11081d527c220244478800800f016c0858027004200646ff8037002a3dec02c80b11eee12dc167811f1d3a04b4003817f04723dd408290e701023dc425d85831ee6012c9f993bb09d606fca184239859e001c0bf80b11eee37fc11e85831ee208e402580451ee6364c25c82f581f2500a11cc0271bfe0b3c08f8e9d000e02c47bb823d0b063dc47bc9449025a00547bd84b700b200dc02d802f0fae1f8c11c807901fe50a467f84eb284108e66ff810b004e0b3c08f8e9d000e02c47bb823d0b063dc47bc944900b200547bd84b700b604b401b90c30ffa04c41b487d70fc61f2c41687eb02fe008400c802d0102511c25c8cff1ee6021c05582c304aa3c8c1b882391ece111417a8d930406035c17b92d3259a3d0217ac1f127d108f6003812d059e047c74e80151ef602c47bb84b700b237fc01b805b004e08f495581bf00f233fc7bc94451422511c2758d931ee201149ca423d859e001c0bf812d002a3dec0588f77096e01646ff805b0216009c0108019277604cc0258045000a00243fe8f731b261f9c44380f9010212e47b89425288611aa003c12d059e047c74e80151ef602c47bb84b700b237fc02d8ed9037208f47b88583000d08f608f8e9d0372042c93b811f1d3a06e425b803700b608f425c8f73009643fa11ecf79023e3a740dc802f285208f42758cff010e02b43f19434825b0b3c0588f771bfe00bc09685831ee23de417a8ed901e603ac7ba8cff098208f217ac0e1004e05fc8739447099904b60968f7301c20b3c00a8f7b01623ddc25b80591bfe042c010801905ea020495581811ece1e142de85ec85eb0b3c17a812d1ee60b3c00a8f7b01623ddc25b8dff004e00b42608f7108ae0e8c67f92bb11161a0c400c89709211a0e0588f77025a1a062de8f728747038407580e31db2364c10180d885eb3dd407980ef01d20e8c76c412d81c20b3c0588f771bfe009c01785f105ea055c0ad940309763dd406c812c8be315f42c18f711ef212e4a13823d0a1613369e38cfe85eb0b3c08f8e9d00b237fc08584cd02664b0441192ab1db233fc50884bb05e9133607082cf002a3dec0588f77096e01640108019100222d42668f71097202040c08f670b0b1e142f844cd81c20b3c08f8e9d002a3dec0588f77096e37fc01784cd1db24b0ca2d44cd859e03840bf940309763dd407780e9074733fc5088d92859f00547bd80b11eee01646ff810b1caa0b3c1d18f710b0616fc0998801116a12dc2f543a3859e395402380151ef602c47bb84b700b237fc01b805b021613341d18ed90b0a04cc7c287f71eea200c2a088f48b0b12dc34184cd008e1a042c24683808e00dc02d84c11eea03cc87f46819ef212dc01b805b005e50a411e84eb0a1633fc7ba80eb25924a8c861888b0fca228445880ad0a8a))) (q (ReplayFast.packedGroup 6 0xa840098f73000e395405d85d518ba04842e9815b015e3ddc08b8dff0b06119c061875f0cf2193c35386cb0ce22a4433d8a8e8187001c72a811f1d3a07740fa84451db102ee017800300fe004c16240af802601547b9405f805e02ba02cc0071caa000c03f802f00b23dec25b80c280b300bc0038e550246048402c8f75002a045c6ff800302160a4c14c829f1e823c8c7b3837100aa3ddc05d81350ffa20a49e94055800e3954001807b00fe3bfa009c0071caa000c03d807f18ba004c25484a509563ddc7b88f7b0c8617fc2e892e8802700540038e55022e37fc08f8e9d000601dc01380551e820a341498f7b002606e40df8ed91ef233fca24926b1ee23dd40aa8583033e3dda009c0071caa045c6ff800300aa3d041488f67051a3c8c1b88015023e3a7402d93df0fee1ff4445882900be1234009824080bf012c0018077004e14bc02f40558096000c03b802700aa017e6c980d9002a001c72a81171bfe00dc08f8e9d00b607541018ed903723de48628ed9000601dc01380f301d604747ba4055800e395408f8e9d0116017c0ea8f6f0a5e0c1402a80cf00264b9a02fc52f000e39540258015022e37fc01b805b00aa004c246888b0f96039402eced92386000a02ac04b002a001c72a81171bfe00dc08f8e9d000601dc02d802700ba124c246865708ae3dec7b88299053e3c8c7b3805521861f643fe882b27be0b3c0df8cfe80ab000c03b802701d2038c02a405d800e395408f8e9d0116012c00a81171bfe00dc001807700b6042c013888d11161f243e5845701d2038c7b880559eea143c67f4015800e395408b8dff023e3a74001807b00ee01fc013805d00aa05d40b98f771ece0a4402f829f1e823dcc7bd86570bfe16dc0ad80d91b2607cc045852f01921fd42494007800e000c03f85b700f60054093c5ff1eed02c6001802f00fe126a043c1272521005600385b7000601fc01785c10589001e0038ed9002a021c7b3401581623ddc0b780071db2000c0858015029a07548e14015901621940588f7702de0054001807b00ee01fc02d8f6f074e0f241e683690f0a3dec14c87191e4615541b88dff028a046e3698ff68177000c03f802f0b0650a41d58f708163042c08d8f6702da000c03b80071db201ec11081d5029a20243f8880b10ca20d405d8d93028e01fc02d802f025a37fc7b783a707920dc4791828d1e824bb4182800d019e099429780b0825b000c03b807b0442046410840bb82363d9c0b680071db2000c03d807700fe042c11081d50402053474e88050ff218042be812d017637fa096c015000601dc013882306d504769d78cfe8237001c76c8087888a000c1488f41052e3c8c112829f1ef601fc02d802f0762021c405883504c64b2c058c655093a3dca043c10b029e054c0b481ed1bfe046474e4015800e3b64001810b1eea005402e816902da05bc6ff8f671eee04641488e9d1e82021c22281ed0762054a043c003053e0a5c79182911e8201dc03f8027005e202c402882b1106021c7b8943308e24f4c2be8369274d021e2d093a7090a0e3c369864c802b011c001807700b6042c013802f010e37fc08c811b023a3a7402c812d016205344048803002a4b247fe8f708163000c03b8027016107ae16d86ba825b00bc0438dff0236047402c800300ee016c085802701de03a467f8d9324ea4084a0981d5058613ac0a6880b100a20ac441812d1e820a347918f79288e3dc42368013047d04b608580e91b2603bc67f927503aa053440588351ede0ec40018077004e408403f805b005e4eac17b82af04ca242432a8299093a04b2043c0071db2000c03b807f00b6042c01783a301de03a467f8d9324ea4eac0ea82f7029a3dbc4058805101220d443287f9111e021c7a083b104ca097c32a8013093a3dcc293941c810f000c0f58269010d0e8e023800300ee009c80e8809006e016c861800300fe00bc25a84a71ef63dcc343849c859f0dc492782c3204107ae001807f02160a4414682931ece3c8c7bd8371026a0f2c2be939a810f01ec03b807f203e43ca003c047000601dc02d8027005e05ac0038e9d024e049408c8dff006e021c7ba80f300b2430c404945f11e9021e0038e9d023237fc0b5810b004e150431f939d100a1fe4099857d03d6021c7b841eb8afa000c03d807f0c81021e001807f005e0eac2424007800e3dd404380eb03d633fa11ec22504bd085e28980b883d7000c03b807f14c21532096cf730cae3dea043c0071eea011c0b5810b03ae4e7440488050ff2000c03f805b005e021c7b8803b218612942588f731ef6127434592a6810f3de4001807f005e142c64d84851bfe15f49604007808e05ac08581d7273a202400380f321e1005601d84ad2185001e001807700b6009c01781b9037637fc67f8f790236047477e80b91ee2144401d8f7501e60164861400380b6042c01780070232045c74e8e55008e005476c81d702d6000c7ba81eb1b2603940968f77047a040c67f8035042e3dcc2e2939d1012430c25280871ee1085e00a8ed9000e046474e80031eea04b47bb823d020633fc0dd821703d6364c08b8e55021600bc9b980e521e104b610b80151db207ac6c980e500063dd400381171caa05ac08c8e9d03ae011c02d810b005e04b47b98f7919363dc49e288090ffd04b600a8ed903d6364c0728007022e) (q (ReplayFast.packedGroup 6 0x474604780bca35b1cdc9815199856246628d1c3bb0f11464e37c8319261219c28bec6790e0d45e615c905682bf06a49a44117822e057a8bad33302c605f41cb516989c2184284cc74906c2426430a51558ae20c7a8a5c60f0c2215e489cc4e7006515de2bb84e50c19208e0188463104508d6123823492331e8c86a8918a25b1b3c881c2b305d94406933937ea1ff0abc36786baa1e300a401681b0a1cf1e4437782ab0862236443688bd07d61ccc30250b9a62e1c1a830c0bd01224c9280fc4371fee49449bf48419082420280ed2f321aa4842805c353080246e27fec35307fe4c2a7fbc3bf0eda1e227c2c79d24453dee3af91549ee71d24805480f8d7e203a406c6bf10193dc636991fc9e831cf49074f2382e24f2277fc4a527e53bf63ce913890af1dcc42b48018ec220022f6c4b70bd9333e9be8ba4993701bc9774c5d82d64b1262dc11723d9316613f92ca97ff132c95a485b8eee216a5ebc69b24e52d5e3728cce921f0a34487482986ae20a2411c6f710452a66370934288d712dc2354a9581d24faa336c2930cd90476272811c8fdb038c3f6468383061a0a0a9c41b02a52a460c6940c877b04ec1de431383120c4a547c29f28ad2a2e13c924e94c3137c9aa49078dd2241a492c0e324fd23fe074925c91eb03d492c48f38ebe452a46fc76f11fd231e0b488f491871dbc47948b58f2a237a458c03f118d22b607383332742210a450c08d27cd225e0c29288910f03dc9d548858ec246b2440c6d7264d21f625d912c90f708a4830439d89720e7242bc42d124a41c2414c2a7085a0f8a411c77b26bd203e8c9934288d30d84234480d90824d0a402c1c51c0d200612991ad0a2a4d6a3ffc17527b51fee19e920a8feb21c448b87a48fd31a348ba466ba84e19ba23fc47f15c21b1c361866a88ff1fa45fb86bf17e619a43f48bf70d7e2fcc1a3847f0fea2e743fb87fb0ffe198c3b98b7c8fff10c458c86f5055e0c623fdc35716f91fde2048a488feb1fa45fb86c5177e2f4c31a862f0c762fa45f68a8d09c2177a3f4c6bd0eb2108c3da87c30f7e2fcc5fc86c1177e186c3f1cbed0c5e2f4a335cbf30f862fda23fc66b08fe2fe23ebc7c317e51c36466865a8cd719ac3df8bf68cd71afc5f9847f0cd31f045fc447f88fe2df2331c6930d3249c223fc66308fe2fd2331c6bd1396271c21b842d08722c645ce8a8d0e1a1e7415c866317ee1afc3628bf3177e1bd485c466384620d943a4873d05721e7435e89cb138e105c3da90bd03520694019862108f2137c45f866b08c911fe5be87730d26420412b8b7d1242247c466885908fe2d541a883bf076511fe12b869308fe2fdc35f86c717e62b848f586790d0a196c5f8447f8d7a1d7421087c30f6a2fcc36186c115c22efc84d91eb04a646b423f85150d220bcc33486670cc608bc157935e8e1b10b45ce920f22be2b8420b86c717ed0a5614a82548d0717440b0438f830e05141c7838c8d0312cc07a87ca8ceb040c05f46558ebe1942321c205228519063bf86748c7f00b40b045f1a3f20952187c0fb01b60c3c89d40cb801e032a18ac2bb062a44ea2f6c28b0b0b05ec3ed45638d9e1c7a235c17b0b09002601d88850fb600242354541820202ea294c0fb22e1143e94387e8899b040c2889284893f1a9c35982ec8927211c410449181fa036a238c09d01361aea236d09b04e111a61af8032888b08a438643cd81fa15321e5c54b0c3a1f121d5c91b074706ac019436b86ae0ee442b83e2863f1e748d1431789a213ca167d17d06a2474a162c4bb093909961328a95151618a454c426584ca2f5c3188bfe84cb18dc3168bda84c701e493c423f863e1acc18b419f8c7a1b7c46941558da24e020a9d0570eba1ab43da414f818a351a02cc0590a3504b62038a3a824f03e48a14123868216d208ec02b005e15dc0d78612819f03fc05dc08f204102c63ba85e522f102be3a49346813f1afc9794089856a027a02ec2ab0aa1016e8918c2c80b31b6c810851c80ab1a9c3de4015821a48e2009c16924f5001e86188b10bdd000e001807f00f6001c2db8127000e1a0400385b70161001e00a80071caa045c6ff80030216004c7b9805900ba3dec14c829f00aa3c8c7b38f7706e2016c9ec813480b7000c02e8f7b05263d0402480131ee601547bb8059002a001c72a81171bfe00dc08f8e9d00fe016c01785f1011250a43eb8cff09d61f8ca28405d80263dcc02c8015000e395408b8dff006e047c74e800300fe016c085802f015e3ddc02e8f710176033c14b828d1ece3d043c280490bda17c4a1487d709d63de43f19452819f01747b880bb015e3ddc0098f7300b200540038e55022e37fc01b811f1d3a000c03f805b005e3c8c06785f1285213ac7bc851519fe51443f287fb0fb64f7c0248f6705223d02067c05d1ee202ec0578f7700263dcc02c8015000e395408b8dff02164f6a061c6cb0c9902ee0038e55022e37fc08f8e9d000601dc01381bf1ff9017606180071caa02ec0ad80af1eee045c6ff858300263dcc02c8015023e3a74001810b052e3d9c3c2805c8187001c72a8c5d00263dcc09080bb0ba602bc7bb81171bfe160c0018f2301860a447b383930f0a0dc43af8b568187001c72a80bb02b602bc7bb81171bfe160c0098f7300b2005408f8e9d0216030c02ec5ed03720172061c6790006) (ReplayFast.packedGroup 6 0x95491c9250a9a710bc80e54d1851e0d328ebc32523ad533e5e68be30a6e3092a66d4c71695532e05c82eaa993296450486391499531e5af8537169d531605e91d10126184aa61c1a920b953063be874aa5734d6c95c438387061d2a058c0b1175952f62be85f716ea52f45c052cd83524b342ef54bf8afa17dc5e78a59181252f605485e51a3152ee020803f073552e637684d10e59045e0be8116a96f1d0c3de54b58de619aaa59c2b50d7519ae342866b0c9550d63d29435121552c619e9272a95f2d0c5ad83570ab6528aa56c1a9244d52ae36e86baa953186c3da54a38f22528a9c4c6ef21014e1e9c3863927114e1e9c38a92a94f1b8435f8840a94b1e6c37a903897af21ac5eb54a386161cd4478887117af247c98d430b8d422f5a060c0c10615527ea4f94a30c7618cc5ec54a3982618c45f254a1841e082c04a80da91ef1fd447b502389b6408aa4fcaa3152e18bc54450bb8dea42eaa4ecba51766526e3178b98a9334484616549793f2277431789bea1ff1bd487f549589861802a49c6010ae5524639d85e08ae7176c2ec85730939523e4fa948d93b618bc4de548b8cf62d72058cba3173202c45d554898f321bec81c54878cf62e1aa42cb6324262e32a41ca75242629eaa40cb4324262daa965c1a9259551fe1f786baa8fb1a1438f50a38efa428a926c073008600f403693cd249947662f291d8a593156c45c87cf259218148d38bcca38308dc3ac91c0a47704340b4923aa8f711c49ef54798396331aa3bd29126bd51d64669422a61f1db498754738dee19ba930c76b24c24052903c6d9240d51c63be91f0a8df1d64a36c6d10ca551ae80a8b58a6b7010c0208652a5734ae49ad50e58efa175a3c6cae30c822b9a395c74f1112229c3c6878b0cf21cac872864aa8d30eec955539f8ab24e7aa32c4e10a41518e44c84f2a8c318f437484db11b1483631e920ca8bf1a148f5545da7da02f2a2dd4270c95516684c874a9fdf0d5c3a98feea6ab4d541f4509986be4262a2ac4690e95514e015803109ca246aa28c7530f1e15649d753d78cf24f5a7f7c5591fdd464e1359192a89f1b4c28f5449896a1f6aa21c1bf19cd51060d483f6a87b19e4233864aa877119ca25543989a223621f0c6f111b1067e45b86bf0f1e4e6c26d83e1033d3fbe3bc8feea86f066c9cd5435a01222dc2ad819b27d550ce0dc8588a8630144029867690671ae4177480984be20cc40452d38dbe4b4a92fc76d24bd50be233864ea85b24443d2542b8eda0d4498c542984ba0c1aa12c22904dd508e36f867b0ed2196aa10c77d265913ee35182ad09f600d480c523ba476052aa0fc67b0ed21e229d7c63d275d506e29b8e15283341640a15113805e00c488954178a6e0c5a9fdc0d3021131b66369318a7ef498495553f58ae21d2a9f9c6e911a54fc6018847923a540563a79014a7d7181435183e6a5571d3c9554003800606e40e28e9d19fe4fa604781b6a7cf009c0a050158ed640529f0c8eb0e114f7e04381b6a7b737fc9608ca6a7b321e440553d78a6e1c129cbcf97272e38629e9c1b91d4d4f2634f88f0a78f3a9c9d18e0ea78b094c9b8802b260d49e6157927924e621ec17653af8eea23c2415c4990ced1f3641587cca75719e48f5423586be08d29d4c6f70ef619c29cfc5e50b114e763ca88bb118223c443886a107d54c663a79318890b130c242539b8ab6136c30253959b0207e47234235856208d29c7c041007a0baa9c0c2570ce14df62768708a6b74afc9ad864ca6e700ac01781ae9b2b079c6ca5371910a47ac9adc4c5090948163b09204a6ab1cc446c50378d9a40da909c76d24254d26a13864ea687079c77453338efe4432993c8a104190b5605486c905a94c967008e9f037e340298bce191a36071477c4e7f9cfe07bc71c53138d922362721ce4303f235f2985cd7703f238f2984c1cb1df14c0e22e84e8a5df35fc0fc8e44a5db078c0f38d58a5cf4b9c71d81f91ae94b9e0f181e71aad4b966dd81f91a79061e0c3928888330acc1ae841907f142fe37190bea5bf09748bb52d38cf61c1a967d345121a0fe2966c6b907f147b63b091eca59741dc35986b90f7a1d0430a45179c0a3a8c0df8d068a0f141c28b86baa593156c96252c79d4e3bbc0dd8d109967071c0e48cb2a58b135430252c3a7da02e2179d307011e0bca960c101017d4af635386b10a354aee3728706909f23f44278378a3db1b4c32591ed0c994ae61258032a56b474c91c8484a12300ac84852ab8ed617943c5529b9dc638140dc8ea2a523014c24c8032a51f1ac430a5287820602ea448c89111c149fe8a1823e9f3b09ac0194e659cca17147ce527b813a023c290527985e2504c11f52778ab61812939c2f128264822936c04f009a083a935d4270c96499e25f924e87f70fec35c8610a4cb1aec27084e709ca496c242936b0ca5497692c846ca4b70c648688320a4b34dac333864ca1eb414c87a85e0a0d31d643689239204e0a5483450f186c643c483b5257812a08fa928c6910c99493e9ae86910c9519b69b5866d20d148e68e9807f098a487a911d09b04dd487e12a864ca2ef1da436f867b0cb645dc3c452198d860b52908c7930ab623ba905d09b23fb19347f6865281631d3c05851f9a68a243483b51ed84963fea8e9c65326ba0952352c4d50d4a236443888bd1bb5))))) (q (q (q (ReplayFast.packedGroup 6 0x29345298a51213f19ec7ff48ef8ae251c48da86b10c2a064c4778b8d14722e2458186bf21f923be4778c25183e2cbc7f3c67b116a43bc4bc48ef86ae5384485900907ca22d42048a208f430f6c3ca874f0afa3f9c3b6835711de17dc3d08c2d180e427c60f47a1a9e20d5c3b687950e9e49cc2048fef0cc61e8460052738afa17dc5268a51213f543c9c24fe7971a28e45c78b87213e537a477c7c507b615f41ab8fe7185a307c31e86e7213a248448e886911de2f34313950d17c6154445a83e50d96544c1518b2f07fa2bb41a086f524e523be60f909d123a21a4373835709c21b344778551116a0f9415182a7165e0ff457683410dea0c6422682ec9fcf0d5c3a7857d1fce296420494df121640241f2922b8326448e7f5905d09c2189a7f3c3570eda1d3c7f3840929e6537a7f3c357245615c43e283db0e9e286452886e7213a247443487cf2266290c270906b1fce1a641fe84030aa228a40c9888504a64eac30943dba56e1f141ed8b8d185a1db48918b8d06ae15f4a2f8bcd0c4e31ec5f186ed2102248448e951310d22bb436783472a1a22d41f28b2f07fa49e2a2fc6f30f36138481b82a311de154480bc6ed17c523be0c98fea87b71f143a7857d28be17dc4778a3917022e3c20494df0ab217943b590171222242c4448fe320120f6ca7648efa8be23bca78ca59181246462048fee91df0d5c915876d0afa517c2fb874f11de189c7e191910bca1bb45ea48ef86ae48ac3b6945f0e9e54648c894a50d361bbc47785591641517e3a7945f14722e3ca6f876712163f8c84086ed16f5517e379879b0e9e15f43b6835728be296420494df121640241f183e50546064c81b862720b9517e1ab922b23221a4c376906b148a242c20494f0a3234204a2f891d0d324642a2fc85708061024514945f14314eae28a88ec8e1b2ec451d8b6b286a1d3c386952f17564eac3e09529175954be95b870d2a5b2e8c5d9952b8c6a2e62386cb6b0eda2ec451d94350e9e54ac5d593ab0f8251c48da94e1175a2c2c36e89130cf6097438653ab97621f145d9909d0f42248448e86c50d8e23343e78b9715a2476ca528b4327562c2aa95d2b714761f145d9952b12163f8c84086ed173154ae5d8922d23b62b44a2f8b42aa531afc5d1874f175619ec80a9525a32223f2407c6e1101d543e3a7950eaa3315f42fb874f15c65464a925527855620baa92caef15c615644775523889a0c62a90c2af25f5547e4898911119a229ca8d92b7170d546e3a7867b0dbe405432c87871702121c2f19420aa2f15f42fb863d18f21794600543597521d3c2be862318f6545ca8d855b286a1db4478886b11762444a8f9399176223bca7087c117654e660cd9398aa3f295c47794e12a3b1f0452c5399a7320faaa8dd5170afa188c6088ba5149e2e0c915840915ca3ea420f844716b60efc7cd55178e9e546ca1a8357293a1f04a8b5435971a28e4a1a8b6aaa372e941ab8b82aa33179463c522b854e101c91590d507c5545e3a7835717622eb435f906b1222229ca8c941f2a2d54663a78357175a1afc8358913119a0e84a119517a56e2eaaa8ad3a302860d941fa55138f2a0a9c989551189c2186c828531389a24c4a9d5d3ab12f1543e2ac85e518f223c2a86c19320b9542e95285e0a9631bd481c94b0aa130974a1155078352243499448ef8f1e23bc478891d1222498aa28c8a728a20e7c95554b3a61e242aa54d13725221774a33866ea8d319ec32c458983362d94200858927362f922c4c19b0ab61e4c0978588a6ab11c40db43978eba51a41cb5261880a0a9c36193549fff1d3c2ac92609fe710cc7ff8ff326fd4f6e0479444913b4d6ca13926b0c964a4433094b28b1f229c444874f0b1e50f43c345e990d60fa40c986108653385c65393db0bce17a49208329279e378241dc1930c291cd636b94a88aff10042028ac08477179445287b31901074e054812f0d921d3c2f385e903a6227439a857f09f9074e05488191076074c7f882d504764f3a2c5c5e50ab21d3c44488a72a0e162a938c4310dde0aac9385507a87a4052a82c1a30065540e23881aeaa0306542199391210122963a785590bca1f8445254ff9242247c46888890e0e1636a1e858ca9fb1b0c3608ad6a9f711d423243e18c7a0f82a7cd1b50d624142a7bc1e71b45404e6048aa30c6e2f92417c6f109a2234a3e4cc7920250f8626d83e087b750cc1ed8f0308963e9a26ec6b305e11366365864a87bb1b3c17743598dce18f421888cd07ba0d6c1ac88d909ba136429687c929ce230c417827f04bd498e931906aa9eb11e423243c78e9e17a41e3878aa27315dc89c860ca9e7242ca78cfe320124c6aa77d06b0f4a1b1c560840f143153b6840869d07cd53ae1fa8193274607340f48e12a9d31b3c17853f38c7a4fcaa73c6e70cb94e5e2239396a86b1024a1a54e5833629628d3c8b90f9e469c93b50e3a1c61e92a71c5e320a5235e3a78b5d180204bc9cf478386a60aac1f4458986a61d3c45d88c10fa2222442888710b120de41f487830d42235aa70d06b29c21afc5d654e1a0d61e9435f840914a5537e20487a4a9bb138482854db8e9e15642f2876b18e623c22fdc67b283e17ec383522b880e48aa47bc40311ed536629b8fb6a9af1d3c955941f1801535635f874f20d62444453941f18162a6c3188bdca4a3) (ReplayFast.packedGroup 6 0x9643ca87970afa27cc574937f123e24744348c4f13ee17dca878ae293ef1dfc2b889f70e95313e56b8ae906ae0fac45a82a3155a1be42a58add0d7614dc3058eae93ef255c0c9909893e702c412c82a7085a27cc370937f29fa215c4908405113223445218a45217e134429b82cb09f127ce1538bc914a61b2420294b917bd20a6202882893af4dfc84e8c1a93470ce493c490f90a221641bc83b3025e294412e8a2091870a9c42b488b84ba21ac42c83b28d03156c2ac8bfc8cb7516c33943db82b20874a50422d805a06ba058c19f0f7e067c3a78bb307b608b4a4e865b0f8602c232dcbab0dce2daca888b970f862eb433d86c106b2239438283dd8a6e2e621acc67b0eda232c4539423074a1e22116cb99045a2e943178bb2845b2ecc32d8b6b17660f6c21b8b0b0df210e454189a3134e067c3cb874f0afa1dfc38685712a222e6424c94270dda1f0c5d687590da20d643a5864b0ca6239433c822d114e3fdc806909916850f6e5d9879116d61db44d289a1033e1d3c12c8bad26fe1b84490891f123a233446888a707ba16dc1ed8bab0c7a19eca0f942311863fdc3c383c307820e845a1921111e210845d2855d02aa186c5cb86c10e0e1c1429b8681111650721edc3db11a7526c5d243db8f224dfc48f83dd1242234437083db033d0f764538b6b0eda067c3a7857d0bee2e8c2ac85e52556543c80a8c7907760e841a7867929023d743ae84210da247ac326858b0256243a1edc7970afa15c4a88877f0eb21b443a583592312414c2f0818328cd0d665cb86c1284e2e649eb864a85af18ec5cc42598f86067e3a7825907b60b5c1ac83dd171a2e0c3e08b890d7e41ac48592b7170e067c5bd43dd84b20f6c1ac879506ae10a44eb83dd165e3094a388c0713e64adc1ac43dd84b20f6c4eb835905ae4adc1ee94710afa17dc1ab876d0f2a1d3c469891111de15642f288f10c4632021eec74f07b9275e3e0835985ae0d642e3cb83171e14b63178b7a86b30b5c3a7876d085a30b4609852d0ab60d5c3ca8911121623c445b869f29ca49da16bc74f06b20b5c4eb8b8d17021dac3e08b892a3e171a4ebc2d706b21e541ab87c113ae309460392b713e7307c31e909e93af4adc3a7879506ae1f043b6857d0bee234c488890b11124024454840911de15642f294db11e2112c3508c4f28662312477c911114e244c4668c011806508c1d294d691a71e543a794df115343f431e8a5085af0d6416b8b81171e1e8631a8b7a8b8f537c51c42d78afa0d642fb842d185a30243e2842d08522cc41a0874f05ae14b6a6f8a5885af1bfc2f28559085a27dc4f9842906ae1db43ca874f1226244441c88a9114e23c495590150d421a5463283a707860f041df86790b8e2d948f586cb09561d8457791510c9a101c076823705ad0d661ac8b8d085a10a46169471165d0d663a7835928e246d43e086dd0dee0f745c48b03170e1afc33d906b2112244c17e947487bb10a45958b290d7e41ac4898911119a229c46943598e9e15f41ac87a1131a26445c78b890ece10c421986bf0dc22c0c53d906b1226233446883dd170e19ec32c87050a4e2dea1eec77f0df214b4386849907b91e861ac874f0afa10ac21684291546309c59886bf20d6244c48888cd11a2229c3d088d318411e864fc89f50efe1be4386849917ca1b8c29683dda01a448a1acc74f0afa0f744c68991171e1d9c2188433160629ec1a086f50f422e1c31e86e7224628e40c9840929be244c485900906b22dd4313905116f61aac35c9513063a0c645659413225d0d662188b030dea262c4c7879b0f2a40dc81c82a315960fa4363835916f50f76215842d08522a8c598857d13ea27e43d086f506821e6c3a7922b14b21024a6f890b2012231415182a7206e0c7418c8aef282611341ee47a186821e821edcbb107b62dac3a788ef0f822eb495b952893a74ba40b248efa8e246d43e08b0b0dee2eb45d586bf0cf641ac998897887b72ecc1ed865baa562e8a1edcbb3293a2dac12c8437161610e45418bb113461d3c2be83db175a538435f86e11226244446688d1114e448c0d181a70cb62eac469d41f074a508a32dc77f0df21c34948852d856e464a1edcbb104b22dac21c8a83086e2c2c2b889a3134e1d3c2be83410dea1e845d5852d0c4e2e5c306905d0aee1b148998b990d561ae427381a30066244c18c8899119a0f6a296c6e70c7a2dac21b8b0b0dea0d0421c8a830f361e3c3a784e11fd6068c0d3865b294a40dc3d28ad10546244c488890b0d8e234c46688ef0a5a2e62477c74f11de1b9c31e8b6b0eda268c4d394e70cb20e9433c931923da2d0a477c8a70c7a2dac3b689a3134e1ccc1cf94810f1219e48f647a18dea15c438684990f42189c306905d0d72139c0d18f9d06311e8637a879b09c240dc7f5809b056e5412386c77f0ae217842eb866f02b2519a32dca3b07fa104456886cf294a49e21edc6ed16d61db412b826b04522eaca73865b0a4e19e4a17831684b7504c17742598e1a50d43a783db0f421f04477951704b22e3451c8b8117122e1ca6f85e50ed619ec99b42598f2a0d5c87e8259184a301c84f8c1e84b30d5c3b6874f0812537c7f7925f1226244448589d713a6300c600855f0aba233446888a720121afc33d86df28461c1c38294d70f0e0f9412c825b078606643e38680a1fb)) (q (ReplayFast.packedGroup 6 0x4d8c365879d10261cf41f8935b1001204e9ac93630afa0fcc359881507be24743e7881329de2d8c52b8aed154204bc20594ea902b25ac0cc87c690034fc481b80330e1601a490f47df81621e748cf841306ba1d849b193290e5a09d43ef8c2d14b22cc45518aef1842104421a91be8fbf02c4209857d0ec20d741fa81ab0f3a1cb482b86b926524d648cf85710eda1d3c3e486270c191f263b0935b0f8e0f7c490891d119a1f3c3e691ef13e21f2460f47cd92ae2b9c3e4d1f723d91f1e5978a6f155a2ca421c90848bcf1b2c3ce91dd05720d0437a8319063a42ec81b84e50c4e530c2f3912b2262105403c80750e3e4994300928d0e6e41923d0c7490c251c360d493868d371b34270858a8cd72d6431c8a748c831e3c1df840f2855179e9ac9363298642f415c915f06821bd48948319063a06ac3a1914300ee01b403a8fe5212e3a4ca54458b8f3a42ea2c4c73d0e8619ac45f43df886e4e221e3c57d23a6509c2b8874f123e247445387cf033e0efc7fb872b0cf2178c32685dd04aa01ec749419f96c644cc5a541998efe51da058c19f033202c412cc7bf171d02c60cf87bf0332096461383df033e02c42ad83570eda1e543a78a590336162421083c70d3e1a6c30288bd11824e74438842924c22cc4577855d867254821e3c55b06ae1e541e343df833e1efc1ef43c59836300c1e28b5e87bf0664609819907be30242f285590afa17dc0cf8a5904b2309c368875901620d5c3b687950e9e157439a85e71346162c5988b65055610a420087c88bcf30242f2857d0bee29643ca8aef080a52fc63992c10cea3ffc7bb87031f69162e2f2819f0da202c41ab81990f2a268c8f58b310cf210a463c8ffe8abb17942ac876d0e9e10842238b65077e31ac9fb43df833e066412c8c270da202c43a7857d07be186c3d9855d1842162c4d185e716622d942f4c3bf25bd162e36f867b0c7a2f3c360857114b21e5457782a7080a02a42c5835910d61f7c46284cf1075179e8f593c526e2221412982b508ea3fb48138077299515760cf80b103320f7c3d9861b14b21b443ac83570f2e1d3c2be877f09a619e42ae8b65077e1004097884f1fed15763bf84d30d0e19e43968bcf14b227e49ad835f0aba2bbc15384050152162c215842915461c34598458b86ae1db41f18d1310d64b0492084550abf229c8d1455d8efe268c9e2937104da1acc41544d38c96509c8c443df86ae1db43ca815507fa108c210844715de2d9415383bf18da21aca8688c4878f23c445d8a59286e2f921e2c12f0c7a22921aac7bf1825089e36c89a28333089c0cc830b8a5a2e0a113c1990ece02c40cf874f085a089c1fe8421061652ba113c19f016210b4113937f123a06640aa83550afa188443488b9085a0d5c3b383c5078e10b41ab8ae5149e2c8c93888b5080206f40e18b5b110a094c28a82eb08a633821e2c42d06ae0f141e3c55b273208ea1e2c57d0c422b9452782af10022d6c200830a86ab21a44148329949e08ee3178a44844f09640cc8c0d03a718bc5ef41998ece09640588795033e1e5c2be864117121b843ac81d307fa108c2108a3915962ce41538ff306a604bc1138b7503322e1c19485f704762e02194cb7517121b0c51c877f16f6152ca0c84d10a6e422c61e88da844f1b443ac84e10c3654442f4858b1701074e0cf86410da21d6412c8b890dc21d9c05887970afa1cd45ba8a39044e10c42198b0313462b2c2028329167204bc0cc8b870df20f7c3e64199825e0d4c0548405054e262c4c787950e9e18f433d84d3102a214c481887f03a20de41aa8787078e157c2ae8199078a1f1c2f381d30a7e1f2a1efcb7517121dfc5bd854b28350ca6320819f01621d6439a86d104b22e2411384311606268c21986e10ece1e5c1ef83290b031e845c0432994722dd456580a9080a29ec5c48991131a262c4c787950e9e15f4386926b170e18f433d84d3120621fc3c385810bc60ca49d885d88e1b1be4396870d09af0d7c84c849920190f7e51c8acb080a10c45818b750dc21d3c398834f07be135c5c386f90e5a1f36a2e94bc8e5b15c48fd44d78152101426988151206074490a941e89a7544c5bd422796ea1b0451c86e11316263c9bf8921123a20e443482271596268c58184d322b22ce2269d37f124223445ba86c10dc247ac33c870506b714dc5bd4227854e10147fe872d1fe20b541f184d309ae089c140824106b61f324a9c73b0c191906058842d0ece09640cf874f0afa254c1df830b07fa10041ff87590da21cd45298a1926fe44044d1891f0cf219ec453864b0c9a29449559427088a1904526430b877e10b41ab87670f2a2f5c185942a92a702c421683570ece09640cf87590da2254c5af937f1242247c48e8a29113221a44148ac108461cd45a589a30d822bd493888b5038607040c9858b16b23fac26794c709f1254e0cf875904b215f4210873513ee254c442937123d6094c7f6802b00ee0a74a65495384b202c421689d7123e229c49088d1119a0d5c3b387950e9e27cc5738ae912aa254c56b863d0dce507c8f2867b29fa3ffc1e183c10aba196438387870e0a179c07a853717d650724fbc19f08421d6439a86d10afa27dc442937104a6268c9e29427005e00c4359935f0e8646b490283d3028127de0cf842102aa1d6439a86d126b602c421683570ece) (q (ReplayFast.packedGroup 6 0x4bfc11b83090f9a06645714309924220fc41c832529fe0c2416982d103961fb21cbc35d07ea064ca5d87910eda25bc595937f0c56248448f891d1642233445388b9240618143bf869f165223c4a1183a1283d06062be80b1233e0d741fa9057054647743c8876d0f3a18848e8869b0c1206a497f874b0c2608dc22281810e5e15641cb934f0dde0f7c490883911a20e7c36088d909a22b74360832526fa0b4a1cfc3ad180633e43bf9242872f1db45888bc917820f7c3bf8921178e2334a844181816247748cf905705461ab435c857d06ba0fd48e8869b0352184c97f8237088a06043c8876d0f3a1d3c1cb839f0dde0f7c48f88f1241a30bc1d683af064a2b9c532872d0c722b8a1d7c69529fe317c095844f209d0e7e3c88b2b073e4dfc617917283031e443b680b10e9e15f43998731072e06041cf86ef07be248448f88d111120eb436088d909de13b42c387050e12179433c867b064a192ca13878c875b2ba40548a52873f2ab40548a20830333e41d783a1197e34340c08e92872f290c56b8b1117921bbc1ef94fd064a2484a7f883905a2072c16943078eba52ec3b6861b13ba2c8c5728c0d086e1bbc1ef86c3064a248448f883f11a2229c183870704ae097433c8c0b23da19c408c877f072e2ff20cfc40d1fea31d4a5940af815e156c3c986030eda02c43a7857d033e30b42c4862314b220548cf841315de4d8c208922d1f5231d448888f1073e0eb47cb8f5707a209b22c4c19f0162477440a419f815e156c3c986030eda02c43a7857d0f92067c2c4861f100220ac0c9900529de244448588511fc60f7c57a8a21109f0efc1a8840f246120ae3a787930ab615f4301861f10021db4964891d07be2bd451083bf081e04bc9cb93c690031db4597843707be31ec40045898b121f12400d485123d1f1e400865a8b13067c057876d0e9e162431787c707fa1e944858b151fc60f7a3e3c76d015e1f240cf85890c061b34a4780b10e9e4d8c415873d06ca1f1c80283f727e20afca4b803290570fd43e3c1930f8d162605786032931067e3e480af10561f14301857d0c4602c415c855b0f261e743a786cb06821bd485d831d0632133ca09858922be483c83b83fd0326181445d87d110a224540cf87a5077e0d44909837715da319c1648c308b131b2c2c4482b8f8a1b4c057860301620ae42ad879d0e9e0d0437a948f217644a441584cf21b20ff483b81930c0a1f4448a87a5224120ee301949e90570ae437a834122521b348af8813a1b2162a400d43100651f26057876d01621d3c8ee841306ba0fd40c9860329321f1e31791a7162a24741ef470d9222476a34dc36503560fd232dc6d326b649449f880690065184e21c843714dd179e0c5822087f703146d143c7954215f42fb90ab23b2301a057c0b10e9e15f40578c111826188c52783c710262d6a1e3d1dd233e104c5918ae5086e4322057c7c5016215f41e385e7102a196c1fe844b0892105434d80af07f6184c1b182bd0e1a41da1fdc57d0c4e2054058882b03520fea057c0b10f3a02bc1b182bd206e41dc37981a9105502be27086cb01621f1c3e4882b0c2a1cec9ad80af0fbf013c02682068f931b2c3ce86f30d0a40dc38f82bf0a8e1f24017849b26be19cc39b92588f8f06a40d681ab0f9220aa34dc6cb0f3a15f415c86f522520c7485d869b0f8e0d8ca5693868f8f139415c92b50e7a52b483b914300da425a32dc7c5078e179c36580b10f3a4d6432d82b3241e0d1c1788801206e1cf43a480b509c21c2c32594470c19196e2be80b10f8a0f1c2f3865b26c620543ef862720c2184c1fd857d0bee02c43a781a9274620ac3e384371a423f0c70f85e503962932309c6cb0de620ec39b92590c2520ee34286f30d964d7c41d910c8fbf15f4058865b26b24d8c27087df07ea1d2430a47df8eda1d3c0d481ab0f921f1c1ef891f123a229c3e7866b29de0efc9558c068f931b2c37986850f921cdc92c935b27e219cc02980328f9350c4338844504da193c0388ffa8cb74d8c365879d057242ec8af94b10d36139439e92b48bcf15f42fb80b123ba467c209835d07ea06a42f38c2d181229645988aef1546179420884351f4d179e05891dd082615f43b0835d07ea06ac97f8445035242ac82b86b326b2467c3b6874f0f22179c31386130f021f1c18f843707be155ca8b8e751ebe441448e46138d961a1432d45e78d961d849ad87c90d0a19cc02991ec878f1f1436580b10afa179c3ef8815078e0ff422484150c26189ca61882b0de61a143bf910d0cde20ee22293488c270ff42b886cb0f3a13842ef882b0de61a143bf86bb221a1c7c1f784450c26142c327482b8eda1d3c3e3843707be247c48e87cf29de2d8c1df8351121d20563a78c2d14b22d94409c3bf06a2476c097840f07e348cc48843c781624d642be83f10c4e20041e38019004206ac7ee48018d960acc1a382ed05e2093c05c807501fe1fa61ea8454878f02c42be862729864d8c2f386cb0eda1d3c409873d0e864ad4a5a84e50f8e0f1c1ef43f181624d649b1857d0bce15c436583f1200a0fdc1fa86b30e7a1d0c1b2935b23a648e49f8947710010fc6058876d09c24d649b1857d0bce15c4365874f03560fc4159920f20f24ed439e87430de61c2c3f4864b08f220061ce8033009e019c30085dc87e306ac27085df26b2) (ReplayFast.packedGroup 6 0x2cba0cfc0af016206049078743202240143e08749069e1cf48cf87bf0afa4adc8f887bd22ae1ac43068627033e2d7c5298b2b17be2a74207843507f5067e159874f0d7e41ac4898911119a21440cf82f31ee208dca848b5d077e103c1bb42f395ea2ca431e8640833f288451485e914a1066637d9078830302c49b180af0f7e1d3c2be81812a2a0664311857b29de2444485819f015e1df43e082f3030202c42be936308ea0fcc95b87bd0e7a1a9c91c91d324a2472c98842f38e9e060405880af0f7e06642be95150c4615eca77890b12224d8c24a819f8d020bcc3e0819f09de064c1e344ef8afa17dc45b88a70f1e02bc3b6874f24ee1a7c95b92130fc209d42778b59074217947b1419f8f1e2d6c0cf8ae48af72bb45b18a57025e102c70c4495815e1df40589165030202c405787bf03321f042be862326c61b4c23a83f30e7a0d9495b865b24a24a9c93d44758efa0eb635987bc8333060405880af0f7e15f40cc862720c253e423a82f3075a0fdc1fa86b90f4111d65768bcd16c6295c054840b1a35066605880af03320f1e1fb83f50d6652da0ccc0b1015e1efc0d482f3078e06641d6c475016206a40c080af0e9e53bc4898911107e229c95b84ef077e2bd45608b5f16ba0eb4a1443c7816211d434d935903024d8c05791b50d661bdc1f9873d0cb50bce05890b1015d060605880af0f7e1db43a7857d23ba0d7482b83f50d5a064c23a83c7092a060417984ed04a20e7c8db83bb0b0e23f4964857b1821161e3a7857d0f1213bc33c877b09a50f1e23a80b106ba0fd40c99057057e1ae435691dd015e1efc3a7857d092a188c0c094bb05e609441cf91b7077613b41e3877b09de23f42bd8c1f165e4b7c612457b8f9e469c8f78ae489df4aaca6b8c02878f1e7418f8087078d13b635990a2892b02c482b86b306ba0fd48ee80af0f7e06a48da8495033306645974495815e02c482b86b3236a11d41ae83f523ba1d3c2be92b70f7a1cdc1798251073e46dc1dd84950d7e5494a6b449581624d8c8ee8275015e415c35991b506ba0fd40d4847514a62ba45958c1b082248b41d691be88eb1f0405743c78af6009423c882323da146c264924e875b2444477843528a22a6a0ccc0af0f7e2a8421a83c6830302c482b86b3015e1cdc3de40af816215f4057841703020eb45b281990db240147a0819314b25454097847516622f9424a8c1326b2404455180df029f10d40a74495825e0d443b6874f0ab60ebc9cd88fd11763fdc444858c88eb483c1b287490f860acc20b93630f3a12520ccc181075a2d941a883bf13f227d405880af082e1d3c2be8aef14b25454097840b1876384c1bc8c39109a4c3c2ad855918263024a838aa3086a2cc43e18198875b06044fc89f5016202bc20b876d0e9e15f43ae91dd02a6467c1ae90570f862cc457783f5057e309c36183250dca29641798251073e46dc18483bb086a2a8c0d090b9035219e48f68620873f046444b88b1028211541bdc07506990c268db844f11ba3dbc0e38e0085e70d741cd811925fd06060c080b1015e105c9b1876d0f3a1d3c2be87c306121b64159920f200a4ed47a0834f0e861d241b287b5092a0eb431082f326b206a430582370c2652ac840891f10a2229c276839f077e3fdc1bd941f0cf204bc2698a50873f15f44c1866b006622742328475073d13b63a78b5f09da294a1d6c6d90f6a064c159876d0e6a3dc411b83ad0eda1d3c48f891d10a20ebc5ad8a4f09db0efc097837a892b1b643da93b5044e0ce47b89003049e02cc96e85150a12512c37c924f00d612fc91b445fa38611521d6c3df072f2c8c3178b14861302c405781810f8615f420b93630eb21b440aa830907ee0fd435986b9057e1d0c3a48365072e18543104397a6b64fc43e34309816202bc20b81810afa54543e18199072e1b443ac936323a6055491c87910eda0eb41a787430e920c2431081a90c264dfc48f839f0bee19aca64950f025e384c2058ae2873f509ca8593108613064c05884170afa54543e18199072e1d643b6874f0e6a0e7c0d2861326fe247418483af9172156c302869f24210eb605880af082e06042be95150f8606641cb81550da21d649b191d324721e741f9907505460afc1cf862108be509c0d4874b0c2649749bf8921123e20fc1d783ad15810ebe45388590eda1d3c1df83511fee0ed43958679028e178c33985d90f010eb657a8a7523ae2d3a1cfc0b1082e15f4a8a87c303320e5c368875926b64d8c9f88735075a0e7c184c30915c90e7e3a7855b073d0eb63b683df26fe25bc30981a100650e7e0c98791123e247445c86050c661a7ca4192130342260c019430996b6293c1848b22872f2d7c5748a5316560c26205812f086e384a0ccc759082e4d8c368923902aa1e7415c90bd22be0d940cc862103524994183c6f920d219b4928807724fd0666368875923a648e428286bb0df241a433692570cb5060605880af082e4d8c2be875d23ba054c8cf835d20ae1f0ca5d83f520ea1ae415f8181060e066421b861312de068401991ed25fe11e43158251164244dc90184650efe12543484199815e02c420b91dd02a6467c1ae875d0f860fd483a90570d5a0afc2be936303020c1c2ad861b09d6064c15194bb0eda1d3c1cb86ef07be18ac490891d119a22e49cd86050c661a5c5ef949f0342)))) (q (q (ReplayFast.packedGroup 6 0x8943eb88810aa2290c0e986c1085a4dfc49088d111321b843ad86d1062d19263a88ff68aa3192421681d326fe247443486e10fae08941ab819b105201742a882a303360f9420088810c5e2b7440a822715e9205642a844f25f519264118a4f085a074c9bf891d10d220a43eb882315ca089436c8fe11046276c4ee881516b6221442a847b0b4e113c324920490ab0554427c25325f222120e9c84f0f86074a427c823109b1f0c60647d7815e1f5c4268a49085a4dfc48e8869044a0d5c0cd882900ba0f9458c8ae108020ce4a908b54909b02bc5f68823844a208c41ac61910573f843558fd89047089441187590e69208e3eb80af085a4dfc48e8869124223443708a49177e11fc414881515c22d548f586790e0a14dc5e947d7815e1f5a40ac6d1085a1db41ab83bf0ea210045eb8851114e0ddc8e08ff6901b504c1044801898616ca3ffc13d01011fb615782ec84c30e742ee422584c20ff4112869516c60ff420f8aed0fd30a9c80b88568f9b0abc37a833d06311f2605486c9200d1f1e3bf839c8f43034c2a6478d873a16c234ac76d0e9a1632112c7510449198e33d89068b77066c5da45578c32503a130c2610ea2198a130c42108460ff41308225085a0d5c3e18557054e16ea2abcabf14262b0c0cd939126fd09861fe876d085a0d5ca51855717ae229c42882610c321d6c33183bf06f21e2c09590ae8cc7108421183fd0f8616ec1538ac08b77215c370866284c30ff42108423015e1a541fe842d06ae1db45eb88a710a20efc7fb83770cf208dc83f422587fa1db4216835729462f5c453885910a249c405783bf1fee0de41bb878b076a0ecc13f810d02d212dc2dd82250bd61ffc45988ab106a200c130814d0dce540234acb4d0d2a2af23aec72f0c091d3e30c8b548e574e7430246ed83364b1234ac2a70dda215a331c6ed16a1163e3178a468b1b0d5c21686630f4616342c7468988022bda338c77f0df219c2340c077281519ce3bf84970bad19be344877f0de6125c33746498c924bea335c01d004a4dcca29405d8dde017232dc325243513be36990930cb600ca053c77f0bb5028e2688537211642fc38284f9051219e405380a309de0cac2438843274214c226bc5710f361dfc39684d70bad17ee36f85fa87b701d41ed465b88f2146a320c2a5064a0b52309c3bf2439179636587612571163e33188408b1b242c34e900920e1162633d825d16ad161e3a7884e8af70aac18444ef8df24c52269c77f09a50c5e18b8705092b14dc52243178d8219e4522864b0a6e119c18b447583362a5a239c6030f6e527a1f0c63b14890f1e33188410d3a0c221e2c15907a90e7e09081648613406c1f141818dc220320a7c6f70ef64e02058c6cd249902be057814f171a1efc5c7830b015e02c40a78b8d0f7e2e3c3b38791082e15f434d8a390302186c3e183c50bee2e042f283091672050c097839f187e483c1a788a48613105c34d835d06120fd40d48a7a878b02bc058814f171a1efc5c7898d132228e40c0861b0f862e24370841726c64d6434d803309ca1d9c3ce857d2a0e29ec1848b39028604bc1cf86d9241e3d041138b030876420448f889d29c6163a1cfcb7514722b2c830840b0152329a184cb891472105c3df8b8f0eba47748cf835d25fe2c0c56583f508760c941848251073d060605880af029e2e3420b9363131a26449ac869b0aee00ca0a7c14f0f1e02bc058874f078a2e0c1e38b39147204bc8ed8913122222240c08b8108e62dec3e0841517122b2ca3886bf256e2c0c5c382a507c111ce5bd87c109b62e2435f906b121622dc93b819309da0fda1e3c0af078a2e0c058874f233e104c1ae8acb07ea47bc0c9890b116e4e6c5bd43c5829e02bc51c83c51672476c4898911119a229c95b8b870ed2546c17943c5815e053c058874f233e104c82b8acb0d6647bc8da8b810ed6547c179c7c11711053e0578b8f06161d9c0578991131a02c43a7814f167228e4207812f0f4a244444481811702541c53d863b16f506063a7939e829f47748cf841306ba2c0c56583f514721bbc36384110352210421d8a7a815f02c405787bf03020bcc60f814f08262d8c1df874f06a20ff452b812f06f22154482941f0f823092179d2b7015d060605792b701621f043c7814f082a104c1fe874f29de244c48888cd114e0bcc5ae8b5f030219eca38946a85e721443a783bf06a250ac1bc863d025e29420c0cb5d16be542457a414f816202bc3df874f0afa0604802919f0326053c1798c1116c61e4c2ad95150c46295c0978c41290a22ec9cd8be285e7053c05780b10302483c3a187c106ca1d241a7873d233e401415993630f7e1db43ce857d0c464adc8f887bd0d4e1ac436e93b505e606941e283c708e60d1422983db24da227486694fb006511ce17880b900ee01d410f87e8878f1a9c9da86b10e920f1c1a2845307b649b4866803308e6411423243c78d621a9c24f82f1016a0f1a1e2c78f0e9e1a0445483c50d7e41ac4888889241a235a1e3c7490e860f6c12783d508aa07fc2f0904529250bce0d882f3011e0bc20cfc6a7033d0bce3a7832305e6535484483bf29150bce6068a9d0c622f7a0cfd2ad0a4613042a94199877e45da0a7c0b10302467c8029363015e1efc2be90112a2a067c4f889ed14ae2d8c5508be3212e04bc0cc9157029e) (q (ReplayFast.packedGroup 6 0x1efc30184eb0476037c5758a5523a218944774fc388f616ca2adc6e920e508ee11d8b6123ba2cb47e1855b153d3f0e11d8b6123ba2cb48cb86b306ba3d8c6078b8b086e30ac8518c05059f18a45f0423b859e2a7c11d8c2b08722e2a11dcbe10f823f0c1678a9f171610d459686fb04760c64190925b012a11241fb423b81be095c1678a9f047630a46118b8b086a2cb4371875515d6103436391f10eca1df43bd8c05183a41cc99588c89f870b3c54f82b9165a156e21a8b8a859f08ec6148755059e0d3c5c5855b18561a7c06f8ff515d51a7e4f589e92696303c06f8aeb18521b1c3c7891312220ebc8f292b71839156e1678be113d627a42ad862f181d156e0d4890c883b139423242cf93d627a41679347181d0b3e5c5823b1852037c5758ff512261b1c3c782cf20ca0ebe2b08c050e5e51c4596902317c10b3e1a8823b1852037c5758a551fea24443aa878f23ca30741678773256e30aa167c78f01be2bac7fa89110eaa0d448f28c1d121622dc36382cf0d3e4adc3028c2b032610dc9138b2c84771efc615823b165a10dc5c5423b8f7e30ac20b936301be2bac4f589e922f2457c85e8b8b16c21cf41b28439153e06940d48a550066102c11d8bcb20c202a468d86210da211ec8e9423b969a037e06f8c2904762e2c3df8c2b087242ec54f423b81be30a420e8759233e2d843df87c3171630ac61183510ee6420c490891d11a23f0c1d78bcb0ab6037c614908f083a3f0c8cf8b610eb21f0c61187bf18562e2c3b99083123a0acc80180a1124222641278351075e2f2c37088d10d82092411d4fc3832640122adc323113a2f821fdca9f0c66303a1d7c8810e6a2fd46078757075d08ee5f084d10475037e2ad8a9f01be42bc60740dfa33e2d8452a840f1716156c54f87551f86308c20a90bf030230ac84f935929122cb406f83fb17c142fe20a8439086a30ac5969489213d3f0e7e187c118553f0e5f0855b1f85421637d90d68ab729545c5855b2022303a2add065233e2d841a8840f0eaa1e3c4f589e92696303c3d28913122223345f08629180a51c495b8b2d183a10548f28979210a156c33c910f17e942ee808905ea15f18c45f0509fa41e1d0c3e087bf18522e2c8cf8b6114aa103c8428a9f1796308c5f0854b0a6e3e9421a91f1165942165e587bf185229548cf8b61081e1f0461190110c4a2f842a594d8a0eb2a7c31d8be0a0d3181426d8be0a0cb4114615505f981e41163178be0a0731dcc5c5501b8f364fd21bec23702560df23f0d01b0f451ea61ab878f0fc21ea281bc20b012a083a1c7c761072a0e3c1cd501ba1aa0fa280bd28f0f794056379935e8ff71b3c3fd500f8f2a549a803c22b05813ffe0ca83e897cf1da499a4aa597ce18c455241278402049a7fecb13086a2de257ec43915f93fee0bf85da9fef3f8c8504ff38d8e10dc20888409fdb2e740e98b7c959b10145664fe5854e23121f3c42f07cd3f0e31d8a9e9f6b102452a4f9d94aa1ee45964f77a1422e2a586cb07085a2c32080c1012509150e25a80ef0a853dc62168b8a9ec7104c9914f5d880e24622c6c7730b193d0621b880e9d5f1cdc8f84e9389c2185273ac51f0c4d1ee637782ab086210243dc8b5699370eb48cb4c8188260fd263dc6f506821c7a63cc7690d7e19ec99c4c758d7e508c998906a98e702548a04c6d812a06ba635c34729d1319e8a8828705121e22009d22900253196211932098bf1d7c3264c4f8b321492620c029005a06da61fc80710624aba16fc2df26d530ee0c2903e98730d9483b40b189c202c2618c471036130be05e91d1057e0fe25f5c71127d9204e3668813244d2f5e05486cb0ec21a14325864d08ce08dc8074bc1a0be04da5dfc10d2775236626a88d896af1d4ca6f4b51838a4c225a6c6d327e12bde15e90f09587019c64d47d78d961f5a2aec41f0ab91cb63cd872c957f1e5c90342cf8eaa0b3a4f8c3d113e11fb619c87ec957b1b647f04a978d0a443a523d4a101f6083a4fbc8a521de5422445c357111622924f9c4c70a9922ee3bd94728d4322ec46088f110e21a841f449f185320e4a4eec22f04e9275e36b890487d710ac1f5498f8da24d6a4c6c24d05d9260e342864e81471b8c051495580f246a2487d1d1017a139c7f5490588424a72477c0a91a41237686a88a491b70d5c21591b891af10a457c48bf91ca1c12459c7990efa1d2c2f090531163060c455d2e902b922a62338679228922961ab9110913b1b0485f4889856209b243fc75f26ed21563a185da905302bc5fb47ff8dc21c123f4c6c115b51f5e379947c844b23f447d87cf1fc6498a0e9c1d30f6e08943b1c6ff0f891a560b793a48aa3012402383b889ef1c14a1e84f687bf1d8c2d585af08fa1ffa11dc5370e0a13dc33c943a844b1fa434a840914a61fa41128695081208ea112c7d70fd21a5420485510e9a08943b68a4f14320f7c51082af0d9e1e6ca5843df87be017448e81930f9e3f7c8998a4290471b14a1c47e983a61fa46124815818a05246ad47e98eda10b40e987e915da1b3c40a891f10a224844668347044a0d5c52b8823165e0abca9082ed16c608dc1df875108020dda411c35724e210045b191eb0cf21a144bc8c1e902b405c84047e983a6295c20287e88faf02bc0e98bf71492102434a4551880e1a52269c4d317e10c5e358852283a7) (ReplayFast.packedGroup 6 0x1bbc390455b8d8e10443d144fd8856473a27cc1c51a250fee06b917123c10b3e36c8c6484b71b04372832527c20b52129c25b1852037c3df8c2a81bf037c5d78f71059e303c12983fb227e2fd21fdc25b1852094c1678c0f0c360fec3ab84f887f70b3c607825b1852094c30d83fb09f3275c5b043fb859e303c12d8c2904a60fec39a83fd09f230ac06f8baf06a61a5ca888c0487f70b3c607825309c2096c614861b12a5094e1298c2304b613f2129cbcb0d8213e461586e114aa0fec44d80df175e156c57582530e4e10045b087b9282e2f82129c2cf181e096c61484230db24c845fa80df175e0a8c1558b2d06720bc45f0853704a51c9e27c8c2b01be1dbc5d7455b89f230ac3708a5501be2ebc15384050edd13e612d84f88ab30d4c3aa830884b7096c57586c714aa037c5d784090f4e156459680df175e2954204888a8ab3096c57586c701be2ebc153872714aa10241678c0f0f2a47c4a3892b70eca30145c58c1d0c7a156c3d187a9122615645f08bf50dd244fc9898bca8ab7037c5d782cf181e1c9c5c592b7183a51c460291f10e6e096c57586c7054e2954204875317ea44fc5e587a71226242c41c88cd20123fc486982370c9a2f8433c890689eb1dd42ad425b8e4e295406f8baf08121fd449187a71226233454b8b2d055e47c43bd823b089a13d436790dd067a096a27ac23b04ae47c43bd8c1d28e230143b28c2309ea41cc5f04a9794aa037c5d784090fea222c3d349238e4e295406f8baf08120b3c60789230df62cb489f8bf511162d5a491c727059e303c49194891659248e1678c0f0e4e295406f8baf081244fc5c591b517ea10a47f78c048feb1c9c35f87f49117242c80489228feb1f0461147d18ec21e6c27394548ee31d843cd85710efa516234bc5590ee2528a301c777111513f63e18c28859f419416784f98f7e30a227ac6e317c10b3e06f8baf09ea0b3c5b084030eaa0d4c52a819b0fea0fec3e880df175e0fa435182ab208a18145968c2b0ac251c460244f595d629545c580df175e066c3638407054e2a7c46242cf89ea0b3c5e544f594aa037c5d78409083e1e7c3018ff90aba188c5c58b2d08523ea2167c72701be2ebc7da86c501be2ebc27a87a312160b3c6029471256e2cb45f08c1d0c7a403a27ac0df175e0fec3e887250dda29521f3c2ab07cd094e1fd889b014213ac27a846704a60fec44d80a109fa055461486c509f113f61fd889b014213d423384fd09f313e42688be089fb1af436286c918522bac3ac82e30ca5094e2be86270eb21b448a287b30ca61a5c54b825309f91a5e081902e89fb29545b0812f01be2ebc200857d152e393405c8075028a385227ac4fd0d2e13d2726c57d14aa037c5d7802b004e4dc40a18b61080204bc70a4a9794aa037c5d78aeb017e490433a80bd23a2101403a8ef5004e3aac0a081b91c291ee623388848edf215c5c5472794aa30ac39386c517961b1c5758e5716c23934611876f165a529482f476f81be2ebc20183530e4e1b145e58e4d184630ac93887b90ede2fd454b8c1c9caf037c5d78ff90aba3e745fa472781be2ebc7da87269c433fdc48547279856037c5d78f711856037c5d787270d3a2e2c8388a9f90e2245c3d3472798562a7c4858fe320724202390ce210e421c9c9374721a1021c847104e4d98562e2c37086bf01be2ebc2168773210224743e78a9f94aa037c97a8bae91df10b454c43fb81be2ebc4778c291f6a0fea491c8a517150fee1fd8c2311de30a435f930c91df1efc61580df175e3dc43df8c2b07f6308c4919039210521be35f87a2907b1dcc98d43fb8f8630a43e08c2b124621bc06f8baf17160d5c3b9842d1f6a4c6a1d7c83912261e9a11dc2af2109037e1d783fb23c620f45b083af07f642f45968b8b183a097496d82750476037c57588ef1ea127ae3b0844504da0a441ca48ef8816295241ec3af07f642f406f89eb13d20fd41ae869fa5b60fd41fb873d0e860d9435686b3057e474c9af845b0065196e1b182bd20ed0fee2098b61082e30a406f8aeb1fea242c7f18913107229541fe83af04760fec59684490896196c61187c11eee30aa32dc2a5064a486432d8e9e87f70ebc15c9077069e2e2c2098b61082e30a406f8aeb1fea244442c823b08920fec3e286fb0632095c34f8a9f219e46d4602469f875e0ae483b834f1716104c5b0841718521d5434f43fb889611241d782b920ee0d3c5c5841316c2105c61480df15d63fd44888859047627ac4f486f50f820c6461582570ee60ee40a3890d04160fea32dc1bb1db50ebe32d8c2b075e303c0d490748cb71f044778e4d16c21efc6148b2d18460ebc60781a9153e08ec06f8aeb17c2196c41e8ff49c9b0ebc6078a5501be2bac3df8c29082206a454f823b232e104c35991b5171642ac98e8c0491df47741d78c0f28e2301437d82b914aa06a454f823b01be2bac5b0840b171642ac0a48e6708920c7418c88a126d630141d78c0f03522a7c11d80df15d62e2c8558149197e395c1648e4c875f411461586030326037c57587bf185223bc5e5902308262d847fa8913121622dc3df8c2901be2bac3638793075e41a2811c7bf1852037c5758a55082208ec4f589e926c63ea4311875f20460d748ee919717162cb48ce902b183a09d48df50238ebe4d8c06f86d30906474a477d0451856))) (q (ReplayFast.packedGroup 6 0x33bc682837105fe248a00ec2fb0a5601b4039896509d6153c4b1801700de036c01e801d00864adc24e894d09e2149c64942fb92ca0bec4bf806d00e613ac2a7801700de036c01f8531060635241b983711b4e111c6d0430385f614c44b2898f13f61b144bf87550f1e01b403984eb0a9e208c1808303113a20bc485906a913b25fc01f8c3d18c20dcc2248c70904725944c789fb0d8a01b403984eb0a9e25fc80e89a91262103c20a8fa48a6325944c789fb12fe1d543c786f100da01cc275854f002e01bc06d804118a6361c899891310460c0c79b42fb80da01cc4b284eb0a9e005c03780db008214dc17c82fb18a631546c38f370d820c04181889d105e238217dc01700da01bc06d897f007e00f402082fb1a9214c41758e15089e0db47054531889238741808e0285f725fc1b9837105f63e5401e8d0f131e112c49981c51dd50bee01e8041088e113c17542f98d8225fc3c7875520d614dc36086f109a201b4039896509d6153c4b1801700de036c00d80711226242c44f88d10e121c1433c82fb0a6230d4243882f11760be41378d8c85f714dc360806f003601c417d82ff105e09b462b49838d72147a4bdc6bf29a525e6214901c92d70dc476049678ac218124b2c7c112c700644fa495f838a06e4665494f84da4ea24a6cfb51b6a149c6d946a58f261a924a2ce011a02071476d4019931e00644f648e98082010c9ad86510d7a45f23cfc37306e2342a34bc761200117961a992708613182c0db40b188621a5a00cc0190dfe1e7c854401993ca02c43628b6100de0c2400c88e920e225ec4e88965129e10343b386ef108210dc4c4406380de25aa00cc0b109d6018c00c8017003a41c42f24309861224a60218884861300f4020830907fa23b2184cb6111d20c24377892901621b1442087670ee62652474c75512f50c2649480b100de257c3aa86cf0d8a00f402088e9068e25144b082ef06a60a8c18449298d9e02c43628b6100de00f40208983129a10c44af840306a64bcc1a3890b05de22dc80482a30d7224a46ed83e912ce064c4a8c56b0c292536037803d008225344748960929b10dc4ce898481632d844c3899f016241c44d840b192c6253c4a680b112a1258e4bc89830162258c218899d1335258e0378962933b00f402088e8930701bc01e804112ca10c4474899c92f32efc0378041008641c44b2864f130619e44e6909d124223344bc89888163185c058499f96c201044da49518c5e254234bc2ab0d2d261e5b08041130e267c4dac9cf023626d24b1c9630c5e259a4cfd071136d266e4cd862f133d26de3b089df1361261e5b0898700de010402189b712fe3fd4488890b114e3f8c32490a10cf219544b249b793a227044db498796c226244d989870c6a2754a4689db29b925ee838897aa10300fc0208761082640024c1c0410086260a5dfc6cd0d9e252a4efc04100861b4c32947078dc21c1a4e3c047177d01be03789df138d41d618e9063047d41ce2d8856b0c49037e023914880df037c03749df80de1edc4c790710f892706036803d008601cc4e0862f13be185c27093cd0a39276e30b862f13b541c602080430ebe3abe365865280df27a44fa806f0e8247c2037ceaf00de00fc02180730b6251c42ff4e8d8f8227ea672cde719ca06fc746506983de3542832c7370e8216ca82fc7490b6131762588c5ca08b37a4a218e8e9ba3329c6f081bb1ba138360bb8e0ca0731df493449e9938e27a25a4c6c71691263e3ac898e8643014402686b90d620c82817c0fb29a140ae20a81aea047025c35d501781fa12ec9ea849ca01f0bfc1954ff7a48e1d841c64fef8b2a168c3a54e938c4e3a4c3114fb58a5e14ac7e34f9d830a0882404c80902953dde25390c29ee312ac8614f6389521f7279ac29f218d3aae2e087dc8d2b045434a48ad810a22b25dfc169177d161625485849caf101c3d14e4d831a08826d5c0ff044133ee3d9862699030c044564c7983125032632d3e7204117ae2ce86228483131c9d941318bd602bc2f74011903a20943fc817305060dc40988011048130ae102917098531c1c843886e96930a9c18448d791ae2d225b9cb95167a100c5b94c23850e03c419a4c1d86a6100c1bb4c0f86de0dc479a4c0592aa2fd62638552975f2ebc1294be18ec252ec9014bcb81d605c40e28214975f02bc5fc4b8b898e18020dac4c703692d8605780de938f02bc4e34b578ad2429a596c6c50e9a19ec9979132960f06cc0d7856b005244e2575c74d18f12a7e3be857112a52a5e03580670bfd29c62bb900d22952956207886e80bf12f402f928a924733ec687829104d922561ae8f62818b031444a892292a7013c02985e092472a74613863b17bd226e3a190f4912b2eb40d4934d13ca4d2a3dcc33905dd03163dc8bad153a1fd42c1947122ae4adc59580c517e6222e0578252818b2f7c06281ad035644fc44584351711222e5e4854b17be36bc2938dad073a36ac2788c91250a511403a8d7903c605746ad47f597be2a7431b8c028f732eb43d4c1a925961d0c3a490168473014c11c47a781f21dd634084548edf1dbc21c843714e11dbe583843b14fd1d5e1ae8c808e6b105c39a873d07e51c9e36c87b48e433ea469081cb1c3d160e7f586b12369123e7d68e190b063eea065c39d0bb1018603087db112a1fbc065848e8d2f) (q (ReplayFast.packedGroup 6 0x1d643e183690f7e1e5c1f983f706ca324c80191d3247211ec4fc8033012a11c40d2866d047e2bbc52c840b11ab32545e88b79150e23545894c95815233fc6898cf705fa2cc2649d28527b61dd2643cde3039232a263ace131c0e0e946fb4c71877e1db43c548e38cc2499a46ac435064a3dba3aec6c30f260a9437283250e12238c45c875d11a9318e20b883518ad096e152825a98c3426c1364c578f7e2eba62ac07d237530fe14c829f0731259611b839891af1a1426c4801900216ba444c8d7085a10dc5794809855e22222f7c29b052e0baa16dc39506be09b210bc10305b64fb410b406f82de17bc883806e8fdf1aac358850927da5112006c41312c9002e13d8c3f0fde031c005800d101117e60c485a10bf1314e29580cc987b12ec1e64c358e660f9260ec19b127d2f8626a906722652efe2648554875f1b1420883af1fe12e8610f821d01012dbe19292ba91b31e4c46c4b0d89be1192583c13f005a0952538c02f006211944cc814094ab1b4c3ce86bb20860afc5a6803293ff34b467e86571a7127f604781ae8b8300d401c8ced19e2170465b454f8982153a1f3c40907cd27ee0f6816d074e25cc9df903c836b0ea491d4017802e06d234fc0170d3d1dc600b87708fa3005c3e84239802e08e24fac01723f127b600b8b0693d3005c5384813802e204a1efc01707bd279600b947689af005c26b44ef802e13ba4efc017259d276e00b900c93ab005c89c49d3802e541a4e8c0172521273e00b91ec939b005c9a549c1802e42620afc01702bd11a600b84688757005c1d549bd802e4d124dcc0172339243600b890c936f005c92a49b5802e3e124d9c017226d26c600b8efc935f005c86649ad802e43624d5c01721c126a600b8f72933f005c7ee499d802e425a4cdc0172125266600b90a49237005c48d4997802e40b2019c0170065020600b8080932b1e743cd81b2932705bc755498f802e1b3c97b49899a0e3e342788f86858f0b2c1638c86930f0b2c1638cee91f72c3421b843116dd13a604e84e885bf192416f88fa930b1e64a60497f84c64a7a4bbc7410e8a1cec4e949758df61bdc137497382da052a3d3c0fb0f4d000e0e38002928f012c4a3404189660102246c18d091925c60c48ff68b0b012c2c2496586ba2f822acc4030ab1226e3a4889a92c702bc7f643a381360e8a4b0c755183925763638e5692b71d5452a49598e9a31d2301c4290c05018e3b0806284f30c44817423d84f208f24a7c761236d0c7e3b0831e872b1d841ca439b8ec20e6a4a6c20126a11a661a38415225913ee34c84fa833f1ac40cf494b8e6e49724a4c751203d23de3b091748fcb1d5447b42df8ea24c3a056c7512425006601d8efe801f1b04a0b400987220b7a002c4f100121f940568005001e00624a3c0f31eed03260fc8169021a17140648ba0927f102487149339c4244ca498c40911b50f9e0ca83e6918f231c4fc492983ca07dc720492784f645848074923935e26640e989fc91d3074c49e48e189c242d2463c93f113b18ec4df488f82f205dc3c5482f8e6e17721d1c017057a0e8a1ccc7610731208e4458a8c8fe31fc469784a91a511fc625384b31a5512962918521098203f42a9448da15a17fa237c1891fde3fda008c173038a004482d40c98fe2223c064800f0919115e22b84a508dd1f5601a80e30f951bc62d0818929291af63ce835d268114c603c80770d210ece01b80351939053e45388590eda0efc32483b30cf2053a24fc30105fe3d7a1bacd9b1b220bf46d843038672482411f887b093d0b4636182a5064a0b4217dc02b005e06da17cc6db056a02cc17742d5812a053689f81b680e32a8c53d842d150501be0b7814c80c7106c800404385720c62020c1750b7e07e40989107118d00fe1d393c0803300ec27884ad22f5005e01f8063135600fc037806312c2010c00b88851292010495f86cb13520c9437287610ca219e400c874d2111018e00b8043110a005c0208043257e018c00c80170ec201c44ef89471296256c0398409124d01ce45290d51fd101c60398019080e018c16a88e305f20bec4528871122e01c43d142fb8d96264a17cc0170ec21b9419288e885ab006443487cf114a1e8c3a6899480e7005c02080430d7a4afa038c01900db1d34129403fa102005a01ecd73060a3b2a00dcd431bea0c147004019802e4204036898f003626e40378977135a0aac4cb803d114a21b441c803f12ba006416a89328033263c036803f0032257201fc03f002d00664c7806f12ee00644ff83251d1900f64c789ad00da00f402083fd05d62574202893280db005c4948323131e006c4dc806f12ee005c4ae9081135a265c49982a5080a0b543ea88a4807f107c9c74017802e26cc00dc041023627a200bc9bd12c600fc0378965002e25cc29b86e3131e25dc362897f003601c48ff891311a21c1433c894e807f01bc4b2801712e614dc3718971131e01bc4bb8b2d12e9005e00b82f8803b14bc7c5401792ca005c29b89e4802f01b44b2806f00e200741a6807309d6153c00b80db12fe00f401f83250a620b2417d8c94807f1b24152806d12ca01bc038801d069a1bc4268807309d6153c4bf898f007e01046318e031e4a31841ba837311aa4c4c47189130e121e8c4fd42f9803a25944c7895905f2257217dc06f007e00f400d8041195a) (ReplayFast.packedGroup 6 0x19e444c914508ce003c5ec43b582de105c0aa861910990cfe23d832780d201dc19f8033034a49fa0b7c16f0f860c9c5ef42a985720aa2193c62f04b10ab61fa83f7055a1d0c3599430855b42f4802869e82df096420b888102de18bc5de416f8a5a1a5439282590dc2094c26a86c10c5e05bc279892126fe4284193867b06b223943ff416f84b2094c3b3862f0a5a1a542b087250afa14f429f816f1206248485082ad064f2c5415c82a917b90ab633d941f0c921e1c1e083c312fa26043ee416f84b2094c3b3862f0d8214b434a85670aca1584399872f0e4a1b842c7857d1132234446c82a308ae2f740b78b150553105c0aa861926c622043ac86d10f3a268c85e86f923a61aec238930282df14fc29e86c10ece10dc850891f10b2229c2a8816f055219fc193870685530aa415684fb007640620b7c3c3076a05bc3c5445791a2233444c853f0d82542433d94230cb24b4c13d941d111a224c441884908ae0cac05492248a5b14b412c469584b214b420b88810f862b74a668add04b2094c2c78417110215f43ac86d10ea20d441df86330c5618bc5de84d50d8214f434a8b15134642f49b191d30326119c30288bd113248940548b688d2b1d9c21b9389123e247442c88a711720ed43c5869525892b7612c8417110218bc5de8259082e1b8431784d509e622f449092c52142064c85e8b148b1f094c20b81550c32293c3e182590b1e105c4408a4304b21b8420b81550c32293c44087c309aa2b749bf8921191e13ca56ec417147224bc44087590da209649b18add0872268c8af90bd1412474c1b281a508f600ca64ec1c10386327266fccdf1ba13e1e7178e8503be35b2005c2ff00153e160ee8f779eee07cc8344f779ac607e47144d8397ba2e6458a860316f50b362de852717a90b1e1638d9319160b346c14013802602aa064c52f01913dce0e982529ebf11dc0194f3997563bfe12e89589d973b2c1ae8a3a9d971d0c76591f1147210a45104efd897e0e749274a37a56e1a4251ac99b0a3d28ce5198a350c5228da765ca39085a2962760c9a30d9e1b643e24be7883e268a470c61711c110760db841d006522a633d8be689e71b04468889909e622a43824eab9336410a746c2af1c41395e33d82649c431b5435d483da0123f8c1ab842d1079215e370885680db01b43d243838ec20e0a55fc6f9157d215e153840710ad381e8f490a09c0315a42f985b0802f013400b40c981c603226fac4b705161e140034ddb84560952037c11509661a54057806e9b670a2c01b8173254536860ba817902f6377a6cdc51525093646974933a9b0f2e241df825286f701ec1bd4d859e723e6c1b88e1e99db374c74281c519a126ee0148cec91ab23544dd4d43846209c2697d1d1021134ae6bd8ed105fe3b7a694c07d027e2002686ca4d199718ac5274ad586a6332a4ddc9bb15a933de0df81bb1bc533d610e8190992b021c64a4cf1a06e06da23ac19d141211d4541419d833a28ec0cb8ba4833b06540ce8a4e99db009c1b34ccb86a22daa65dc05105260202567c353159d32de043874b192b46540db4b178dca1b8c36f8b16990f2d6c3158b5889f313e46708ef30396378a27cc4f9038e321a649cb2b0a6e2c52647ca53092b12545214add947210dc5104aa98a6e2b72038c07108662aa263ac53717a1318e4448b36869b01e403f834c98af2eb41eec3dd172d0b1e1638d850592323a352c4050d492f465bd842d17c92de65c3842d18412aa65c7842b1765299e5338af1087629ca533c4370872299a4ddcaa9086e2b1a46ac8d513752bee57d8bb3171e10a45984afb95f62c2c21b8b6a95f710c42168b02954f2bc455383ff15f52c4e87d8b1296d318bc56e4b41a7fe500c0db4b13a1ee304a352c2a70d921a92567cb4106a22da24ddcacf08522ad246ac431085a2a9a27cc4f91c251d762b889848b7313943e84355873a4392132c76b1196229c90686590b721e1a12cc25904ca1efc5b2835518c61efc8ee87c30eae467c0c98c2716622bbc60984d511aa1d721aacbd10f860d52332c36503420fd21aac41706aa4d8c63187bf02a6415c3ab87af03422c4c15f86b90ec226ec310803313720c7c23d864b26ba11943328aa5897e1a421aac3550f861efc55287bf18c62de41aa8c5717a247748cf862104a62cc45518aef086a162461086bd0c5a302262bc2650f7e054c5b2435598c60d525e8c7bf04ca2d925bcc4171102315a589c881175d2a1e5e788d58a6e2f9232fc2b32005099620b87590da20da43df936318ae220412988d5089e114c132900513460d14630928514b22e3c1df865f1a163d247c98ee7038a0ec463a93751cb9197e1b483bf0cbe2a1c6868cdd0762071c65d937519492a1e0e581c91bbe3ba49ba83b11c75197e67a81c91d99165e68781c91dd509963df89f9082e4d8c368875906d248e462b88d50f860a54326902723a611ec0aa859718c61efc3cb865f0e960d9401982bf07ee11c40d286611136099232fc41726c61b443ac83692472315c46a87c3052a193481391d308f6318c3df87970e86197c3bf83f508e200cc0d0826491ab1b4420b8c5711024d8c3ac87c306d21efc54382b305720afc8e9847b11aa0fd41b289f9006523563ac93630da23184830936313f22bbc52c80330816068446a4a878da2105c62b888126c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ba6dace031ed20dc479247e98d7e1b0c3f44d8b9dd60dc47624d5d8eaa21ba1b9cf2d1c160dcc7ca4d55809601240228d8a813f094c04f867b17ba14dc5e34d4989964302655c75f256e41942d987bd0ad21a9c5ff864a985345142658c28879f00dc01d8035195503ce07983ce95b707840ef8dae88bb11746dd816d1bbd220e64f83dd0e9e0d4c19282ab1552220c56d87510fc12b265548ac89a07012c0238e78993f1bfca664adf83d2078c73b48ff84ee09cc13f469595be340a079c0f101e50f3e07980f501da338a09bc8ff20aa2afc09b870319c63bac72080ed079e19f44e34281806e00e401a8c9e826f3b247788ee51bd60dc414040058afa411c34a81370e063c246718e4101da001204fc6ff07ba53343a88787120623f446887cf25a6027c60f4137a0aa03cc09b8ed68d2b411c7728f0d19d2391c34a800494ab29547c04d41a56e1d7c32a865317fe1a9c8da4a559f8a1c0c7df48ffa0aa2afc76f88ff19b522e652a88b8829f053c4354aaf852e0f52142caaf0509186e30d8db89a6734cc7cc8e7107523d6a699cd331cc60e947294d33874e0ec47a54d27874e0ec47a64d25874e0ec4766492192423dda559c7331bca3b7c78d82891565342647a8cc183ce36da65ccbcb1eed324e1a6837b0bfd322e0f68e828cdb03dc046866c979707745e54c879dc61c0c7904c5d90fe4daa558c047156130a6348829928d924a66ae89291ce12f2e0f18e30928f1c0c4a38fd2802b005472c48d981e223625e0d2b70df6458a55fcabf1bc92ef61d28e368e671ccc46c4b6983ba38aa5a6c77d256e2d320b5c17102d52d361ce85e094ab079c52a4afd9c0a3a8c087c10f1e451cce07a873288b3025422c4adf9a4e1c0c6924005a0aa15f44e3800502da377c2ce8eee800b15f44e386ff000a152c6f2859d1e31252656f8948826f336c76e8e39208e04dc76f48ff8a6603bc47f4adf895a12d47c44add85060a2c7944abf9bba1c0c6f549259bfa1c0c70843cfa0aa37947628371079d1f563ea87eb12492ace82389c71c812ac602480451aa50a1679782851f3d2abe141828b1e7923e647c8e4906e63972555c3711c6923e61b783711c95038e12884b880af015c07188f894ab078c6aa49fb938e27ec0228d5c93f700dc9d649939b4238323f3c085152911760b9817102d238ea22bc45d08ad15467018f8f1f063da42a88e58836b06d4701413782da0012055c177026e1ff43f3897d015602146dc8db51aba0a2c62e497d9a6634942a88cc092933e3c2588f828aa30a2c2a849219f0a3e1c0f281e11a9d06d67b48e59036a3d0a071c0e301de366247ccca3191634246828cb901d223e2079c92101d603cc682492199b603bc76f40e581ca35cc0718cda91eb23d46bd4015802a3da41d38f7c8acb3e3c2b28f8a91ff3b7c7728e3911f312d44e348f592523c020b5c17702d636f2471c04d01ee020246cc8ff11ea366245ec9850f2e1f1245ccd7303f238e2072c0eb01ca322a44dc6bf0e9a30a2449c35f06c211a44e88464911b37946e181df1a91220e56c853715bd213635c84648fff2acc5588aaf0e9e2cb455543cf82e64b5c1e74759857644ec18d474f8dfe324c588473381ce35ea25cc05309720202392c02702c11c1e3bf844c8d3f05c410a469581e203d478d428199d203b4140450f81ce03b464242819d92391c67482810592143c4e34463a30e126c23185b28cdb47c406d465f808e264a30dc1df03ca39da2c7c17117822f2a2b2c04b1ee1154625889c68a7b0bf41808d408a5b040c2aa4505822a27ea27dc17325b204da279cc8716c9134e02480451ae1117e22f8f6b05023cba22fc283050e3c9a13fc45f04fe0a2413d8f4e84ff117c79f827f1ed9117e13e828b050e3d1a22ec27f05163b3222bced504fa3bc21e1c36f06e63caa193c28b28910c1e11c84cb231900fe0b483a7007e05be9df83c8818b4784019402f882e09640aa816f005e186c0628b6117da18cc54642a98eb21b449339144818b105c0aa802f0c3605bc3df80c500d6013c02980670c02176458940c5882e19940aa802f26c61d643e186d1018a266c7559005241e06943a4803329ea11e44719144818b19945a691d30a0a295401986b3034a0fda017c16f082e05543e183d7005e0c9c15480c5060d0f061b2889a864f404431042a9855205bc3ac86d104b20c9c1298b6116aa2c645be89490cf219ec26943b588762bf219fccdf039223e2017c4170da21d649b1802f02de4ad401281550c42105c4ef402f82de105c0aa8621082e4d8c0b782a904b20f5c0d486d10eb200bc19f907f04aa4f4422f433f8f8619e4062815504a62d845be874f12922c62017c6d10eb24ad401791d3284e48e43e1837b0c0205742ec9386864f4e1c12c42a982de105c3e186d10f3a0ae485e9363064e0c1c0d489a305510c9e20b915f06ca4d8c85e82b902aa1d643e186d10f3a0cfc5a691d32472141435d86f90cda0c9c928433f882e457c1b2874926c642f40aa87590f861b4419c83030cbe013404a85150a1200cc8a28abf1dfa53d2183c41702de18840aa42a98eb21b448e99239256a117418386ba82df105c3ac87c30da222049b1816f1346457c85e82a923a649441b2846d067d05be1da816f082e22040aa861904b2094c5ad8bc317062c8c85089491242) (ReplayFast.packedGroup 6 0xc8c3f487010416083c81b8279190e05ac0ea85e315fa13e42cc862503461074111809f1a66110443a886110621c9473d85971cf2115c1e447259f723ebc7358c591ea5096e02b86ff12fe004c0c692a908a2114ca2684c30f7e096c31f8d40803b00746cc425b84c64aa48c284c31cee063411c848d026e164431287a904b6064c0938bc104e6321c39284ab1a6603245538e79064a2ada392c7e90dfe094c64f874f18ae1d44155840106a6220c3f091351719096e30a86ab228d04de37f8caa80af39dc13186ff12fe15f400983fd089604dc2cc87b30c4a109c3d4844708924adc5ff870100ae013c50389f480af4adc3d4825b22862f041398285092a288402b8d33099f0c9450a428584fe2ac407992b7079e0a1497388b9087e1c0c7088d33111a521c433443f95be4e52142c27f150a34cc0308d0514c60c94534425b8f5242dc06e8a02826f098c22583fd1cee1bfc4bf80130f7e111c2248427256e2ffc09b8b67256e096c8a18bc104e60a0652a8df303d22a147eb84cf1f1904de95b870107ae098c2be872507de37f40ea80f30f6e52840b58a5505ee0b9421f887710e6206c1408215026d0a06140816b1be6381414289471465096e85b865b10660374490825a8e4b42dc106820b01b6060c3924a2588aa24848688279005234cc14a8373144929de0dc81c519a5280e32d8921150a096e1368d3314ee280c534825b14c528ce5198d0f1c4600446984e4b9c963532702cd07038a381276ac99b1ebe38aa062d3630cca0312768cf191f6e07246984ecd8392341a764c5051ef13b161828f449d4307047474e9188d2413a70dc44d1a860e52544d36300652a1654285371511002e1d4800a9c17062494446958df6528201dc03b006a1a52009c0130bed343e70581c51a1d341668281c51c05373e11489748caf021432b4b6983c62da26e6d11b1bb206ec6584cdf9bca32760e58ce2867f0cfc66f8c9d28f23722009d2b7002534764af8dcc999b33340e28dce996732cc68e81c51c3539ee0e381c9195939e6200840f16e139de03f92b29cc71a9c359838305dd004e00986ff0b322ffc43f4e539ca611ba72cc6d5249d394e1c285929c63072466b4dc59df2339c0e18e8e94bf330c0e28dc4947f28a452b8403147528be52f8a3f080628ba6f9cf211dc61c0c78c41ed9c8a3c140f68e8e893f127c1ba4deb8fb621141958da585fa0c046b84cef9c0607047504ce9962a2c843148b229067125494d8703106503264a48e031b3234147c580c91cb128ce6f98ec5038a33ba404c75f0b420d0c3294387892a34cc51940138f321bfc00985a30b421b5443f935d0ca6132c348877b0687062482c838708dd0b8600f81ae8027004c3af86d505c20d0c8c2877b0dee17fc23191f100f619dc404844505d90d0e17086ff00262ffc43f84c3255217fc0c7845485c31bfc00986d50ebe098c5fa8453089e0d0c19c92b719562ffc8fe848323d60b84124863f15fa488c643c4951a6628e202cc0590171318635591c689bb1a9c26e4b51933238c257ecb5115fa37a25a8d3170392071c6584afd96a2339a540c52b1b4929fe77d8deb039633a222ed29b08ba1c0c53ecf191cc63aea22ecf211d7e06e4713416b82d61172539c18325d520ce7298deb19d206fc74844cf8e0634cc2678a7e8e0312f425042d985b246c22cfc1bf19c5004e21180128b2706248a944cf8cf629f2172d2b70df6548a009c01305d20b8c95b86ff17fe21fc2cf864c80271bfc95b8bff0026168443f40138dfe4adc5ff80130b2621fa009c6ff083e112c2238449082a29cc3af92b717fe098c1fe857d05861e6440085b30bfe154c250846700f6060c52a820b15020b64172910f0492004c3dd86bb04e2133c895823b106624841ee874f085229ea009c20b01e647c463080dd1242321c57e8013193e0f743a78a7b15421c044bc401381e63aec0098e638372388a540c6ff256e1b548fe4a73882a1124225841f04c6398c540880114e617fc3a1812500ce060c8f894a113d92a0613187410ad64fbc8f887bd0366026c35394a10c7e0bba539c6ff083e112c2238449082a398c95b8bff04c60ff43cc88010b661d2c2ff855308ce1eec03d818314aa443c36a91fd08e20b6422686bb0476133ca5080db10660f743a78429085e29ea419cd091a6629cc540883314ed321e13f8c8700c1398e13187370e7647c43de86a70d661ac4177860d0c7e52840d94e5d811e4fba729d11b1c4d392e0e28c9895fb4a6c57e4e49a82a083a333d20b0cce08c43a54e378ebe3f0a718c75f1f8600ca6dbc75f25a1004e6db8e231a623aec73d808b002520ce3608d5d28c6244a1d8d0f31ca90b9e72e8f9307623d220f5c2e703d51546355883280af015c2a844ab9c2a3ebc7dc8e6b1b4e345c25580c88fff2c5c3ff48279e8636d47be8d991a0a3c9418288268543500483e82a09c5700cc4cc84649c2312c42558fc6924b05c40bb89249c1b05c40bb8e0a8c7f060ca2685ff00fe130c31f8d2b8ebe512a32bc0c705fe0c047ad40619aaa2afc78d8d2b1dd63c3c6bd8dd10e663b4401b81730956195c0304dc38cda08321b9cdc306e638541b88f329bfb060ca0a44fb9bca3b447758f01074a13ea6c5cd8b1bc925ae6ee896b1dad37466bd852f1e1d370e1b9836f06da37ca6dec1e903ce)) (q (ReplayFast.packedGroup 6 0x1a9c1ed860128ce01fc25184c311fe193c13990291aaa0a1401d8cb31be508568848cab0c3607541078159023e172c651860128ce06dc261808f0a3a0a1424a8c7f1e32249410a881f196a1d2c7658c94996b3ef470e8f991b663f02030cd550c360184659c925218932ae37f8c9d0ad23296618854a95572aac6dd4ca38f3a480234fc69f042a05dc7074c9d8dfe301264cccb5059238d2649cce105923b0a194c32914b1321e17f8cf898b309fc9b58adc989f014c019899908b616ca618c75f25e113ee6c584fa924b24947064c0f856e2ee6333831891f723ec6078bb908522e4a607c8fb16652f2e2108b77a6ea082a00ac0151c05124e249821896d31a9c356831896a306e46254b07849e36da55fd36d04110cee3418208866f0cec19b8080837b2afc5838de9037a3762583cabf038e3a8255fce191df206e47564ab798ee06f46254ab3888a09d41af8394954f50041b3823305d929fe2a08afc94ef05c47074a738f5a1f12534c7c5084240fc531d375040d0a1622b83870e060a146f947338e664a1a519cc3318a207146214a2f820a4a7a515cd4d193206fc6b74a25805208bc4844a15a00a466c1fb41ed83da07740f18e32940f03f48b849ed823206da170c2e113d9280e265924e93f704145fa49898c4a25443134983a27e166c9ef497d976210045b1495f981e00fa1c3c3871e41039628780e4928f4bbc0f18a5e91b333340dd81b91949223697582088b3f167c6ea8a771d15167e2cf8a77037632b22cfc59f1bc9220e5b48e7e90eb131c28e48679b6e09245a84833882a107c8ad48018d661a9c1778e6328011f563ea8a848fd30d8c01947d5892a0f743a7842f223d0fb604783ed035d0a061408f008e671b6c16e86ba813f027c73e450f81e2143a392c1bf0382346a380c6db05e11a56627819e8c7f0ac417743178d4e0c5a30dc8d90e65165e37d80dc8b2b3afc0dd8d388957168c729449f9b9a41120dacdb503690dd624f83751d8a3e021a1c74f193e127c1ba8ec51b090b2e7118d31037e3aea0f2c1e103ca3562145cf19050b388c0e28d308503347c0e28e1c84b73de47668ee2826f096c09b8ca3039237fa12dced919b6072c6ee414b8aee4242005c16d001504de0e281c719fd02ae356898280af0c749bd8982800b00142fb40139a92046a002c0050026098c14580be800b1bfc13c814b091a015c3cc86ff12fe00142ca859d031204ec08b80ab0bfe01ac12d87430f7604dc4f680c9092a28245e58e8b03ea3c0209bc3f30d5a04da12dc0050312513402b87610f320d0a09bd36307ea275461840c99b8a032468d81bb1d5903260de8e30815718fc002d2b70e021bfc4bf814b091a015c1b4857d04c62ffc14081370b22096c002818f089e17fc25187bf0c4a2d9c0558495141203248a1912b0c2903260798ab30192186c4468171051227ea055c33f083a450c14284ab1cf6327455f400584b60a0437f8bff1cee098c380897f0296123402b83690afa004c8278b670e86350c8f88c9301ba03cc2cb84951412001406484ab25ce22344be82cb0155165e13f841d050a12ac73d8060850b2a1438188b884b704dc2c882810dfe2ffc73b82630e0225fc0a5848d00ae004c3d98625088e11245b3825b190e1bfc8a38d410d561ab430a82e522860a1209bc1370503098c37f897f0296123402b8599098617fc5b38067031e0a0457e894f209e1254504874306c247c44f680dd19710a0602b8e77098617fc0c7825b02962d9c2cc86ff17fe25fc24684490501096e2268d430731052e0a591850ef6015c13192a90b2d052e12d814a870f389c0e28d388297015c0a581890b421d84a268387071619421c3c14b0d2a06242ff806b04c639dc11c944d00ae04ec2d085950dfe004c392845519264774a08903704160e1c0db43438b420d0c32a4725829606242ff806b04c639dc11c944d0b3a16842ca86ff12fe015c229941111761bfc8a38d41070e1ab422682e50faa1d3c3928fc51f220bf47b247d59ec23e347df82fd19d11c9612987030cf626247c08e5b1ed60e9c5bb4695829618fe0c4944d00ae16843b083910ca1163e1648f3a88af3814771414b83aa015c37f845702961efc95b926d0e022ffc2c785910b3218941c3c761070e19422c7c6ff00ae115c4bf83690afa2bf424a858f1d96413c0c785ff098632aa0a5c05708ae098c37f87bf088e4adc936870117fe052c2c885990c4a165c3a18399070f451c12586ab0c2a11944ed414b8dfe4adc5ff805708261124223845704c625fc0ea87610f6e165c3a187410f760e64400844d0bfe059c0c190370416528452a82f706321ae489e8387036e37cc0858a5f1a4e052c9ec84408b2f1d843cc87bd14e61a522c7ce1d1e02163c68f4457831a4aa4228844b289a130c827874300aa451a02bc0570b42004c0c48e77160e513432a441d996629fa12dc6ff04b5015e02b828b8dfe09e695b825b97fe443a04fcd1d12be06ec65140579cee515c95b87010dfe2ffc12d805704c625fc00987b70f7e11543f4832319260bdc8f890b10e821d9420e8279013e12545048a25228612ac973843f111a28bc1b7867b1455027e0b585e315fa0cfc2cc9143013e12ac6818e7b0b2e35ec8238ce31e36374414587d4883b060c31f9415067e12541b98a2884f349b437f8c9305ee) (q (ReplayFast.packedGroup 6 0x283c1f644959fd618921f6c01107da166437f87b309f61a9c8a343ed87da33ec0084485914202ec10843ed80221bfc3d987c50f321df41f685cb03061ef4353845d0a4a1214267808f092a166c6518982892b11744aa90290c9d121602f85cb090a166c459448592aa3a4c08f80bb011e40aa22ec59929290fb637f80110f661f1495b877d08ba19b422583ed0b92083c25e849d221e12121f6d3e507da1782242c02b12aa3a4c810841526e5117637f80110f661f143be87bd0a4a16645a683ed8ae2188a142c0b901263faa122c7d1188e07d46264231914e192208ec74d108104268468bdc80230fb43cd80110dfe112ca7c87c514e61ec42118421082e04742f985f509464174242845d28ca09140848095228606bc11885308213231c9ab86ff0212020465d8687047e1bf43ea8471035e047c6844245a8ca53e446393570dfe0a1483f849526d6091404a9157228606bc3388077005a4942122c571021202041228d09023e2752251c01107da112c37f94f90f8a1ec4211842120ba4d5c22e848528ca2a141458a08890b53748e8445d8dfe128a08ec11d0ae21bfc4aa8c05248e208c307914301765194242845d28ce280c03d865323161cb222ec6ff180a0a1424a8cc11e310fb60088a050efa11742b483ed0ebe19da1f6ca0500220fb451b845d0f321df425585f50896127c93a875f1155117651b8a050efa1e641f68011089620244aa897108ba450c5eb828528ce060c4a34a3787da29143188a4e941b222c524445d88ba127ca339275030624821f6c0110896202450287990efa0fb42b48a0d0ebe394c33b8c31150a29f2506c01114110fb650283ed09961bfc505d46700f628da502c011293d0fb6008844b1012178c5a88569140a1e643be87bf256e282c25587990ebe0fb2505ca0b141928165a8844b10121bfc3e287b1082e00440d98a050b42451a5a8c01110122d443cc877d12e225542258a09050a11745ebc1b316df105405d4b5188961bfc3e28421082e491c0d98a0588ba2812404c6ff141e30142b48b510efe20245a8877f0ad21f1453987971ca63292404c7990a963294369880896a3131c29880130aa922ae4558920941f1bfc64e910f0a95282e5078aeb14152cb63df949e95bb4bb49854ab3a38a2aca4c9c17113252b3e3c9946095930da45674309813a0c22534c0e918a529563618b6e943f15b471b49e5850e2b723f7c6b50fdd258e26f94f48ee32a7c3b84927851a373a051c6c1014513de36084f68d931b245eb49258092249a3dcc2af0f7122f636f8b2c904f1dfc4f247f38ec2455226bc76109ad0fb614283ed08b91f460ee81e918911a7e6218b5118a11a560f181e71ac10fb63a5808707d919de65181b28ccf365476d4011888e00422d1c6810175163e107926d023e00ca251d4dd0a95043e21180be8023043c00886ff0946133e22584fb0f8a1bec443820c8947043c225801108464c9a087c011021e128c2d186ff099e13ec3e286af0f76394a267c44b1795128e2258011021e0f3e9d8820a821f112c2678011079e128c2be81d5093e03cc24a8ebb1c46043c78c44cf8896004425192ad0dfe133c27dd1b50f89133e008849f20ba1efc19444a38dfe27ec1a1820c879f112c008905d093e128c10581590ba2173ca3381d50dfe0d0c0798df30d3e249440f832923e24adc3de88ff255a180424a84c31fa23f5c1e792a289470044106432b8e6e52420dad3fb19760c62066cbef0bc101861298963175d00ee07380cd002b1fcc19540118dfe0044102809500c215a400a877d23e24adc3de8b4d01b61a9c2989146802b01842fa85690afa00441028201009a075437f83fd14e61f143cb87b1082e108c21088a1207e16cc01d81a320a253744ea83430d721ac400a8647181e199c0da828b223e115c27d874e836b125469981b5099e287a00ac64d050a29549b58495063234cc00a88d5064a287a01dc5f5207e228437f87c50f2e17cc04a82010326178c0db80870eca1dfc01d86790a62004c2aa84a289f70c9446a44a386520a2c88f825307ba327c1a987510f0e23f443483e9054e2bbc2168ac88077228437f803b068703f45fa406180220254030877d23e2255406d40618dfe29cc00882050402382c02689550f8a1e5c3d884170846108403081a30ae241444ea94a10d721ac418c826726d609ac8fe4061812a080437f81b7180a0184265946700f61a44118c77f010d0186450803b850a0ca2008c44b0dfe00440c4903f1c161d841c285690312261453440118076068c0d380610be615f437f94dd0a96414435886b90d5615dca61857103aa53e4884821524da0c7453987c5203600cc3e882cf2802088c118864d017a19dc348827700220d0c14540118dfe152c24a882709f600442c788d48023387468f8f9900223cda030c03b29ba069c0d18955250a53742bb8485079e1bfc2a581d529f2442410a926d041e29cc80d803302b208c4300946704fe128c142849500c100ee01d875f0d291ffe20a81b68d2b00ec10a85690dfe16cc34a9297117a4a6234ac03b195604242b4821519461bfc107811f18fe1f143cc91f1256e1ef44c2907d0d2a200464a838306ea1d3c3ff8f8d0b1f163c6984c7f99461e5c2108cb6807700ec10ac5d1041d00ee8848cab0c36075437f821514e647c495b87bd12aa) (ReplayFast.packedGroup 6 0x2e46244209949a332c4158d0c821f467c01740b98b661f1424585f704c602e4087888113ae108c105820d26ea2284698410f84c617dc05c810f157e504c5e580c8821f06f40878d3081731d6c2ce861d0f660cfca0980b9030608222d9c5b316252ee665a8c128b67098c2fb87c5059e02ec5fa81a3152e18642b5875b0f2e122c41a8fd913aa108422487b10d721ac49ab8d290b66115c14585ff1a3e1c0c0c183872942191c5dc462b8c562e02665c619199534c624f87b3067d33de3a192ea99db31fc8e88d1a911b0d3c1f4833b90e2245c98040b98f2e187405c9413004e0cec4464ca999da33dc67081b9195133766ef8cdd037e3a0202ec05d18592a06724820c93cf14f40e28c428c2b44fc94280b901262542261d44d19b5122e548848a8017039c00540d1a0c60342245c48b0f820634a26848b255217dc2298cdb09862c4c2b5860d0b361362245cd31000a279c24589cd1a29122e0028bad2552130c25e85f7000a4adc60d8c0314a6087c5ef848b1a2a1854100844b0f7e30942048a811f5d185622586149a2b2f7c60186291819185652985571fbe15ac6128bc90c2a102467d8faf1f5613c468a4d39881e2d7a699c1a9162534c622585f70f8a20d45894d2781b6084268fcc27180618d45ef4d1d84ce08fa687cea91c2606fc6894d09825a32cc57d8fa09a0b304c0cd8bb29a0741dc2134cfb8f361aac35884e1258533ae4cf8e8503f638a21b8ceef1bd20dc47634abb95763dba653c037006a329a55dcd131f263e847098abb1e612c1e58384b88f3f329c3cf8cea99d342f41fd4ce38ebe021a347c68f0d1a0202045c08b03e2320266dc6ab0d621c7a65cd18720924f2a3e8c6cd0fa132ae24085ac898b131465d4981a14e1f123f2c9ef130226943f2896c968b1afc8fa4ab789ba158a518c6ad0d661c7a4cfc1ef03ea38fa4b9c3a712e509261248b131056336c4cf806084932c4c124899f199927b655b8cb9168927061598c6a90af1e74342c339079f318426e8e8c849309245898ccd281e15dc1e781bc8aef32ac52c448f9382413a124c24916250b3604789ec84933334124848f00c21d8409689e90ad644f489f918f298a461c2bb8af11f760b3442b457786be1d843cd856b0e96092c06186850f01123e124812d032615dc9d18a31091e461c7dd8e191f6616f4526812f16b132ae526863514890b361668ed08aef44fc1248577025a32ac81f807d194a126c6714cab8ad653146554249999a09243e24ce39f763edc166c2cd1f6509264f482b1068e1b3c12482ec99b7094c5d78823015e18e45f44cd382320b82666d38720253306455825299732adc2078411158104b60968a3f947e10442048ad0947f2bb42028bb092fb28fc4be8a3f0812103c5a1442d95de2b2c2168ad095af2c843158b2295532b5c5548ae8996b074c5c1485794ae296450c8a3b14a6215c51c4cb3972e2f3c0e98b7499572bf45f5cc4904a504b652b812d14312e6e38b845480e301c45d98a8308722daa2f7c4550bde0f525b9c76b18112d16514840d14312ade5768a5708162d8a518cb9d15c20a9c23f8b9d17ee2d54518875506a61f82518cbf7173a100c5aa4675820628c433a4a4186020bf46c74a31a336144a50dcab718a10ffe5208a3107fe286a59bc07d00ea154a578c4e10a95296e2008b9a947b2dcc73c8a3d08622bc251ece79166d28b65a28a2d14b6100c51e44c989924ac24ffc1032509278601a89ff13c1048e15c812295732fac9b44233a00e0b041198394950f130425d8464863709ac18d4a2788222ae2511c407081a289a344ca230d122c3a4cfc1a9133d15265438c268a8f15242a38080994b01f48264c9f856200ca1c7c2b10a41091e123838e94e7094c0578baf08fe2e745398bf6915722ac5d84a378e1e28da338c7610ae219c2378c761193e1bc41c88652993f1d842d9864707312eee59a90ed17750c2e1858c9d95de2ecc6098c2d171e0a9c363819b0e9a0d5c3f04c958b961494a3d4c3398a206ec6194a5f94be3912649c0b31da932267258d7e984733f46fd81c51da5124e61180f10925321e70f8eb3037e3482456cbb316ca2e3c61088ad166122ae4558c2c98ff2f3c0548aee98a7309c5d681d3171131360e98a7a9893311c52c430b8616074c4694c479472074c51d4c4398860bf41808c889887321c6484c0f981e0bf41808d64981f35b417f8e988a7b14f46fc82ff1a8d2aee1b882c915752f5e3178b8296a32e3460f8e07165d2a165c683bf16c51486290870f0d7529ce0588b18946f1c5435d463f8fae0e72255c367095618fa507c55105de0ad471549838d8e260a505cc2d16ca2bbc5c7874d1fea45bc6384a058996131c38f4983854e1f82253c4a7095a3f224b8c9711dc603b4673497181e203ac68343cd898e0f3243ac4c310e9251e21787e4915b0efc30148ab83a62e32449c3571711210659588a5171120266498eda8fab1d545aa40d38dea034c904405d97622cbc02e8b8c8fa34ab438f4695860222b2116c0290459138e27180da8d0f1ac435385210a4a166431146778d2a4bba008c44900210fb60f98d7880230fb400886ff0f661f1433b8599256e35246a046778996282a338c8930e59172e35486b50a3d17260e98b0289f727449f244cf89ce036a255c3832801128e891862287db)))) (q (q (ReplayFast.packedGroup 6 0xdde3a6886f122221441bb823702350cc65d185c3173102e61988c0680e72ec45978c1f0c062e32007c06d04a625f489f92b700e647c439b800f18062eb46128b5f1792306c5ef8b4525e618f43748913119a544c27a80b915d1003e2d9800f0dc61b7c5ee45b396c62d2c5ae94cd1179003e2bb8ad5001d01ce95b80730d262c5c5d68c2516be2cac4bc8b888aef1e3c3ca8bb0801f003c5e68c1f299e1b0433d8467117d003e4ad8911001e119e45387510cf619241328b80801f2444453891311322f1c5ee8b872116003c3248ae708ce19e411d8c5d235501ce89f857716862d8c5a58af500e62ce22bbd2b7227e1d4456a857716162c845958b2f16521e544ad867b0b6515de2bb8bad184a2e245a289788aef2b543a8857716d617a45d545778aee307c4fb8b8c8aef1e543a8895b168a25e44888b811cae2e1a036c06d0aed195615c86f5068244a4409447788ee02aa279c48309e501b603684f787062c4a279c75f23a50c8627384e5064200ca1c1c1a9269a27321adc35b16e901b6030806d2a590df644285a7240901b61be87c300d90df627b8253070601b402d84f318123414609856106fa2d942108881179e4b144608871171e22d4598822715de10147f2437d88020d4c3a8862b0dda2f3c440861d08462bbc15383e910d62144241811b06fa16b2315c7950d4113ce27b84f304a5183e5fe8c0b0cc62f622c0c423157913de036875b00b618642b585af02560b3c2c08aef080a2e3c1ab84f716ca108441544f7971e309c5f286e304a61d6c3a883bf06f2214c368913f11322344659854918fe134427b45e5962a22945bd45c38c522e92036d52d198216045d78581171e0d5c60484090f2a1f1402d82530e9a17941a0875f00da244c488890b113220e442888a72012183c5b2855d193a2bbc47982a7179e0f8c36485c316f1183e1df864912c219e411b80c28bcb1d345c7840916622bec1558073183a32cc4798c128b872f94374875f0d961bd44898911119a099427a867904ae443c26c871f047e12043d045b384ca24422c0c25303a616022c8c67b113514769ba85b08a371b8c5f244e98aba2b9a245c7530fa9060e749860e80b7060c02d80050f82294a021c6fb008509e646c8cdc8307060c3df805a8307016c3e0805b0306001468a418384f217dc131848b281e254430a859d0d721ac4273833f00b6098c73b848b0416083495b818302c2036c016827123650cc6608862917c509e60c9805b152e0cc44e687c1000a094c6018c25181a1d3413c855b15d2467c69c84e884f3001460185610bee242c45b92c504f22f22274c2530e9a1e3c20a91a5069e13a2198c05b000a094c19887c109e32ea46018c25175a30343a68409112613a62b092b718364ebca16433180b600142fb826304a6122c3e0913f0c2a4adc6018c25175a25fc5e48bff0e9a2d1420487a3122624444858915107223348048817066213c457e84e90b322ba432a82a7246913c60c9812b062650140e88fad09e23b42274cafd0987166443f4331a56e306c6128bad08121d343c7876b03260cc45d68ae9054e23145c443318c7a107c5af835311e20fa42e1869d0556197459580b984ae08ea02dc5771626016c05c85f704c6122c2618331068e3f7c05f833f0b3a0322261c449066302e402d848b0bee3f7c13189f3066111063a69337245d0e0e3b38b728663082c4a881830985016e05c87c31a66016a104c501146d016e131805b017628fc104825309160cc457e8c790626147467685b304c6016c05d820909160cc457e83130bee02e40c48c790a3a094c1c183411a110e0e261913c8663098c02d80bb041202e42fb8a97088e112421383310d9a0e0c43a8cb916261b343cd81a3034e13842908ed506be08ac1cc43318892111c10480b90bee0cc463c8189098644f4589433180b6109c51f819304a60cc46168bb3179e2bbc3a686c50b210cc6245826300b602ec10484270172094c19885b2871f453c4054331a23e069c2fb856b04c627cc54b8afb0dea1b2c50f871f08d21bc202dc0b9068e1b3c10485f704c6122c02d83311cba4a14618838398f20c4c0c484c30a350cc63678afd09ba062450285fe80b7082405c85f7152e0ff420f805b066221d465c8b130d9e1e6c0d181a709c20e3c76a43318bee098c30a8b1280b74d5c05c8347058608240c986ff04c6094c24585e303aa4a1422b911f00b630b45d98bcf16ca1d3491789710d8a0d4c48887e1114e0aac638844106620c2e423887680b7098c942820926ae02e4129848b0ece016c17d8a33199e0e0c56b84e921fd016e9ab82090bee2a5c0d381a304a6178c02d874d245e1d9c48888a70f0e19e443342098bee16642cd80b904a6178c1048abf147e064c1858c2d17662f3c577874d0d8a0a9c88587e0861728fc3b388ab0e9a48bc48888a70f0e19e426c4209861602e42fb826304a62afc10445b3999e13ce0e9862b17050e0e2f284f28413064c94287fb18d60a8c4558cb315f61d3449f8bb304122c2a185c5f704a60ff42d983830c2e0c2a1c1c5b3084e02e4312879b0705164615387e1075e0d3c4b243838bee16642c8859b1d5e235c3c083828b6716cc2fb8abf8c2e2c4a2d9c5f70b32166c05c86250f36182c26c8eaf0e160b62104c93316d502e62fb87c501722964104841704a6) (q (ReplayFast.packedGroup 6 0x4adca38877d294201e44aa8572894b056402f845d1c550a8625987dc825f05140a192471585004e03694710efa04bc95b87bf07b6087c229844b00262bd415085710b0607fc38642a1a74e01b4a388623054208041ba827505974d8c62042a180da1df43de94710542080c1ba892704e609d49538a250596067ca6642a180da1df43de86b10d4e084433684a50a965334165401380da1efc95b812f0ea64dd400986e906a9004e225806d0efa1ef4359812f256e1efca3883db08a2114c3a981ff07ee160c0ad856912a6189439985f30b36004c5d082a113091cce2c186250efa15a4399476b87422d4a3a9c06d0ad21df42ed86e98bc6094c5af8b5d15d62d8a097c06d28e21df495b87bd0d661ac43df845108a6112c37481ff02b64dd41018feb07ee170c3a986231f2e3ea470c8f791b523ab4097830114960efc57f475380da4adca38877d0f7a1acc1fb85c30ea63e5c7d48f791b52094c18083bf16051d4e03685690efa1ef435983f70d623fac10f86250ea627ec2cd8687130a26eca0089088ea701b43be87bd0d623fac312856928e20f6c399c7991ef51bb607389248dd3112c228806d0f7e1df43de86b30d4e4adc37483f30e7a1d242ed8b4d0bc212f4927403b9f2a3e4c6ce8f67060214ac01d46e9843e01b4a3883db256e1df42e186e9274e1bb431185710e1b40e4382c5e10de3473411c46ed9f2e3ea47378e19074e04bc5be46e98efa1ef435892b728e21e642b493e50bb612f424e802b2226036c2cd821120a20bea1aac56906aa16b236cc2b30db2137463086ba8b5f15ac2d746e3a6ce364a368c1bf1c311b26281873285e337fc67f81bf1d3908ae17882eb0456266497e432f9db635e47679041065d1a9678c87b31de9031e153879527e5005600a80c68d13389478e81c51a69034e37a90dd055e1f3436780d30ac6504c177854d098231722e1c40f145a10043448e79176e170c5d546a38ea231c2350c33b114913ce2798ba68d3b102451346938d12103c2048af289d319742748b468cbb102c200840f15a5196618084568c7b16f42e28e6c8c574dd424f46299dc63a8c0dd8d068c1f3bbc9e98e0e8c07383c77781c51a2117a668588051dcd179610593751a610de633d83788b871d442f445bb8e9a41b22bbd3651a251586924922f24422b620afc1a9121a057a2a8d375207e01d4a50453b868a1dd2244c4d50d4a101424444f5815e305a279c1d317091226391848886370adc18d44f1a1d62eea274c401080a2b12245c74d0f0d122639787290e6218ac302426b8f9a09ac16f44678d7e1d3433d876910de226c4898911119a234445394230cb21c14a0f878704f6122429d817b015e1f72231cfb10b7e39a21f1c91d0f9e48ba1d0c40f08122cfa036c00f074201b45268a450f5218a452743a180da1f0403687bf001e0f8c5268a5314ae1afc5288a450dc6094c506874d0cc619ec46488cb0f9e23943d1870512fa04b47fc8c8e85bf0cf486e87cd21fe504c2268550801f003c3df806c829f1d7c26c400f80da1f0400740ad8336016e61a93ea801f01b402d800f0f52094c0a78c03184a30343b5874d256e306c0568b5f233e2ba4208855b122623345c49197082647744ee8b2b0dd6097432e85bd1ea902b631e878f0ac22e24056870c829f094c00783e3029e307c33d82df233e2bb45c691dd165e0de6a84889114a90b7e129867b0c7a01b43d48c110f26301c2b08b6305be2e320a7c3e304a601b400787a9029d0996a0f83a104c9053e35f874d08ce13d48cf878f232e47741518b17091641b44898911119a229c0a78379283e508c56783a108c5122e58b8c0b15ca2c8c33d8411064a226a233c95b1226244446688a7029e0de433d864887c74adc03643318da613ca05cd19713720c7a007c06d001e094c0578b9d17e62fa45fb84090e9a21bc48988cd04a602bc5f992b717e2198c5e9400f801e02e4007806d07c6094c278833104a64adc35f874d0f46242c8048913119a24441bc860f029e0d642dd43e388120cc20a7c60f180218a45ee400f80da44fc0078c07184a2f343608253256e307c36f867b17c6533c33188910e09003e036913f0aee003c5d18bad172e2dac3bc8253256e1d348998bab12221b7c33d8959114e09941d08788801f1024036913f168a003c2bb82530e9a1e8c4898911121622644669009256e053c1f18c0318362f7c5e4863d120e1ba4a89867923d62ba21f1c37906ae1d34204913f07c60d645e38bdd211613a21f1c74d227e0f8c1f28b490d3a064c4a886ab17ce2b9c72b8ae288c72f5472b8bdc86f32e041bc8b7a829f10243a687a31216402442084090e9a1e8c4859009122623342f2814f114a2e041bcc663170d053e59086631651003e007897d00da15dc0a7882904a5053e0a7837791162d520a7c48b15aa4adc12980af17e62fc443786df08ce2442007c00f0172003c198897d001e01b412984f10e9a21bc48588b7122215dc0a7819b06ee2d6459c876b0ac2259c1ab93c886ef242c80488b712222b541f4869d0d46119c4b392b71801053e4be874d10de2444453885100da016c5ad8b8315920efc324941f06ee0de433c8c0b0c4a04ac45d875f1956118a039cbb116c62cbc5c68a8500e62cec214814f11490ede9d48257076d16ce0cd8b8289eb2d645ad8629169d) (ReplayFast.packedGroup 6 0x3c22271c4b3095a3c2a202c4b30d51067e9aa87390e7e1d140cf43879dc21e147724373991a35140e28d7486df264c6d0870c86db15a43ba435589d2197434e42f1806200b424e807d027d02461c38e3c8083010400987c50f561ebc225821f00da0244310850905e24d8c50a8665040207fc04780cf241e410c18187430e921bf44e885e085e3004c036844b0f8a1ebc3d5804100c202463cb85691102511492093db0052009c0488093200a0d9c2b9404180261f140178040845702ac28f83f3135a1d0c3a4895280bf1dfc27d404180be07fc61d80130f8a1eac225821f00da010411582eb098e4de2175d0310bb108ae2b48881253e153c2d8404180be07fc61d80130f8a1eac3d787970896114c10f821d00da010480184dd013651ec9aa87410efe0084115862105d602ac22e85d88457004c3e287ab0f5e01b4115845d185108ae2ec85b104562c1a020c05f0402004c3e28453043e0874020823f26d60bc43108057098a41fa178c06d00261f143d5805f04020104229823f18821ebc3cb8569129632da020c05f1882004c3e287af0f560874020845d23a50b5657d8aba8083004c030806d08a2017c0ff8c41040230ec00987c50f561ebc3cb844b08a607542b48cb712960104044c66d0afe0db2020c0e115f6384c6d18fa70082399a02fc0130f8a00bc02f84b880af149402b405f89c6080c9a6806d02b64dd400987c50f561ebc3cb844b08a611442b4888101121a0c51785f30b32017c3a58ba105aa0fdc42680c485ab0d9ca008aa71a3a0bc43a7408980261f14017821f0896004c3e2888109c64dd43d5806d0ad216c42a7820308a611440448227047e4dac17882d51a1d0bc61788cef06e6261c56042f186de533216ac2f1085a0b5433640898896004c3e284e326ea1eac03685690b62080c9a6845308a21d3c1aa900318c20ac423d808886ab1014992857f16860d54585474f95f6343a271c0130f8a00bc3a784b980260182205c4e30a3d101620288d485d7400c17580ab049e12e2202c4050816318a3a7c74f0b32004c3e287af0f564d3403685f326ba2e823a7c06d00261f142b487ab0bb2176c3bf874f0b4e0aa23a7c06d0ad2176c3bf878d0bb11c363868eec8e6714ac2938d968e1b05cc0bb8de682f3325c0bc8d7c8d5312b425a8fce8d4b111443d907a8d0f12bc25b8fcc825f04bc77b419f996e175c354819e82f307146a540898422056c044803282eb05e46f081751ded05e60bc81711c2d041e59b92a70a160f5422a810700d612ec01989b3161919b61298b651672074c5a14659977a38ea2fdc0130f89170e07e90308b0f4a1429d91d080e701cc73d8cde81c33e547358f7501c2369a2b9c9a30d761d2c3bf86fc878701a403383d4870f36fc0e28cbc86df10041b6c40b15a10d561aa8445181e070429e435586aa0c041e18def06da38221aac35506de0db469f43559ad207046a2400b9b46399c0058f50862f0c046c442d58f3e0b246f640739c2a01cc352419f85f6127425d839d192904be70b81c51a3103860058f5280e7071468b40138f82004c16a8376802701b43be87bd0dba1efc95b801328e20b5407085710706160c2e18193025e067c12987bf0b86160c0c9812f0efa1ef436e807300224cb4243835480e7170c09780730ea2476c35f89131222242c46888a7201217ec3c18baa833f094c3a8819f23b6244c48888cd10a2229c4548b050b0e2c6a0cfc0af163d04be129812f033e476c488890b10a240243c18b9f0b0e2db20cfc0af17f504be0578b1c81c301b400982d50ae6056c3be812f0f7e4adca3886230cda0814070854b033e2cac3a78f191c460a2c0e3808f23a21ffc7db419f833e192c8e89285082a14ea0cfc5c3188209d41ba84490e190386036801305aa15cc3df86230cda08140ad877d025e1ef4358926d256e51c407081a5033e192c34393630cb1067e12980af163103863538c41036e09d4047927b18462bf418b911f033e3014024844708920e7407085310d12180c22b89e1070e12dc6d083a50f0a218a343c449082a0dd405d807704e519664d9803309de2a1c958464b95fa447c64484490cb10d561aa91db00e50d56489890b119a40243c18bab0ed251a216ac75f00da51c41ed82d50b0640fc95b94f90efa1ef4353877908ba280c32542d580da15a4009877d05aa0d54336878100da15a43be87990ee919b6036877d041608349ba866d093d0d56036926d28e20f6c95b877d0d0e40fc1aa8afd011e19b4107910902b606dc9b18ed520c214ec942468784164dd40de42d580da15a400987bf256e1df4312873308920b540ad93750ea61a1c3c0c75f19451a1e3be87bd0d66083483b866d0e7a1de41a186868ef315a43c690e48ea718942b4877d0f7a51c43cc84270ea61dd410647538ad21df43cc866d10021d2c2cd85a521ca405c29242d58ad21df43cc85db0416083c2cd808719460b52399c7bf0c4a01b42b4877d0f7a1acc009926d28e20f6c95b873326c60fdc33281a507e63b5481f873d073a16c402f91090f4e5282399c06d0ad21df400994710f321d4c22a8a4726ea1ccc3bac75f196d1d4e3df862500da15a43be87bd0d6651c41ed80130f32113c1ea8681254e0a5ca5093750e6632dca0385a50a491cce6e1833e8e1b3d5c7d483051b511ba604793b68ae7))) (q (ReplayFast.packedGroup 6 0x30f471582b1146d0a260d183830ae21e6c34185ef0956406a0bac041000204bc3e182250c4e001c305806d0f3628dc158887f026305d409885d882eb014c22d89da8263013c23d89da800304bc02080830f86089431384c300822adc22385630de61b3c51882ef18f615f403685b703aa23fc222887f0c7e17641028000825f0104003860b025e1f0c11281310c4d04de2cc91468263010438a87c300da0e0c21381a70ae21e6c51b8131056e115493689db0d022a1c2a64131a00e317a097c08300821f0c03680070706109c09b841d05120d5437f85b701e628c416682f70dea0c641998455108a0a444579457025e05d425b8130859b001c1c1822500821f0c31380830afa109c1aa841d026e0a2407982cd0b36166426c42cd994e01b41c180410f86004c2db812f02ea12dc57d87e50fb9020e003860b00da1e6c02087c301061454313890f0b4a161c17182e90e164b42041c4cd000e182c036879b00821f0c00982250c4e243c041859b059a1c2c0f58eae859b0104036890f0d9e451a041d28500ee1e6c48790ff0586504c30d857d07061f0c37f85b703aa1a041b7858705c60ba46f886f30e1609cc20288ff01062bec3f293cf0fba3dfa112c007227e0e0c25c4083880a0dbc30d84d301060cba003c0072076115402087c30c46001c2d38625044a40fc033807b0b5204649c193750d9a01b42b482cd0e32147c2fd899b0efe0bc42ec42cd8d9a0d143878501059a310421381b71a560be2166c79d28fd089681f807506e22dbc1664007800e0894547854e844b01b402087c30c46001c2f985f50b3616642f186250d9a15a40c9801308aa0ff42a786790e161c642c780ab036a17ec3b2877f08821054129866d15f622b402e8751044a122a220c45507fa01043e1801304a6282c2208b508bf7328c64a458f8c4617d42cd85690b1e013407b868e8b1f115410a858f082a13ea2c7cca3084d153e02087c30a5b188c278d10f0c490d163668cdb0a3d0cae0e28dc0820f43a42788bbb21422c3a003c0410f86189403686230ad21d7c24185b080033554072836f00020ecc78887cb0fba001c3f5854e8083004c03680410a5a414482e810708a6112419593a3106a1f12195ca7f15fa0d1467d4107808201b429690510d564174009810703fe087422587c51fc21ed41a18bef0655041e020806d0a5a4144355905d002617ec08393570b1e2bf47f0895519f5163e03680410a5a530c009858e820f414427386b9298641742b8806113021d6c9ba8551231e1764083839c8bdb114c224820b26ea0cfa2f4c16d1b7d179609787850bd1177667d8fea87430e8452d876a8a5b010400987c50c320e0c03044e3884e517457e44af89c63362041cdf10c360dbc25784d301061f644b58ed710ca22241e442e985ba0ba435d408389a637aa020c0410106112c296457f8aea0d9409444999c323e5c4af8e6e86db07fc1b685da86871cdc39d85da85d7346c3688eac83833e5c70781c11d4d041e2ec80530efe4b844db4083808201b4083808305d64dd424c8343040d12669ba8a6301fa40c459b8553027e051426085750bba1cdc2d542eb8082020c00982eb093e06f42bf88a085d70834041c1070bca01b4009804105d6041c57e810317ea27fc2819287010613ec936808f26c61994258920f208600cc102905309320c0c37e42eb820e0bac2f2cb37207d0bae00987c5082e01b4175858f8022195a175c0130f8a105c3d6806d008246f425c408381fa08141754015a23e07542c78c8901060c0400a457f88461f12083c107008214b6009852c86db1d242ba86e8820f1124020810706da2bf41b880c88acb3c140dd8d2086db1594083801300da1f143cb87ad0f62108c20b806106da17922b9cd3503763c721b6d03f188201ec12a836d0efe47f22b2c01300da159400887c504a6105c62945658082004c03687c516ae111c083804108ae180c143836f051603cc03685b70d12094c05789c513920a82296c1550f8913a611f8375085b2c54591862f1661041e02080130f8a041c0aa43cb88aa063c0394371a0761152083c0130f8a01b42118417114213ea044c5cd222d01ce55784e8807f39141b88eef1bd200fc782404180e6004c1e5801300c201b403980130f8a1eac04487b300824d8c33285e5034a041c2a540898a2214b42fe93930c423154013813f1c0101ce2fd80410aca01cc2f287b3002615fc620808926ea04646784089889e13e412980610cda2bec440833919660a54044842d01521e7a039c5650bf601042f2857f0aca17ec3d98041002615cc81d85ed00e5195e62982528bdb13e4129806118a622046598c7518ad15fe01785fa8ae701042fd87b308a9159603680410bf61ecc017801309f6504c440806089f7083c106815b27d112c6936820f206e228420a920f26c61d0c4db4405880a1a1c7ea84b11f9513a62238681142a02ec1599406800309fc6aa836f01e6086440d881f10421fac00087db09d21fc42b2865709f5000601b80350002320c54a8cac8a9f05e47818f17148229a2292c10d01bd0e1e66281c51b8d001e76b8d731dc20e1c022800689f705e41b985ed1b7113a625a84b302f21f9c69b41b9837232bc0dd8dd6837307140dc8cd4887b0bf41d2843c89c7138c65081bb1b95138e0e281b9199112be2718f17095e) (q (ReplayFast.packedGroup 6 0xec02b87c30c4a020c0ff8c3b0706001c2258451043a004c55b936b06aa0b5422e863f0bb1020e7f586b919b64fe42a6807f0cde12ec13985d9040616d202bc03b000e000410f821d008201b406a820301061c2c38c8293098a043402b8272810701b400080d503fe020a06ac0410002087410f803b0d9a01b406a870b052632ec4cb8a050bb10356000804100760874003805100da03542858547051a0104366864e81ab1b3438f83450de60352049d3630cca0fdc13a82bf104d00ee0038001043a01043e1806d00761c2c38c8713021a024c11f83190406080435c80d51fd6147c3124093800e000422580410f86004c03680930c4a0e0c083937503fe3fac63083550e9d041e03683830082112c228821f0f86004c0ea80ab040225f400540e98ed22e42055cfeb099e0842049c041000200ec10f821d036a0104000844b000e00ec38c806d0e160434049871308a208743e1801303aa02ac10080d5045603a2055c06d00821f0c25185690002112c003803b0e321c2c086871308a2087c10e801303aa041c055800b01aa102a086c77f0cde50c43458ba0820f024c1aa80ab87ea0fdc3a180ab08ba0982049c8ed18d6191c055403b8002087402087c300da4ccc01d823f16d2080c10080d5228e128a01dc06d008200042258007266600ec61d820103fe024c3e186250c4e039c228801307060754074c35500172bec00540e78ae2087455b80dfa7f203541a185b0812701043e1801301be024c1c1913f14e5038617e831681bf0104003800108961f0c4be89c113d9035622e80ca80770104036933300021f0c251856900761c3c38a80d50406405c2ec85e10e7e0f3428090230921035601d806d00821f0c25193330002087c06a86251fd608449fc854d10fa4dd42608e010e6e4cb206ac06d010701043e1910f094500ee03680410f86128c00080070896004c55b8cdb14623fac1fb862506aa0d142d3874e800f0004225821f0082001c10092850176023c26686cd21ba00ec0418a310ac6242482586f3284900ee0208001000e080410f80bb21ba4a1428486cd03fe064c050844b08a2084c3e1801303aa00ec38580d512fa073c40888191fc6245c074800b9f26002c7b740d58f3a07ac88140d391f604bc51e403b8002001c10081ff15621144020821f017643741618d9b099a30ec0c980a10896084c3e186ff002601b42db81d504fe039c0e780e10076204440c80d31fc6245c06f80d500160cd4422884310e603a41eb843d1eb237dc01b832681d3041c91788fa81bf25241d88e551bfe364c086803701d2037a073c041000e000410f92850f8625f40d48093a21e188a003c001043e01043e1806d000e0a1431240078082000410f806d0f86024c073821d000e06d6027868e82eb3d447b7810385fe368a003c51500da01043e1809301ce128c2b48001043e08740818007026201441498cbb132e4a044178e00826308fc3e688a0825f0efc444410380da01043e1809301ce000410f821d26c2008434740938bfa1444049849481cf01b402087c30946336c7f584f081ab039c07a8da681a705cc2f44007910e0842000c00116ee001a041d17f088a2892003c00100821f0c37f806d000e1c64389808307063fac35c84e509ce034c04f833f01e6111c21387df1952082c13c82c305de056c1438033066a088c1148845095e20c417e83a504bd034e041800101a601b2041c041000e1c64385806d0f86000425180130c4a020c26585990bea040c04f833f01e602ac22381b5195209e406a8afa82070104003800100da1f0c312808309464c9c26585f5016a32ec10687cd110d020e02087c30c4a13ac003871900021bfc0ea8083013e0cfc079859f088e0dbc13c80d5084e0b0c14383351096228c2a284930966339206ac28719521bfc0ea83d70cb619548bf84af05fa10f4185833281070004036808301a74c7ca09820c8107010400387130e1600043e1806d0c4618942b48509267e1ce49f69327016a0ba487f8455053e036c09740078002010403680d3041a001c7f5931f079a336a003c0d300da000404187df000e401402087c30026188c31285990bea0d142808547041a32a43ef820b15f603543e6826702b61292069c007000201043e1806d020615c47f5931f1d26083406984e70922336a081c06d0002020c00380410f86188c31285690206142c28085b10e7243fc51b82b509220832081c04119524014367801318f62bea041c00100821f0c03680830ae23fac74986150206336a041c001000e01043e186250a22020a097c3c5040d020e05980410d9e31ec05a80db200a13ec0364007800201043e1806d000e0cfc21387df13a6196c31183310c49001e9938001800e1e6c1c1860b000240fc81d806d0082020c87f83da810701043e1842708a90006003860b00821f0c04182250c4e000409781310b32166c03680410e261c2c0d18a8f08aa0e0c3cd926d0d760b641588a0f06ce0222098c12f00820004389870b0f86089431380070c1601b42b8879b0d760ac4098875f0b6104be02080010e261c2c33c8225000e182c0c980410f860e0c1aa879b00261aec15182530cda22ac6598ad50ea2158436287e1122208c45b5400180821f0c11286270106001c305806d025e00040ba85990b3617d436781a703461e6c144926d041e) (ReplayFast.packedGroup 6 0xc6e72181e703c6357a18bc8ef06b22eaa097c43f11721c0c6de812e817f1e9c06c4029817e4b0403b80288617104c1ae8697209e0a5c907919726c61ab42f842dd83f607a4720422b85ba33ac0f18e2e81a307a40fe822a8053504c05e80bf047e00a4068422b845635da183c7670f110be60f48cea85e30bc40fa81e903fa358a178c2f107da3a12178c1dd03ce35b2174c60919450b9e0928832804b00ac01242e3873e23da16ec1dd133d0b661ab83ea85ab105442b4293850e0a4a142c07d0509034e3b380d2859b1be418d42c1882a2702051c2f7014500960128a70856312a432f429387763162144ca7f03790a1603f830684e7311c129426b830a03fc920888118c909861018c5a84bf0a641ca4231823e27f2117c38b08a908ae69e81cb190908960d9928320ad088e2088014840f1bd48b141db8692151a0ebc435085e2daa0e0c76119ed06e60dd8cfc836f16742fb41b58b4e142c313419f895a4f72097c8f50e064e52083c4dd18c241e207ac0f5020e322c71e410d9dd20ea4767410b80fa01fc1ea410783c2076c71640f59de6399c0eb8ea881d314449c540e780220012062c0c5034a00ca070c0e10dc5037e2b493e50472176a041c30105fa020a069c76d01d1005600a82e71cce0ea47a840938ad20d0c8e485d8810b1cf42b4878d20a5015e0dc8ce480830bfc6d7403b8de604348f340138052418a000c0010082114c2248341068e00ec009855114fd00fe54481b68027000422480410e36114c1a3803b0a8200fc20e844f09f249b41a087c30e2e1c74388801300da015c1c1860b06aa23ec2f28a4702b226ac22e85f31ce9015e1a3854124da1894311805702b605644d5866f0be611f4115819e80af0d04523403f8002010401d84530682154201dc04100020d1c229820d114217b200ac2e7074e0e94727400180821f0c000806d002a4144a61905d00821bfc0ea803f00ae01cc042844b040231841aa803a810b000401f806d0082005482e805720a21ac435594c329ba1e6c00984e324da447c4f4826b15f5015ea6e9375274640fc9ab8ca50bb20d0c31f918e807f0104000806d002a4144a6e905d0ae2004ca628cfb282601d4340903f007e0b8c86e94c30cda2bec6c2403f80da000400a905d20a233eca6e93db0ae214eca62403b810a1c8200ac03b0002010437f806d03aa024c02b8073002a00fc225820113821c844f68084807f000403680410076024c02b8073002a0f5c00985b708ae25c401f82050246192c216403f81be180c143911f0dfe075452f83a702a2202c401884910f2206c199843d05ee308c2228219007d01ce223845115f900560098057007600540398060810b3e5c7bc8da91a360a1c34a407380ae004c020800100da00ec049844b0e4207fc100821f043a1bfc0ea80d30be62d0413b807306aa3de46d486951a3501ce3fd8afa802b0bec620806d0082000404986ff03aa180c57e845712e2109c143911f0586005419a8205012a211452f81b7100e042c4b9405780da0104000803b0126004c02b808501ea039c22380730796056425840f5843a087c22581ff019e483c15987430e921c141b640e788aa1054450812304a613a41bb8baf015e1a946c28b19086e2df2042c01300c2015e01d806d0002015c042808f088e11441e185a30796161c4d4920e810b024c2b48085082a30c48e840df81be05dc53b40df9dde05cc6f44085834215a4047936308aa07fc067920f0e7a1d0c62785e080af01b402080010076024c9f4815b01a617d402b83d508a21a0414881312941015e036803b27d2056c02080010126021406985f305f6015c225842709f61b3ca0980f711c6528437a813104d232ec24e8c7b27ca1cfc364405780da00ec9f4815b0042010400080930026075422a821f04024f8c02b827712fa3ea427484450931034e1a191bc81274dd49d19357011715a42ec83430bb61f1c2d540858bea33d2041c9e71ae100ee000801300da020c10f844b007642f41fb86b30126021410184e8810b0fdc15f90bd1a4d00ee01d80830896114400080410dfe075406a80d326ea080c643851714560a1c0458c81010a335a069c00101061144225803b01aa010437f801300da16dc0ea80d305ee1fec1aa8f791cde346c7d48287074e05b4076838f02a103567cb8ea703863442069c97d15f63ea201dc083043e010406a820300ae000406a93750106114422581c10406010437f801301a625f401d844509d10356041934d0896087c10e804104221214a0988870d9e1bd409882af0d1e412c2a3856281a73e040698f7881070004041900504160834450862a81070104000820b041a4dd40de929b088e109c3078287093e504c27582c3037a0b7494d86ff0d3e221c17b86f5026243fc19685130a0e137c66d884b14fa4a3445180f5094e151202bd0dd233616d201dcda91d5a3ea422f808a800f15c42ec85db0efe2402000c04100da1f0c000821d043e00ec02b86250c4e15c4003870b0e260a4c65d84c5132e281499685d90e6e1472003c06d00821f0c02b86250ae2189c01d8001043e08740418c3b040207fc0d181a7000e16d4518822f00be037a003c0410f86015c312806d0002087c01d80830c16069c0d181ff18760e0c3cd8627000e112c06a8a37045e0b0402f80e681ab00040368041043e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac2108601106a017c348934d00ce24bc032822100020084034806b1682054c93e845d0615014e029804f067a17644ec8637137d0cf60ea8067009a013c035833d124244642ff8a9f03aa231a19ec06500ce0882028c33d0f821074497806700ca01440268221000227e4036803b1322278c3b986e704a61d340e989a702460d7420991a512de3fcc4ab433d803e008419e843d24da06c221ec441087a0cf40218253132206a40e989a688af2d840304441913a10f63e089f88833078c6bc433d8f8227e4026804f0fbe248449d841d125e013419e89350822492c4858fe3107a428449e8123126d0cf620e892f067a24dc850891d0f9e476c49c841911d2250221bc00f008510763e187c1125e107450084370002225489044379402250c31d89c2883b1f0c3e0892314010cf6157833d0dea44a20d7c1250fd206ba1f6c3ed1109106e46e87a486d71d84234874a818310a437588a506d621b40a3883f0182083a202c35708520aac3728fe70cf6542412e819310b6233c0a387d301820842201cd211a0e0bf467e4333866610fa1ffc1f503de399a1f8c8f515b624a218bc07900fa01fc18b43ed88f60ad21f5c0f91f390e3e3df8329071e20d4506438f882e1efc5f54323a4fa176a16acbc301522b92167d1af247e1df4974428b916217445b3419986ee0b3c3df81990086291431d8a5883330ddc41a84210f7e010c1bb88350896186489e856b227e5314a078199071e1f0c9ab8af10516447c2a4843318ad06661bb84171069060635f874d081215ea021c3eb14120fc45508043150610240c08a6f0d4229ea0c0ca0907e22a840218a8308120fac0c08a6503322a8c37088c314f506661f88aa107d647c495b825314f61df454d8265152506062ae8a7507e22a843aa8a0900862a0c20483eb14f6060411d92b704a6095c0cc8a9a8087010c20a832314de0c0c93a82d486470fac1f88aa106462a8c0218a7b1412428448e87cf12b60fb2191c04314f610541f88aa107d642c495b8a6f04a63bfc54d404387e22a841f58a0914ca10441ff8aa3256e094c54d86df0b222564191832504ae010c53743ff87d60fc43db8762866344fc57b833087e30ddc3df83f1082e20d4a4f43f184a61efc1f88aa287db467c53a438f8eb618641c7855687d70fac55187c115390fae1f58a9d04a60fb41f8cc4d15050fb61298a09233e29d43a887c31542103c3d28913121623347f183f107d90fae54e8a6514121f0c550841104a61d348a6890b1fc60fac1f6c3ed14dd0fae5328a090f862a8420882530e9a453448988cd07d62a0c1f8c6cb0b161bd415c8123068244c418c8c7b0fae095c33c88df15350fb68508a7a87d73134129418194f601c40c08aa287b701b450443d780022882037c5bf00dd0f5604685030b8643fc24843cd86d2000202cc11f03fe46ba015c02b08c201621e5c5bf1cc90ea60bd8df486b3132c4f88080862f057406f414982920d6216dc355062d0a3e14782da86ef094c0578060865b013c892411d84ca2ca2030c11d17f21efc006c061001a2a32030c32d15c201845ce919f079500361bb8b1900c22e741968ae116fa10d40ea9005082a0ea45f9811d17f200345e9915717d2475440a432d97ee29242088bf700c22e74129874d07522fcc196886e875319a408ec3cd151a01845ce8a4900da00041ae811d17ee106c96687e2823b0f345468061173a2924000811d233e2b8208ec37716322df421b8a490dde11fc20882530ece04721bbc3a906ee2fe45248001079a2a321bbc3a90f7e2fdc52487c117e60ddc5be43a980c247745ce406187ae01841ed8ae107522d541ea82ab0aba2c621eac7bf17ee2df423f83d5151a094c3a687f712310f6e12983d5151a2df423f82a70f7e2fdc3a68f5c87ab1efc5fb8b7d07aa2fcc129806d28e24adc58c8bf10fee27da1eac6690f6e0f5c03043a986d20ea41e58a8c87530ea45fb87bf0f862fe41298bf308664dfc48e8869201629221d4c3a9079a2fe21d4c47f25e6242c804891110b2534c58c840307aa2b841d48a4887ab51c45f4823b04ae13f45be43cd8c762f4a196c90b1fc6244c4668253015e2f4c5be832d079a2eba196c253015e272c196862f0c6a208c5f689d317d10f3612980af001a4adc5f4866317e1003612980af16fa094c05789cb0efa00343df8bf7141a0dde1bb82530e9a0f348b7895a879b094c0578377077e4adca0f8bf08797000452443c58ae216e47f543c38646010a1d8c74d0ece529a1d4c353054e3ffa1c7ccd30b5d0b6e22282da86e31d547fa840d07e10ad615a8c9e807b369401e4317862e0ffa1b7c22b23020bc217cc74d26710a46148927e84570be4115436da1fe44c486e4367a6da413a1acc76d0c250d2631e84628123024427c415982b204f41e98cf485430a8412943458856464206cc16502c6009c03a80d8868707ec71d433583361222018c02b0062139448d409183f60242199c78525cd034606884f8865f104c4a7432d88722a6218bca23142e100c50940c5a6c60312150c4f3182909ee18b937e80931d348368911114e244c46886bf15d6256445e92d3283e012413d853f054100fe3ab8413034a00fa132c74d20da2444453878f0dbe19ec1328958854305ec1504145978a14dc5ed4143a76205140a193a300ea009c193c0d91241) (ReplayFast.packedGroup 6 0x316c13981370bb608ac39e85931ca6114c91e8ab306e90676006804303020bdc1bb810104ba067406e923d00ea0dba0cec77d0f7a1acc00687bf008606041bb810104ba15a4178844b08a6470c85683f7033a0aac20e84931ff50aae35983f7016213740968d0f1ad60c0474e425d8efa424495b82a718b60972153c5690bb617842f9849c84bb4adc3cc825d0e7a0a2c042425d8ad21d7c4c2413798b611bc2ed410186ee44fc2b4877d0f321ef42c186a70d66097409b81010c2a023c9ed91d108aa4c1c1bf853a826f0ddc3af877d0f824adc006879906ee53e413980b1008609740c082f70b06455c06890ad23861a443de86a7026e1de2139c5690b52316c82c832284bb160c1bb877d29f209743af82e884bb11243be87bd0d661a9c2c192b70f8200341bb87bf0302010c335822d04ba109c139942101ce30945af8947175909ce24e839d00f201fc25f86151a560bba12ec583256e15a43be87990ec2021c459831709390606a3881810f822caa0c0c77d0302097400680430efa47c45918631162909763be85b723e225a495b837704a62ca42be913f00922c420c0c7bf23e22cba060cb831216402446d400d8efa16dc058947100021efc95b87c11936094c3de86dd001a25a44b68b2f16522c545958b0b0812119a006d471256e00043cc877d0f7e094c006921720fa326c3e080c103022dac79c8bb0830300340008181171a101460f418185561e643be9217069e1afc3a6818108121f8421482730b6503066128c1b17122eb43bb825d0556102421480c108963d42139c7610ee21d740c9888c81630a9c058837114420d4451d827314a64adc1298a51080a28e2058c35114760dc451082ab05aa09cc5298043016228e416c8871122e16ec1294371854e51c426040b189820a9c058835103261dc423a42a786a22faa058c35114760b541398a530d7e0e3c4be82a714420dc40588a5886e30d4451d82a7144228a41a982d50eaa0e3c4be827314a61afc1b883db0efa0edc2bd437186a228ec15383e114410a9e51482d504e6294c1a8838f12fa0dc46ae8913119a0a9c50c823b04a6095ca118a510ef647c21b8c2d514521d541a8838f12fa28ec1b88a5887c328a416a827312f6294a1b8c58d14710a9e1a88a3b054e28a416a8755071e25f41398a530d7e15644ae890b06e2296441e8a3886e328a41b88a38876f0d4451d827314a60b54495892d23e2288421786e507b64adc2db8a4514a2119c129437186a228ec16a827314a61afc215897908e60f6a1a8c3511432467c1a88a1905aa094c3a6827314a628e41c78a29077e0dc451092df14a20edc95b8a58876f09cc529825305aa1d347a04371882a457c3a191f10f890d4651c825305aa09cc5298351144247745148ff51222229c32486790986132a1a8ca3904a60b543a6827314a628343ce837914a20d441ae934107b610d41b8880f14b10dc63bd80b886a30b541398a5304a60de452883250dca0b0c3b68a0d0afa1afc1c78a2913da0efc7fa83511136244c488890b06e219e433f867d11a221647f184cb0e12428429f83b714b109cea8e83e10f820ca4a8e8043070609ca19bd0e708621cbc39187290e621caa05ac337055e1b6c38082ed016a093402842d185a223ac52a44cd8cf2443a265ca43221e2832261c4c3071e1d8a262d0730b59130e95b84c1141a094c2db857d05aa24ac0248a5089832914526863707b511cea388a20882f1e643b0877103fe0b3a16ac38f14ad0b4e2af8910818b199406242a5800220ea087c52109fe1f4206dc211041603e406d402f84b200bc22b4063834a1102017c06304b2043c239802f0d7a15a43e184170cca465c01f86b908f60aa4232410f84b243e4031c41702aa00bc031823723ba043c44087c304b2130c5918c0d09820e3c16a82a50d860b4c41b8fe321422e0a031d46f0b4e018a261c10f15c91306591832515c9099613287bf1761099613294711745099612987c1256e2eb45b58265175512e60d683aa8803447c0fe8c88879f10048ae43b7938e0eda006c0af001906be19c830324ea0f3a00fc01f035d0fb600f83ec86d7007c1b54359803e0d621e2c01f07890ad600f82b48063007c01840c5803e0312247c01f091d00fe00f803e83b7007c0ed415f803e057a25bc01f174102e600f80b88963007c34744af803e324a256c01f0ce1092600f82488957007c2a34337803e0cda253c01f1d21129600f8e2a8943007c7554499803e3cd21d1c01f0745125600f898e8927007ca044489803e16e2242c01f13e911fe00f89e887bf007c1ef447d803e135a234c01f09dd118e00f89de88c3007c4ea445f803e274a220c01f139d10f600f84688757007c1d5441d803e4f8a19ec01f13790cb600f890c82a7007c863410d803e26d2040c01f136501ae00f89b080d3007c4d74067803e26b2032c01f1355017e00f899c80b7007c4cd4053803e246a019c01f0065014600f8080809f013c692810c809f196471f404d803e169c09d8a34804712844b140218336242c45b900900b5007e497801f00a610da00fc01f009a013c10780530085007e028801f00422a7c3e24021803e24bc033806504420004028806900d600845a0841320ae13b43e2402180ce01949a68220803f0cb4497806700ca088400080510042007c011804f00d2)) (q (ReplayFast.packedGroup 6 0xd2c0ed820d04164ec42d3823913121aac358830e84731b3420541db868e08e20bec7c302b2114c1a386b50e8a262474985a7027a076c99385ca82b30d1c2a081590f2e1e6c4ca86230c4a00042d3813d03b6172a0acc45306820d2c0ac8c2b148e14a20acc453280a03441a0834704a602bc021843700c200043e0856902b216a43e180650ce609f41dd84430702083c0be85d3025a2bec7d18da30a5e360a13ec0d10086000422487c3023205f4119c341068e114c5cd8711046505f622983470a82083c0be8065018a06a45308624846711c411983090d7503461a081d504fa14a40688c5b280a114c18d825308a6113c38d833281a309f40ea83470682150429484530892034213ec45305e207541a0902484ef275c3e2414d9876225c08c80cf27b6023c8cf814c8097012c63e41bf837e397a130cf1f1e2a0ac472341df992232fc0ef8ce0848f443c24186d3216a1324291423da27e293a0cec071033908ee0a383ca844f108c11342398e2e2ae211ac9952a0508be8f182ac82df1d7c0b7421780be12e20f8c799059d05662fa815883b31e7436c41cb8e6a00ba0e0c4df26090036006806c837b081463941bb8e8e070203cc079050906e610b8674833f19dc021417b88ae2eba0bbc08108c905be24084b109b105b60b68409159905b6563841116e104ae02c812a81c71d8470085f301c6414a0a8c43b086a2e4a09ac73d20bd04ae1fa8365235d045613982ab039603de64881f9197d03be3b0879b25aa123a075cc5b252a46ba06ac3ff1d5207ec71640c983f607f46ac40b582ba058c2ba8121130902363b3843107c64e2201cc009189600e450d8c37007231440ec879b0d6e1abc3ce844918fa0c74634830114d6066c53640398f3a30dc35b86af08a6112c63e8c69063a31dc0f8830107b229aa004c009007249d2025cc4b019231a201cc009114200ac20f800080570354004800101d6045409588871142504c36d80ef04160874212808d01ee012c05a8b130056020401c85d928ce131c63d87c481df4adc0778887089a1fb2095d1692825045645094130db628440de8887067208bc3f640ef8476221a015c8a128261b6c04680f707aa00ac077877f110e0e7419c82af0fda4af4a9140ef887a0dac90b8247010100ae22d802a81d70354000800911424914a0986db01ee1e643cd8c4b18fa286c63b83d904060874682879b0e8a1cfc35b8ccf0bc2176c11c84531319035693a8008819331142828c6e809746641888234807301fc2f983de801300e40048e8f0256045400080c907123a9c0bb83911d2a0a0c66b80eb06d2075402583c910c24dba025c0090192045400080391d1e04ac1c48ea707223a54141838519ae03ac3b080351d6605dc62583a71c664ec49b685d3047a15f42db8eb91d7a012c7b14009807204ac1308eb31c6600241d381348013054408a80010256061407c803904c204d4719804706d2335c01a816d001217142df8eb91d7a035411c85f91d7609dc75b80ef033d00267198eb303aa00220a8c115000204ac01c82611c663acc0ea85b7026a0e9c004c369077605b40a8880b10ca40f41e493bd1d4600240b78e9a822b04ac1f58114826b1144753400984fa0a0c1438e9b1d2a002475141158256316c0f6804281ab12ec2e18cb9187900e606a844b025603540dc937507120e141c88761276215f408a8c33026a0bd49638039047a15cc0dd817b26da16dc2e98f130892012c25489710fb908f69ba93b105aa4db20ddc1bb037204ac6198c5b03aa03549ba839105ea00e41c492c7022a04d41c28761276215f42b9844902ee25c410c881f115e16142358d2d0b2a174c8194135826a111c96341b981aa111c06a844b05d61594224862903da4b1c282836906e104d6141828705ea002431440d58256032407c826101aa00047ce40d586d204d408a80d502df0c44147413588a2032208ac11508a204ac191811504c206e41b4845301ab03540b7813503863b247d441b988960456191812b019206e41c492c7022a0e942b24115822a06e4095832301920e4417a8389258e0a0c1c28c3306d20c5c17593b106fe0b542b9817b0792217442f882d104a08f454584490c520b24201437fa6da04aa18bc14704150456095832301920e24963839105ea0a0c1b48c5b03da0bac08a8316864704ac191937503da0dc60008042864704ac00083ea862f04ac69081bb07d63c120dcc1b91da50bd676381bb19e50bae66181bb1c8905be1758cc2822b04541d3816d02de25ca175c1c31cdd04ae24f812b08960bac39281c3196104ae6ec8cd7025602840e582eb0896127a09accc31a0e335c69085051a2104ce09983cd026901be0f7806e85d301b402142d980b6513a16ac5d1242d0a762d0889682a70a740a942ab9b8207e46a342739cce07e46d1425d84ba078c0f38cbf24ea356a12ece3f19c207e493a8d78837f07e46cf419d808602c40ce825d05560bc48e190ad02fe10740df82731ba506fe0f98d47037e3242155c043033a02c493a8ca9238642b40bf82f5235d0976115818104ba374c93a827399a2072c8ef425d83de37040df9275197d067662d822b1f3a03e40c0c18103e607bc6ad41819ada07e47174137826e10e421a8b30826f2c0c21d8b8e82030034021818105ee0ddc080825d0ad21df43cc92b7033a) (q (ReplayFast.packedGroup 6 0x1dfc226807f0422002c04c809701b502663bf873f0f8a1d8406580990bb20e7426c409983b600ae015832880ff084435c8099212a036a005c7c508a2112c0148453043e002c0558feb2246123c1e286b9027646b484a822900fd002e2b88451089600a40d38105096e002c82784a70e86139488e85da80171f1408284b70cde112c229820102062acc22f84510052087410f81d5029a225c2f985d9132e12ec55b80b1021e05b400541058052112c2288571020a44fc3e2821d043e04e424485db0c1a117408b8359029d04e6014844b08a215c408287c5043a087c03291ac821f04b400a4105912e473442a904e80f3094c56581d315a100de01b8524805302c400681ff00021d5c101845300f208fc57d80288103303c74b83051acd01e6225800d00f200a40ff82330eae2bea03cc20303fe114c10e821f26f601e4028826700da056ca38807f065200043b0909a80ff0c847f540798406114c10e8451046601fc5e0810f02061f143cb8e1b26f61be4166877f092e085c03c80810bad040e03f866f040d00a62288028816f00340bd404196161724598402981620004225821d021e080c2298029089607fc05880b7001a00041e2823f00823a7c607842c808300043ab83c5020601045d2949b1a0901060008757047e04140cd840917063dcc60c87c3054213d403088810a9605147ad80411ef90416585819b16022c9c0e98b24820708fc6d18f6f1ea20bfc21640b7889602c400091ad0496112c05880010e86413c9d8877d02b600a40ff820308a60414274844b016200043a1904f27621df40ad802903fe080c22980b702063dbc74f81c31a01040e082823f085a040c60782ff1886070c6d1410580622544273803282073a647a881c319f102de22580b100021d0c82793b10baa1dfc8d6877d0e7e056c1018453005208fc0ff8757043e17743f780b70f8618942578105020604b47a84103885a04b40814105825a3dba05bc44b0162000482780290406114c11f87c504d61bf40f5402981620004225816f00521c1c8d6402982de02c4000844b00524ec482783930e920622014c16f089602c4000820303fe087c2b48189072a1d1c1af81390b9e00a49e1839280530004082802915664d7c95b90150d4e24143e24029a3e20c0c01480b704ed04e610e821f02de112c05880010ad206241ca818f197601441af845303fe080c09c87570ec2051c0d8827526f6426a0d8c001072a0d3c12b92b704d210b42e382530eda0ee442c891f214206c46828eb0836306c43c28d051d4906c66828eb4831f15a403f85f30ce6350a0c4c28d088a113425b80790ce505be05880010896087408741399fd615c411986b90d62122418e84452359043e0dd8366820b3acc69081c31f51032e38587130d750196128816f00a1009689880fd0b16037200bc7c1004a005c228894f00c6057c5894017a6a61f0400b802504921f0c1e983d109560194666406b821e00ca032c8950c49018e0828f9c804b1f0482b802500c61d848f190cb06ba01ac3bf86ad002e019438c813901960c2a09cc76107161932032d0df26a5018e15f82bd01021ae40628a870cca478c03281050a9a1c640314065857e0af404086b9018a2a1c1ae92cd057227ac01287c300ca4a8425580510c4a03f4274410f88f617c2012c3d30049043615f8032804b01ec1ae894f072a04e465287150e1e1e740dc87190e3a1d8408687b503b20092086c7150e1e1e740dc87190e3a0b049b185f1088206d415f810e804b082428582bd0be1005e263835d002e413c0c7839b052e014401287610f3a2e2c9fe85ff0112043482b86b9057e0af404e83ab293d027623d8464802f0094263835d0f3a0624120809d00a2005c5c5810518f20b540cf41778d720afc15e84a4813b0d740c487610f3a027435c82bf057a05dc0d88b8a842b0a7c12f41b1827616842524177898e02242ff409d86ba0fe408c80250f3a0f441ca8a370486027402f81b0821b0934300402586ba1d843ce917920ae478c06286b9057e04340c48313004a12440448a9115010436263835d0ec2413c1cd818f052e014400b81050bfe08540864161806605842e98176849b15a44c242398a56149c6d6421785761d6418a831c830306040fd81fd03ea353a0e5cd6f03f238ca0c6cc0f1d3d023e03b829080cf0acc1fb818d020e03fc15993db280e019c03d824d187636aca2091a503961cf43a48217267e188a033c10701fe0acca0393db011e4d8c8cf91a50e7a1d241b2806720f200cc23c8963289619843858aa4831b041c0c6919f1b5608ce00080b0842f0d741b1836501fe0acc9ed850d280e36ac250830310f60dd41eb420da5ca079c0f18d3a836f041472641a3841a05f6178804282b31b3428f4117a80a16740db8feb0c3d0346068834708a611243e0828902f6045c124815926ea022a0acc453068e034422487c102f6045c12482890ec204f48c1848100c9045e3e0817b08a60d1c06884490512062413e806d086e045c1158119207e052c170822526c6085a068c7c301a21c6c29640d182fa0564229823901a20e0c000879b034608ca13ec5f50be60192119c449089e08ca11cc449067d05f6068834711421504229820c81a30344021415981a20dc406880430f8605f40ac41db8b3a06dc89185ea82b31c740ac84530682) (ReplayFast.packedGroup 6 0x2eac0698c2116f20f1a0f0c4510896123a0bbc17720ad066626e81988397101c4c140ef81de503c08189508347068c6b781f51b61068e0fe81f31d6501fe03f81ca827700cc09d84a683330ad47104189840e18420bdc41500cd05d6204833b11b505460ea876f02a22cca0a6c761051504c60358c9a81af01ac8f84097a2da30e48b5406b8efa0ba404b844b0f82075404b91c30ef642b43488743241e0ddc39b83f326c61ab422892510e860fcc15f86ad07ea4d8c0ed91ad0d3601aa04bc1d501ae1d0c9078351026205343bd822b012e457c1f989dd02ea2b742088acb15ce394455641758e86457c8ab409783aa035c11587c106a205ec2f18253015e05343bd877d08260fbc0ba86fb088e112418e831905ca49d422c914301e601d42989035207e025c2e0878513ca098469181e1070d05d63a1920f0262104c111891310720ff40ea80d70f820d44129817b06ee1dec0ba844725ce1e1421f853106622efc1f88aa9299a0efc6c38b030c822dd20bac7430421035e3be87430e6e07c405a8165215601d4013922701ae068a098c3510efa10dc0c4877b02ea094c0a687650e86483c098417b84a605343bd877d0eca1d0c113920f043a05d40c4813182620894209817b0f820efc3a8819922ee0de4361867b0dbe42e412b83c3028908960c4817503aa457c1f991d5044a051210ec0b10e86483c10e8acb0ef62e1c129874d0eca156c48888a7091619ec179421d84a61d343a1920f0ef6087448188fd119a1f3c11191dd0f820d442ad8ae715d25424556422384a61d340dd886f229a1f04574421d84a61d343a1920f044e07543bd877d0eca1a8c3c5848b0776088c33d821d0f822d7a10ec2530eca122c351877d0ef6089c0ea8743241e1d343c583bb044608a4275867b23ba104c3e082e3156630bc574821d06a1088e5ae8ae723ba104c17183511566088a114c67906ee094c33d910f0f822f22113c77d05d108964ee8e50829b1df43a1814d241e2b8a108c21122ae41da0a6c743044a457c8ee82b90df61dec3be814d1702094c6008b590e9a0efc3e08c03089244548bb42258ef61df45c0825318022c8417484350b121f04601421d882202a42bb42178e964ddc8c58650801f098c00780b0805f5014017400f801e39320fcc1f90831084615c91a083b706cc1128119065d029625f80a4805f00bc0ed4209805e1312103c02f1311080e01782da840300bc34941ff805e0e820f7c02f1a0507ae01784a283bb00bc1aa405d805e01720c1c02f0305076601788aa825b00bc09641c3805e533a0ddc02f13d906e6017897c836b00bc74941b1805e448a0cdc02f224d06660178c24831f00bc4f7418d805e188a0c4c02f171905ee0178b6282eb00bc60f416f805e30b20b6c02f1611056e0178b9482ab00bc5d8414d805e301a0a3c02f17c505160178b2e828700bc59a4139805e109a09bc02f0c4d04c60178aec824304dc02140fb82620bc411581d5024203ec3b082e3016a1df403a85970f7904c609881e903ea3a0a098cef303ba3aa2090c24505e2075493a81210f4e0372090c02f217a1a1416d40fb85e2075409080fb19d20672090c1d5045611548b5812107ea067208bc02f0c49043e8ab822a821b00bc3b14039932a00e2082d2931af1040e303848880a7021c35d823505760adc02940e396ca18e45ac40e1856a466a06fc2391b5e14bc7de40db8cb6043483b408181020632066c35308660f92043c02d004e021c029401d8e66007205bc45300cd02ae0f1832a814f397c0f18ee8813303840ba4097847639942de8e608117199c0fe81e91ae501fe0f781f31ac101464bb892080971bd4365871e80771f14017c02f04660142017c04b005e00ec0cc404b84a6012c04581d3084201fc44087c30f6e2e2465986e10d8220d402587b704a632cc0e980b1170613540cd8335066e2b2c11380408117012c4698421106a01fe22b804b871e012c028c1991659012e3df817b0eb609645d9804b000210843e18835184e304c03f80510e4d01fe577851b0669016e005806c80a30df44278361089e0fb497d404da74e050a025c7bf179e1b5c025817b0c3a22042c087c3089224141fe82a5143a2974887811b099a0a6411b936b1bb6091c16886b106322882025c6d706ee1874482823d000244fca4f40298efe0f12005c23308a2112c014821d043e1d840058799236a1df4353804b0ad2037c5a6935c80971d841c6904f0e92178437885da8017002c05b403b912a00ba005c44b08a2087410f800b0726413c071825100a100ae03c8aee8017002c3e1844b0ad200a40aa859d0b4e176405382a8801711442258029043a00ac0058897209e1d0c3a480cd0bb5002e225800b00560b2c10087c508a200a4229803b0e8646b43bf904f089a053408c804b0d9a016c03f9405009a176400b82fb058901fe045829d0a45012e31284e88077002c0158569063e0bec014821d043e037c3e28761054e00ec3458189018500ae00587c508a2112c0148453043a087c108802b0726413c3a187490bb617840c484bd00761804153809727a900ae01482110016112c03f804b0ad204ec2ed927d0055012e3b0836908a2114c311804b25a901fe014800b0f8a11442258453235a1dfc03f8097889a04c43fd91e3021e171a03fc45300521f142258451235a)))) (q (q (ReplayFast.packedGroup 6 0x284021825d009b03a40f481fd1aa10066119804301aa030400c80d5046605f200cc0b101aa038c19f81390586127c1198043009a11241128117013e15f42238279048a32a414381f503d2331c6e48061076603b40b9819b0032167c0b7806b01ce015c2598051031e10bc9c6401989d603f42858e8700323a240d181af01b9038e11980d526ea08ac02140d5889606e4119804301aa07cc0fe8ea881ab06e4119804301c605fc06a40e38372038c6b580f904660882071c1b9016208cc02181f501aa368c9ba8a111a1d01460308154809b01341198043018208cc02182f112a208cc021913100a24dd411540519fbe02c411980430b3e01840b2814700d618ec0b7404d846602c4021804d030606c4028804324ea089424f40c1a4ea0bc2030c2330086018408080c116ca18ec5a740c180c204040dc80b10466010c06080cd85ae2eca060c043032a04048ed890b2012236c0668b8e80c306e405882330086018407191db1216402406081bb174503068ed890b201218e45d988db171d018611980c1037202c4021814916862d6459c8931068a21c40308917227e48845a54149837202c4119804323b6244442c8197174609940a441c1a27e0dda0a4c04316162dac0eb814904a5065e8ed890b2012070446d863716f503060dc8197016208cc0218ba516b603048ed4197816208cc0218197020206e43168b59174607068ed890b201206ee46d8b80832f08cc021863317662d9411980430162065c03883cf10e2245c8ed40178826005c00e83bb0f12465c33c81908187095c22688df0cf2030a043cddb26d606d202fc05f010d00ee01d8086803f1bfc00f40058dfe0012025c04b010d03860708086802f005c04340cb8196021a0acc159010d00960128086836b4254043401d803a021a0d7c36d010d053e0a78086835b53a404341a38dfe170a0cfc2df010d066666d8086832328c404341238246021a0c3c5b5010d05ee51b808682d331ac04341658dfe070a0a9c63f010d052e37f837a827f1a640434137892a021a061c0c3010d04c63eb8086825f1f340434129a1fe021a08ec563010d043e86e808682171bfc34840ff8e2a021a077c70b010d035e37a8086810b1bcc043407f8d9e021a039c6ff0aa901ae3e0808680d31f040024065843a2b2a02ac055144200041ae8145003e1f0400e920f232e038402f8b33156a28c405c803b0e9a156c33c876505a5015602a8a2080bf0004209835d232e00740708a31042a1d5c04d866526c622540c6868d08d212dc8308455030e01ca02ac001112a0e5a01dc41306ba00741978455072a061410f8064803f00ec002c0d7000a4adc0438b03028a0404129811d1641001600f844900fe114c17b806b0f3a00141b2869b07ea14a408f8ce3031a067a002c01f02620bdc043805500fa0d3409f920f020200141bb84810269015600f844900fe04c4042936300d206b402f803300aa483c83c873d0dee39640a5847b08f204da02ac01f08924d8c02f82f7026201ac3ce837b052a0eb41f9873d00aa1aec329864d0dee14c40a94085a6c640141fa83f7045e0a5439e86ad204e1932034c01f08924d8c17b844f00fe04c4229806b010e4244941852907e61cf43de92b7093a1a9c92790270782193400291d5052a01a40c895150b4e067a00fc00d003e470c0bd844b26c60bdc03587bd026248f44ba8128803f01ac00f87bd0d6600340429077023e04040b24085a56e1e7439e839f0516316c0428376803f007c0774067a56e09d200fc08700ce094c07f892103aa0c94098801f0216111c9738acb077e2b02085c131256e021c22a810b0d02459c2a9812e803f4adc90784150202007a07fc2f703aa043a033c0ef03aa0bdc07f844b238604c49b18067247a09b4094c1bb013103fe07f80ef03aa0bdc4419157117103fe07781d505ee046c0ea80ff0115046e225812a81ff084406e873d00ea02d2077c00d008502762b6809c811f0a6c047401b8a7a006a01bc169006d02063ce808081d307ec0fc403f912a00fa05bc415016d0386209801681a315b40e040b383aa0dba043c0b3010e1fd2059c06d010f040401d4081882a06ba026c1d50099014e08d824b09061b4c3af8c9505b2172c1b0856f25d204a2011c0531de607f46bb401f8e92467c29d810708aa4a14059810b0046007a03fc00d00df007401d405383d253da00ec0d1016100561ae83948027326471c4009889600240bf822101f2004c0d18042801302c42258013001201fc411401383d6063424280b1036a1cec3a287411b2204dc27080870062114c00980ff002a089c0ee845101dd004e0f5818d090a06d439d87450e824b546c8813709c2021c0188749215a114c2f3904f002603a400a820301aa208a00ac2b50e01004e0da87490e761d143a092d50bce413c0f58d91031a04dc2708053090a003c0438031238642b422981990162146407086bb0936007410190210026005200ec30305da111400a81ff0402037c00e8a4105fa02041808d8d00de354a00ac34901aa005453c419989c200c42298199090a08a2029c4850e8a1d0439d8d9109c21d2422980f924ea1b4c2f38053209e1374114c203044f035402140538e821d1439d86bb1fb60cf40294225836a07540c6857903d6059411542238c16527a10ec439086a2ad20f8c1d90e9a) (q (ReplayFast.packedGroup 6 0x12d471f8de3006e011c027936b101241bc4a2404584a61e1473981e31e0500f60ea8091005d00ce00d801f00ba00bc0ea801300d21e7401983ef0162013404590cb22da316c85592a500ea16dc05d850f080201fc05082231af20ecc78180cb008a0ea47834033803600bc0ea808108a9006e2258451005e01740678059003e075400980690162006c8bc919701c2076c197894d0d7206441d18897013a19e423b8131090e03dc63f863b0211006e058844b005e01640098c3b022a023c4a640158826005200bcadf1e0d00560098085223e02c2009c069002600540438120802b005400980170eae0fd41b2801b003a11543408033008645ac1fd89208067005c3ab8232803701a40098015002e40143ab83f506ca006c119804280370754019806500fa103407a815d22d601da00bc015002601a400d803d00864ee48b88a070a5200cc22a810700ca1b1c0868069002600cc3408151232e1d340c886792a4a0eec0348017060e1d943b680af01722dfa01ec01b26c600540098055018a06a40588001003e0d748cb919f13d6007402f80e1114211dc08b825b05fa3d5c20181c91da5006e00a80510086069400f820f016200048cb86b906ba4d8c00989eb233e1d843328055002a1e7400e805f08aa00f404c83d3038e058400d85a706e9014600a801303aa0144865916d08aa01740a5801c80a301a40098033002a014402e8065082202c200ac0690026024c225845108a602c48e18015000e010c019807d23b6245440b840f02564d8c1098193129a01740e6806504aa033c47c81f7058d005604980b100d2004c0218033089611443ab9197233e0cbc00a81db0546019444b8063046e0ebc4708052812701a400584f6810f104c1194081a2da013203bc14b08a9014e1da8ffc8027004c00f801c8027014c225805300e602040218093009a22848ee8447000e01a48a1807700ea40fc086808703d2027c0fd801315562b02049c0690126043409140938102001c048d0cb00ea190a042c085207d014e9b190bd0102477415c8053011f42f404082b926c6470c093907480a7115402986812285014e0298454810b01d48a14081a3ba08ca019c033028610d40ad40578ae21e6c3b080850efe1cb41e2848906c2069c094882680a7023c83a40399ce2078c7804033887610e40b640318366001a017c1d5000d0026225845101d5001e003804305e200bc004819d02020362012c0ff004900be034802e800f002408d8007001205fc00c949f0ec202d2017c007293d00b608b80388013015c01780190012001c016803121be06dc09e818b209e42cc09a850b022d00c60168057001200bc00c8007008611440c080f907d649d4726904f0e8642cc0298116805f00bc004804300ae060407c83eb1c9a15fc049925301b500be01690bd008603ec0c0808107f500b622580568013001c0218009031a07b2003c00712a2002402182250c21001e0038057005a001c02180d905e100b601884e7000e121400c843d0ec200bc04886b10d721e6c02181b10ee24d0480d810d003a066405285d918b600cc61f802d02ae09c492d80b2800f00bc85684850032025c00384170339025e273943f247e0604021402f89ce025c017804304c61234193402f8d7202dc82e8097005e078402b40978f3612140a68018812344c404840338062139c0198c5b0d7245ac04b80b78032118c196805d03dd025e273843d04960e62048c4e1194a010c86f82f0809b01340748d5b03ce38fa040c0f9008601d40b1818080bb02dc02e806900e601bc22a405d81220204021900500e6467c1598681089e025c2289171020e013402e40a18086028406080c92686367a064c1fd03d235d2060c059187246ba050c1bf03fa07ec6ab409f814e07a41a1409180d201cc8cf82b30f3a02dc80280c50cca483c9b1853b0e7a1d0c3a4810d027e05a4127928508f2085c07784a080fb07545338b3d086a2be2039c41f082a0062001c019083e0b0c00e81ad014207440e78171000604cc07891f30ff9015e115820b008501460f2805680474d3c59840198046112c0dc8023003208cc021812700a2019e064827280a3006402c802380a208cc00c80b10372008a02ec0a104b9015e99e8e3c8047010c0118c6d037a49d408c809080a301740288057027208cc00c81b3132a02c402180610c1601cc02b80b10892017403e89450466010c00c805102720b0c11680e500fe0ecc6bc830d1bc601142238ee902e60a1c376938d1d9e0bdc033810c80ff079c6a381c5192101f6119804300fa015c00c81b301620174030860b0c12014409c9373132a0b9c021804d023e0ad40f481fd0892111c086837301ce05e412987851b021b5471082ef0f7619143a5407d803208cc021805d00ae06cc05880610c16014409c899500e704348ab86fb1d19018688f840103f606f452f405d803208cc08c93a318da40fc03a807d26ea01440d98043227e01cc1f8806102c9014609c8233003201fc0288119274608d417080ef0b4e451a028c233003201448ab82330032007409c807f00ae08b44ca87b901ae04bc0d7811d0c8a04c4236405180ba02c402b81390466010c087809f041a07140288061028a10bc0ef405d80d6007409c823300324dcc0c9811f037a0ad40c3806100b9027e026810480af08cc00c92750462) (ReplayFast.packedGroup 5 0x319a006c00900b6010a004c01903aa0034004801503aa003c0068c5b000a0ddc00c8761021a00740038031045a047c0a69141037a08c42b584610612082404d80cb02f6054c865807b02ce0f4c098804b04de355413f808b0046020c62180df1a460a0401a8542801b001400a800d03aa001c9ed81d5000e4dcc116845306ee0064086844b08a204ec0138095026e04b4033400d83aa001400a82530032001c018804d132a31b4a09810d024a046400e80610042182c22a8399001a05ec03982370546076465983af00550086223807109f100361bb801903aa0014003804d18da0094018801528260464030800b077a04941cc809f0c8e01c40228d22800b0054080800d086e001c0d9806b000a42ac10d8021024e009616e803880430034003806b0202006485592b7009a112c85691c300ce042c8f5812c802b0ddc00a800d227e00c200ac015176607044694015821a005200dc25303b210245dc8021245d005612981d908120ddc00a913f245e242c45b9009003602b45dc401b84a60764204922f122a205c4859009116e0ddc89f874d0afa2bec17b8bd1002e074c1ab8d051826072c1f484db00560a8c30285670005005e5eb8b8e802b0ddc0ce913f0365003e3cd802c80170054002800b001e006c666800b0036010c00b80130031005e3cd83770016006c003860b0b32005c0d587f30b9a05da00bc007032602c400b88850259006e1bb80b10b3a166412985e3000201b40af8cb303b21b1400d8207034e12b4069801115d6009433c814e804b094c17c81d88023076400884091755006e05880010c16040c19f85d11019003e0028015001602c400780070312000403681030ba2082a007c3fd0a66001400a800b06ee1664305800f0086004c3058193000a0054058879b002f010c129807119660764362874d0f46242c80480cd176a005c1d88b8e802f094c0ec83e711ce0104094802a802307c45c383571755003e0c983fd01620ddc2be825303aa000403685df034e004465981d9095a1b143c7874d0f46244448a8817003a01cc8e8802b01e602a40e781d102e2086440e87f90266044c088920d03e1002e2258377001e1144058859d002e4f6c00580431c9a004c07c801901d601c408a40178162001c2478000802b185c1bb4005838201ac00283dd02ca003402180b102ea0d6a009c06900de00bc0ea801b0026104c22a916d009a47748ab4013805e07540198095017e01a4223801303aa3332009c5b703aa00bc019801b0f3a49d400a83ef003e01740098069007a097401b8025002d00de11180ca802f029c149801701e600d405380b1008a4e0c0b582810156))) (q (ReplayFast.packedGroup 4 0x1c0048119030a050461d80130086114401d40018002001400c4007800e00043ab80028013007c00140058026010a001c009086e001400a825300320764659874d00161b148998bb3171e242c204835708362cc40018be509a2003401580c7039600440c98028801b01cc760400384a600140ec874d002a32cc8998915102e242c804800b176610245c7841b06ee15f40048357008634145dc8be1118a072c2b382a300560434001400b8016094c00681d3000a006c00b8bd08017094c0068409245e244c468889f113202340e98009086e16dc002801506ee15f4659898b00822dec005804901460042005c009086e0064129800d03a6010c204808d000a0104917890b16f6005465986c50f36244c44c801d001e4b8c23e847f00ae002c3e48078801f001400a825319661344008819f018e01e2006c015172e094c3a68009086e2dac4998b0b2266242c7f1891311a2227c44c891117320034051827a801b0ddc1298015001210dc006874d172e44cc48889131132242c7f188d300322dac499804316162e6400784d1119a1b143b0801d00424b8c23e805700161f2456840218f222eac9f982a3018606d2007cb0b00322dac4538b97134226943b38569227a1aac273848917ce02f43bf8ad104f602a43e4801d19ce341c29a8539111e) (q (ReplayFast.packedGroup 2 0x1c004841301c200140af81a1007e465c02f86b9001a003c00885d321b6116c107811711420562008c003001600242098007000a068401f805f01c200748cb819108aa003400783d30bb205dc06882051a5e1262007c35d0ec21e74044847b02ed0036001806d0009002e005800300021144197400b8006) (ReplayFast.packedGroup 0 0x1620004001805d00060d743b0800b0f3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37971 : (runProg 6 (evenMask 217) (s37971,get4 s37971 0) p37971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z733,Z4732,Z733,Z733⟩,⟨Z1506,(R (R Z5797 u48 48) u112 112),Z1506,Z1506⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7109 u95 95),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3632,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z982 4),(R Z4964 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u114 Z1752 114),(R Z6673 u46 46),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2690 u50 50),Z7296,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z372 68),Z3861,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1137,(R Z5214 u91 91),Z1137,Z1137⟩,⟨Z1952,(R Z6820 u95 95),Z1952,Z1952⟩,⟨Z2875,(R Z7455 u95 95),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4287 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1317,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1317,Z1317⟩,⟨Z2140,Z6944,Z2140,Z2140⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7656 u46 46) u95 95),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R (R Z4777 u48 48) u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1539 96),(R (R Z5846 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z7143 u95 95),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩⟩,⟨⟨Z228,Z3691,Z228,Z228⟩,⟨Z1018,(R (R Z5040 u48 48) u112 112),Z1018,Z1018⟩,⟨(R Z1816 u103 103),Z6735,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2732 53),Z7337,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1181 u95 95),(R (R Z5278 u48 48) u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1974,(R (R Z6852 u46 46) u95 95),Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R Z7484 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z637,(R (R Z4393 u48 48) u112 112),Z637,Z637⟩,⟨Z1343,(R Z5548 u124 124),Z1343,Z1343⟩,⟨Z2177,Z6986,Z2177,Z2177⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7733 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3543,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z888 u50 50),(R Z4824 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1578 u32 32),(R Z6153 u46 46),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u114 Z2599 114),Z7196,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z281,Z3741,Z281,Z281⟩,⟨Z1070,(R (R Z5081 u48 48) u112 112),Z1070,Z1070⟩,⟨(R u68 Z1857 68),Z6758,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z7399,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4112 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1217 96),Z5332,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2052 u48 48),Z6888,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2937 121),Z7568,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z658,(R (R Z4542 u103 103) u124 124),Z658,Z658⟩,⟨Z1403,(R (R Z5673 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2198,(R Z7044 u95 95),Z2198,Z2198⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7785 u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3583,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z940,Z4905,Z940,Z940⟩,⟨(R u65 Z1698 65),Z6469,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7241,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,⟨Z1114,(R (R Z5150 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u117 Z1905 117),(R Z6784 u95 95),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z7429,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4198,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1271 121),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6913 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7619 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z711,(R (R Z4653 u48 48) u112 112),Z711,Z711⟩,⟨Z1461,(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),Z1461,Z1461⟩,⟨(R Z2241 u111 111),Z7072,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z753 u111 111),(R (R (R Z4744 u48 48) u78 78) u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1510,(R (R Z5801 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2328,(R Z7119 u95 95),Z2328,Z2328⟩⟩,⟨⟨(R u1 Z182 1),Z3641,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5005 u48 48) u103 103) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1771,Z6718,Z1771,Z1771⟩,⟨Z2698,Z7300,Z2698,Z2698⟩⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨Z1153,(R Z5220 u91 91),Z1153,Z1153⟩,⟨Z1959,Z6827,Z1959,Z1959⟩,⟨(R Z2883 u64 64),Z7462,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4330 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1326,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1326,Z1326⟩,⟨(R Z2159 u46 46),Z6961,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3074 u64 64),Z7665,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4792 u48 48) u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1564,Z1564⟩,⟨(R u47 Z2412 47),Z7173,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨Z248,Z3719,Z248,Z248⟩,⟨(R u53 Z1036 53),Z5059,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1827 4),(R Z6739 u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z7353 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,(R Z3982 u78 78),Z436,Z436⟩,⟨Z1195,(R (R Z5293 u48 48) u112 112),Z1195,Z1195⟩,⟨Z1984,Z6863,Z1984,Z1984⟩,⟨(R u57 Z2920 57),Z7510,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z641,Z4406,Z641,Z641⟩,⟨Z1349,Z5564,Z1349,Z1349⟩,⟨Z2181,(R Z6997 u46 46),Z2181,Z2181⟩,⟨(R Z3183 u46 46),(R (R Z7737 u46 46) u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u114 Z897 114),(R (R (R Z4861 u48 48) u78 78) u112 112),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6260 u95 95),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2606 114),Z7204,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z303,Z3786,Z303,Z303⟩,⟨Z1088,(R Z5090 u91 91),Z1088,Z1088⟩,⟨(R u68 Z1863 68),Z6766,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z7409,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨(R u96 Z1226 96),Z5339,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z6895,Z2072,Z2072⟩,⟨(R u121 Z2944 121),Z7578,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z666,(R (R Z4563 u48 48) u112 112),Z666,Z666⟩,⟨(R Z1415 u32 32),(R (R Z5689 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2217,Z7053,Z2217,Z2217⟩,⟨Z3319,(R Z7799 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z950,(R Z4922 u91 91),Z950,Z950⟩,⟨Z1723,(R Z6480 u46 46),Z1723,Z1723⟩,⟨Z2649,Z7250,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3830,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1122,(R (R Z5174 u48 48) u112 112),Z1122,Z1122⟩,⟨(R Z1919 u103 103),Z6791,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),(R Z7435 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4225 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1288,(R Z5423 u91 91),Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z6921,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3001 57),Z7637,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1472,(R (R Z5754 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2258,(R Z7078 u46 46),Z2258,Z2258⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4750 u78 78),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1520,(R (R Z5821 u48 48) u112 112),Z1520,Z1520⟩,⟨(R Z2345 u111 111),Z7126,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3647,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z5017,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z6722 u95 95),Z1789,Z1789⟩,⟨(R Z2717 u124 124),Z7305,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z395 1),Z3876,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1161,(R (R Z5251 u48 48) u112 112),Z1161,Z1161⟩,⟨Z1965,(R Z6835 u46 46),Z1965,Z1965⟩,⟨(R u128 Z2894 128),Z7469,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z595,(R (R (R Z4344 u48 48) u91 91) u112 112),Z595,Z595⟩,⟨Z1331,(R Z5502 u91 91),Z1331,Z1331⟩,⟨Z2163,(R Z6967 u46 46),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7683 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4797 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1568,(R Z6013 u46 46),Z1568,Z1568⟩,⟨(R u47 Z2416 47),Z7182,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨Z254,Z3729,Z254,Z254⟩,⟨(R u117 Z1056 117),(R Z5070 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R Z6744 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z7365 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z461,(R Z4034 u78 78),Z461,Z461⟩,⟨(R Z1206 u32 32),(R (R Z5297 u48 48) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2000,(R Z6870 u46 46),Z2000,Z2000⟩,⟨(R u57 Z2927 57),(R Z7522 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4474,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1358,(R (R Z5570 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2186,(R (R Z7005 u46 46) u95 95),Z2186,Z2186⟩,⟨(R u128 Z3199 128),Z7749,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u114 Z905 114),(R (R (R Z4884 u48 48) u78 78) u112 112),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6336 u46 46),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7218 u95 95),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨Z310,Z3799,Z310,Z310⟩,⟨Z1098,(R (R Z5108 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u53 Z1874 53),(R Z6770 u95 95),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7417,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z518,Z4158,Z518,Z518⟩,⟨(R u57 Z1239 57),(R Z5369 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6902,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2950 57),(R Z7588 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4578 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1431 96),Z5704,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2225,Z7058,Z2225,Z2225⟩,⟨Z3337,(R Z7819 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z967 u91 91),(R Z4934 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1738 u50 50),Z6545,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2661 u113 113),(R Z7259 u95 95),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1126,(R Z5193 u91 91),Z1126,Z1126⟩,⟨Z1937,Z6801,Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z7442,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4234,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1302,(R Z5429 u91 91),Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6933,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7644,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z719,(R (R Z4668 u48 48) u112 112),Z719,Z719⟩,⟨Z1490,(R (R Z5769 u48 48) u112 112),Z1490,Z1490⟩,⟨(R Z2268 u48 48),Z7087,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4761 u48 48) u78 78) u112 112),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1531,Z5837,Z1531,Z1531⟩,⟨Z2380,(R Z7133 u46 46),Z2380,Z2380⟩⟩,⟨⟨(R u65 Z214 65),Z3675,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),Z5035,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,(R Z6727 u46 46),Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R Z7323 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1177 u95 95),(R (R Z5270 u48 48) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1970,Z6843,Z1970,Z1970⟩,⟨(R u128 Z2902 128),(R Z7475 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z607,(R Z4364 u91 91),Z607,Z607⟩,⟨Z1338,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1338,Z1338⟩,⟨Z2173,Z6976,Z2173,Z2173⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7699 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z869,(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112),Z869,Z869⟩,⟨Z1572,Z6129,Z1572,Z1572⟩,⟨(R u47 Z2420 47),Z7190,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R Z276 u78 78),Z3735,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1064 117),Z5074,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),Z6752,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7379 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z469,Z4060,Z469,Z469⟩,⟨(R u96 Z1210 96),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2034,(R Z6879 u46 46),Z2034,Z2034⟩,⟨(R u121 Z2931 121),(R (R Z7535 u46 46) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z653,Z4506,Z653,Z653⟩,⟨Z1367,(R Z5585 u124 124),Z1367,Z1367⟩,⟨Z2191,Z7025,Z2191,Z2191⟩,⟨(R Z3233 u64 64),Z7757,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z926,(R (R (R Z4888 u48 48) u78 78) u112 112),Z926,Z926⟩,⟨Z1680,Z6453,Z1680,Z1680⟩,⟨Z2634,Z7232,Z2634,Z2634⟩⟩,⟨⟨(R Z329 u103 103),Z3806,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1107,(R Z5135 u124 124),Z1107,Z1107⟩,⟨(R u53 Z1883 53),Z6780,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2788 117),Z7424,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z526,Z4174,Z526,Z526⟩,⟨(R u57 Z1253 57),(R (R Z5383 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z6907,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7595,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z707,(R (R Z4596 u48 48) u112 112),Z707,Z707⟩,⟨Z1450,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1450,Z1450⟩,⟨(R Z2237 u111 111),(R Z7064 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3611,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z973 4),(R Z4957 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u114 Z1744 114),(R Z6581 u95 95),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2666,Z7272,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1130,Z5207,Z1130,Z1130⟩,⟨(R Z1948 u46 46),(R Z6809 u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7449 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4258,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1311,(R Z5453 u91 91),Z1311,Z1311⟩,⟨(R u121 Z2128 121),(R Z6937 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z7648 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4672 u48 48) u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1498,(R (R Z5773 u48 48) u112 112),Z1498,Z1498⟩,⟨(R Z2290 u112 112),(R Z7098 u95 95),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z736,(R (R Z4736 u78 78) u91 91),Z736,Z736⟩,⟨Z1507,(R (R Z5798 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2295,Z7112,Z2295,Z2295⟩⟩,⟨⟨Z175,Z3633,Z175,Z175⟩,⟨(R u4 Z984 4),(R (R Z4972 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u114 Z1755 114),Z6713,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2692 u50 50),Z7297,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u68 Z373 68),Z3862,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1143,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1143,Z1143⟩,⟨Z1954,Z6821,Z1954,Z1954⟩,⟨Z2878,(R Z7456 u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4288 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1319,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1319,Z1319⟩,⟨Z2151,Z6947,Z2151,Z2151⟩,⟨Z3062,Z7661,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4782 u78 78),Z811,Z811⟩,⟨(R u96 Z1541 96),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z7159 u46 46),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩⟩,⟨⟨Z237,Z3696,Z237,Z237⟩,⟨Z1023,(R (R Z5041 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R Z7339 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z5285 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1975,(R Z6854 u95 95),Z1975,Z1975⟩,⟨(R u57 Z2916 57),Z7502,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z638,(R (R Z4394 u48 48) u112 112),Z638,Z638⟩,⟨Z1344,(R (R Z5552 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2178,(R Z6992 u95 95),Z2178,Z2178⟩,⟨(R Z3180 u64 64),(R Z7734 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3545,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z892,(R (R (R Z4842 u48 48) u78 78) u112 112),Z892,Z892⟩,⟨(R u96 Z1643 96),(R Z6156 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u114 Z2600 114),Z7197,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z290,Z3756,Z290,Z290⟩,⟨Z1076,Z5084,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z6760 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7402 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4116,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z5333 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2055 u48 48),Z6889,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2938 121),Z7572,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,(R Z4548 u103 103),Z660,Z660⟩,⟨Z1404,(R (R Z5680 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u47 Z2200 47),Z7047,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7787 u46 46) u95 95),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3585,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z941,(R Z4906 u91 91),Z941,Z941⟩,⟨(R u65 Z1700 65),Z6471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7242,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3827,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1119,(R (R Z5158 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z6787,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z7430 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4210 u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5401 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),Z6917,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2982 121),(R Z7623 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4656 u48 48) u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1469,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1469,Z1469⟩,⟨Z2242,(R Z7073 u95 95),Z2242,Z2242⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z754 u95 95) u111 111),(R Z4746 u78 78),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1517,(R (R Z5818 u48 48) u112 112),Z1517,Z1517⟩,⟨Z2330,Z7122,Z2330,Z2330⟩⟩,⟨⟨(R u1 Z186 1),Z3642,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z990 4),(R Z5011 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,Z6719,Z1782,Z1782⟩,⟨Z2699,Z7301,Z2699,Z2699⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨Z1155,(R (R Z5228 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1961,Z6829,Z1961,Z1961⟩,⟨(R u128 Z2890 128),Z7463,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4341 u48 48) u91 91) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1328,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),Z1328,Z1328⟩,⟨Z2160,Z6964,Z2160,Z2160⟩,⟨(R Z3075 u64 64),Z7667,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4794 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1565,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1565,Z1565⟩,⟨(R u47 Z2413 47),Z7176,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨Z249,Z3725,Z249,Z249⟩,⟨(R u53 Z1038 53),Z5061,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),Z6740,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z7356,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R (R (R Z4021 u48 48) u78 78) u112 112),Z440,Z440⟩,⟨(R Z1203 u32 32),(R (R Z5294 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z1986 47),Z6864,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2921 57),(R Z7513 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z644,(R Z4410 u124 124),Z644,Z644⟩,⟨Z1351,(R (R Z5567 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2183,(R Z7001 u95 95),Z2183,Z2183⟩,⟨(R u128 Z3196 128),Z7741,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3551,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u114 Z899 114),(R (R Z4865 u78 78) u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6280 u46 46),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7205,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z304,Z3787,Z304,Z304⟩,⟨Z1090,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1090,Z1090⟩,⟨(R u68 Z1864 68),Z6767,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7411,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z514,Z4142,Z514,Z514⟩,⟨(R u96 Z1228 96),(R (R Z5356 u48 48) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6896,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7582,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z669,(R (R Z4564 u48 48) u112 112),Z669,Z669⟩,⟨Z1418,(R (R (R Z5690 u48 48) u112 112) u124 124),Z1418,Z1418⟩,⟨Z2219,Z7055,Z2219,Z2219⟩,⟨Z3323,Z7803,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z956,Z4923,Z956,Z956⟩,⟨Z1734,Z6513,Z1734,Z1734⟩,⟨Z2658,Z7251,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z345 4),Z3832,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1123,(R (R (R Z5175 u48 48) u112 112) u124 124),Z1123,Z1123⟩,⟨Z1924,Z6796,Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z7438,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4226 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1296,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1296,Z1296⟩,⟨(R u121 Z2115 121),Z6922,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3002 57),(R Z7639 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,(R (R (R Z4664 u48 48) u112 112) u124 124),Z716,Z716⟩,⟨Z1473,Z5757,Z1473,Z1473⟩,⟨(R Z2264 u48 48),Z7080,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3452,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,(R Z4752 u78 78),Z758,Z758⟩,⟨(R u96 Z1527 96),(R (R Z5822 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2346,(R Z7128 u95 95),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z208 65),Z3649,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),(R (R Z5022 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,Z6724,Z1790,Z1790⟩,⟨(R u53 Z2721 53),Z7310,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3877,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1167,Z5257,Z1167,Z1167⟩,⟨Z1966,(R Z6839 u95 95),Z1966,Z1966⟩,⟨(R u128 Z2896 128),(R Z7470 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z599,(R Z4354 u91 91),Z599,Z599⟩,⟨Z1335,(R (R Z5507 u91 91) u124 124),Z1335,Z1335⟩,⟨Z2164,Z6972,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7688 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1569,(R Z6016 u46 46),Z1569,Z1569⟩,⟨(R u47 Z2417 47),(R Z7184 u46 46),(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z264,Z3730,Z264,Z264⟩,⟨(R u117 Z1058 117),Z5071,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),Z6746,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R (R Z7366 u46 46) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z462,(R Z4042 u78 78),Z462,Z462⟩,⟨(R Z1207 u32 32),(R Z5311 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,Z6872,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7525,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4486 u48 48) u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1363,(R (R Z5571 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2187,Z7009,Z2187,Z2187⟩,⟨(R u128 Z3200 128),(R Z7750 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u114 Z908 114),(R (R (R Z4885 u48 48) u78 78) u112 112),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6377,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7221,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨Z315,Z3801,Z315,Z315⟩,⟨Z1099,Z5113,Z1099,Z1099⟩,⟨(R u53 Z1877 53),Z6773,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7419 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z519,(R (R Z4161 u48 48) u112 112),Z519,Z519⟩,⟨(R u57 Z1242 57),(R Z5371 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6904,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2952 57),Z7591,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4593 u48 48) u112 112),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 Z1432 96),(R (R (R Z5710 u48 48) u103 103) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2230,(R Z7059 u95 95),Z2230,Z2230⟩,⟨Z3339,(R Z7828 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3606,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z968 u91 91),(R Z4937 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1739,Z6549,Z1739,Z1739⟩,⟨(R Z2662 u113 113),(R Z7260 u95 95),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u4 Z352 4),Z3839,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨(R Z1945 u46 46),(R Z6802 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2833 117),(R Z7444 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4238,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1305,(R Z5430 u91 91),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z6934,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z7645,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4669 u48 48) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R Z1495 u95 95),(R (R Z5770 u48 48) u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2270,Z7089,Z2270,Z2270⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z4766 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1533,(R (R Z5843 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2382,Z7135,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z218 65),Z3677,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),(R (R Z5037 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1813 u103 103),Z6732,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2726 53),(R Z7328 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,Z5272,Z1178,Z1178⟩,⟨Z1971,(R Z6844 u46 46),Z1971,Z1971⟩,⟨(R u128 Z2903 128),Z7477,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z609,(R Z4378 u103 103),Z609,Z609⟩,⟨Z1339,(R Z5540 u103 103),Z1339,Z1339⟩,⟨Z2174,(R Z6978 u46 46),Z2174,Z2174⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7701 u46 46) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z875,(R (R (R Z4819 u48 48) u78 78) u112 112),Z875,Z875⟩,⟨Z1573,Z6131,Z1573,Z1573⟩,⟨(R u47 Z2421 47),Z7191,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨Z277,Z3737,Z277,Z277⟩,⟨(R u117 Z1065 117),Z5076,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),Z6753,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7384 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z476,(R Z4064 u91 91),Z476,Z476⟩,⟨Z1211,(R Z5325 u91 91),Z1211,Z1211⟩,⟨Z2040,Z6884,Z2040,Z2040⟩,⟨(R u121 Z2933 121),(R Z7553 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z654,Z4512,Z654,Z654⟩,⟨Z1394,Z5586,Z1394,Z1394⟩,⟨Z2193,Z7038,Z2193,Z2193⟩,⟨(R u128 Z3242 128),(R Z7759 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3579,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z932,(R Z4899 u78 78),Z932,Z932⟩,⟨(R u65 Z1689 65),Z6455,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7234 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R Z330 u103 103),Z3808,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨(R u53 Z1885 53),Z6781,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),(R Z7425 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z532,(R Z4178 u124 124),Z532,Z532⟩,⟨(R u57 Z1254 57),(R (R Z5390 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R Z6908 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2978 121),(R Z7599 u95 95),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z708,(R (R Z4622 u48 48) u112 112),Z708,Z708⟩,⟨Z1453,(R Z5731 u103 103),Z1453,Z1453⟩,⟨(R Z2238 u111 111),Z7069,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u114 Z1746 114),(R (R Z6585 u46 46) u95 95),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2671,(R Z7279 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z366 68),Z3858,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1132,(R Z5208 u91 91),Z1132,Z1132⟩,⟨(R Z1949 u46 46),Z6812,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2847 117),Z7451,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4274,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1312,(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),Z1312,Z1312⟩,⟨Z2131,Z6940,Z2131,Z2131⟩,⟨(R u121 Z3036 121),Z7650,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 Z724 47),Z4714,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1499 u95 95),Z5784,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7103 u46 46),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z742,(R (R Z4740 u78 78) u103 103),Z742,Z742⟩,⟨Z1508,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1508,Z1508⟩,⟨(R Z2320 u46 46),(R Z7114 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3635,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z986 4),(R (R Z4995 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1760,Z6716,Z1760,Z1760⟩,⟨(R u114 Z2693 114),(R Z7298 u95 95),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3864,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1146,(R Z5217 u91 91),Z1146,Z1146⟩,⟨Z1955,Z6823,Z1955,Z1955⟩,⟨(R Z2880 u64 64),(R (R Z7457 u46 46) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4314 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1320,(R Z5484 u91 91),Z1320,Z1320⟩,⟨Z2152,Z6949,Z2152,Z2152⟩,⟨Z3072,Z7662,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z4784 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,(R (R Z5848 u48 48) u112 112),Z1544,Z1544⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7163 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩⟩,⟨⟨Z242,Z3707,Z242,Z242⟩,⟨(R u53 Z1027 53),Z5053,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),Z6737,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z7344 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,(R Z5289 u124 124),Z1186,Z1186⟩,⟨Z1976,Z6857,Z1976,Z1976⟩,⟨(R u57 Z2917 57),Z7506,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z639,(R (R Z4395 u48 48) u112 112),Z639,Z639⟩,⟨Z1346,(R (R Z5559 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2179,Z6994,Z2179,Z2179⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7735 u95 95),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3547,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u114 Z894 114),(R (R (R (R Z4852 u48 48) u78 78) u103 103) u112 112),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u96 Z1644 96),(R Z6220 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u114 Z2601 114),(R Z7198 u46 46),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z301,Z3763,Z301,Z301⟩,⟨Z1082,Z5086,Z1082,Z1082⟩,⟨(R u68 Z1860 68),Z6762,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7405,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4126,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1222 96),Z5336,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2056 u48 48),Z6890,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2940 121),(R Z7574 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z663,(R (R Z4561 u48 48) u112 112),Z663,Z663⟩,⟨Z1409,Z5686,Z1409,Z1409⟩,⟨(R u47 Z2207 47),(R Z7049 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7792 u46 46) u95 95),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z942,(R (R Z4914 u48 48) u112 112),Z942,Z942⟩,⟨(R Z1706 u113 113),Z6473,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2647,Z7243,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z339 4),Z3828,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1120,(R (R Z5165 u48 48) u112 112),Z1120,Z1120⟩,⟨(R u117 Z1914 117),Z6788,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z7432,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4214,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z5402 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6919,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,(R Z7628 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z713,(R (R Z4658 u48 48) u112 112),Z713,Z713⟩,⟨Z1470,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1470,Z1470⟩,⟨Z2245,Z7076,Z2245,Z2245⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z755 u95 95) u111 111),(R (R Z4748 u78 78) u124 124),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1518,(R (R Z5819 u48 48) u112 112),Z1518,Z1518⟩,⟨(R Z2342 u111 111),Z7123,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3644,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),(R (R Z5014 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,Z6720,Z1787,Z1787⟩,⟨(R u114 Z2704 114),Z7302,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1156,(R Z5232 u124 124),Z1156,Z1156⟩,⟨Z1962,(R Z6830 u95 95),Z1962,Z1962⟩,⟨Z2891,Z7466,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1329,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1329,Z1329⟩,⟨(R Z2161 u46 46),Z6965,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3078 u64 64),(R Z7674 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4795 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,(R (R Z5852 u48 48) u112 112),Z1566,Z1566⟩,⟨(R u47 Z2414 47),Z7178,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨Z250,Z3726,Z250,Z250⟩,⟨(R u53 Z1039 53),(R (R Z5066 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1831 4),Z6742,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z7358 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z453,(R (R (R Z4023 u48 48) u78 78) u112 112),Z453,Z453⟩,⟨(R Z1204 u32 32),(R (R (R Z5295 u48 48) u112 112) u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u47 Z1988 47),(R Z6865 u46 46),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u57 Z2922 57),Z7516,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z645,Z4414,Z645,Z645⟩,⟨Z1352,(R (R Z5568 u48 48) u112 112),Z1352,Z1352⟩,⟨Z2184,(R Z7002 u95 95),Z2184,Z2184⟩,⟨(R u128 Z3197 128),(R Z7744 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z901,(R (R (R Z4869 u48 48) u78 78) u112 112),Z901,Z901⟩,⟨(R u96 Z1649 96),(R Z6316 u95 95),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7206 u95 95),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z306,Z3789,Z306,Z306⟩,⟨Z1093,(R Z5100 u91 91),Z1093,Z1093⟩,⟨Z1865,Z6768,Z1865,Z1865⟩,⟨(R u117 Z2782 117),Z7412,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z515,(R Z4146 u103 103),Z515,Z515⟩,⟨Z1231,(R Z5363 u103 103),Z1231,Z1231⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6897 u46 46),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2947 57),(R Z7584 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4570,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1419 u32 32),(R (R Z5691 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2223,Z7056,Z2223,Z2223⟩,⟨Z3325,Z7806,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z964 u91 91),Z4929,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1735 u50 50),(R Z6517 u46 46),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2659,Z7252,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1124,(R (R Z5176 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1928,Z6799,Z1928,Z1928⟩,⟨(R u53 Z2820 53),Z7439,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4227 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1299,(R Z5427 u91 91),Z1299,Z1299⟩,⟨(R u121 Z2117 121),(R Z6923 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3003 57),Z7641,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z717,(R (R Z4666 u48 48) u112 112),Z717,Z717⟩,⟨Z1479,(R (R Z5761 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2266,Z7085,Z2266,Z2266⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u32 32),(R (R Z4753 u78 78) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1528 96),Z5834,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2347 u111 111),Z7131,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3651,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),Z5028,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1793,Z6725,Z1793,Z1793⟩,⟨(R u53 Z2722 53),(R Z7316 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1174,(R (R (R Z5261 u48 48) u103 103) u112 112),Z1174,Z1174⟩,⟨Z1968,Z6841,Z1968,Z1968⟩,⟨(R u128 Z2899 128),Z7472,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z602,(R (R Z4358 u91 91) u124 124),Z602,Z602⟩,⟨Z1336,(R Z5508 u91 91),Z1336,Z1336⟩,⟨Z2166,(R Z6973 u95 95),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7691,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z859 u113 113),(R (R Z4804 u78 78) u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1570,Z6077,Z1570,Z1570⟩,⟨(R u47 Z2418 47),Z7188,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z270,Z3732,Z270,Z270⟩,⟨(R u117 Z1059 117),Z5072,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),Z6749,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7368 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z464,Z4052,Z464,Z464⟩,⟨(R Z1208 u32 32),Z5312,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2031,(R Z6874 u46 46),Z2031,Z2031⟩,⟨(R u57 Z2929 57),(R Z7527 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4498,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1364,Z5582,Z1364,Z1364⟩,⟨Z2188,Z7010,Z2188,Z2188⟩,⟨Z3209,Z7754,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3570,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z911,(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124),Z911,Z911⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6379,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2613,Z7228,Z2613,Z2613⟩⟩,⟨⟨Z321,Z3803,Z321,Z321⟩,⟨Z1100,Z5114,Z1100,Z1100⟩,⟨(R u53 Z1879 53),Z6774,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7421,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z520,(R (R Z4163 u48 48) u112 112),Z520,Z520⟩,⟨(R u57 Z1244 57),(R (R Z5375 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u112 112),Z6905,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2953 57),Z7592,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,(R (R Z4594 u48 48) u112 112),Z705,Z705⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5718 u48 48) u103 103) u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2235,Z7062,Z2235,Z2235⟩,⟨Z3341,Z7835,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3609,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z969 u91 91),(R (R Z4945 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u114 Z1741 114),(R Z6553 u46 46),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2663 u113 113),(R (R Z7261 u46 46) u95 95),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u4 Z353 4),Z3840,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1128,(R (R Z5201 u48 48) u112 112),Z1128,Z1128⟩,⟨(R Z1946 u46 46),Z6807,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2836 117),Z7447,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4242 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1308,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1308,Z1308⟩,⟨(R u121 Z2125 121),Z6935,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z7646,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4670 u48 48) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R Z1496 u95 95),(R (R (R Z5771 u48 48) u112 112) u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2272,Z7095,Z2272,Z2272⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z790 96),(R Z4767 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1535,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1535,Z1535⟩,⟨Z2391,(R Z7139 u95 95),Z2391,Z2391⟩⟩,⟨⟨(R u65 Z219 65),Z3679,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),(R (R Z5038 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1814 u103 103),Z6733,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),Z7333,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1179 u95 95),Z5273,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1972,Z6846,Z1972,Z1972⟩,⟨(R u128 Z2905 128),(R Z7479 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z615,Z4382,Z615,Z615⟩,⟨Z1340,(R (R Z5544 u48 48) u112 112),Z1340,Z1340⟩,⟨Z2175,Z6982,Z2175,Z2175⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7713,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3536,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,(R Z4822 u78 78),Z885,Z885⟩,⟨(R Z1574 u32 32),Z6145,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7192,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),Z3738,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1067 117),Z5078,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),Z6754,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z7388 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,⟨Z1212,(R Z5326 u91 91),Z1212,Z1212⟩,⟨Z2042,Z6886,Z2042,Z2042⟩,⟨(R u121 Z2934 121),(R Z7562 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z655,(R (R (R Z4526 u48 48) u103 103) u112 112),Z655,Z655⟩,⟨Z1396,(R (R (R Z5656 u48 48) u103 103) u112 112),Z1396,Z1396⟩,⟨(R u47 Z2194 47),Z7042,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z7776 u95 95),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3581,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z935,(R Z4900 u78 78),Z935,Z935⟩,⟨(R u65 Z1692 65),Z6456,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7238,Z2639,Z2639⟩⟩,⟨⟨(R Z332 u103 103),Z3809,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1110,(R (R (R Z5141 u48 48) u103 103) u112 112),Z1110,Z1110⟩,⟨(R u53 Z1887 53),Z6782,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2806,Z7426,Z2806,Z2806⟩⟩,⟨⟨(R Z540 u91 91),Z4182,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z5398 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),Z6911,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2979 121),(R Z7600 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4624 u48 48) u112 112),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1458,(R (R (R Z5733 u48 48) u103 103) u112 112),Z1458,Z1458⟩,⟨Z2239,Z7070,Z2239,Z2239⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3620,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z978 4),(R Z4961 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1749,(R (R Z6588 u46 46) u95 95),Z1749,Z1749⟩,⟨Z2683,Z7294,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z367 68),Z3859,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1134,(R Z5210 u91 91),Z1134,Z1134⟩,⟨(R Z1950 u46 46),(R Z6814 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2857 u103 103),(R Z7453 u95 95),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4285 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1313,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1313,Z1313⟩,⟨Z2136,Z6941,Z2136,Z2136⟩,⟨(R u121 Z3037 121),(R Z7654 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4724 u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1500,(R (R Z5789 u48 48) u112 112),Z1500,Z1500⟩,⟨(R Z2292 u124 124),Z7107,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z752 u95 95),(R Z4743 u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1509,(R (R Z5800 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2326,Z7118,Z2326,Z2326⟩⟩,⟨⟨(R u1 Z180 1),Z3637,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z987 4),Z5001,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z6717,Z1765,Z1765⟩,⟨(R u114 Z2696 114),Z7299,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z379 68),Z3866,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1151,(R (R Z5219 u91 91) u124 124),Z1151,Z1151⟩,⟨Z1957,(R Z6825 u46 46),Z1957,Z1957⟩,⟨(R Z2881 u64 64),(R Z7459 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4326 u91 91) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1322,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1322,Z1322⟩,⟨(R Z2157 u46 46),Z6953,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3073 u64 64),(R Z7663 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R Z4785 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1551 u78 78),(R (R Z5849 u48 48) u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z7168 u46 46),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩⟩,⟨⟨Z243,Z3710,Z243,Z243⟩,⟨(R u53 Z1032 53),(R Z5058 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),Z6738,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7349 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3978 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1189,Z5291,Z1189,Z1189⟩,⟨(R u47 Z1982 47),Z6861,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2918 57),(R Z7508 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z640,(R (R Z4396 u48 48) u112 112),Z640,Z640⟩,⟨Z1347,Z5562,Z1347,Z1347⟩,⟨Z2180,Z6995,Z2180,Z2180⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7736 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3548,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z895,(R (R Z4855 u78 78) u103 103),Z895,Z895⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6236,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u114 Z2602 114),Z7200,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z302,Z3784,Z302,Z302⟩,⟨Z1087,(R Z5088 u91 91),Z1087,Z1087⟩,⟨(R u68 Z1862 68),Z6764,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z7407 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,(R Z4130 u91 91),Z493,Z493⟩,⟨(R u96 Z1223 96),Z5338,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,(R Z6892 u95 95),Z2068,Z2068⟩,⟨(R u121 Z2941 121),Z7576,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z664,(R (R Z4562 u48 48) u112 112),Z664,Z664⟩,⟨Z1410,(R (R Z5688 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2213,Z7051,Z2213,Z2213⟩,⟨Z3317,Z7797,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z944,Z4921,Z944,Z944⟩,⟨Z1712,(R Z6477 u46 46),Z1712,Z1712⟩,⟨Z2648,(R Z7248 u95 95),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3829,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1121,(R (R Z5173 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u117 Z1917 117),(R Z6789 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z7434,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z546,Z4222,Z546,Z546⟩,⟨(R Z1282 u91 91),Z5413,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2102 57),Z6920,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),Z7633,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4660 u48 48) u112 112),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1471,(R Z5749 u103 103),Z1471,Z1471⟩,⟨Z2256,Z7077,Z2256,Z2256⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z4749 u78 78),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1519,(R (R (R Z5820 u48 48) u112 112) u124 124),Z1519,Z1519⟩,⟨(R Z2344 u111 111),(R Z7124 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3645,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z5016,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,Z6721,Z1788,Z1788⟩,⟨(R u114 Z2705 114),(R Z7303 u46 46),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1158,Z5233,Z1158,Z1158⟩,⟨Z1963,Z6833,Z1963,Z1963⟩,⟨(R u128 Z2893 128),Z7468,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4343 u48 48) u91 91) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1330,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1330,Z1330⟩,⟨(R Z2162 u46 46),Z6966,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7676,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z4796 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1567,(R Z5993 u95 95),Z1567,Z1567⟩,⟨(R u47 Z2415 47),(R Z7179 u95 95),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨Z251,Z3727,Z251,Z251⟩,⟨(R u117 Z1053 117),Z5068,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),Z6743,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),(R Z7364 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z459,(R (R (R Z4024 u48 48) u78 78) u112 112),Z459,Z459⟩,⟨Z1205,(R (R Z5296 u48 48) u112 112),Z1205,Z1205⟩,⟨(R u47 Z1995 47),Z6869,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2926 57),(R Z7518 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4416,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1355,(R (R (R Z5569 u48 48) u112 112) u124 124),Z1355,Z1355⟩,⟨Z2185,(R Z7003 u95 95),Z2185,Z2185⟩,⟨(R u128 Z3198 128),Z7748,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u114 Z903 114),(R (R (R Z4876 u48 48) u78 78) u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6329,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7217,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z307,Z3792,Z307,Z307⟩,⟨Z1095,(R Z5101 u91 91),Z1095,Z1095⟩,⟨Z1871,Z6769,Z1871,Z1871⟩,⟨(R u117 Z2783 117),(R Z7414 u95 95),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z517,Z4150,Z517,Z517⟩,⟨Z1235,(R (R (R Z5366 u48 48) u103 103) u112 112),Z1235,Z1235⟩,⟨(R Z2079 u103 103),Z6901,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2949 57),Z7586,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4574,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1420 u32 32),(R (R Z5692 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2224,Z7057,Z2224,Z2224⟩,⟨Z3331,Z7810,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3595,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z966,(R (R Z4930 u48 48) u112 112),Z966,Z966⟩,⟨(R Z1736 u50 50),(R Z6520 u46 46),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2660 u113 113),(R Z7253 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1125,(R (R Z5177 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1931,Z6800,Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R Z7440 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4228 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1300,(R (R Z5428 u91 91) u124 124),Z1300,Z1300⟩,⟨(R u121 Z2119 121),(R Z6928 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),(R Z7643 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4667 u48 48) u112 112),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1481,(R Z5765 u124 124),Z1481,Z1481⟩,⟨(R Z2267 u48 48),(R Z7086 u95 95),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z780 u48 48),(R Z4754 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u96 Z1530 96),(R Z5836 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2379,Z7132,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z213 65),Z3674,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),(R (R Z5029 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1799,Z6726,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z7320,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1176 u95 95),(R Z5263 u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1969,Z6842,Z1969,Z1969⟩,⟨(R u128 Z2900 128),Z7474,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z603,(R Z4362 u91 91),Z603,Z603⟩,⟨Z1337,(R (R Z5525 u48 48) u112 112),Z1337,Z1337⟩,⟨Z2167,Z6975,Z2167,Z2167⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7693 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3527,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,(R (R Z4805 u78 78) u91 91),Z864,Z864⟩,⟨Z1571,(R Z6088 u46 46),Z1571,Z1571⟩,⟨(R u47 Z2419 47),Z7189,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R Z275 u78 78),Z3733,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1062 117),(R Z5073 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),Z6750,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7373 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z466,Z4056,Z466,Z466⟩,⟨Z1209,(R Z5313 u91 91),Z1209,Z1209⟩,⟨Z2033,Z6876,Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R Z7533 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4502 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1365,(R Z5584 u124 124),Z1365,Z1365⟩,⟨Z2189,(R Z7023 u46 46),Z2189,Z2189⟩,⟨Z3211,(R Z7755 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z917,(R (R (R Z4887 u48 48) u78 78) u112 112),Z917,Z917⟩,⟨(R u1 Z1663 1),Z6425,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7229 u95 95),Z2623,Z2623⟩⟩,⟨⟨Z328,Z3805,Z328,Z328⟩,⟨Z1101,(R (R Z5131 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u53 Z1881 53),(R Z6775 u46 46),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2787 117),Z7423,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z523,(R (R Z4164 u48 48) u112 112),Z523,Z523⟩,⟨(R u57 Z1248 57),(R Z5379 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,⟨(R u57 Z2956 57),(R Z7593 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,(R (R Z4595 u48 48) u112 112),Z706,Z706⟩,⟨Z1447,(R Z5724 u103 103),Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z7063,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3351,(R Z7838 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3610,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z970,(R Z4954 u91 91),Z970,Z970⟩,⟨Z1743,(R Z6556 u46 46),Z1743,Z1743⟩,⟨(R Z2665 u113 113),(R Z7263 u95 95),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z1947,Z6808,Z1947,Z1947⟩,⟨(R u117 Z2843 117),Z7448,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4246,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1310,(R Z5449 u91 91),Z1310,Z1310⟩,⟨(R u121 Z2126 121),Z6936,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z7647,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z722,(R (R Z4671 u48 48) u112 112),Z722,Z722⟩,⟨(R Z1497 u95 95),(R (R Z5772 u48 48) u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2289 u112 112) u124 124),Z7097,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z792 96),(R (R Z4769 u78 78) u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1537 96),(R (R Z5845 u48 48) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2395 u112 112),(R (R Z7141 u46 46) u95 95),(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨Z225,Z3684,Z225,Z225⟩,⟨(R u68 Z1016 68),(R (R (R Z5039 u48 48) u112 112) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z6734,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z7334 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1180 u95 95),Z5275,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1973,(R Z6850 u95 95),Z1973,Z1973⟩,⟨Z2908,Z7481,Z2908,Z2908⟩⟩,⟨⟨Z624,Z4390,Z624,Z624⟩,⟨Z1342,Z5547,Z1342,Z1342⟩,⟨Z2176,(R Z6983 u95 95),Z2176,Z2176⟩,⟨Z3158,(R Z7728 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z887 u50 50),(R (R Z4823 u78 78) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1577 u32 32),Z6149,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u114 Z2598 114),(R Z7193 u95 95),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3739,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1069 117),Z5080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z6755 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z7393 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4096 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1213 96),(R Z5329 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2046,Z6887,Z2046,Z2046⟩,⟨(R u121 Z2935 121),Z7567,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,(R (R (R Z4528 u48 48) u103 103) u112 112),Z657,Z657⟩,⟨Z1398,(R (R Z5665 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u47 Z2196 47),Z7043,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z7783 u46 46) u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3582,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z938,(R (R Z4901 u78 78) u124 124),Z938,Z938⟩,⟨(R u65 Z1694 65),(R Z6457 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,(R Z7239 u95 95),Z2644,Z2644⟩⟩,⟨⟨(R Z333 u103 103),Z3823,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1113,(R (R Z5145 u103 103) u124 124),Z1113,Z1113⟩,⟨(R u117 Z1903 117),Z6783,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z7428,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z541,Z4190,Z541,Z541⟩,⟨(R u121 Z1270 121),(R (R Z5399 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2093 57),Z6912,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R (R Z7601 u46 46) u95 95),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨Z710,(R Z4638 u124 124),Z710,Z710⟩,⟨Z1459,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1459,Z1459⟩,⟨(R Z2240 u111 111),Z7071,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3625,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z980 4),(R (R Z4963 u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u114 Z1750 114),(R Z6660 u46 46),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2684,Z7295,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z371 68),Z3860,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1135,(R Z5212 u91 91),Z1135,Z1135⟩,⟨Z1951,Z6819,Z1951,Z1951⟩,⟨Z2859,(R Z7454 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4286 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1316,(R Z5472 u91 91),Z1316,Z1316⟩,⟨Z2138,(R Z6942 u46 46),Z2138,Z2138⟩,⟨(R u121 Z3039 121),(R Z7655 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z732,Z4730,Z732,Z732⟩,⟨Z1505,Z5795,Z1505,Z1505⟩,⟨(R (R Z2293 u112 112) u124 124),Z7108,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37971 ok37971)
