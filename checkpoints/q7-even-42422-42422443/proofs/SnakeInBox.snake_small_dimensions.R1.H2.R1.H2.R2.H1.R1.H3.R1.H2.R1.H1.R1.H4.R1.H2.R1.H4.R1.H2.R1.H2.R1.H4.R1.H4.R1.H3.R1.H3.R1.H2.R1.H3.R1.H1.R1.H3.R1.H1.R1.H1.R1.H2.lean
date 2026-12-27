import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29016 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 8855256905078282829868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698520779) (lf 9371972930014716657754) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 114354578489376) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 819749699107340332) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 1008906384169156660) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 13288128572) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1116992772072472630) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 119860458373196) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454570696) (lf 12348842040) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1024123)) (node (node (lf 120956615032972) (lf 119855693643860) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 123158993207372) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 90169483231246) (lf 1892579) (lf 1892579)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 1384613) (lf 7896125292435443646508) (lf 1384613) (lf 1384613)) (node (lf 100344827939109294114947084) (lf 124803965255692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 101166076067876) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652990688889487364) (lf 819750798753185838) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 123157382545460) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 15234203680) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 114362497499206) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 1835141) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322647) (lf 16912449614) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 16845881406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093884496544902529118)) (node (node (lf 122056126677134) (lf 1035945571099918422) (lf 122056126677134) (lf 122056126677134)) (node (lf 1613893) (lf 139646433132622) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 747678906030800916) (lf 16040911015) (lf 16040911015)) (lf 3522863))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 98967723868206) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1022425976594284558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 107763280150566) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 12080685108) (lf 9731956875) (lf 9731956875)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1022438072698765348) (lf 119311441748167) (lf 119311441748167)) (lf 8121147495)) (node (node (lf 3825410071) (lf 963882479369502796) (lf 3825410071) (lf 3825410071)) (node (lf 94300641405253634983526424) (lf 139652339056726) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353229) (lf 15235481688) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 11476967587) (lf 1144034161180262490) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1135039055815114830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 90170020102166) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3211583))) (node (node (node (lf 598057) (lf 3391869) (lf 598057) (lf 598057)) (node (lf 1062946280693907596) (lf 123156979892270) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396576851988690042896) (lf 1130525562193559572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507057660081) (lf 120958090969136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456911) (lf 1116991672560844852) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 981884780365381686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1022418282294476848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 155032951603210) (lf 119855693643854) (lf 155032951603210) (lf 155032951603210)) (node (lf 68723570810925) (lf 136354743648356) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587355) (lf 91268860657676) (lf 17114587355) (lf 17114587355)) (lf 3195157)) (node (node (lf 6641602578041397330052) (lf 1135043454465704056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 1144050653250650196) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 96767358402586) (lf 2056429) (lf 2056429)) (lf 3440975)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 112161729380396) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 13153894432) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812045835) (lf 94566926155820) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 117659824472116) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 1022413882771505178) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 14898937916) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1144014369970962486) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 131955086458956) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454455960) (lf 124807857881148) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2089211)) (node (node (lf 14765162636) (lf 126452897726548) (lf 14765162636) (lf 14765162636)) (node (lf 1556656) (lf 1008926176989364300) (lf 1556656) (lf 1556656)) (node (lf 13134604257418382426180) (lf 9529950222) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178789))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9371864818334892130348) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1022418279878557708) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 8117450188125295378468) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 918829990555516974) (lf 9731940491) (lf 9731940491)) (node (lf 16174686383) (lf 1116991671688134708) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 124809065988128) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 120960238452816) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546404981246148614) (lf 15436128358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1835092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 1022438074980466758) (lf 68725718605909) (lf 68725718605909)) (lf 115457101795695841518534718)) (node (node (lf 999903581216882830) (lf 1135024762902249558) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926090784102505085681668) (lf 123159932780622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175128805) (lf 7969822183543728963604) (lf 16175128805) (lf 16175128805)) (lf 3424565))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 59927477723149) (lf 11677630510) (lf 59927477723149) (lf 59927477723149)) (node (lf 52232238784527) (lf 15234875406) (lf 52232238784527) (lf 52232238784527)) (node (lf 1144046262788341934) (lf 118758396592166) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1187857) (lf 98965106835508) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1022418281623388198) (lf 135804250415303) (lf 135804250415303)) (lf 8523800663)) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974313) (lf 131956025983066) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364451415) (lf 16846127196) (lf 69825364451415) (lf 69825364451415)) (lf 3326217)) (node (node (lf 12013887651) (lf 139653010202750) (lf 12013887651) (lf 12013887651)) (node (lf 963880284776317062) (lf 1135024762163740756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117024664419893416) (lf 101165136543766) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3195205))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 123156979941422) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579145) (lf 1022407285433204758) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 8117450199120411656248) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 918834388467810358) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 8486466144289054965814) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 1022435874480783408) (lf 66526426865737) (lf 66526426865737)) (lf 1693419988264583256)) (node (node (lf 1269907) (lf 125353386082382) (lf 1269907) (lf 1269907)) (node (lf 174826577117230) (lf 136354877866086) (lf 174826577117230) (lf 174826577117230)) (node (lf 123710025212113) (lf 108861046964236) (lf 123710025212113) (lf 123710025212113)) (lf 3326229)) (node (node (lf 1368103) (lf 6641611587432091074604) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 9371927891819419615318) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 114359544709146) (lf 2056431) (lf 2056431)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 119858310889516) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688525) (lf 1080990369439416422) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177957) (lf 14496235552) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 1026915281966759980) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 131953475846196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 972862188551864346) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 8191327250706466537534) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1105998) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 688206) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 811068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020088513050675347516)) (node (node (lf 12819062927) (lf 138547525812308) (lf 12819062927) (lf 12819062927)) (node (lf 4765294659) (lf 1135030265090900044) (lf 4765294659) (lf 4765294659)) (node (lf 16443547813) (lf 114358739402766) (lf 16443547813) (lf 16443547813)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 1144008871808450604) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 1022438071088152588) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 118758262374436) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758505101) (lf 963865986829303854) (lf 13758505101) (lf 13758505101)) (node (lf 132503030833297) (lf 1135030263480287284) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470487) (lf 2056224) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712114405) (lf 122060286967896) (lf 16712114405) (lf 16712114405))) (node (node (lf 118209782161559) (lf 16644104312) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 16643981396) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 972891875365814352) (lf 139103322218715) (lf 139103322218715)) (lf 1148555359906676926)) (node (node (lf 19327623184) (lf 123159933149274) (lf 19327623184) (lf 19327623184)) (node (lf 918844288368394372) (lf 1144034160575987790) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175128745) (lf 8191237155624174780436) (lf 16175128745) (lf 16175128745)) (lf 3473719))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 125356003328046) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 1022413882368851988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 101166881374256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957263) (lf 963869285364187188) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579221) (lf 100061195911222) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1022431475763118118) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 10268893333) (lf 1117004866834595916) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 15302656100) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 6493920523659648335884) (lf 123710025195735) (lf 123710025195735)) (lf 3293453)) (node (node (lf 88253503491431971867082756) (lf 1117018060839911524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 1135026961187029076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 8117504223624242528278) (lf 893003) (lf 893003)) (lf 3162439))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1035951071275302958) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 124804636573718) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007667) (lf 114361557975096) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 100064484294710) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 9371927874227233570870) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601361141784) (lf 11812167728) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 16712130777)) (node (node (lf 14698111115) (lf 131950455947342) (lf 14698111115) (lf 14698111115)) (node (lf 17114325175) (lf 138554572243056) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 122055186694156) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277079)) (node (node (lf 88859811120682653817520134) (lf 9371756731943835041836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712329) (lf 9372026971011221946454) (lf 1712329) (lf 1712329)) (node (lf 1859755) (lf 936838887815544864) (lf 1859755) (lf 1859755)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 131952938975276) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 1144052858850623612) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 747687702123823140) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 1116987274514333740) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 7896125296833490157620) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 124805575901216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645284720644) (lf 14362402902) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015642841255) (lf 15301640270) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350171) (lf 972881979761164350) (lf 122610379350171) (lf 122610379350171)) (lf 139105000128748)) (node (node (lf 14966513807) (lf 123159664697430) (lf 14966513807) (lf 14966513807)) (node (lf 13624729795) (lf 117653516222542) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 82473304375316) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457325))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 1144037462198173740) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1130485979371716622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 96768163708966) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863553039) (lf 1080959577141149742) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 12214452278) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1022421580024102948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443547829)) (node (node (lf 7896026202252887867526) (lf 17046683655) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279119913) (lf 15034138710) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353243) (lf 16846028880) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649892996) (lf 138553498501198) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16711983305) (lf 84672461881366) (lf 16711983305) (lf 16711983305)) (lf 3277113))) (node (node (node (lf 204817) (lf 3473785) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 138550143057966) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1130511268542185492) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 108863462883376) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288604689) (lf 1026919680013271092) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1080963973643878454) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 11140882470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130743)) (node (node (lf 14563877013) (lf 8926167118) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 16913268860) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 738667307118886924) (lf 15101321431) (lf 15101321431)) (lf 3244303)) (node (node (lf 125906229436579) (lf 1135033558861054054) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 138553498501204) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 122055857782806) (lf 811083) (lf 811083)) (lf 3440973))) (node (node (node (lf 1384593) (lf 98965106622469) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 9150611976940543574062) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823225868432) (lf 1022431474689376278) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 120958627840056) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570224147) (lf 123157517230134) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296204436) (lf 9150620988537844842550) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136903762043081) (lf 1130512370469748792) (lf 136903762043081) (lf 136903762043081)) (lf 136905641107641)) (node (node (lf 14832328853) (lf 138547525812302) (lf 14832328853) (lf 14832328853)) (node (lf 12819292335) (lf 139654889193596) (lf 12819292335) (lf 12819292335)) (node (lf 123709823844560) (lf 792711602964267022) (lf 123709823844560) (lf 123709823844560)) (lf 3195163)) (node (node (lf 127005875298467) (lf 819749695819005996) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107537483) (lf 1080987070501879898) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 990888681219162144) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473751))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 8486322024707362447494) (lf 9150404810258172526636) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13758980235) (lf 9298194960918998990938) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 120952453562400) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 11543814188) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 112162266251316) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 16845553686) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 13959299132) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1135007170581987382) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930775) (lf 15034056780) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 15235219512) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1040507)) (node (node (lf 14765211796) (lf 15033475156) (lf 14765211796) (lf 14765211796)) (node (lf 12752191664) (lf 1080976068271833164) (lf 12752191664) (lf 12752191664)) (node (lf 1859779) (lf 91268994875406) (lf 1859779) (lf 1859779)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 8043699245025388494892) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1022407284762116108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 882795691481989156) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797105876965343236) (lf 11678031918) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849709) (lf 963869282075836468) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 124807723647008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 8191345269503022563398) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1835143) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 17046683726) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 15235317828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544902529086)) (node (node (lf 122058542629014) (lf 1080981567239487574) (lf 122058542629014) (lf 122058542629014)) (node (lf 55531042021443) (lf 123159664312398) (lf 55531042021443) (lf 55531042021443)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959)) (lf 3309873))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1130512367651176462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 108862791794726) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745239183) (lf 12080021511) (lf 11745239183) (lf 11745239183)) (node (lf 12148170915) (lf 126456051843126) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 15235055652) (lf 119311441748119) (lf 119311441748119)) (lf 8121147479)) (node (node (lf 5972893719) (lf 963882479503720524) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 15034171482) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135030266232520908) (lf 16846094424) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227913)) (node (node (lf 12013838499) (lf 125359359058020) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1144052852273938510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664420122792) (lf 91269531746326) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3244351))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1035923578652573742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540187664) (lf 15234924564) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16174948529) (lf 122057602613296) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 1116992771199762486) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 124806381404208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 1270064574753816586) (lf 119855827861582) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 173726931255340) (lf 138553766936676) (lf 173726931255340) (lf 173726931255340)) (node (lf 17114587351) (lf 96766418878476) (lf 17114587351) (lf 17114587351)) (lf 3227925)) (node (node (lf 8412490009117514285188) (lf 1144050653720461432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 1144052852273938516) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 101165404979226) (lf 1941707) (lf 1941707)) (lf 3457359)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 11543363628) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 1080989269927788644) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 13288128544) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 94567060373548) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 119858847760436) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 124804905009178) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8117450202418946539582) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 13691297868) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 136353133035596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 124808529051708) (lf 1794139) (lf 1794139)) (lf 2056411)) (node (node (lf 10403111055) (lf 136348368306260) (lf 10403111055) (lf 10403111055)) (node (lf 12752191664) (lf 8855419052257054507084) (lf 12752191664) (lf 12752191664)) (node (lf 13134604257418382426148) (lf 107761669537806) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3506535) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 963864884029276204) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 124803965485068) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 107763145932836) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 95666437734446) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 1135006070466052148) (lf 11879686313) (lf 11879686313)) (node (lf 52232775721031) (lf 124809334456352) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 122059750096976) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044238889312262) (lf 16107217008) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 15301640276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 1022439174492110918) (lf 68725718605901) (lf 68725718605901)) (lf 1148555360443678942)) (node (node (lf 158331889188880) (lf 1144031962022789206) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926681079912863791333380) (lf 1035947767908483150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999717) (lf 8117396136133673811988) (lf 16711999717) (lf 16711999717)) (lf 3473717))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104534087) (lf 16845488142) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 8191345251910836518950) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 98964972666932) (lf 1140973581) (lf 1140973581)) (node (lf 819754100241744018) (lf 139650191573046) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 119311441649815) (lf 124805710315558) (lf 119311441649815) (lf 119311441649815)) (lf 8523800631)) (node (node (lf 3825475609) (lf 1035940073407561804) (lf 3825475609) (lf 3825475609)) (node (lf 101717107974297) (lf 136354072559706) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451407) (lf 14898978910) (lf 69825364451407) (lf 69825364451407)) (lf 3195149)) (node (node (lf 8338730055520019054755) (lf 139653010219134) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 123159932780628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117024664285675688) (lf 10066821142) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3227973))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 1135002771931168814) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353741) (lf 1022408384944848918) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 107764488110136) (lf 974947) (lf 974947))) (node (node (lf 936845489248256140) (lf 918834388602028086) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973625493) (lf 8855401025763917086774) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 1130525564072607792) (lf 66526426865689) (lf 66526426865689)) (lf 1693419988264583224)) (node (node (lf 1269899) (lf 126452763508814) (lf 1269899) (lf 1269899)) (node (lf 174830805049390) (lf 138553901154406) (lf 174830805049390) (lf 174830805049390)) (node (lf 123710025179345) (lf 114358605185036) (lf 123710025179345) (lf 123710025179345)) (lf 3162391)) (node (node (lf 56628540153895) (lf 95669054717996) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 1135030265761988694) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 8117540254620284813338) (lf 1958091) (lf 1958091)) (lf 3260753)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 15033794604) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 1135033564967960678) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 999920069864292384) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 1035922481221517356) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 136351522422836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380672499858) (lf 1022438072027676698) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859763) (lf 118760007204926) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 1089620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 14362001486) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 1007676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14020088513050675216444)) (node (node (lf 14966546575) (lf 139646903238740) (lf 14966546575) (lf 14966546575)) (node (lf 13356277955) (lf 1144037464345657420) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 118756785979406) (lf 15369543845) (lf 15369543845)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9371909854331165917228) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 1130525561656688652) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 8191345250811324891172) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758734477) (lf 981880385204600878) (lf 13758734477) (lf 13758734477)) (node (lf 16174686377) (lf 9371972909123995729972) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 1022408385884373028) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 122060555403356) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 16912523388) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 16912449620) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1022435876628267088) (lf 15101305051) (lf 15101305051)) (lf 9408965512754617893054)) (node (node (lf 158331889188880) (lf 1035947769988956250) (lf 158331889188880) (lf 158331889188880)) (node (lf 8412634141899923931268) (lf 125359358771278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999689) (lf 107762072190996) (lf 16711999689) (lf 16711999689)) (lf 3178809))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 126455514972206) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1022418280415428628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792661942320) (lf 11811651632) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 981883683739484212) (lf 2214731789) (lf 2214731789)) (node (lf 33538661834789) (lf 963870381587415094) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976533143) (lf 1022435873809694758) (lf 122609976533143) (lf 122609976533143)) (lf 17114800375)) (node (node (lf 12416393367) (lf 1135019264605519879) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297257) (lf 15436873830) (lf 136901614297257) (lf 136901614297257)) (node (lf 140202833862875) (lf 81373255860236) (lf 140202833862875) (lf 140202833862875)) (lf 3326221)) (node (node (lf 88255274414891845003001860) (lf 1135032459349426276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 125359358771284) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 114359276273686) (lf 909411) (lf 909411)) (lf 3260743))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1080987067549089838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353681) (lf 1022425977131155478) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 8117540271112959230008) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 963870384875814966) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 1135030263614505014) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622509769) (lf 16845766704) (lf 123709622509769) (lf 123709622509769)) (lf 136905775325369)) (node (node (lf 14698111123) (lf 136348502523982) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 139654083887216) (lf 1564847) (lf 1564847)) (node (lf 123709958095064) (lf 81373390077966) (lf 123709958095064) (lf 123709958095064)) (lf 3293463)) (node (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777865) (lf 9298276023513268551766) (lf 1777865) (lf 1777865)) (node (lf 2056395) (lf 11006148640) (lf 2056395) (lf 2056395)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 1384615) (lf 136350985551916) (lf 1384615) (lf 1384615)) (node (lf 51132458639373) (lf 9298194966416557129828) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 91270471270436) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 1135001673023848492) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 8855355988668131672116) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076869) (lf 124805710135328) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 8191345268403510935620) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268876947) (lf 14630821978) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 15435874382) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1022435875420307518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105000128732)) (node (node (lf 14966841495) (lf 123159664713814) (lf 14966841495) (lf 14966841495)) (node (lf 14161600707) (lf 15033073742) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 84672327663636) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522861))) (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (node (lf 26941055131685) (lf 9298194935630231552044) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 124804099473422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 101166210285606) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448974183116652550) (lf 1116988374025961518) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 12214501430) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1022424878559035428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135043461982748852)) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 126458199326806) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218701) (lf 990910671921840216) (lf 139103322218701) (lf 139103322218701)) (lf 3547567)) (node (node (lf 2885984291) (lf 1135026961791287386) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 139653010145358) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 990874387567869974) (lf 16711983273) (lf 16711983273)) (lf 3309881))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 139649654702126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523156041) (lf 1022431474555158548) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 8117504237917893689392) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 1035926879268028468) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 1116992771199713334) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 15235072038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975)) (node (node (lf 14564139161) (lf 9060384846) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 17047486590) (lf 16711622825) (lf 16711622825)) (node (lf 17114603743) (lf 936825693675978764) (lf 17114603743) (lf 17114603743)) (lf 3260687)) (node (node (lf 99517413531813) (lf 1135033558995271782) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 139653010145364) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 10335027226) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457357))) (node (node (node (lf 1646737) (lf 100064618266629) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 9371972905825460846638) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069898653840) (lf 1022435872735952918) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023669) (lf 122058139484216) (lf 2023669) (lf 2023669))) (node (node (lf 3422773267) (lf 1026920779524898870) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 13690847308) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 1022431476971077688) (lf 136903762043033) (lf 136903762043033)) (lf 16711884985)) (node (node (lf 14832328845) (lf 139646903238734) (lf 14832328845) (lf 14832328845)) (node (lf 140200551833775) (lf 112155823816780) (lf 140200551833775) (lf 140200551833775)) (node (lf 827491) (lf 936826793187606542) (lf 827491) (lf 827491)) (lf 3244315)) (node (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553867) (lf 1135030266030424154) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 11811553312) (lf 1941613) (lf 1941613)) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 9297978762848117375020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 9371981937213971415130) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 491552) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 918828890909671468) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 12080234548) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 124804904779802) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 14496235580) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1135007170716205110) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 125358016593996) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570648) (lf 12349038648) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1007707)) (node (node (lf 14765211788) (lf 15033491540) (lf 14765211788) (lf 14765211788)) (node (lf 12752191664) (lf 1135019264605585484) (lf 12752191664) (lf 12752191664)) (node (lf 1859747) (lf 96766553096206) (lf 1859747) (lf 1859747)) (lf 3293473))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 1450153) (lf 1008918478260371500) (lf 1450153) (lf 1450153)) (node (lf 114912724082885) (lf 1022408384273760268) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 11006345252) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270128132100) (lf 11678048302) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702697) (lf 123157382594612) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 124808529051680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 120959567364166) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256632912558071889926) (lf 15301910628) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 14362001492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 16845930564) (lf 1810525) (lf 1810525)) (lf 14093884496544902398014)) (node (node (lf 122058542629006) (lf 1117010364258517078) (lf 122058542629006) (lf 122058542629006)) (node (lf 55531042054213) (lf 1080981565829988430) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 96766955749396) (lf 131407143297191) (lf 131407143297191)) (lf 3162419))) (node (node (node (lf 122887) (lf 3359091) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 112161863598126) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 1022431474152505358) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 8117504232420335550502) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 918833288956182580) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 16845668388) (lf 122610110881991) (lf 122610110881991)) (lf 8121147447)) (node (node (lf 2214797333) (lf 123158993608780) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 125358956118106) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 14764761180) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 11476983971) (lf 138553498574972) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 123159664312404) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080990369708572840) (lf 96767089967126) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3350935))) (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 1062946280693858444) (lf 963865983540953134) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226405969936) (lf 16845537300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919390896) (lf 12348522552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 12214902838) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 8043744286519220420662) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1130512369932877872) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 155037179535378) (lf 15033475150) (lf 155037179535378) (lf 155037179535378)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 101164465455116) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277077)) (node (node (lf 8412526037914533249156) (lf 1144052852743716988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1008926177660452950) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 990876586591354906) (lf 1941675) (lf 1941675)) (lf 3490127)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 11543412780) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688581) (lf 1135032465456332900) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389500973) (lf 13959299104) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885902347) (lf 963864887183458348) (lf 2885902347) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 15033860148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1022421579353014298) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 108864402407486) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 13691314252) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 138552156323916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 124809065988156) (lf 52233044189211) (lf 52233044189211)) (lf 2072701)) (node (node (lf 12819062935) (lf 138546787287045) (lf 12819062935) (lf 12819062935)) (node (lf 1507504) (lf 9298140910026889052236) (lf 1507504) (lf 1507504)) (node (lf 107598678076771388835266596) (lf 108861181181966) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 123156845674540) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1130511268005314572) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 108862657576996) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472331) (lf 95666571952174) (lf 13758472331) (lf 13758472331)) (node (lf 11879686289) (lf 1144013269855010868) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 138003608223776) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 8191345279398627213400) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282175639) (lf 16107233392) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 15435874388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556749) (lf 15235334214) (lf 68725718556749) (lf 68725718556749)) (lf 1148555360443678910)) (node (node (lf 158331889188880) (lf 1144031962157006934) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926681115941660810297348) (lf 1080983764853276750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081639) (lf 101165002326036) (lf 16712081639) (lf 16712081639)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 119858445107246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 124804502126612) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657386792662171728) (lf 120957419880486) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2214731791) (lf 98961684070407) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 918834385179476022) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1022425978204897318) (lf 135804250415255) (lf 135804250415255)) (lf 7986798679)) (node (node (lf 5972959257) (lf 1035940073541779532) (lf 5972959257) (lf 5972959257)) (node (lf 136901614297269) (lf 138553095848026) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418639) (lf 16846143582) (lf 69825364418639) (lf 69825364418639)) (lf 3244301)) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1080983764853276756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 107762206408726) (lf 909421) (lf 909421)) (lf 3260741))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 9371909855430677545006) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 1130494776001740822) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 108863999754296) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 100064484245558) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 9150548930943806783542) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 11811971120) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 13872496543863466033208)) (node (node (lf 1794203) (lf 126452897726542) (lf 1794203) (lf 1794203)) (node (lf 12819292335) (lf 139653412798566) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 118756651761676) (lf 123709890961617) (lf 123709890961617)) (lf 3211543)) (node (node (lf 56628540203047) (lf 9371729710346070769708) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646789) (lf 1144037465016746070) (lf 1646789) (lf 1646789)) (node (lf 1958059) (lf 118757591285786) (lf 1958059) (lf 1958059)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 125355869110316) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1135039062526099568) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 14764703776) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 1035922481355735084) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 138550545711156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369477) (lf 15234973722) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 120959030493246) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 1106004) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 14630469710) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825607806998102042) (lf 2056252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 114852565098911132447113276)) (node (node (lf 14966841499) (lf 981902375437156438) (lf 14966841499) (lf 14966841499)) (node (lf 13624713411) (lf 9298239989218691383372) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 120955809267726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943))) (node (node (node (lf 106501) (lf 3506539) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 9371927868729675431980) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 15234859020) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 120957285662756) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 1026916381612605486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 9298194940028278063156) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1022418281489170468) (lf 52232641372183) (lf 52232641372183)) (lf 16980549861)) (node (node (lf 118209782145171) (lf 16912539772) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 17046683732) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766861) (lf 1022438075651555408) (lf 139103053766861) (lf 139103053766861)) (lf 3162371)) (node (node (lf 158331889188880) (lf 1035947770123173978) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 126458870415438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711999657) (lf 108861583835156) (lf 16711999657) (lf 16711999657)) (lf 3211577))) (node (node (node (lf 204807) (lf 3424633) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 131953073193006) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 124804502355988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657386792527724592) (lf 104465416306736) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3288473613) (lf 123157382996020) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 981884780365332534) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 1022438072832983078) (lf 135804653068439) (lf 135804653068439)) (lf 16712130791)) (node (node (lf 14563877015) (lf 1135019265344110668) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 16107962480) (lf 12416622761) (lf 12416622761)) (node (lf 15101321435) (lf 82472767504396) (lf 15101321435) (lf 15101321435)) (lf 3162383)) (node (node (lf 99517413499043) (lf 1135032459483644004) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 126458870415444) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 118757322850326) (lf 1007727) (lf 1007727)) (lf 3342663))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 1135030263077634094) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080987069898653896) (lf 1130512368188047382) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 811059) (lf 118759604551736) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 981884783251111990) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1144037462869262390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 124806918275128) (lf 136904298930391) (lf 136904298930391)) (lf 16712114393)) (node (node (lf 14698111115) (lf 138547391594574) (lf 14698111115) (lf 14698111115)) (node (lf 17114325167) (lf 138555109113976) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 82472901722126) (lf 123709958095056) (lf 123709958095056)) (lf 3326231)) (node (node (lf 100617059360931) (lf 7527091331768779194412) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 990883183660941344) (lf 2056363) (lf 2056363)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 138550008840236) (lf 11879653541) (lf 11879653541)) (node (lf 59929625468941) (lf 9371981942711529554020) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676909) (lf 96768029491236) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 1135001673158066220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 9371864822732938641460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076821) (lf 124806381305888) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131109) (lf 122058944790596) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 14630838362) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 16107044942) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 12751495230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105000063196)) (node (node (lf 14966841487) (lf 1026938371845161046) (lf 14966841487) (lf 14966841487)) (node (lf 14161633475) (lf 131948912214094) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 9932374036) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408175))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 33538124898341) (lf 9372026947921477763116) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707800064226900869260) (lf 1022408384407977998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 882796790993616934) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961593089371192508422) (lf 1135002772669693998) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691405331) (lf 119858981978166) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038389123694614) (lf 1130511269615927332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023543)) (node (node (lf 1677910037) (lf 112159112151116) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 131955757547606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305037) (lf 1022438076188426328) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 3422855203) (lf 1135026961925505114) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 1117018059967332430) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081609) (lf 10066591766) (lf 16712081609) (lf 16712081609)) (lf 3244349))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 918829987132964910) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177937) (lf 114361021104176) (lf 16175177937) (lf 16175177937))) (node (node (lf 5436219409) (lf 1035926879402246196) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1144014369366589494) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 11141079078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 972878684850667668) (lf 117656670355534) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622809) (lf 126459138850916) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 9395503116) (lf 140202699612375) (lf 140202699612375)) (lf 3326223)) (node (node (lf 125905692598437) (lf 1144040758115811430) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286981) (lf 1135033558256894036) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 90170288537626) (lf 1958125) (lf 1958125)) (lf 3490125))) (node (node (node (lf 1384601) (lf 783720902088310828) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898621072) (lf 1022438071759241238) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056437) (lf 12751192124) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 13690896460) (lf 34638441930803) (lf 34638441930803)) (node (lf 136904298930377) (lf 1022435875017654328) (lf 136904298930377) (lf 136904298930377)) (lf 1121531563521802424)) (node (node (lf 14832279693) (lf 117656670355540) (lf 14832279693) (lf 14832279693)) (node (lf 17114325175) (lf 1135019264605536332) (lf 17114325175) (lf 17114325175)) (node (lf 843875) (lf 990869989521358862) (lf 843875) (lf 843875)) (lf 3178785)) (node (node (lf 6715398561535624495238) (lf 8043600165833586163756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107521035) (lf 1144037465285181530) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 990893079265738784) (lf 7584194661) (lf 7584194661)) (lf 3178841))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9371765739143089799212) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 9298239996915272777818) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 972885277557686304) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 94566926106668) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 12080283700) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1022408385213284378) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 14764703804) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1144014369366392839) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 126457528238156) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117012018962432152) (lf 16845832248) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2072827)) (node (node (lf 120956615032972) (lf 125353251864660) (lf 120956615032972) (lf 120956615032972)) (node (lf 1556664) (lf 9298122895628379537484) (lf 1556664) (lf 1556664)) (node (lf 1876069) (lf 101164599672846) (lf 1876069) (lf 1876069)) (lf 3326241))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 1515689) (lf 8855355984270085161004) (lf 1515689) (lf 1515689)) (node (lf 114912724082829) (lf 1022413881831981068) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 104464611000356) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 918829990421299246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 1026919677798547508) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726246480931749908) (lf 118753900298272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 122059079008326) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 15301927012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 14630469716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 1022435875957178438) (lf 51133398294605) (lf 51133398294605)) (lf 14093884496544365527102)) (node (node (lf 122058542596238) (lf 1135024762768031830) (lf 122058542596238) (lf 122058542596238)) (node (lf 55531042086981) (lf 1135024762163740750) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 7231952420594004721684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 11677581358) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1130525561790906382) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 114360350015526) (lf 17114718383) (lf 17114718383))) (node (node (lf 783705509597364358) (lf 98964972617780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1022413883576811558) (lf 122610110881943) (lf 122610110881943)) (lf 8523800679)) (node (node (lf 3825410069) (lf 123158993625164) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 126458467762266) (lf 12416639157) (lf 12416639157)) (node (lf 52232909938767) (lf 15235514460) (lf 52232909938767) (lf 52232909938767)) (lf 3293449)) (node (node (lf 12013854883) (lf 138553498591356) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1080981565829988436) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117019166727536808) (lf 8117396137233185439766) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3547567))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 981880382318870574) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 124804636344342) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 7969876246530466807864) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 12214919222) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 1008923976489680950) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 1022431476434206768) (lf 66526426882133) (lf 66526426882133)) (lf 2039929)) (node (node (lf 155037179535370) (lf 125353251864654) (lf 155037179535370) (lf 155037179535370)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212121) (lf 9395732492) (lf 123710025212121) (lf 123710025212121)) (lf 3293461)) (node (node (lf 8412526040113757855876) (lf 1144052852877934716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646791) (lf 9298140915524447191126) (lf 1646791) (lf 1646791)) (node (lf 1958115) (lf 10335256602) (lf 1958115) (lf 1958115)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 117659287601196) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 1144039664711090276) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 990910671452045344) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 981879285692973100) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1022431474957811738) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 114361960628286) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1089614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 139651667968076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 124809334456380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14020088513050675347548)) (node (node (lf 14966546583) (lf 138546787287047) (lf 14966546583) (lf 14966546583)) (node (lf 1597507) (lf 9371927886321861476428) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 8117504219226196017166) (lf 16443547845) (lf 16443547845)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1116987273641574444) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1022431474018287628) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 114360215797796) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021453) (lf 95666572001326) (lf 11611021453) (lf 11611021453)) (node (lf 16174686381) (lf 1008926175378751540) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1859616) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 120960775323736) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 16644087928) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 16107044948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977997) (lf 16845946950) (lf 123709890977997) (lf 123709890977997)) (lf 1148555360443547838)) (node (node (lf 19327623192) (lf 123159933132890) (lf 19327623192) (lf 19327623192)) (node (lf 125907840311491) (lf 1135026961187029070) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128777) (lf 9932603412) (lf 16175128777) (lf 16175128777)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 15033810990) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 1022407285298987028) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662171696) (lf 122056931524646) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288473615) (lf 963869285229969460) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579237) (lf 9371864823832450269238) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631447) (lf 1130512369261789222) (lf 122609976631447) (lf 122609976631447)) (lf 7986798647)) (node (node (lf 5973155865) (lf 1117004866700378188) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 139652607492186) (lf 12416639129) (lf 12416639129)) (node (lf 1576312102422495310) (lf 78074720927756) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3260685)) (node (node (lf 55528894341157) (lf 1080989263820882020) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789254) (lf 1117012562409111636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 108861718052886) (lf 893027) (lf 893027)) (lf 3342661))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 1008926174976098350) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579089) (lf 1130500273559961622) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 8117504242315940200504) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 100064618463286) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 8855419040162426601526) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691900403601495359512) (lf 15235153968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466033208)) (node (node (lf 14698111123) (lf 131950321729614) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 136355548954736) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764496) (lf 8191345237617185357836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227927)) (node (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 9371981935014948159574) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 8191345245313766752282) (lf 1859787) (lf 1859787)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 126455380754476) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 1144046261780856944) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 14898937888) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403045515) (lf 1080958477495304236) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 139650057355316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 16845586458) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056518695862450) (lf 122058542137406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 14362386518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 1835086) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350227) (lf 1022431477373730878) (lf 122610379350227) (lf 122610379350227)) (lf 1139548161054703836)) (node (node (lf 12819030159) (lf 981902375571374166) (lf 12819030159) (lf 12819030159)) (node (lf 14161584323) (lf 9372081008709192351820) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 122055320911886) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 172037) (lf 3539307) (lf 172037) (lf 172037)) (node (lf 783720904639398026) (lf 1135030262943416364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 16845471756) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 122056797306916) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 1035923580867362862) (lf 1171471) (lf 1171471)) (node (lf 8855234388183685070992) (lf 112162400469046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65427317907479) (lf 124805576097828) (lf 65427317907479) (lf 65427317907479)) (lf 16980549813)) (node (node (lf 14429905047) (lf 17046741118) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 15235416144) (lf 14832853197) (lf 14832853197)) (lf 3416479)) (node (node (lf 1335331) (lf 1080983766262743130) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 131956428636238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081637) (lf 114359142055956) (lf 16712081637) (lf 16712081637)) (lf 3227961))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 130304007577741) (lf 136351119769646) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1022421578950361108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194321) (lf 107763951239216) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 123157383012404) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 123157516763190) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1130525563401519142) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775)) (node (node (lf 12416393365) (lf 1144026464464650316) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 16644833400) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 84671790792716) (lf 140202833862871) (lf 140202833862871)) (lf 3211535)) (node (node (lf 125905692565667) (lf 1117019160351539302) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 131956428636244) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 8191345243114743496726) (lf 909387) (lf 909387)) (lf 3375437))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 8486529190285791756334) (lf 105015240155307) (lf 105015240155307)) (node (lf 1008921229187940496) (lf 936831192509579286) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 8191345261806441168952) (lf 679987) (lf 679987))) (node (node (lf 3422740499) (lf 981884783385329718) (lf 3422740499) (lf 3422740499)) (node (lf 1098977826827436180) (lf 9371972910223507357750) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509721) (lf 1022424879901212728) (lf 123709622509721) (lf 123709622509721)) (lf 16712114361)) (node (node (lf 10403094669) (lf 138546787237895) (lf 10403094669) (lf 10403094669)) (node (lf 2089151) (lf 139654620758136) (lf 2089151) (lf 2089151)) (node (lf 123709958062288) (lf 84671925010446) (lf 123709958062288) (lf 123709958062288)) (lf 3162395)) (node (node (lf 127005338427555) (lf 819749695416352812) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 1035951074228093018) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 11140382752) (lf 1663147) (lf 1663147)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 139649520484396) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 9372081028500401651824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 828752495416639524) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 1144008872278605868) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 98961684283444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 124806918242336) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 8117504250012521594950) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147957909) (lf 1835013) (lf 12147957909) (lf 12147957909)) (node (lf 135802505322663) (lf 16643981390) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 15235268670) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2089087)) (node (node (lf 104463940632718) (lf 1035945570965700694) (lf 104463940632718) (lf 104463940632718)) (node (lf 8338874188302428700867) (lf 138546787287118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 90169885884436) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 33538124898317) (lf 9372080991117006307372) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 1130494775464869902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 11140562982) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593105863934074886) (lf 1144009971790233646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11289650596080848748562) (lf 15033876534) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 122610110882003) (lf 1022431475628900388) (lf 122610110882003) (lf 122610110882003)) (lf 8523817079)) (node (node (lf 2214797335) (lf 112159246368844) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289750364184) (lf 138552827412566) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980386013) (lf 1022439175700070488) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 11208532131) (lf 1144034161046044762) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1117019159478976590) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081577) (lf 738672806287671318) (lf 16712081577) (lf 16712081577)) (lf 3162431))) (node (node (node (lf 598041) (lf 3375485) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 981880382318821422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434513) (lf 1022438071625023508) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177905) (lf 118759067680816) (lf 16175177905) (lf 16175177905))) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 963870381587464246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 16845684774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783927)) (node (node (lf 1269787) (lf 117656804573262) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 131956697071716) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967070935) (lf 90169349013516) (lf 14967070935) (lf 14967070935)) (lf 3178773)) (node (node (lf 125906229502117) (lf 1144046255673950320) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 1135039055815114836) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 91269800181786) (lf 1941731) (lf 1941731)) (lf 3408207))) (node (node (node (lf 1646745) (lf 810742499852582956) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609772716176) (lf 1022439171270885398) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 13153894460) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1080963975053443126) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 117661435084876) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930329) (lf 1130525564609478712) (lf 136904298930329) (lf 136904298930329)) (lf 2056315)) (node (node (lf 10335977612) (lf 117656804573268) (lf 10335977612) (lf 10335977612)) (node (lf 17114325167) (lf 1144026463994495052) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 9529720846) (lf 1876195) (lf 1876195)) (lf 3211553)) (node (node (lf 8486285992611741450374) (lf 1008906383632285740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 9150612001129799385178) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 12348489760) (lf 8389533805) (lf 8389533805)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p29016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6c4aa4ba797f62e442938bd892ab34841b986850cfa1bf4384870b12aa3c8c7cd8f9901c6020c09d84fb02b22e9c071870b0e12031c23b8565010a023c2048ceb195a318461980d9006e028c781c1ab0e973c0c3a54f9b9e4629d27ccc6850cfa1bf469087090e1625547cc8cdf189609ac6794f9986de080a791c4ff137b11cc0414955937a279c4aa89c69a433c8c6904f9586ce296274dc9d50b7e249c2c385bd0bea0d6474d8f951db6008c0f2825c9f2b17a433285f501ce098274dc58703ce287454a81cf19891ebe43988570f5d3196355884990ae212433c4801909e20025fac77d17c7216c3aa4bc3835a20045d7c84f0f012e9e3858709132230245e1854717e927562de86850cfa275437e835d126a3e2a4eac9d50e122e9c60c47f98d9a12e43fc8598974f16f42df870913aa279c3858c090cc613fc27a808317ea2f8c0728ba70ace35342a38bc2974f1c243858c090be610fc6a48527172d275633185bf124e161c2de870b0be6192c5ac84ff09ea264449a8083019203940708d4d0ace10fc1dc8d491a7230dc6258d25006a105c04383db08ca028c3f3c7e713a721743a54991932215245d3499197ce15345d74955804a161c235856b0ada25541d9897913220e9c2a585271d35249e2db85bd0b7e3e544e982b5124d274e7ca8c650bea17a433289d31a2a249c073826106b23e645474927924e249476d49d393a62754041847318193e5663285bd1f2a0e32632c68f0d0a19f42db8d1506ba1bf4683815905e6319416c8a8e9f330d8450a4f978e9621743b64f95924e24947c547858f4606d440987849f271e2c3a047458e8a045441c87649e1b018c78688029f23200442787e885630ac4041478d909e1e327c7c0e301053e360ad8082974f152c5d34f8b856a0acc0414f89854619041494f879d761a942e8870e9f0b12241cd83c89ef31c2c28f851d0bd63de27c1cf730a4217e4248848f04623e0611780329eff1c2436d86430e591fde42b87f69e63176c3268f3110591f9640a87e49efb03a40414f7b85420e223d8c7b11053210c4144ebd8ab63af2270c45909c13de634487329eef0efc6964f1f8afa3c7a7bac6c70c621c827b9c5ef0d2214827b8c3bf0b313dbe30987189edb0fb4041477790b61dda7b5c7831ed33c3403147b7909e1eda3ddc8130f753d9e2d185c69ecb04b40414f638c561c827b0c6410cc920ce41985da9ebf18fc3954f5d8a621c6c340851a95531b7439548618d4a2aa239bc73710c13d6e22e86509e5b1c141fc860b1e593d6631180b304c1201e43788068e4f1c0c3934f578c7e1cc27aac6cb0e491416198829907051406280807f0a093d4e3728137065d138614c865089b7138434484da8e4718e438186cb06ce1c8a7a8c7030e1e3c547a7c7030d8e18c4391459d8afa16727a6c5810b0a07fa7a5c34f070d1cf639e882d0bb520be2ac85768f3b176c138882f10c61e72407c2a907111ce639c880e9d97182c29586698a961c0c334870f10be1cf4403886d1d9519a62a583fb0c6e1c0c33386690e4211ec287480990c620227a4c407080a00ca7a3c40307fe00ca7a2c72108f711ec4044f1b8c463c6a7a1c82710e53d062c1858500653cfe244855f0a453cf6364854d0e413cee43387db90861f6a79cc53b0c3e1c7279bc64f1e6b2184431883c9e673adc41d4f3190de20ea797c4850a4e143a796c8710e6e2024436873d10be14ac38786690a1d3cae3158f298e061c8a793c45905361942792c6e5026e0ca278acf1510d91e8634a84e28e771cec3d04f2386ca0e0a413c857104d3c8643987209d7f3afc2ed4f1f877e16723fcc82910861fe2789cf1304e13c762ed880d108620ca78dc0b304c53c6624486e50abe04dc27147218e061c823ebc50f0842201c43787d69e2f201c78ac86f10bd1e7e421879e9e271e7c42188749e2303f40904f0f8686018c3dc8f0d90721d12785c3930795168602885a104fe07fa17cc041042a06fc0f242ef85de1a0c17c4f0980a2085c13d81fc9e0f05140788113035e3c163b08f0390ba1dfa0b3c4890a3905960b3800b02c93c0606981aa9dff040c08086969dfb0b041944eb58dc63ad277dc3e308f13be601f815701053bae2d183e71dd516962c085a50bf13bde0df81e29deb014c1cc83c89de700f412c843301693bae0288eea9de3014410c808280030034000821103a13bbe11686231ddb10042fc4eeb840200c41e6467587c611f2338c05307ce020a337c6750ce219bc2ed859b105e218c412478b90ba1e2a773c0511dcd3ba610a8051037e0802773c2010036020a3e8c85b0fa13b9638486d31dc1119e23380829dc7156c2b94ee18c8e0dd43964edf8e0e186435a87189dbb1c1c29f86af0e353b6e1ad835d01053b661f880829daf01dc28148358fba176c39c883482eb05cc0ba803288f71cdc438447588ea01ec23d4ec58af61aac3048ec49dab04dc26e4ed38ede213c3ac4ed18532092a767c70b08021482766c13703453b2e381863707f61c84336850e9d930d641794ec78d4e18341b087109d8b073c2c64ec38e06201c404873d0e6e217c438870f0b9a1c82760c5db10e23afe431882e9d7b1c241bb87309d771c1424285290a1d3ae61c983e10d620ed275bc86f10d93ad62c0864503f6169a2e1c6df0e6517062e080810b85) (ReplayFast.packedGroup 6 0x1c247ab4f4d8e0e3dba79fc7091ebd2aa63848aa88b43085c2d04f11807e3c42785c0531e153ce63838f389e7b18dc79e4ef78e163cfa0b3c70b02cd3bce10a8ef69dd7086c7754ee781ce3bca770c7091dc107f602881fc83ff01440ff420180a20802102c05104090f3602983cc87a3014c1e843cb80a60f2a1e4c05307910f3e02983ce8e5f1c24397472d8e121cb2398c7090e611cae384872a8e671c2439945c38e12170a101c0510405078e02081e28a3f1c2c28f451d8e161472291c70b0a45146e385851a8a431c2c290471b8e0e1c6a0e5c58503950e7e2c1839e818f013406345a78b02169a09cc04f027102d601e80b4824300fc09041e1808207820f3c04103cd079602081e48767010c1d943b180860ec21dbc043076d0ed602183b48773010c1dc4ec78e023b1a2cac57f0b291c76383871c8e331c1c38c47178e0e1c5a63ac70118e931be3808c6e845301041144c818c2e320276ac70b1ee53b460288f4c9d73010c75c4735848a09046af40158e6a005274dc09b0bf11236245848d0065389e2f88e26987f052401d8c3e9c4f17bc04e8f409c3f06240c1809101693536318859a9a870e641e54d2184ee09d41934c758e0a2d32125c609039e092a637c7050e063022494c05309b523de0ce857690db156476a482d8dae137434086fc903b04bc27d86d709b613741f1839b07951eae2bc844b89fa23da16fc4fb09bd08a6035802303c90196020803f126601946378e1880cb00fc0208c6f00ca24cc2db8d4318ea2494037807300e216b403a8ee7055219047728373051e08a4351857b0c1a1c044608929126e23940e786c70c620aec2c58d21121e20744378843104620b443687ab12aa166c2ed82df08960c043944c7580ca0aa463a4d4380ca32044414c7586a2249e1b6838a80cb00fc0208c6f00c91e662be86350d9e387a032c06511811c4636c892680cb16dc492829100ca350c6928711114631d46a6471180ca350c45189331c3208ac0e788e506a2183435387010e22219c42187991da20e2a6a6c041039e389a63ac367126d019646085b7124a228c6a68d430036019403982fb03fa073c2d6804118ea24a270fc1ed0b35386601e8041197a23046dfc361110535361b788e49a93242c29689129a8700f40208cbd11051e9e34084c30df90b8e35186050af61c0440b87a710be163417184a10e2934e635186051a5f1c043884d258da62712690c57b102e162a683ce1f1b7e0c1470c4cff90861e6267cce251b5e0b6c7324ceb807a010c235844299cb0fec75d47138e021c4a138c29904e1335e0e78e24999f121c2a485108fc7210c3f14cc58a921c8261fc49f187d2f963598be4997b0abc1324c83807e01046374c81807a0104151822d04bd31d60f68e1a98df0d641774c6d8bda19925f2c03f00820b045f24bfd97fa018a62cc06317fa029a616c3a71c55271631f872c924f0d441b783268dff0d441b7838a8bd319a44434291852200f40208043124e1c242fa85f30bd2198c12f86ff08d6110429289c518b230b444f4c598c0a1c2c61688870cd2223a37fc90b12661bfc4894c2d807a01046164c4790862072616ccf3198a090c61b45e9852200f402189270be617a4332843d12660abc48986ff12152f961a882f48dff1a8c302803f007a0104021857b0dfe1a3c33e83a70a5a16246168c59197a206c42b88650e2a091c16e82f710fd1d56022885b0eaa02f24d6c7830365255631885988e87213c3a180628f0f1fb40d687c50f0d24260318f9303a11a3640d885710c91a160a980828523249c148868d0bd219942de870b0e121a1433e82b51f163b6c37e84fb09fe2f9247ec27b03fd23e63fe876b90b61daa47bc4ff01052286414880c8d1b16b42bd804d00a6228437d88f711f21a32423c863108e19e247ccd391a5e111c625468d8d1a013c029868509be257c6a184af1a5d23de0278c8291430144027870b0e121a3c342867d0dfa0cac4508c8311ee0c1468348f780a2337a450c4e5121223dc47e88ef0c62152c47c84f511e6121c1df87f88523249c4aa85bd135a1a1433e88a10dfa198c1488eda8e8b1d140314c43835a2ebe5d7876e8523350c679868d0d0a17d42f4804f009a01440298c831896337c1488d2f09be09ac25788b0987f30e408a87ff0ec321743b049ad8b7a249c4aa88a101ce11cc23789ac98730f7427849ad8b0e350c4d68c3697fb274c3a04b898f0206d24d6c70b0772150c6928d490936106c5c048a18b0e1c2c45080e708e611bc1dc85431a92349461b841b18c22e22450c6fb0cc616fc2fa85e917fa13fc2b584f51e4619c4027804d00a20a4461f88a118de320461c8c7504d6113c45648a1809a228462189ad188d228661f804f0d0a1a3c028832b0bd217d4026829118da26b467f88a119d526b625a89ac98db013c342868f00a20cac2f485f5009a0a4467288a119f126b6385870912be26b42a58996987f0144026804f187e31b46678cd7096a113c4af4cad979614b45c44c618a5614a45c04bfd97fa17a402685f500a20a4402786850d1e0cac6838cf31906312c66f88a1860a09ac4504c3381de049a5fec70b0e12020c27d8be58aca35343848be517db2e8c5dd854717d92e8e2a4854b17452f96385870913ab2ff45d4854d17c925562d685bf124e16f42f489d50cca)) (q (ReplayFast.packedGroup 6 0x17942fb843e8caf197432b85f8a13f2f0c276509d85d60482844c6fb07e6171c2ca86fb2112426e30885c6a13315b433250978d72165284ac7d50ee91cce32187328f8b0ea43a9c7c50ea5424e092801103dd424629b8fe6a11f0f9c1e7508d8f8a1da2845c08100f211f2844c6fb0b9141862ff90608f431b9409b87a11ea5421e2f185f704b9421635b8716a107109c21985f8865b084401c804702823da2192c32d0d160c92840c14901de12bc094498192b2152c4c0507f905220c282dc0df20b541f62c983b4a0f708e40f1507982161a5a83bc56d0a051e462c881e48ea31e443a8507581e20452839c4d3079141c63b68761022941be00580a2a0db03bc08a875f0ed62112835c7910ecd41a61c988fd0b560ed2832c08720c9419e4e98756a0cb02f43ab89d30145418e10e81e4a0c33cdc387505f8db20c9a7b6c0431ed941762c983b8a0b7023c05a50598a7a3f5282bc8130dd541562a48ec2a0a7173479450518dda1e94428504f81ea0492826c08b017935e606d80d11af1412e24e811491fb0f8447e5049902621ca823c1b903a1411612981e2a087044c3b0876ca03f181c80f504187f2108a81fc6bf0e49409e36c9026a07b07ec19750278d66409a81dc6210e3140e60e786ab0b1540de15d8848a06b121435f8fcea06718e43935031868e0e1a817c351070d1c4e3528712a05b0cc4194502b8d822122814c6b70e31409e1a686fca04b0b041a682f0a04708b4130502181a6029a513c60b144d407e1d3858ca03b077c17b501b89ea402a80cc6e10d2d405e2ec850e9ffb1a9c3068ffca02b1b4c3975013811e00ca808c60d0e1d403e36a85a6a01b1b54801500b8dae400a804c2bb0d4e3fea803c4e7097540163058faaa0071acc1ac86fc944f183451350019e861e623d8c7b106193ffe3658fda9ffb0d8438a4ffb8afa1b3c42449558c7625527fcc0b30c4608b415082609fef1ef43b181129feb1e9442f4ff381b63dae7b581aa9fe30aec5484ec98d663b227f7c5f704c13fb63b087409fd7077c7f4c61d0b293f9e2008fd49fcb120c2514fe3880214dc29042d18fe2204c42484a505a21bb2761c6bf0d363b0a7f0c8710e6e1c3a7efc6050d461c3a7eec1d504b93f6e2428fce9ee710047b94fd9872e0ec27ebc6db0c861caa7eac623016610fa761cec30a1e17442eb870f1e2a1c827e9c6ad10913f3e352852910ae3b0c28788711f9d3f4675b850f1f9f175c3904fcd9e2a34ba7e5c1c303c10a4e07182929f930e4c1e44d4d8d3a121c2738d4c9f4f14ec7d34fc78a5218143344fc58a7e1c5a7e1ce0d1c16111c6bf4fc1843607f27dfc8090a1d3ef629f856e9f770ea43e280629f73186435a87168fd7215437487eb10a13ede7088e0b095e36f26a6c3a71a993ed635783f30df93ece39b88529f63089c2e24faf8d3a1baa3d1c293052a08cc10044b989721fdc405429f8e8e1e8c14f4c338c0e30ca6a6c5271a9a20627d6c871101220627d5cf170e293ea629e857890af202439b88569f4f187c38b4fa58bc61c5a421c6d30e550a9e366884310e90a9615382a50105210e414884286eb0dd432387309f4716247d0c4a31f3f1fcc40f4f9d8c161c3a7cdc61f0a6a1c5a7ccc6dd1dc13e4e34d8f898c1614ac7c18f170e1d3e1e30f87189f0b150430f871c9f07121c29583f90a1d3dce297851a9ee308740f34f5d844a17127aac4851e5f0fec2874f23855a0aac0414d4d8946333e3f8880a997b154462cc4890a3530ce1d3858892ab08ac41948fd87260f32437c4e70dd120661fc881890db00d462c48638e163e0a3ebc7050fad217629e8572903b01a440e47f98afa1fe242dc4711e45215e3808f8690ab1b347b8484f8e163d72426c57d1a99212e372886c8f4f1a243d34845808e30ca421c57d12a9210630b8cbc9073014447e48378e06333a16fc6d705bd208e3818f5490331c1479745898af61622089c037022516662be859883a700e40e941d1807207421d5c03b07550ea601d83a8875b00ec1d640a5806a0292050c0350141028e01a80a2814f00d40534129808e04a2093c047024d04ae023812a824b011c0924117806e045a05dc045017502f602280bc817f011405f41f1809207c20f7c04903dd046601b8118822b00dc08a43c380960f0a1e0c04b07811c9638187248b3715f42cd481590c620623d2c86f0f491fae43788228f9b20e43e6479790721e5a3c7c8390f1d1d3e41c874e8eb720e43ad47d390721faa3e5c8390fa51f1e42787ca8f2b213c3ca476f909e1dba3b1c84f0ec51e6e3e3879a8ff720543fd47f3902a1fca3eec8150fb920ce42188329037210c420481390ae21523d4c8570f511fc642b87f08f9f215c40d47c58f8a1f3a402c7c510091fb63e287ec8fab1f143ea47a390261e8a3c8c8130f211f2642e87c88ef321743bc42bf90b60afa00ac85b0029204642d88108f7f216c3df479390b61e4a33cc84d0cf120c642586788f4b211433c45db906e176a3a4c8310bb50afe3d282be80c71d2403147478e8e018a3a0c74100c51cfe39f80628e1f1c0438747158e021c52394c7030e51145638285148a1f1c1428745118e0a1442289c7050a25162e2bd858a8b1b15ec2c64d4380a6350a692c7091a49271638489c499d7185467542918e0e0a427b7c0531f093d7e1168f889eaf) (ReplayFast.packedGroup 6 0x46161ed8391088a461283cc42f016904360869078a393105c8e3c0870196028a8e2c3912331470e01d83db1ed13c0e78180a2a3830f940414cad811632b28dfc13f22e91bce37986f91dfd46f6204919aa377102405151b7805e46da8dcc0892339099620483b084b7096c2f28264a36f132c1e451b58dc6171a8d9c5930b8d448689084eca363056c37d835ea35f168c1f383caa35b0fb41da51ab87c60f228d4c15b0df6469e1f98506a34b0f9c1e451a387260f841d851a1885e11da8cfc3eb0a05467606b84150145466e04480a2a30f05148c3519987ae0f028cbc13f232b310c0935193844e020a8c8c12506861eec3b9518f819610542249064a31b021c06580bca3131d848c4518b87ca0f228c4c77f0369461e0778f04a30b12d41e05183844219c28c0c9d30f9245f28bfc6df0e5d45f620d83a9001e028a8bdc0190042020a8bcc1c30595005e00b801f010545de20d80a2a2eb011c7b55173872a0eca8b8c847104a16727ddc04b07223eea83ac12105ce0bb434b4095828a41d2049c093012a17e28b7c593076545b622480bca0fb0fb483e516b84de02ea88bc215222d32b622380bc98c30c747844745806e1d121dbc397076d2e9e6308cad174d31866308ba6a2d309e414285f8a2cf12bc093475181ce109c04a80b4814b02943a89046a2cb03c416d81128e8f1d1c8b1c7bb0679458603e8081076a00bc090515f827e03d462181249daf01ec76b515d841206e40e9506d827a41b28adc7cb1ed200141e051598c2a11028abc09904f2031a782c1ad1e0a04527e4c3e11f913b660748ed8a2ab09f40ff8029018d454e01d83dd1ed145461f4842b0761453e04580baa29b052c19f4cf58be2453265ac04f020a314e0b58f40989f313c65a8cf505ba314a622c0cd18894536131906304c1452e62681491951452620a80d7014d451e16c81470225451609e80ef0249450e16e9046a28305340a28c5ca27f010401e8262a27b034c89dc0890141418e2bf858520c544e60ac8508989f44e462a82d7189d44e616c82db196d44de0dc8908a26744cc3a0513581a6036c61751338ec20462898c2eb119930f60248045187944be04780c6a25b056c1f28508a2571dc4093512781e230fa852c12711f213b267bc0d301123c0c05048cd8afe16144664c2999f633dc20a8c289f4704fc0934f678096011c6394f0d8d0e1a442c085830796137a69fc57f0b0a08840f24d2b8c0e0e9c7d14ca39a46127c6a04c7f9946127c6544591807e1642624c0e708ed233610f81e48ed334ac69f84af18fd164607f80911e81163e2bf8581063701fc03e85c485f303a423e41178c561afc7944007808e001c6ba40579e1a13b202ac155099604e2003c04b1b1a0c6c00383e70d721acc0248d8300963d9c6c6400982aa132c1f28506800f0c6c0258d8d000e364c0aa84cb07ca1bd428340079e2235cc0248d83000e0c5c6c3831b0096363402a849f1b160f8400440558092360c46682db1b02164417c40098636012c0048d8c800f0c6c0258d8d224e001c6c580098b1e44a2003d12b1ae6012c6c68c490996364c254831b0092360c24f8007119a00242c382f91b020b6c6c386f72149001e24f84a9000e015402b82cd022e1da440284eca257449c0258d8d063601246c18f110d661ae47b3c21b1ecd44a61c983b4a24f012c1f38d8c8013002402a805709da0eb4890c7cd100531260248d8300963bac6c643d189a2135c34b431b8092360c0258d8d189631241e884d109ae1a5c18d81c7224244961008205042e0864891c373071544860258d8d0092168c6c1511f83661dfc3b0811287a301246c1804b1b1a168c1e8511d8686446e3db8b8887a301246c1804b1b1a312c6248eeb06460c6c34b839b07a1446610c82009e2305447885117837e07827e0cfc10b4d44561108594a227186c1d78594a2231a742c4510f81d20e22886c0e501d210f2885c6610cb617e20d4c04f009a06a2884c4010a5e147a28ac4870a293f3e242854b1f9d441e3658f28a20b100428d5103843e079a802cf830a564012880cfcd0e4121562be8854a1ff1abc7a650fd8e1e43ee78b8512a1f31c3c78b8f2ea1ef1c3c7d986e8a1eb0aec36887a4a1e7166437483bb09ca1362878c02d03f943a6874864c8fd718b42be87eaa1df219c40d864c998b1b2466250ed8a5219a2860c5511ee51ea686086e885c31ea4409884905c2125c37650eb8dd643a6409883ea1cf13dc2bb50e58c7e2aa2871c833106143867ec83b10726136286fcc471019437686c8422a1b7162420f90d98fba207a86bc22103cd43561f683b8a1a70aec3d250d190ea1f8c22850cf877e1fe2866c2c10d2d432e0df81fca1931a2c17850bba17621d2863c1df0c3a097240ac8151079415e82b8872a18b0fc423e50c38b161bac860c81510a542fe75b8f28a17b0b1408e82f2a177206c3274f339e661c8285cc4891fc542de799864ca16b1a9438750b38b7e01940414107820e0424858c6f50de21a5a857c0cd035542b616d81d0a15704e408481070d2d1f561e087d50eb942a6322828ea01f17742f5843c8887171480785ca8877110c2f1843a8f0f036c3c384608ecf044c19e87bb0ecd42361ea8391022a42341d450a781b62e22852c15304320c5c1af50a38ed60492850c0d3006a011c07787448cbb))) (q (q (ReplayFast.packedGroup 6 0x11748f052af894e4104956c1112557027c0bf52a9880e10147e6803303aa0bc2812c6b320494a9e0fa923aa07b0de481e52a590522152951c0b1018603aa950c6090b114a7e08e82ee8cbb02cc32e8f589ecb06940d180c31ec9436686c9040a53b128c3f98678a537204c3a4529982da155428e529789121a5a820c52720814a562ac8ecc85930b24019486f8d3e21ba92dc69f24b54a1634f9284a52718b49455291874e4442947c3b5087549260fd83269d6b492475a528d8c3e4212437c6c310dd43761d390dd22213e7e34f83a722223e7c253528b88ba193240ac62d0bfa0e9c22e91110847205432641878bfa121434f83f9074e498c888815f103e1f743f98423094e027c0888186a21315540b69108a5131b34424528783d20cc41934f7982da3de2942c57d0d8245c2941c53d247d4a0607f812085c31a7c170527f87d60ec2935c52724d5429e3a190a69b5702ac0c24da9823e49ba6d3cda91b4e36aa93ec3fb0a2549c629383f924e149ee2f185f704c53de62a985331ef1170e020803d04b50dee323837b0b8549e693b9096a00f1b0c803527787da0ec293ac0b10875407635c901c9ddb1854776458d8a4e163281bc6c5206d49ce07280b4a4e33c749354e6783aa098a6d4cdab093a12847334da79b4e126c6d4526f8a7a3d6e0598188886f18b47ad4429885210dc2fc526d8afa1b3c0f6830c8b1b1aa41d3858d24d7121493550c38bfa430a935c3f90a2549a62fe92692221498e2939262a4d32054327458da1be1632933c5dd0bd610e2932c3eb0769498e35485fd090a0e9c1fc858921be144a930c62f0c9d497e0c480e51c3d49760ec8032872b0e541d8525b8d86139c376525982b2048292bc053078e00ca92ac2bb22e1494e40a9038a4a3116421d50a983f642a281ec6e3207939a60fb90d7039536ae7398dab093e39a2927c04f009a069a1cec39d0925493621d843f00863d1a925c85322e31c1424288468fd71a7c3f547fb8da215f41df91710cf20c2c3fd84bca22b165488a81e09f7f331424385491f7e21c2924c22707ce172a923c2af245b185c33250c98cf643227eec22f1fb9141685d850524594916623881b0b160904327524383f61b8c193924186621baa91fc0b303093bd675a83e71ede3bd42904ae38d7e1b2c571523d8c0a1a8c2c54f498d2a0b147a48522a477155491cc533246f48cc0ba851d0a3e124491ac407006548ce24784050a3511b620080b30c461102233c46d08cd48c62fe8c4710364444209864ca45f10142038175006604740c1522da0ae045a915c613138a19ec38c50bb8c5617f485d8116a45308ac12547b183da1ec43cc522789ea12244255225845a185c2fc5223a34a3ad2910c6ab2435430624490c0909f1c742f1884ea43f0e241c38299066243ae875864e90d71e6c43549bd88e226f290ec3730711486e19a86c50dd545c62be9170a16716f48594fe18bfe3f827c0c5ff1f0147d60a291f4a2430f748904fbb87aa3eea052c209014941d60ab9074a2b7012c8ad4f05828a3c123b3c1470ecd1f5e1fc87d69fcb1a947f2519781ea465a8e6c6bf239946060699180a43304fc0d64ba397462d0a850c13f2141485e0a590aea113089c8444f07806e3c1a883c62b220d48160aa9204a4030f6490051ff844a47fa8fdc14723f547c61f491f0a3bf0d1c8ef5165828e4592656c0d1195945b6068916ca2cf050c8b351438412450a8aac0e122a9483e0a28114a0cb032c83250ad842242b2873c55921cd41a61f6906890af14a442b4faf8d823eba8fec6db241d1eb60aa87aca36708848d951e9844247f23c8c2210f2146c611391b0a2df0fb48b750478412411a888c5fd222133d62ef8cf4a13b055c84e48558c662152839c3e320e5411610e90449af303746bc4a278bfe289a426c6c71099211609e88449073085c41c50cb842a432a003c045000d44a61f09128a25f037c89747338db61cca7f5c6b91fd50a462f082909e170f847854ef380823bca7f0cfe1220d3f3616291e89f033f348834863816615fc2008863088217e40b78171075e3e02811c2a32045444e3698f3e83bf1ae40ef8f1b222608c41178033058a047417b52158a723ee2909c4010a6e147a908c47b0e51483e2b18732a41b0fcc2844f8d84463e32905c21d03c148261f88663240f08942e547ad899a04e2186c8470f5a0c32902c317098604e239fc3df01ba1cfa901c3ef0a0d46ce1f691b2a40312ac22283c0a2af011c0a187429d37038406391571d3547fe32f8255056d1d4e030805b014e1d4c1d5505d87da41728fec59303c9412e078814920951d2e3a58f00a3f70b6c08c47558efa002c3aa51f993a6471a8fbc373051947d62508f04a3e700941da51f18086039c2178083004a0eca8f7c0e3018d41e607390789db3089476c51ed81d2089433182b6a3d710bc8d151e9858600ca8f3c03103c547960718476a24344841d451e38dba2712842c54121093f962968fe4a3c30fdc20f4f359e6a19428efc2c105e147763578fa6a3b71a0434486fc8f4f136c36b87a709b147662c185810d221a1c26c91d787c60f2a8eacbe30ed602f414ac00b02490a3614a85ed0519474e38d86af0d6e2a4a8e8c4890aba146a77ec3471df9473e34183288fd71b3427387eaa39b1a6c8804c598abe31628e5c5610e5d) (ReplayFast.packedGroup 6 0x47f463a869f256a1b145ac8b43090a14a48158b5b1a3a44b2815c48516b21b1434f8f7f16a640ac40585d923c62ce4966d2d7162d47f695a8b5905762a348fe8b430a521a7c387885f1d6e4b3417f8b55220e2d6a966ce9323c64c02749c6e71d254ad60c38abea3fb2484491860b0c0a18345818b5103be284a2ecc4850d3e2d645aa85290bfe1c3c432885f109240ac40385d916a64b9428747a98d3e4b3233bc7a922210bfe34f8b5916862d5429485ff0e1e219440982ff24b64ad459c91fd16a50bfe34f8b430a522d542ff870f10be201c43388290cee0bfc9608b530e6615147978b1698b3100429a8c58a633086c101528d8a4a059a896c701108e2124438886520a53e7e409928905fa496a7b0c6bf1ec5203e3158cc486e316042e042d185523d820c3c2d1101e4c649a081870a4a15047cf8b02830f4d0498c850b101e0dc4953818716050dc69a093190a160b4437383710d7e203c315928d0c3e2a3438b867b0d021a0c99e81170e420d942a2912d17454cf62fe86bf0d3e4cf29a0d31906e2203c31586bf05a24d042a08b0325fe4c729a0c2d11f722d4298cc2d106e2203c98c8b51168614e499f50bb853642ea99fcb43267e2c0c40a8b16a67f17f431586bf0d3e4a3430f8a8d0e2e1a0469d85450e424cf643a887324c6311c40982cf8b160b3c375531985a23ee429c8b42901f0b441b8933f0d7e4d0499e85410dce2c0c98c8b5516723d3440786e50d021a0c5278639263a15141b7912d9e4a04dc896533da67a0b429a0cb510d6a3d345aa533f85a22d0c29c933da5da2d5299dc7d30f714cbe1b78f24901f0db440752ad9092202c2874ccf894a333c28752638af61afc381869f10ea21cc623881321bb4b344244f9f8c020fe424292631f3e43740af92aca5db184c38e52538c5e494c327432785820d1c193510589ce1fe2790cf1d24f93bd6320870b0c2a4bb2766c2af07113abe154828c85a30b445ac4e0f975e04aa6f5c36f20610b461b782d09a7714dc88247798c724732168c6e71d9a14041b8932f0d3e3bd459c877905a214dc3e0cb0325e21b8e42f8eb71e7a2c5a168c16d09ce120c35f87010d3e34ec6f58e0f0dc64bc443287f105a23c1c25246e3a6064cf43718f208ef34cbc1b886bf0dce3b34280933b20622ce42418ef509ce05b4285870105f61a7c1338eaf0a6e0da45468b030f824bc43bc886502ca32441684eafa65e0dc43738ecd0a022ce477a84e71d5d40b634a82c9080a148a77ac5250a5a2ce40b6933d0dc63bd49818f2196061afc9098fe30a8a1a548168f20a67b2c0c9098fe30a8a1a54344902d10e63cf47ba8bb4a0a7414c387533b8dce3b34749c5011d262ce299cc185225e0692749c4e71d254cde92b83af073d0cee34f84eb06761bb291ad233246a146a99ac171080e148a1b8c37116b53b36997855f02da3b32999c61704c140b624187f71026401c816925aa66317b47ac459d8c62167281ad03516b54cbe1b89300a05b048c816512d89ba44b4271532d902621ba991cf1102fd4be629b846c8f4308b415090a886e30dc43d08f7f138a4c9a975c0c305191e8636f86e725d63d4c2b181370d2a1e849918324a5d73e6436f86e725d60c5c1a7856323fa4c1403d92f8a5d73e64975856323fa04dc163930500f207fa8aac21722a9271636f837113894cae3728489026e157c26e52f18a5a3e72164c2c70591059e0b68166a3a347442f592f0a65317dc2028407227e00ca0b3c55f02cd497693c925ca64f1fac5aa5325808200fc17b5323a25a1372990c8691f394c7e2be863503da1e7298ecf4510314c6e2d48c3316a14c662a48d4ca62f11ec98ac54b1ea94c4e4049016a62315247ed530f962e21cc79e5035974640d2986c6391e5108d676a82350a414c2e1bc9242a60718e49815309a222126c37450bfa17e217a983c47b1e5d4a165a98f4f250a21c2982c1a70346025c06353038c6e2982980cb4316b640d497fc54b162d4bf67428e7f093e36ba81acb4316b240d45ad52258c82489297dc3e709b54be628492f789ba136c24583caa5eb03348af47eb96722c5c3f58b528abb1b742ae872ea5e7158c3975037951a40dc55f42e185c22192978c55d15514bbe0b69212a5db100429b8fe31daa08d62478491046a17e21dcc3e907714bae1be8f24a5d349ec220524b839a096a910c69f151a2d4455f9221057615ec362924aa5cf2144869c6c521a50d2e160811f06960bca8f0c3eb077120d641a91e0a5cb15143995279808601042ca525da4ba49e2953cb030a4e2d0a0d4c5330aaa1474344869525aa0de40d492a7064d4b8e374849b0b114b862be863307f620ca815c57d20554b7e2968529171d3d261618f48a5bb05b4299855503463c440c152db9f9a1a5a67bc14d19ed4a26352870109064a2296cc4590ae14b5e2a38ce4a5ab00f401f8180a5a713fc27a8138a22b1ac488a52d18d021482967c3a723c14abe1d392ae8b3311142cc52cd8dd2125488852cb80a2014c2d352c983de1e5c3b852c7810207fa962c15f252949f6242927c88430fe421052c3837e07fa960c6290d82166a95fc0bd257b2fd40d64f038112034c78152bb81e2044a95cc0f1223f051488f52b7806e00ec25347c78fd21f1c1d552b58d821baa959c62d0c9d4a262be9288846b08d41198032a563)) (q (ReplayFast.packedGroup 6 0x204c34f857b21b912ee24284ba830f16040c345419e2a3f7a29ac69f261111de01086e288db1df40d7417188ee11b20b7c16f06ee05c223bc617055e491c1f88477071912ee29487de82e312ec33b817102de0d945ad8b5516b22d0c29a811710e220242ec44bb8cee05c40b7836516b62d645a187030c264bb42428edf205215045a88a8d160615ec15d84bb25091f7e89685cf0ba642fc387467782e21c3498042358d3e0e9c33b4171846a05bc1bb87df046a05c45ac47df8a162d6c5aa8b590a72485499f8b508f5317fc380869f0e1e114c4338865188e204c3d447c1a662218a3d8c62b1f0111b6157853701663d642368841045e47a23d1ca131d8e2a3211ac16f06ee0dcc11a451b8a6e48fa11ac6c50d3e2d6c28d8b0325e2217c75b8235149d146e0b7836516b605b420092131dee1514411851b10e51cce92b85a68e6317fc38746e380d2048233cc2231df1157603b82b68a0b183c938447786ae0d547c5808308de1992229c57b1fea3f7a1e2c62b0c6e2eda186c04f009a067a11ac367261906c61239040830f122480c41718a724bb20b7c16f030e1a7c55f86c502e23dfc5a981b116aa08d459c84e7061a0dd43988a4f0bba1e648148829151a216419a86ee861b139c24186290a8a1fe4183c3bf162d08d67bf8b530afa157436e8b431dc21cb452785dd0f3240a44129255151906c60b7922b02e3061c0b7869f16b608d40d88171060e2ce4241932716a618c455f87030c2640a45468b17057615343fd417196b606c45a98187157e08d41b38a4f02de1a7c5a1848502e22d5429a83c5101617620b8cb530c6215f4381861305521904332902902e2116481b8b17016e1f842a583fb08a50c1e5a98631157e0d9c5278c5916060c1c5aa8601078a20fc186445588ba2c5a1e2c6c5104e204c96083010dd50c1e30982a90c82199439992e483632c5c0d88b4316b605bc2a5830716aa3d8429a9316860f06c45a183fb16b6152c31b8485030e2afc11a8367149e191438186c502de1a7c30982a9078a199481485a908b22a345a882bb0af6434c4188679102e1f8c39c84530a1e02dc24d8f5f2542284a0d8c187157e2d6c11a870302de1a7c1838b390906139c1e28b5503620f1e2a68b168363120c7b088730fee204c0d843c58d8a184c81485a9151a2d4419a857b25ce1bba183c187157e2d6c11a8367149e1604490892302de1c1c34f86e70dc214142448c590abe2c5c1e283c723462c0c31b830716aa20545a886b50c32115434b8595107e070c409921b02ea3d2454643078c260c1a11acb5b046a2d5408b8871101205bc23b8b430a6a176698a8b168a6b2d0c0c38525254e187c8428fb9244111de08b88730a3621d440d862b08ee05ba28dc81310de2ce223bcc5908ab2c0c300830da5162c5a11acb5b030e05bc34f8613205208d45a1848508ee0c345a9863108a911de5ad82350dce140459c8ba309ce1594748430d82de184c8148235168612140c3869f061a293c31c8455962e1c0c55f86c50a961ca44398871206e20242bd8f2f16a214947dc430d8dc218f411a8b43090a061c55f816f0c2640a454682bb066a1c0c362869f055216a43328b5108b215ec8b8830d0fbe07a414685a7016e0eec58b92ff0c6e115211ac16f0c26061c49089230e0e17645a986e3149e0aa4320866507e205c40718477080214d47cd82350d02064c28d473380f2030c3d146e3830e2afc3099029151a0aec19a86c50f6117660c38abf02de184c8148a8d05760cd438186c50d3e1b9c2ec85011672120c2738d1920a117660b786e718b2141458191a3251a16a45a883a70a723a2a25dc187157e1a7c869881726350c1e31e82a90cca168c975847685ff219442f8849100e405a0fbc48510ae1fd442981b18d8a139c92d8303097506be0d78059036105be0b7818716b22afc38081f70dc62d0c24282ff1eae40ac8f18545060e2ce480387f510124b3217fcb5903ee1b8c5a18187157e1b1438082ff0bb11b8e2ae91fd0e6507de0c38abf16b205bc5ad81f716721b8c5a98f9f261d1b8e34f8b5916b605bc0fb903516721b8c9788b030e16061c55f8367149e1b142c086451dde284c30687c116aa18ac90f47c19242248c0b68ef50f81347e2968c759f3a3c5479e41f796b607dc98047eb85fa1baa0fbc187157e05bc1b38a4f16b24a340fb45058dc2157c24484e309b204bc90641f78abe122449089230d3e05b469d93350346148c5818133162e17dc2f584050c163e7401988671052206c0fb828f05320aa421b8b5483ef18dc0c38abf0d8a07a40fb859b16a505be7498b5918ea1a7c2ae8b5b02de3d3a0b8c28d04361e8a0b7cb5918ea15745ad8d1f0912061c55f86c51242248c385869f0dc22c5c31b8f2910e21cdc9788b03080214dc7f1817102de1fac5aa8fe714263b1c2828a8d16a21ae434b82c3266e3f323f5cc750d3e2d642ae8b5b030e2afc3628b170c6e3ca4438873725e22c0c29b84010dc2347c49089230e1618f49a186151dda48942368863045e44a47e0473396aa1ccc3f54f4f96a63d3c438873725e23474581534396b62d64509860d18ea061c55f86c50d3e2c5c31b8f2910e21cdc946870ea683054c09c52e587e211da7f3c46d1fce0fa4887847ca5af18ac7f051fd8ac23d5a68ec53702cd1cce2b0873298eb) (ReplayFast.packedGroup 6 0x3c5e78b9204a0b31a0c33d92488cbf197c2fc4fc59f8a05ba82bd11b06793f1632e8fc516da1ae45b28b451dfb1afc77e4fc582de3af435c86b30c7e17027cccfb324093e26323872c9dfb3f6c2a58b189d2f4a645a24d3b8d8217fc87b4c05868e4cba600c6370a961c8241bc549242220da5b4c3fb16d12fa62ad872e9763156c1be4b6d8d721adc5b149c190ea21cc623881316b904d62fe81348cbb1a0494c43278d7e415c7b041358c9e49a441f849b102648fa098c52917624b7c35c8529180217fc292869902622164429881b0e6e193c3268d2f05321164922865d146904c635c8c010a4a1a6433d886f17d204c437586e90662126c1c2829924d104c64e089bf0c961b043628c0515e20c9c1a38efd03f207cc0fd8385026204d414c84671e8e49a482c83a124ea0ada5b5c1cf16a52d9e99e8f6096bb1afc29a4b539032437c80f4b478bba4a9a59dc3e507992cb615793329637111c6e94b0787e2464a13acb2d02e705cc5a982751e722c1a13ac40916ce2d1c1fc852716d62db45ae83a704ea2cec86a8b1b0a8e3a725b6c173260e2d4a5b5cb5304ea2cec2ad8b6d16362da631b8fbe96cf2d4c7d281728e3b14e438e4ac38d923d8a0b9cb6b02e62d4a529c3771a4905ce5298b6d0ab605cc5b481f786ee40520b9ca5316da156c1be827516761a6c58d81f7160e2d9c0b98b4683ef294c5b6855b06fa2b0c58d83770e5e1a2413a8b3b1a762d1c2a38e9703ee2cb21bec37d22fd2d9e2a38f8894a709d459d86c9165a294c9888b4694a72cb48848b07240a217c75b8a5295530d4436c86fc94a709d459d8f3d16352056096834f065115be2aa8f7284eb2d4c9768b6d0ade2da458d8815168e152c13a8b5d165a294c9838b6a94a712145298ec28adf09d45ae8b530ade16dc7cc456f96a609d45ae91dd160e16dc5b386010add285e35f8720902b1fec5a9453b8c261c5a13acb2d04ea2d4c5b58a530c0a2aa213acb2d04ea2d4c58d8fa71f8a2c1c2fd86130ade2d9c40a8b6884eb09d458d8b5325da2db459686af16d21afc29d8559253a3aec5a38a170a961824759931d21d23d7c583453b8a7614c45839137168d211e15d86ad108d3e665b38b6b0bfe3e6289bc54b263915be7cc85590a7e1b5c35784f51f7215bc37e83f11f6143a62928f990ab24bb45b68b6704ea3ee42b9857516ba139427a845916d21afc874923e9f332dac5548a5316592aa69768b6d15521fec5a34aa98cd22c6a529c52d0a522c1c8608b4689c30e24270857484eb189c13a8a530c722db42b18aa884eb3e645b686371635071610b81c504ea07f2662c86f20923312849c209226d1e563b7879521254d5604380baa6a71bcc09053518d5e1c5a9a7c1ad175e45129a6ce5f1b4a127c72b534ba0720e9c86c53218e724c829a4c4870a8e3cba9a3d23d0d1a3f7a978c5472009302694c8c0886e315fc1b852998a664a6286ec6c921b9061e38581868f430db43d0501f8d52407a2cec6c70b39481635292f0a0731aa461945538c1240e2084c1092409148e309902882e7154c1ba92ed1d7a0ddc2f591cb07120e1c344852302e64d049a2d30501c2069a9a1c55b06e94cfe7fd8748a3c70e34332835523c52e2e294852d17154ce609c8027020a031c0d24fa58a7e05b42aa8fa49d77188438e45cf890a14a417f87150b9e1744424880b1d7505c61578170a66f11ac21f843b07fe46b27bcc3771ef1213e2a9884e9a77154c69d53318aea40ac97fc07f25fd4c9e10e838ca6370ddc7ab53178c7e3af2987c3770e594c2695385dd1d794c1e29f8fb89fc705b47f14fa988d63ea2980c48509062fa27acc53d1a89186630c927882e33d642f681708f83170c38585370f8120d61fb8834a5ff01dc23c52f38c3240a2976c6dd06ee4bca975c6dd0aae0ddc39752e788b215da96cc5590ae52ec63168bb0a59b14fc92a52c182da068295ac55721c910de3008436a54f14fc38e529d8a72059a1d9c39307654a36315864ca50b034c7b5505390a6214439b8eb720a542960a190a4a4e31e040d7522188d6488292ec46b0a7a48862ba85790ab20fcc9108506a4ab1adc38d524b8a7e4bb290dc6a1243548fe34e86e8a4571a74922522182b605641c39215832a060a7d6cfad0e5147f6873854b260d47a602681a0a10b14cc0b39084a3c70d5c4de51718c4240a2427c531109d40d62359034a25b18dc5e050e78c6e152c3944fa58a3a147c3408fa4a1bb18dc2a68728a17f0dcc0d14f4f8a5e3d3a842c5330aaa05b48158573208305640c15037a056056c2b950358c2a0b42815c573240615d212ac24f04aa17e280cc64f0c9a1cfc3745017871a3c241c3500781fe49627fac2a124393f9e2be907f0f313f0641487989f3f0acc4de8f9a82bb04bc08f835702b93e6e2ac90e70aee13cc7c54f8186620e327afc53d1e9f11ac2ba4f49855248725d6c63717593bd678881a09ddf15ec1d3929c9ddb06840d18373225d3a4e2a48b129d234c742a58b20818b05ac06281a49d1705a409981a297472e8c5a44d19815a05ac0c24c598dd2193427292d8880702b4201843e8fc3186c7a387e100652e8e7e78b1c90af05b40c1482382a204e23fdc53302cd1fd6299816d0aaa4ce23f0c3af08711f7e4339061188e0a64925923c82df05bc95a46e38c2219de35c925c8bb3)))) (q (q (q (ReplayFast.packedGroup 6 0x2d22274cfdf10be3adc35f81170fd61ea2270c52d16ba4d740b743a58a8229341b9913716da18140dd80570a8a20fc4328fdf240a05bc292935d0c561382180c541149a0dcc89b8b6d0c0a06ec02b85450c620c0441f88651fbe48140b7852509c24d72180cb6d226e1504526860503761afc34c87cf104e204c274884d1f5e4b8c55e83011ea10bf630286bf0c5625dc888864f0c9a48fc08b923d0dd60e9410780dd09d60bf4230933b067913a61bc81bb226e1afc409928709d205ca4bbd2910d671a3490245418c7206ec02b913716da1acc35b898d12ee0d941b789c10a962c8435f85290a823ca24bbd031131a015c2a2924f037644dc5b686b30d6e27042a5854912ee0e241c3835714be2cfc4998f9e94bf14a47ef8a5d90be3adc3918ab893832d3455e872310e21cdc7ef920513822c0492e8b48931b0ff40dd49778c7206ec89b86bf16da1adc4c68976931f0d9c96b498da26e2db42fe8699243d25de5b88ac50a52150439149539d6e1c8a176c85918b106ee0dd8057164e152c58841bb8cba2ca202bc95305da44dc0dd8b6d0c0a015c359869924ba2cbc7b0862b210e21d48e692451419254e1768b289213084491e42eda26e05bc89b86bf03760bb4390863712123f6c02b86810ade2b5402b91370d7e06ec17687210c7218dc7ed869916da4d84340856f14be43a45d546b9a2c61dca176c2ed0662015c89b8b6d037621c439b816f1fbe4d8c48486bf1fb61a042b786b30d720e1a176c68100ae44dc5b681bb10e21cdc0b7856f1fbe4d8c439881312121afc7ed86b30d321bb492d82ed0d730dbc92e8aee85db0e1c176834715ca156435c4909a26e06ec5b6869912123d84315926326c63f8417e8326921306ec89b86bf0d322db4302890926be1c82484c68100ae0ff42b7913703761afc7ed84090c724d7235cc6b90d0219ec272849b093a13648948db089d31a64341930a83771c0c89b8b6d0af61adc166869909d2263c4c68b9f0c6e254c5e883fb12ee2f7c7b085fd20920c9c43a88711d7e053c623881b2222162c326864f07ba084411d81bb08be24224bbc4e90d6e015c4bb84e51f522f624bbc4e90d6e2e7c4a98bd1226e1afc34c8c0110e6204c374495389d2015c35b86810ade2f623f4c6b7164113a6274913702de015c35b86810ade2d32274d13716da1adc4a98a6509d24d8c5e044e98d321adc5b6913700ae10244a984850d7e297440b87ef1076214495b86e909d213ac9b285fd0c561934327858b041e037423087e912ee1d0a532c057226e1acc92e816e94bb201c7e8495380ae44dc5b686b30d6e2974292816f26c6254a52ec637226e1afc7a28f5492a748845b8447b88f6300239fc16d0a4a14742aa816e8a234a640b74057a26e1afc288873f12a63f6c02b86390e4221c439b92050cba2c0202bc73f226e254c35f8fdb00ae14447a48b6d0d7229342aa8a45074e435474e495380ae3d2435b8a591bd61adc4a983671591254e39f86b7161a44dc35f86390e5221d46238b6d0d3230ca39fc0570a223d2489b86b70d021cfc4a98a6b14ca29747c9929914cd254e31c873f0a2244dc35f8b6d0d6e2ccc390887310e2204c39b8fdf0a4a254c27285730aaa2c9457e8f93164d254e89b86bf0d321ba239fc0570a223d2489b86bf16da1adc34c85591666292431c872110e621c440987371fbe14942b984e50dd1144659483fd82de44da02bd13700ae05bc1fe805717ad0ff689b8b6d0d323d842fe862b064e21d4198881b0c9e0a641c64057a26e2db435b86990cba2e0c7b085fd0c564124193887510e2053c623881b101244442c5864d0c9e00ec1088b8b00ae498c9b19039074612540de8953171a143c288873f07fa03ec00a40578c5617f440d864d0c9e0374623911107ba00ec5c2898f17a2015c1fc92311f7d2e2e89b8b6d0c563d8443a88710e6e3f7c9b1923115f92e0e5ca8b8b17062f347658b9c971744dc5b686bf1fb62e2c7ef885f1d6e2eb43904b95a26e1afc35b8c0717be2e54896931ca6cb1adc5e0536393823d829b0c6050d7e3dd49afc87510e621c462388130e6e4b8c7ef535d949a2c0481a8b48a6b718dc31c8a46a50f204c413913716da1a0c33d884d250e3eba9acc14b20ad421e3028f610c5621d44388c4710361cdc888923d0c9a193c7ef83a10826073422c82990a4a2bf4843862308714906920838ca6af0d1c1c650498d7e3d84824923e9e2b3c54393533d82f610e2999c22b1d7d478e30b82af23c5339667285291f554cbe2ad8f3ea62312141d38527094d4b7e340867b0ab2138a821c0ef027a410a958c819101a311c81c50d9874e436480f52af868a1e3c3dc52a58a6615d28c9c347070944de8c986b30cba44dc5a5529d8d06301279dc5fd0a5a0e9c79d9204a4d31b2498851378d662cc49348b6d0c0a44dc35990ed163d49d636591fca4d31acc35b8b74a423121429490f89e773cec9584eb58d721acc1bc8eb520b116662cc864ca26f484489b5249a54a2032908c67b17d2464e3598b56a2ff121495751378d662dda7e2c2b707153bf61bb91ca97d30ddc5f44b6d8d661ae45b08b6d0d722caa74bc8651026219c41486c10d321a0c33d859b250e1baa5b6c16f1f8a2db435c8efd0d023a5a874c34706da41627e2cfc521d23f5c0b7855b21d31ae45b250dfa4d6) (ReplayFast.packedGroup 6 0x7be106830503dd0a7606c87850539249e5e889270bbe0b445c5c21b1715249e15487af124e3cfa3d7c35118fd0c3e3d7830e9f3f0cd450d4f8f809a014414b4f458d0e19fc37e81590a612e56343857f0b0219fc5ca4f3f8b0216148924f21819a4af405d4f1f819a4af48a74ebf99462de275ad11b068931fe2c085852231313663f8c4c9d57318c8938c949d43449c6444e9d8f3609326d8c3df08c934ee1f98cbc9a5f089c5c54cbd844a19da65dc57f0b0a2eaa611ccbf1846105465d4ca3943e0d8454b4c338bce177c3324c099946318a603c26b1935301610d81fe97e31a1c33f86fc856315fc2c28041043a0ac40f14a7d853629f25f7c2db0ecd2f7e01c8bd784223daa35bc5ef0bbe1ada5d6c5850b062eb25e8c21b1da12f362bf8581178301ec03c85c4975b05d476a4bab843a078a5cbc00b241d2e5637e83f31eb92e3e1f7847c971b14445ab4b8b87e219da5c1c5570e5d2db60698b5d828a06aa274c57d0c6613a2578c3ef1f1d29ae2ff866894cf05bc5ab4a5f806207e41e549318ab24c1248ac68100e201d426f92df0a11213e86f893c8a77121c82a45318b7a16fc041437f86fe248c52f806700a60134036853109ea47743578919122214ec36f854d0a8e24ec427891c8a7711e42b6853a8a6301a4036850706fe248c52f8053009e24544888931123a14c42448cbd09c6178c33d8716926324c45358af1127618dc2a5931d14cd2bc6035806d0db64ad42e4437f9246139449a837f12222bc427a90c11262245448e8a6b0d3614a47e7893b0db64ad413a8d3b12592bc6578804d00a6297c488891916ba24742a386de96bb0dfc884892295e3248c1bf891115e22d7448c8547221224725aec92314be013c026837f122206840af893508d624b42ff84f5218224c448a891d0d3612141fd852921f92bc6491856d14be0dfc49a8eb322122474294891495bb013402792c086ff24d41bf892d121a019c0368add122211e422e8053009a2bbe6c8844f1d412b761bf892d121a297c033806d1222117423c8eaa86ff0dfc48646df9d563a9c2238d9686ff013452f8911009e0dfc49d8ecb258224721bfc0531222014479f86db1eae439436f82751232239c1df8e4303da0dfc4524acf8dae1422536c5ab04e929ae35f86c112761b6c13a4a178c6e285a52fc92314be155448e4a5f94be24542948527126a299e79c890c94cb01a403685068db7190c36d92ca94bf24442ad85590aaa24ec48c8b69123927063069332931b01048c1405587ca46dc02a497782da3bda124c2490141254e25584af1bb124e620b844920c9242602991c09143228427544f1900213c2483c52b1f39214e299855510a521663448695102b0dbc40a4853a212059c99843cd87c60f32275c6cd09d51fae00a870b0bde101c96d47e98d8e1ca21fec48f0922178c1fe471d82da14e438e85e325a21c6a3efc4851fa51cfe14d84368d6f02b422046b386ca3b3233bc5810afe171a210c60b0a5610822ecc95310bd15be2ff8d2e8a5f169c1cc91a48a2708840f143af875e1102275c6331e3d1386048803288a71c2c94b42f5802a010401f82f487fb101c2008676857f0b046024015857e44dc00a816e874b012484943a396224d2459242fd8c464ba215fcb29002b005433d8be8857b039c33a40578fbe3f7a00ac057002a2cd211dc617204506f6302921082e71b0487941318c2a11ac200852f0871005689b801502dd03ee3599038811b21949024015802a015c6f58aca802b44dc02b8b6d0d6e1a0400a885910a6311c39b90390e7e15bc5bc8173169d005689b86c5002a015c34c886f168224dc49d84e11f3e490200ac05716e6114c02b913716da1a044bb83fd002a214c39b808c802b0ff45b6913708a625dc02b8681002a2194046c2fd02e61fa200ac3fd16da44dc22989770262181402b86990d021f3c00a82fd02e63f7c2b792e30d8a2bc200ac69916da114c30287cf0b1644dc88883a300760ff44bb81310e02015c2bd868110ce217c40d880704761ba42ec86eb25c613ac0de890901f60af458789390ade2c8c5a7862d07f649f480c8833011a005207dc3fd16da44dc22989770262181402b82cd0d321a044838acf0ade2bc456e86e909d6206c316927d203203ec15f423b90be201c433881b0e0219b43628acf0ade2b74578862d07f614a432788330a2608ec0af9283140d04c65b68453074a015c89b929d17e204c4433881b0fd629b41bc8eb517de18a474b47eb8c0a18bc327829926ad04c65b6913708a625dc02b868105fa114c89b813102dd0e9602b86b716f21a0435b8b6d226e015c1d2886f10a61cdc39f817302de1fa62b78b4e8e7f0bf45cb41318d0215bc02b913716da3f7c1b78130874b2db481c881f0fe60e9c02b91370d6e1a6434084e709063f9469583a5183115061b283868a2305bc5ed44e987f63c82270c5590d0219ec27b812f09b9114e02b86b716f10e962938c0886030bec86542fd82e63f7c39f8b8e837718bc14d906080af44dc34081bb0a22015a0b9c5291fbd015e35b8173169a05cc02b854b0fd105ce2a081bb00ae44dc35f870316da0b3434c8173090a152c29484531fbe219c432885f188e206c4098eb705fa2c747a48a4682e715040dd913716da1a64526830102e643a455e83a50f9e204c27084e91e92)) (q (ReplayFast.packedGroup 6 0x10c49290970c22186c495890b0c56193422e890e9377267c4d2860d125e1a6c02080430e1e24944dd90970c3635224ddc99f130626924d3c84f00e201bc0398075003a26ac42f8eb71eea01cc038806f00ea0074497884f1356217c75b8a17134e26ec2d4896a937724bc427807300e201bc03a801d1356217c75b8a1712cd26ae4cf89a520d6260a4d3c07300e201bc03a801d109e24bc7b08a1712dd269635a8882934718ac2ff9100933f24cc489888d02de24ba446c53f1119260e76388c093030fe42958fbe92fb1c7c5f290fc92c3276444988db12b3073c9a3493d9902221a48ac57b18c9213e4278ee5126d14e629c89038d5e1c6a47dc6b11fd1213e4278936911b00fc01e8188909f213c9a18982909f213c9a18b56909f4d0c0b745c7924a186449944dd91f6186448143c98c0a1834448437b810e032c833935483f7073c29383a71c5100760fd901301060dec4c085452026020c00e8379079204dc26e804100863c641e5903d12c21a0c48a897687930dec0fd9013010625642a6897c86f707ec80980830a8a0dec4c941fb86f2404c041801d0a8a0dec1e481370b8e13740fd850912c20f2c78c89c9065322344d741fb8a8a0de409b837b03f63d4c34181a302da057c4bd8937127a246c2a5884e83f7151426e801d06f204dc1948041008607ec1e592df211126663548d2a92f714fc38d43298dca0ca4192869503f60f2c2714975918e152c469493d92ea152c4dd49158bc617dc2ca90a90552172a2e3c3c90dca04dc1bc9013010600742e3861b24f21a0c3588915235e3d4a2e3c5452026020c1e485c709ba24f427a85ca927b151426e813706f200742848961079624f24b0c1fb0df60c9249ec6e5026e0de42a284e30d2a0d44792488d8a9625922e3c4dd0dca04dc1bc801d0b8e14242d683cb09c61a5437d8f248b8f14f467544dd8dca04dc26e92f70d2a40f21e4d0130106010c2a2837b079222342e3893d17ca25844df813113912586021854d12c204c44b2493d92ae153449e45c7a026020c2e3801d24461712446c54506f625042a28be525de2652371c04317ca265409889988b8f0f241bc901301060104021854506f618642e389ab1282269c30d9279212e1ac446789a5215a267c2e4863119023a5c763888c8b8f404c04183c9003a15142e385490a9a488c02080430dc6172435885950c3624f2371c6110b6e49e4533868112c23dcc49e45c78a8a0dec4ab861b24f21a045f289bf1ee627221e4d0130106005c8bd85c7227e18642048379003a15141bd9223079226ac4ae89a7133e18dc296897b1346320430885b70dc6223493c89a522c6233a4bdc619134e182c31b845d0cbb43bc90243c9803a0f249118619081215141bd91b713ca25ec4ee852d077e272432e847913be11742998e9e8cbb184432e9278a36f153448751639d2e3ff289fc54506f62f944df90fd932a15344b04be597ca152487e4be59356152c4ae45c7a026020c48b854506f6404c04190ad227e17142a68967074e320444385c70082010c5f288c7039e38aa89fc03f007a26ac87e89bf139244d6299816d030143f62a3897aa15b00749114f999f3221ba851c3a71d891ad615085c28c331ad430c506b802a0b049925053845a188489f5013809a013c2a28379034d3f860718efa9e1b038415b45a581c611e21d9c3e107650266063802b0052026404d85a5258e0f2a68bd0ad20d6459267dc0d12385323e3678fe6837b152c0de4c799a460e846044c5b8d7e1a9482986ea8b2300f42c285832025137e34386910b22137a622c059195d16461f18f0c80b301648b19111226901668b180db019215fc2c2803d208a46dc6228cbf009a023c7688d0b19a233ec2c88c8f00b21e5c62d82dd1e0d16462c2857f208a32fc69183a10bde177c2c88c5b228608e499e80b480b3036c8db8c7908da036c8db9163188a013401e808f1e8203b47688cd100b2049418590fc99f7036c8db858522c615fc8228cbf188a3b44668804d007a023c7a080ed00b21e243c787651fc231e485191c1060a345c1c08cfa9fc3342c01e87971fc2316a8e0c0590616428a8dbd11122c546b62c0858323ad44461f89110a3130e441e05183a59204928b1c0d919dd02567b38094972f274c3b08b970145429e1eb90a6a26f03c4782512d87ae3da287ecd17050244ba7b3c7610efe06ba08cd1890231348e87e8d229da73b4c8a24ef1a25e0a8482d4293a24a31fc7b342198bce17c42c08585043207fc1008ef1062603a41494797809e1e5a276c3df08c23e442764c7b829a04fc63d5125809601246664c7398e634a267ec14b19f9311606d8c44954b2d5c0b78aa4a14b03d4852511b844e3be2629c16918a544462bf85810cc63d7263fc31718fd43f62bf8583235931ce69e84af18f91da63b490fd095612b463950fd9a4e12d463d50f3809e04142705067a0ce0282236c76b08d943a62579196a1cb034c8cb50db8d0e1a44027805309bd424e069915ea10f177c33f8716a0270134809479781fa3d020f7c141060a07bc1a187970f7141965f1846c879b16042c183cca0ab13b40b784ee89c316142c1803d09c13b4610b827d1da1412604480d50141408e30390daa033021c0504fe584123daa7f0c2dd02253f4e2b585029fa3032c9aa4bd181b606b23c2c247208d) (ReplayFast.packedGroup 6 0x137603982d500ea103430c86e70b95019620682d5065218e4032803f008245c483582ef066217a435f85c711fe1374440869d0bfa0a6c87545c785aa0ca403283671256220c85d85c68bd3320c497440f848e394a1e4c40f007a010439a42d587920194020804305aa10342f486e30b8e0b743d489128dc700fc01e80411b3e091c6a946bd807e010416b82d91b3d1ad601f80411c420b746d645e9881a148c46042d580ca0b544994509839e103e0208e2485ab103c1e48071007e010402180750c3243fc7a68d111c4a36bc73f869905aa073c46583a7093e23147428f390a110b5638188d913a2261c16d82d50d7e127c24c9050881f148c206c06512650f2601e80411082103444c806507922224925816e879300f402083c8881b019401e804121fe0f26420889a81f71abc81d40658792220c03280fb081a18ac31185ff007a0104021825b24f60a64220843d0a4a116479a87308793007445183c900ca17fc315829b20d63cdc4c143c981f61034032840f06520a6c1e488e4881f007445188e501f6103401e804107920a6412d8882881b1a6435286a30d1a261a1e4c0fb00ca17fc315803d00861c8c1b3887525ae206c29292510ca1093600e887d0e46220207dc01d1146019407d89131a922394352898e81f741ac48589131242352407d8365049a245c93492dd12350936489929502be437c48d92270d6903ee0328913240a217c75b86a50bfe3d4408b8275125e16ac07d418786c2182c2bd81cf049a3b141e48ffd10ce33fc0c388328793103420d8e9d0bb509361b0860b102e20843e7873d0f36219412684111ff9061e207824c80cb019448941318d361a9c47040658e1a01040c3892b026216dc032861519060f244a485e9118a0d8466b43c9826216dc07dc0fb124904c647283c902621afc49743c990e21cdc902890b10e21cdc83586151c321c4c533852519d504c647283c9026218e4390890f06de151438f801d00de3cf498281370dc62502098c01d0086229c4558fcf026222ca1e4c01d07924c34794863711551ad600e807100de01d409b932b126214221e4c3650792246c4cf853314cd0f26902885f100e49a49358a67258a245a0c3c92b003a061c4514329803a228a0c3c3290e4621c439b92050792061c38680650c2a320c46241878e4621c439b8186826304c45334187a40a1a940c390110a4a299c675890a87931c8c4388737240a1b2c17d8071008601cc1668ec70d6a0d7c1e4894f25f2226235ac72310e21cdc9028ec70bd21c3403245e98c2a185c44243c990e6204c352803f00860cd437684e502de14cc6d343298652246c365801d1f9e22ac3658fdb0d4a0d9c25d82bb12e90ca600a86cb0d4a007499282b91146246c1b384ba830f00f40208883108224aa00ec187190623ec4678913109e007435a8329111e3f3c44343298d6a007442786cb0d8e22044498913119e0ca4294884f030e16ac3d083c90bd10ca642786c70d9623ec47a89b30f42223a00ec8fb119e061c427860d118e007435e86c90d961b1c19489af11ea26544d389b28653213c36386cb0d921af446789130a523ff442f8807262a23b448988cf0a52213c98a8965030e0d441b6895d12c225aa00ec8e911b624ac467860d118e0d8447488fb12261a940c3884f0c5644042a2801d135e25f427a885c803b233c427862b12261a943068361220223ec194884f119e244c7e78529090a3b1c039807100de01d431586a50c1a0d84880801d10ca23a438188ed05763d6442448c791f6233c489884f11a614a433488c691d3233c489884f127a26947ff89a5127a233c4898187109e3f6c93486bd0d8e25bc4a288e91282252c4d3c36d06a225824b7cf171031259e29486a50c163eac40c493d927a23ec194884e927b213c49e864b0a8a23ec0c3806f00ea25f423c84f50aed24f647d884f127a26dc2a5896e927b01cc038806f00ea00744678913030e213c2db89a5090a14a42a58549127a23b442786cb119e1c0c4d382bb1ffa219448a8966934f061c46089212036245a4d2c8fb1235236e467870d11b6061a4cfc16d25a9258627a90590df906f61d3852d037923ee490803f007a44d246dc61500c9233e2e38933030e320c46090531106073c489804100861ea67c28c2d12151aee24291fc8d1b0104021861b0b290bd6315864e85c3010402188fa837b3ff43468ec4830f244c427899f125e01cc038806f00ea061c00e86bf1356217c75b872506ca21944098867188e269c34d93610af6269411c870d0e064a8437586e90662125424d88490572490c17a8960830f23944d3857b134a213c4cf892f0d7e1c0c17088c1030e24bc42789a7134a267c34d86bf007e010400a82ef264a0cc415c81bd125618ac3d490c3048204d20dec90f109e267c49789a70d3606f448d86bb01f6242a35dc03d0086100429b9158830f00fc020818706620bbc4cf892f109e1afc4d3857b0e06269417088c0830f24bc4d3899f109e34e443288130e061afc4d2857b05c2161c34d870d1f5e1bb492d89bb10920ae44ec82f50d76236c467818711a63f3c46349d980e201cc1af8015264926ee01f8043092e12546d942e19d8e0d8419a82bb05c1269e4dd88651026267c497869b109e1afc37589a713b20cd447249d9918226ec433881b133e2694306884f0082))) (q (q (ReplayFast.packedGroup 6 0x49ec7ea4965860a457a4b0c3f91f7d257636986fc92af35546b684af1ad1253e1f48478929721547a18f3c9293039415b494586e60e1a4a0c2a524391fde77f9258897b1b641a886fd0d061bfc40a80430aed0c263fb848325120c2425e464786ce191a046c7f1011924f60588fa90b7e112a49bc6fb071924ce1ac838c92630d941c4492f84da21fa495c0d504162ff48244925a2860b743c787650d39086616c87668033006410c492180323d1248dc01918a51e5e00c8796922f0064578491380322eb2298c0190a611fae00c87ea92130064484490f8032478a0b8c01902e11cce00c8732921700647cd47e180321f82164c0190591240600c923491ff006481648fb803248e247ac019255123c600c925691db006492f48e980323d92233c01908cd239600c923691c7006491d48e1803248ba46fc0191379077e00c81de91b700647e648d980323e32431c01910c505d600c817491ab006465a448d80321232152c0190549234e00c8e1e919f006471348cb80323c8a3d5c0190f55112e00c844a90b7006442d48c780323e2a462c0191e8d230600c8f408ce300643384033803200ca041c019010520de31c88368c8f07b432348bf9ace090c71248bb94ae0d9c56346e3a4361b8c428464789d63d0c86e46439e2a15ba0ffc6470c8607fa459c01907de3df2455c1410249173e38085ce914f1824915468d80961a323efc7050fbd228e0698b96913f034c90c41ef841a07ba44dc701138106ee34d81ba874b00e41d248998c0e4b3a44bc16f1651224e3158cc4906f1b2441b48918d4a4842447c6a519c90b5622e82d4911b011467d452f8bd614ba444c6a92621221e303934a910b181c86c458d8c0e163234ec13d0d39220e078914691030f548c4487f819a453a43ec6dd17050d2e00a834a90c300548ef485d802a4582427c01521790bc600a82f085ef005417b42f3802a0bca3c8c0150f2120ce33e867f0d0219ec83a48218d523bba3e5c5fd24891f0630d87c08f53185499b44bb8d4a12ea17fc70505fd1e861198e688f37034c8be475b82de2f2a389c5e3265106a60b681a88dc71a8486946cf80763eea35ec39323551ad695e916c8d3b03bc089468d81b644b2342c415075102f609e80ef096a02f489545d98bb23e7230fc2a12245186625080ef027a42322f4c1b91a2d172e5e190548b8f05340da45c3802a3c422c4c0191db5142600c8b0689bb12d48cb4499819a44da05ec75b0f9602f400783c0875b0e441ea83ac838f0b9c0e382ca892b0f6c01d80db02961d0221dc0d301b635aa1a9c35320bd103634d86a710c1029612380a48753034c8cd42e18c5a206c94542d587ee18b422841c3a1ae388a0e0c3dd075101d60a181411ce501ce0a1812680df096c13081c103c9019600c82250105010e00c8ed8808300640278684807f0c0c8a2403d802a0e0417782f3043a070c0f1401d8032497c1c4401b806a034c8df40198032005400d82b92649006e00d803d122614a44d2401b803600f47ef801c8037006483588e5003624bc362803f066200f400e86a30c0a15ec380886710ca311c40988490b121bbc24a8912807f006401f804105dd007600c85e9003a228c0218019124a3fac4418041212e1844495829b0c5e0054346803d0d363524830403d80de24ca00dcc83003300f416a8f7f0032006c021807300ea17142e4806500e2177488a42d586ee00f2126c6d317d10196039807505c2172201ec0650032277c03789e50bfe007445f862f007a010c12688671036264c16a85250a5a14a44ab89bf25f210ec793889e87930a6c91442d580ca230400c89df00de01944f286a7003a22fc317906105320a6c2e1889e849b019400c89df118200fc01e824d0a4a0622126c06f00ca27940c3c6a70e6101c6369872c8033019400c807114a6238a038c06f007a010442080711b7e24ca098c701045618d40c34071807a010442088830b6e14244924019807a0104420806f00ca00740388019003601cc12689e311c222644f089c506c204c40fe835f12020aec16a89d1039e341c976813885ab01bc4f08701003a22ec01f80430b52262c4eb86cf03da3f9c71e84991b41093646082d5138a18fc75e807300e20d7c126807300e20d7c732833502de23c216ac065126d01be03783c9002a4c94814868b05a90f261e4888d11a90f26037861900e201040398075059a0f242e384dd1c4a0b6c2068e6489bb0f24166806f0c3201c4039807509b9171e1e482cd00de1864038803f00e601d46d784dd849a10361af89c50b950f2603783298da61abc38c82d58bba4c3a126c6bd0d6901be032888d13910196206806501f6137431092a716ad019626e8065081a0b5419485c70792226403786af00861c643718e7e80df1c4c20684dd07922264357832905aa01942e388970bfa01bc34e8639007e00f402182d705ba1c6435a8d531b66187c1a88885049a105485b4713881a13741e488990d5e0ca416a80650b8e01040218e2b0e321b8e30f8885074e22221e4c32905aa0194037869d081a171c0e783c88d3b237c14d887e80df0b54032806f003a01cc15b803d00821a7443f840f9c3a103c6b1469d80de0b5400e8073056e00fc0208e1d1b4a0b7472945c780de007403982b70c3201044e7889111b20a6c70e8e53007e00f412382dd1aa1) (ReplayFast.packedGroup 6 0x188c1304d8f827e052c6e44d7d81620612067c0cf1af92f969668ebb17ca0482067c55b01f61c242b083770a8601c41c381830bce056c1ac9352801b363c72d80cf0019019607280649afb156c28041ef9bf236ec6be8df51bfa09ac0f74dd19cc236942508e568b6b16d4041400d9ba239bc7228d8f02820032707c0910169380628c85429be3177c2f784389b7f177c2f7844093af0bcc4eb82ee9a0f1a4c3488d06904703f4411400d860a00326d0c0811b41369e03d80770a0d368603e85069af705545e541ff837e07fa6b6c2250649098e2ef85f104c5095e12882570bf135ae1bb81a29ab7178c7f74d5187ca0f3a6a4c6a70add34e60a5911c86070c0c8af4d2b81164afa683c10f118126b606d8047027e470c4d64ceb8076036c67542c980d60b2267dc13f1c1e06aa5facf0117ea4632675c3db1ed518a631490ce99cb014410b808299af39642548fc8998b3b243459002996b063c6f04c8381ae032c6c84c81806e44ca632c0d701b63572629c08722d9195606d8654985b35ac80c8d90981b452405080871b150c96026832497fb37846b186851cad005e00b80b497a7398c2568dc486830c141a048f1827e265246dc04d01be020a32ac0cd1b21194e1f488da8b9b19542e68652893336146fd8da50932378246dc0e717a522762ff860311390b1616182c511b623c41cf43e180a60f840414bef804e04e25f6c153062e04e25f2c02701692f7e0a98bde825303bc0944bdf80820d2409c4bd3802e41e208cc145023111fe071847e9797041409c44958ec212525e1c0d323792eb63b5850309522112383c5f30bc21c1c21e854286430c843d64b97802a0ba434b4b8384a649ca5b5ce3b04163942583c1bf1e112ba618a93409567420c05a4a6382962f7a3e2c155121107f610b81fc801b09ac0064013987e127c00580130f8902f61eb8445017927966c284471cb1273e36f8449088a363245fcd73088e36d239ac21104263872207c40f0e6a22fa319c633219d11fe1f4847e8a7313f429c48c5809a416c04788c5073e00ca25cc48709724d22417c4f5105d26fe60680fb14ce2f4a4cfd0010e4525160a184af09dd245e02689168baf03d41ef90a502de175a442c59323ce45ba421c05307ce446a3e3c0e707d2468239ec14d213d1cce1ed87c708c11abe074866307e211e22e2c1bf0b4201441f685931de6095446291728abb03bc7d1454180fa157229cc4ff054a448a1dbc6cb0d8e1b245744329960e287a192c0e1010509f62c990d68437013c02883248387014410d808281f714e476e8b43038603ec35787190bba1c6c76f853f0a82303a0e1c0fb0d5e1c642ee81c30a822cd20e1c27d0e66073c07d85c50d5e1c642ee8b530a8a210c4bd8b5a81f709f42e283f90e0a1ccc1db86af0e3217ec38d8edf1f0e43fc07d83290af6073c4a2862b133e0e9c80f8885102e1cf411f90d50385267e29f8b28928b14fc5aa43298d5e3b7c4bd8b5084fb0ca42e280fb0fd227cc365827d0a96282a13ec0fb21fe2864315827d1f5a2832194c32901f61abc4bd8a388e670edc357897b15191716357897b0d5e3e1c581454186ee01c2260c62f0c5a18a4531445583220e22221c6a90d5a2aca1dbc3590d5e1c642f285e30bba3b7c38d90ff0a7e213c1db82f1204a432417782c320063ed40bc811f02fa140c1c69017044a3d7422187330ce2038404e43b79dbe03ec3578359076e273c018838d043a3bcc42785390e32177c2ee90ff0e0e115485883f309261304221445586b203ec76f838d043a43fc80685c5128a0a5a21dc6a90b150ede161851286f726fc53f429780f6020415b428f96aa1154581427d86ca3b7c07d827d13a2279213ec3650d5e1c6c4e8827d0a7e2ca4357871b0a7e2a3435785390e3614fc76f8f8701f62c0c5098b4316d62d4213ec6af0e3614fc7c390ff08ea1abc07d871b1f0e3b7c38c85dd0bca14fc29c8b8306ca2e5c2a0828f0a8a0d741338071018a0e2493989d5054a09f436b83b709f20f9c14b843b1af638046f88d5b048e0dea21dce091aba463c6bf4297835e1df43e88be308760a5c4cf8d8d1b26362c1c89200852f36447e88d6a851f0d741b289d100e20a5c147905b054a2eb4788818b02fd2eb62a289d509f24bea5cbc5e50bba3e3a5c1c365205e1abc38c85dd06ca01c438d853f15e12c1e4f5836713e52bc65ad8a4f06ce2afa4f2c1e706b64c9a4eacbed13a9278e1ea91be93c3068485f80c693bf020403e850293bb18dc39490dd0c621b2c57449d995960aec54b49d78586078a4e8c359070d1fae20287ea939f078c1aa932693930e9c7d0901e902b205437f49c587da0e5e1cb83b4938314840818120937f2a5c1b38a40843f088c10f825a937b03c45f749bb81760bc416181fc936f03bc8a349b3885e0ec247cc14307b212bc82a41b3860606cc5d788aa8baf050c27788f900e5174e2eb85d325591f168ce84150f8926be07a8162935715fc358869681770b04178400d84161e543ac80bb001600348c149a782b2467a4d2c0f5095a049a4cfc449017d265606592bd1fa1264e1f191e48fd30d441b783868c6318c43f443b787660edc8f084d8931f053c3a3498b87f2241c29590fa930f08549614983a31a021c8334093812602d240ac815118d25f61f8847e92eb0a6c930496b8166)) (q (ReplayFast.packedGroup 6 0xd1417d820d0422392c7198ee90b563bca12cc359198a0e3408f85bd118d08ce0b689d502d23c8c0068e8882d305b44ea816902da003479282cd1c263ab40a681af04661e0437383590f6e187c73b833f068a0bec10682111c96432c719416982d208e40b6800d04b210240598189024204ec4ea8f250e9509de25583d909dd09660b6800d13aa2e9c759423396ae2e3453389c30eb614ec5e241ef84260a72006c00d00eb03ec70c400d8aca08cc2a2850b04b205b40c181850a36190c4118727023a047c70c835900ea3a7c0e6873f081210047678d7d1a3209dc247803304423db40db81d9037e020c21c83d30b6617ec006912305320f1460c9347181d003670c86e715e244bc15b899f001a07bc9a38f270f0e2774607473fa0b6067c1b990cb1e6a11d4147800c8e4f3c8c6f28e03035e1c963be877702c9146e0b6851b04b208cc23a828f1d510e0e150836d0711096612c816d0706190e794840105a90e0e0c18e1910463cca16ac18520b6060c1b78f29033e101c7889273232509660b68ee11c3108ce2b28f1703063a8c41181850a8a38647998259046604741ac811f1d3e073416a84011d9e35f405682770d12123c4c6803320fa06fc0ec92670872169c2fd864307060a645ad83c5878a3b7443a881b05ea2d52321c36516b23c9c39242d594de416c0cf836506e60f143938b5510ea206c6ac8a3717722e4439f8a74846709640c188231c323ccc0c282d508023b3c05689c10922123c03f81570066190c0cf83831db61e84142823285ab29bc82d82d5033d09660c188231c323ccc0c2851b14de2ac41ac8e9f04a609644704ab190460b540cf8f7b225d0b561b2837326061c9c6ac88750fc621c4381847517d62f645dc8c1517222bcc55886c90906211c16a845d1a6212bc63b4f33830a3d24897819f1dc23cd44998f329e6b0e048ed85211d9e101c9394f33830a060c1c6835d13821d442f54ee1830a02bc157838d06ba14c2321c36516b2190c5ad4ea38aca0dbc78b818503063b847948401080e416c9398ea3033d3ca60c1852110b237ac4e04ee186de06140c183890542094c89788611dc13c9e43a8c47247a2d42392c72516b51e8e34491db20060d7409046439e462d543d186670c853c965a18b590a522ca24cfc99f18313c8e5468b5906c2284a78cc3591c313c5e0b685649e2b3c44776407780ee11f2777c253139d3b9606680ef179f0b6488f475b8eb62f3a751c3831bdf0d1c7884dd7819a0b6495c4d6f9bde3ab46eb8ea3108303d48b3474b9c2635bc10fc74b2041079615786171082098410f822f03c93b86788819e9dbb0edc3904edba25e067c1c180fd02a2039411282b704a63a7c0904ed98daa14ba76bca1906c22a42431c015219909de7678491030a02b42478033086602c40c184010a361c2c1c6838704ee0a5c2a08ed702411e8634a89c51eba4be43d0854084671004385861b10c617e409082330a813b5e161811f05e208740414ec9819a4afa707c0e71c1d1c961db8724954f1a9435186a7154d3b161b08a868c0b18343024e9f85e2432434a87eb0a4123860c280ab1fba213c4708033091e1482470cfdd11c103ae05780ea9d3b36fc5d34c178242234a5c9cb93182d3566594852d160501d66ac80751b7511be237846901053a5e11780329a5703346954e7381ce024a1ffc5bd07fd39a62de8e688bd7178c2f58664933f2bcc609899f14e930be691841b082630ba6dfcd23074202cc6df47a38e4a21c439b87a316b12aae6ba826b1b85270e5338bd8930b1a8434f8aaa928f26144e183a7128d39be1fa850e999f12146674e698c2a16dc298846f01620a0a098cafd150e283459582750262292272dcb0114222d140de8a8a8c0b181450a43ff8b6e47cc2984283887e0ffc947427784ee0a0c2fc4e4587220f541e14baf975e157271ecd6321ca378271dc77d0efe1dac4e9906f024d38a607a91949c4f03d47d148ffa66a23fa711c29b143d351e8438d4712262e9a5fac69b20c11ad606d86b48c8718ac32149b3828a2fd2164c2c10591269638292e0928b0f644a24975829a26920e3c60312e9040608081c6825304f409448858442221210ac3e9136507fe10a81fe9777181c8bf48e986f223a2431c61d10c51416382850489d31c1427448f5802a23d25c9cbbb08ba2e4a5edcba71a8d29be60c8b930a5a2f6a4e3ca6f14d126c64c289c70a5226c270fcfd92346138a2b7c69b0add386644b8b569bfb113c72c4dc78aba2ebc44f4b8f81c62e3a69cc76b0efa2d724d7c08b135d29be537852914e91bc61098d388b170fcc37885068847108c2c548bb91762dda164c2c91f9535660a5813f1b8d091612082451ab10b2e16182f0839345e416581c904b9273e10e89ce9bf33ccc3284aef8bfa180c50a49cf93ae079a2d2c3ef0b490ed601783b48dbf0f4c7b54375939e2bbc36f41f781a6028a067c1f7019e0dd41be8da706ee4c140aa93388a0308441068e1a83ef07dc067c55b019e140261dc0cd01a6353a067c6fb019e06541c340cf8ab6033a37ccdff1b7a0c146fb40cf8c963b5c5c785010da6033c384864b1dc230ec89783770e5a179c6fc815b0df20d44855819e9bf30ddc28086d31dc23b5c4ef80b31f8930ee28086d3019e0ddc396900f134e05fa2e7c6a50b9d301e6038c3a9beb) (ReplayFast.packedGroup 6 0xf3662a8c9f01de31c2189c57f0026444402c807102f631e4691803b0be2177c2c282610a2633bc3d78cdb180a235402484df079a2e447b540d580b2327406a8c20852701647b540718026043c37380711382060407d80e71daa348c1d08ba713621adc68381530a1101c60bf8013021e348c2bf80e70862251c1f885888027043c69183a1191a004c6f8807101ba31dc6178b810936128462e40dd9a4615fc4a389130dce177c270935101da2e9c61f8d3c8027043c038835901f605ec0098cf51e4501c608786e70bce037407d835906a20e040388c5718f62bc41508f2281bb03746198c8d0dce1a1c113858f179a400c3d78671119a0a4c6288c4c81bb016465280dd1939043e5f8810f0626055c2c8c35925010c4e1898189181e0fc42bf85811f6244442ef846b021e17c4707825d06b234fa189cc0f0afe16042b4853d07e2089c7d88473235a476402087690b12348c2bf894312fe0e9c4ce410f8d0e19fc37e8c0f021e055c2bf858107e2089c7d8847311be010418991e90ad20612189c227222244c40ab85f10bbe0974189410f8d0e19fc37e8359021d0c4e073857f0b020fc47d8846b002d043e607857f0b02043c0c0856907e2089c7d88473235a4764020876918cd043e60780e7119a1a4434983f12222089c020810f235a16441498b91062615a40d043138dce067c6208c5106263cfa5c8cb911a45303e343867f0dfa30d460781790af1303e6558c3506b244c40ab8c8d0b0216147888121188a306407683512232303c6598c93036a309c3be83810ed6067c6b683e718d204946358209061632e2635cccd22ce334a634cc69041231aa659cd2300761d047b589d3194a32148dc8c20995730d40be8578993715644114c41988a30646204c939932082464d4c899986082466d4c279a4600ec0da8f6b0efe30144e98c2719ce1a146444c5f994205346864c35992630d2009cc8d0dce348c6868d0b1856004c62a4c3f987e317a649c57902f6324a64fc6e71a46343461f8c5499271b9c6918eab1a8131ee6918d0d18aa449c6454c4d98f21b9c691803b1ed23dac4018ca9189a30e2628cd23180a33a47508c50983331ec60c4c418dce348c01d8f6b1ed232a4655880318f9053e0a78cfd1951011602580451881323669183db07ba34ca63ec49b187131e68a0914a98ef1b9c6918d3d1a6a317c0098c30986b348c6a083dd0dce348c6a08d3718c6004c61a4c4d9a460e846264c578dce348c68d8c57224e3232636cf951591053e0a7814d193d319e33f86870dfa162463c897e983332a40a18c66981f01240238c6a980f33441048cbe980b083c1058cb297d7179c2ef8bea8cef01b4035867697d734bc3324bd98b522f1232fc6590cbd2dae0a0814b1b791a2e00a868b058242aa52fc4d510450e0e1c18b6a80f701ec52f4bcb886231225e2d09b0cc92e461ea83dd1a4d2e3606d91c295f330ec19f8d5c95e7388c52d4aed980e3272139c63904e52b562f28c6c956342e477b92e50bd529be2b98e1894d3168c60246c78d7e1b2c3634a179d6e30024eec0d11387112482646c78d8e2be24e0cd2318be324c8938d3c8ceb038c33a49b3826e0dbc0d3420587be0f6c7034079840a080c0148079018d262e1ef84611f22262a2dac4fb09f2020a2d9c5b30b69192635392d68b3f167c324499f96ae05bc534498b87be13ba037c62300dd25f60ad850285ff1b4417f44078aca101a470c8e12629108e2fe8422902b1b2440a467382be262a2ccc62d0b3119ae11583fb0e0a19ac33686731d82439a335c3fb0e0a3cbc8fe880d0cd6255248ac69b0e612056365881491eb3cf456a47a1845619bc64743a3964a2c445248abb0f420e8a470c73910ee285a11ac4e7046923060d38bcb034922864658932902b1afc57646438c860d4437f836f09fe13f410d88c68fbf1afc98647a183da2282297c1f90a5d1a8680685b3126613fc46542cf90261a842fe82cf12291e5e2438c8e8eb708ac39f474b8d161bf239fc3fb1e3a4d22393c87310e24c4c3ef47179d0a372c2568e888c871b641b783510dfa086c34185bd1029187e241907e8bf716241c642a38c820a8c916451b9366359a203c9d51d110ff601b8fed11050e0e10682131c710cfe61d80cb1afd01de03f807685ab0fa47ec429d8db2218a12bc2c105e505a6074866312f9044e0a4811282372e0c12980292415024e0728257012500360b4800d1a460e8433f85df0e2e246c0c1818502360a746f886b7079a23043cb811d188a3c8c6868ca11a1231c48748c8a8237348c01d80af1d3a02ac6558d3d11821e5c02c814d07ba046c63e85cb237e12bc10386711a510a7682d8565078905a6489800d80ea0cfc1c189d502d2060c08e800d0a3e0a7416a43c5834a06841b78822867f003419f8e8885ab06140c1800d24263bb416a8822870700340b481831e2a061219fc33f02d2060c0068f23059a386437383590706384c7568e77029a06bc3be87810ed61edc8a6834505f608344118e4b1dd635ba1c1c00d02d2061419f8f231c320d6412c8f250a3e14749098e9f080e0ff405a8ef31db22f0219fc169030a060c00680ab015e2784411836f034a0e0c063429d9e3223d2119c7d31b6105a60b689d502d208cc166816d001a386437383591e4a384c7568e77035e05343c087b7229a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c0d18deb0aee3c4422c92ab08410c4e4b3888f16fd0c2641182f285ef14f429282f7165e0c241b98f7b144e0c4a184c6a506110bde299853f18de14f429285ff0d221214352865d05ee1adc5358b1f0e621afc76185450aee116432846b7961e2c8c35282e18bfe1cc4170886685ef0dcc7bd89d105ee29ac57d86a50e62219c40d862b0bfe090c2a2857708b2193217bc6a5090a17fc651871510ce21943ed89d916462b2c58782f711323fec5368b648cbb1a9432e8a6b148e2974398465d961e2c8c22e85ff14b618bc32e46978bb22ae2349ca5b13b22b2c5b28c8f14d91a462928b3514d62c42345c54711210e8e1d182748d0f28847fe8a988d072a1415d8ab88cff3314499811f00851946315886710be206c75b86511e560a644984673890219ca33bc3671f5919b68f6838c8ccf0ddc46085f923de2fbc6b5465fa5361bba32bc3f9074e4ac4811854525cd17e604b91ee8be30f9c2f7c2af0719004e00986568bcf004c32f45df80261a2a049c013012517560098b96853b004c14e45d3802639ca2e2c01310c5170600990aa8b23004c559458f802617122c2c0130fed10a6009842884ab004c12a44538026114a2c1c013244916060098e9a8aff004c8b4410d80260432289c01320e9143e00986f289f7004c88543d180260f42083c013020d138600990b089bf004c84144b980263bfa24ac0130bf111ee009869688d317fc946443d963e2c2c50d935b14ae152c305866a87fb18343058a2887cf0d541ab88de879b152c47043a18a9611ec7aa43718d361a945f04341a4924d2219fcc471052213455a8c1b0aa628ea189cb730cd22c72184cb7306122952188c66915f50c2656285d916110bde591845d161d0b1635f86ea85631a0c3a5429f87ce3dba00cc3db0031040e08187a285271a5447f41b3827e06ca131c09f067d032e065898280c7050403142458d362612080c3110201090e2958f2d1ec6199c1fc866d2642143a0f7c6a9177505d629f8be4829f1b441844147829a172a087c695058903762ea85d281af036437840d5829607ba056c5470971018e106834080b31aa44e44045842226f200cc41501ae46743f384648027004c33b8063008a004c69183a1003203546f883ef227202b200cc04500c6004c69183a10afe16042c185c101aa10246f88469222234bc5c583cb029e00645ab816f17aa2e6c69683910d9e0efc02c9121195103560228d4700c7018c06e80131a76035206ec04500c615e2056c0dd008b004c33b804500263862052c0e907de236200cc019198e084c6644071828e0ff2022c04500c74444009810f17d60e32022c045002634ec02285df0bce004c2bf858121321702022c071014a05e406a8c8d0026179c2bf85810b8232f43259247124e0f9c65d804500c6053c0568c45192632ca031c013197a0f9c02285810afe179c2e092471976249c3258577191a05d46228c191966018c64941759bde326a031c0591a460e846598063036a308c3bf820913a63094643868519a1029603880a4821f004c1b840ad9a460e8402c80631846298c61440718a7a05f40bd857f0b02161406a9045021e416c0568387107230f403840ada0b615fc2c29045015a31e46468c7f187a348c01d8caf19120a4a056cc4502ea313c05641758702067a087c57f0026179c2c092470b81035600985810afe179c2ef86650b8102b669183a1195e318c604811880c7018c64981b50f061f4c2328c0680c7348c01d80631ed61fb42328ca4814b246c0bf401381aa15fc2c2810f0d26004c17890450be22e545968cba80270294009802124b20354831810f014a313c46b80a5002623242c088dd00a613d47bb88d0814b0354087911100260fcc5ca8243015a029469183a11be2351a056c69305e60bc40ac82b0814b035433f810f22222e542ef87190026348c1d085ef014a443421e892121660554056817b1a0d029606a9063048619fc08791110bbe1c6400985810b0a160c12284fb02b2150c59d81750149091606a810f00260fcc4638b9484870354087801307e62e5427f88c6821f1bec00940dd9236060a06ac9370025029602280719a4632bc69b8cc318c632546818211092a4592009c01317e101160228ed122490066106820b19c1004e00981570b2200640c280190bbe004c9a8807101ce3b540ab810f07e2089c28488430082436c4cd89b118e50066009807102fa44c40ab8d23007615fc2c083f122223ec400c80d519de192c0528cdb180a012412280dd0a1203f407191ad18322e447b58242848b0124691803b009e014c60c8b911ed6321461082451255090e576829e81bb142407188ce814b348c01d8d0d1916317c6158cb719c6332c1ee8243009224aa038c0132262055c0878d23074215fc2ef85810b0a160c03880ff25020b341a6911901ba37c49a88177128e244c0198ba7010a34d46608c311a1e335420a80a481bb004c0bc80719a460e842f785df00e210f40099131021e098c06e8ca5193230846508415048e289206ec071002644c413185df0cfe1c64646810f1a4600ec02c83590f5e3c8c6658c5f196e01247f240718026043c69183a10bbe05f46f88ed526a22f6a009c31300e2004c08781890afe44442ef93510b0a43cc06e83cd05ee36fc28942f78be21a4c2ef82f704ba3c8a189c313195d) (ReplayFast.packedGroup 6 0x18ec42a83bf104a1fe444d84831115197645a88b7115a22c445786a90859086e10d86578b6e14f43d4421b8db20a4449e804f00a214f47d48f5f09ea46a437a821b06560b042c292148ca326a445e89e712f2276c32389048bdf0e3415482b3056a17ba322c05d035914767b7851c8c63021c0698ec91e023c843bf87810c76274c3db91c701420cf41fb822b0c1e08343ce462584da3c8230fc6451e1518061858ed322d517ee6c183051ae917c60a58d2a8bdf112c0fc866d0f5517660fc857287fb085c1fe45af969a2a2c1b08a10822b03bc250811484e30e1c1c6836504e1167602789288a0b0f740a344f78d9644021a5c359069616f4463838c89d32ca42428b4289771804949449589121fac77b443da53214cc24888590242215a216c57d0d9a187c42a442583da1e82210c57b1e610c8e1918a5e812f0b0c04b43fda19626ea1ddc3590bdd0dee7bf819b1fad0cfe1188e96865f10b421284948287050c0778845093a41c2194c4f309ee231a189c69b21ed09fe8d4838c807b1fa4126852504fe01ec2b3853d0a660ca419784f506260cfc59a852504fe01ec27a84fd09fe14f4299856706520cbc189833f0d4a2c3c5a08b4f007a0d944e8837b11960e221bdcca325e22c8a01ec52504fe01ec2b3853d0a660ca419784f506260cfc5a086d1161e4c0435285ff09ca1c0401e89d910421a4a01ec533169e14f458783f90ace0c4c52d84ff09fa13d44e888a106b224cc50f8af3109e08ac98f813904ea16ac6b6803d02f2068219fc62b067e2bf45928981164d0cfe35292d706ce29349348a4a865f0cbc565431389fe13d41b9831311810cbe27a862b065e2b34570898115bd0cbe352873110be3adc1978ae514d62b4a197d26911e90ca627f84fd09ea2dcc5628b2f16922c2459e854903aa250452a431389fa14e40618588815b0efc056427f84fe13fc27e88c7126d09fe32181f884b318dc33541f980f64c5c07541318da64cba075c53f01d62de407581310775075636586390ced04c607585330a7e14f45a68b0d16422b242a58637084103ae0988b3502622b2c03d8f4904b214f4075813100f62c3c0fc85330a7e149452d832904fe075450f427f855e243c2f885ed0c7a15dc863854504fd0756292853f0a7a14cc03d80eb026207e412c8a5b06520b34591863b161e182c1fc837118de08ac18981d504ea0cbc5a0855902ba16bc2bb88c707ce0e32197c54709ce1cfc6678ca71e0e32420eac63b090a07b433781d48627296c115863b161e14940af850509d215ec189827486532c8c31d8b0f0c160fe4242837118de276454b8335065209d493681d506ca08ac7668a1e865316a432b8b64862716a45b2425981d604c45bb41f98a662d3c098c07b01d614cc29e81f906260abc1c683311d9a0d942928131090a316c12c8b1e83f314cc29e81f906272c9c57e8ecb1621096693a8ac683f301ec075853d0a4a04c47a486a503f222ec1e68a470d2e2bea0fcc48504b215dc238843d03f21afc29d83e723fa2c4c1c6815d118d09662a285591d8620548fe8b1e83f3121421e86bf23fa1a0c25d41318d4a14cc29e852502623d2452641319602176455e40eb80f614f409882af1d9a07e41c688f706ba03ac29841b18a9a2cda098c53d0a6601ec7a48131164e09642db8e5a826301ec29e832f0a4a14fc29e807b062604c4352855904b206c42db8afb262a1ce443488770c0a1a1c38a832921b906c62a28967065216dc2d681b086530ca41b0837a826301ec29e833f0aee19fc2db85ad02610cfe03d853d0a4a15142ac833f04b20e8c57e8aa7200a2c921d1cec514190cfe2d483a286272cd4189832f83f215da189c3fd0a8a0c4c12c8ebe85ef4c8c0d1427f90324ac44068c1d14f63f0457b41b1876e182c4b38fad0c7206c2121c60d0c16288a0fcc47308e21abc2fd41b190321ce443b81b10c624ac453b41b1903220343ed8a7b13da0e9c0d88b5280f701ec5d880c58a7a03120eac57d267d03162ad92eb268615dc97f866680f714cc29f81f9169a14fc03d81f916e1025e0ea82f080f707e4299853f0a7a149417b862b0b3a01ec04b80c5048609fc5c38b6916f909fe4c888190e7221dc7b0880f17e5025e1b784bd06a21b6437f89d11ef6151415886fd0e22348433e86b120b207a413f8b330c4a0cfc24a8485101a39ba03dc59d06de19442ac89b3109604dc3729295012e1a5424684db065e01ec063465185ee07e429e853f0a4a2c341fc862b1f7e2cfa2cec2f703f20eec29e853f161a2b2431586cb1d211086365931c877714fc59942f783f214fc5bc4243970a25845e441f9848607e42998b48818b156442586950dca04dc1bc80c50ca1090e0fc85330a7a2c0429285330bfe2c9c352873110ce206c9498b1483f314f429282f703f22dcc584860b06de090c934866921be057c94a8ba484870dbc1218559097a1972121cbc70a7640bc5b741f985ee108412185ff0a4a14f433986a50e1e219c414926906de2bfc2ac89b3109604dc3729295012e1a5424684db065e0eec0f481f90b3a09d2339ca6b16f5090e210852514d618ac17b89810486437c0af836f252a2c4a121c2430a8a18ac4c08a6b097a2e6432ec36f057e212c94a840d0ce5194624681f5065d108629e8b0f05ee2cd490288670fb625bc2a2836f21be)) (q (ReplayFast.packedGroup 6 0x89c728439582ee37821c1c1430f8d0c562568de10326398a0b1c6d70dfa3ae43d3414382c6050c72f814d1bf5050e0b181431b8a33cc6fd814b028a39446d280fd062a058c6fd814b1ca2050c6e281451b4a03f409d813915d240c47884315899a070e261851282c7050c6e2816308ea37820b1cdfb02c634ac0e18d8482c7058c0e1c1431b8a070c72f84b1032e038c0aa804f0a120e2a0b1c3951cc2070c72f84b10ad6398c286815f1bf6050c6e28d85034a022c857844f0efa39643bb87930996354402a81630b2e0bec18e8315002238e41c181f089630e546fd81c31cbe050c6e28e5d0aea036c5e884c70efa2f8c258819b033239546c289e5229e462c133826f006229a471c44b1872a37ec72e8bd10efa2f8c06d8575028637148268604838737ec1ca81431b8a13942b984b11b4a15e40a8818f033606646f08e551b0a135478f8d6304de039c71c83f1038512c627283951cc2050c6e2849d1bf615cc3288f0501e232d219cc781067213c21cac3951bf512660d684658efa05863bb8160872b050c6e283950833065c1c44395828637140278d85019a0e546f0841902a23c4416684651cba15a42b681a500f607e446f82fb062a081c9ac8e5088cb05f46b181431b8a3c4404584650ace398c35a84490296032c33e8e5088cb358c72f814d19ee3c0c32b840e883336141ca8de1019a14f46d28499028a06b43be8be3209a106472e844913ca398c8d18567269910660a18dc5009e15a42b68e6303f24d3422781370cfd0e56339814382860e5472e856d1cbe15a473184ad1bf61a440bc817d1c790e561ca814302fa358c1ca8dfb01b604fc0a181ad0efa1dfc3b589d308ca46740518e570812468c72c84b11cc6137420c44b1828605e42b38de11082397a232c143011210660bc8de0872b37ec06d81430a4a04fc6788ced1b4a03bc1ca8d63035a3c143be877f0f062f8c3b589d30ec21f4c7d191450d3a120c17d86d10576211c35687a5106220f43f7840b1b0a01340fc84e509460f6c20a91490f0e119430192b28817471c7e8918d010e102c20c895501410e566d280ef1bf6036c0a1852519e233b42e28e5f0ace398c290921925721df48cb84dd22be3c145f184b1096e396415d86ad07ca1e943f784a3135a081c1998e5102b6236c1ca45218a42050a2e2cdfb028613fc290c17b1bc113fe2728da501de036c8cb8f05095212bc33f934c872b270c6c241439cc237ec27f85c50ad6148472f8e570ab23f241ca8e591b4a12bc0a145c58b8a15e2290c03b09fe37ec09f80471cc215ac72f849b07ba14846c280cd230e06b439e8f6b1b4a1dfc3c084af040e19dc4008e591ac630e402983e301ce05dc77c8de11ca20cdc8af452189fe15ac72f8dfb0326378426a8d63243a44ba27fcdfb027e011c7308e630ae615d429086871b0a038c27f8e57007619bc6d2815902ee245c6b1820701a6227c20d8f6b0efe0f544e98e5920422634207466f827e3d9c08a44ff8cde13fc348c1af175e369227fc6871b0a056427f89168d0f04fc73080cd215e1df43bf8be313a6199c6b18087238e46348bb8409089e395c8d18e588ccf04fc857877d0ed603340bb8da5230e21146e884b523d639622e2cdfb027e398472e857517a21df43bf876b13a61d842e28de1032636148e48d6302ee369472980ef108a451c25491a91ca117166fd8e5d0b8a03d409f8bd10efa1ddc04581608b8b36142ba85bf833a0e22290ce611bf637842b58e630a1a04fc27f85210e4a06b2290cdfb2082199a1cac3e91cc216fc6b1842f02ee37847e48e5907b212bc8528aff0a5a149c7ec8395077214847dc8be68b7f053404f80d309aa06b46f0877f0326274c6c28087238e02842048239110a103a26ace61029a034c0d6877f0cee395c3b0877d0ed600d482580891e06369420484d51b8a03d48cb916719ad13566798c9b01fa05442df8687099e13542e2468781fa05340d6877d17c6066c72a8199000e36147b5916b1c722fb4728905d0e6919de1ee849b230117162e281208767398472f83b302ee36943438d85019a19da343c1930316398c6e284ad028519de72f8e61076605dc6d2849d230e19ce6e28475831a0e221d9ce611cbe05346b180d3035a1df43bf8be313a619cc3438e630ae619dc6c28087231a471c8bb844f0812395c23a8e59076616a47854687832a0e22341c4a9095e19fe7e48e588cfb0bac20746778f0220040c58dc511f212b472c8e3b0812264a339ce5f029a398406981ad0efe274c72e857907be47240a38d850326062c5e9466f895212d435e8e588cdb2d74335cbad0ef9199e06d80cd1cba245c6c2459d8f5a167232ec17b1ac5195e204841520ba395a328c0cd0c0b06646c245bf87ba0f6472b8e59072641ca2cec4c308f513fe1128227071913866418c2d19063032249ce17043e35c221cc56703f10ffe331857887eb182c55387148437156410d85bf0b5a13d42bb881d11bd086e27a85590b3904c6235882f0522477423585ad0b7e16f410d865702623ea427f84e50b6e1854059853d01624424734917b07fe3d7c01284930872151427083f5057240d463786510cba18144b488ef12da258c4ad895f0d521e5a302c6050c76199c4d08989139a26d444a85290af61d6a333c667132e2674479897f0d52121464746678afa) (ReplayFast.packedGroup 6 0x161c1d64143893e12846c98d9502b61bec2b6920c82030b7434e40bd88261e1a05bc7d5209902663ba876b100a1df4322905480c3050c6fd80b71b0a02f46e280991cbe01846b180d3036639740808de103260ecc73184ad0382264c21585051cad070604c8e5f017a371405b8d85020237840c98e63095a37ec0308d6301a6050c3288e58820302dc6c281b31cba37ec0308d6301a604044e980991cbe02f46e2813f028603d41d484091326396462191668367018408089d30132397c05e8dc51bf6050c0d98de117fa1a0c2eb41b38132397c1ef8dfb00c2358c06980bd1b8a02dc6c281430326398c256814680c301840d98e5c80c302dc6c280610952026472f80bd1b8a12bc72c8fc91cae04043e48143132610c48d584091cc20e3c24d81c08367050c03084a9016e361404c8e5f017a37142568e63225e099c0ce8e55032637846fd813f009a036c27f81ad02fa1df400687bf0e3e0daa030cdfb017a371409f81b30ed61df418a80b71b0a01840d98775100a026472f80bd1b8a050c4c988f91cb101860d98775100a026472f8dfb017a371409f814300c237842eb8e5d0706395c1ee905480c306cc3ba88050ee2026472f8dfb017a371409f804702860ecc21a806120a906ce05e8dc5050e37ea080c0bd1b8a37ec3b6810103660a1e4228e27072a36920d9c76d0366395405e8dc505120c2c71c81010efe026472f8dfb027e02dc6c2814319e612bc72c912f050e0a2c173831597a23972173c4df13250a2604c8e5f1bf602f46e2813f016e36142908315025506ce04c8e5f017a371405b8d851bf606440ce8de112ea398a080cdfb1ac6034c3bf80bd0b89026605e8dc5016e361423a814319e6040472e891702b2056c6d28e51036600fc8a28e55060a38e41448099108a067472c84b51cc5026607189930cea185404c41b3817a37146d280ef1ca21db43b091471ca504066fd80bd1b8a04fc06d81011b4a13c405e8dc5020236940778dfb01b602dc6c28321032239540d98e5102b60b9c731813f028612d472c81ad07ca19aa190c2e71cc602f46e28dfb01b6050c6f0915f09ba465c17d8e5909520f944be8e5112ca3bac71c42e7817a37140808da51bf6036c05b8d85032606746f08e5525720c0c8af82cd1ca20bec8d84101816e361408085bf1cc5040605b8d85020211546f0410182b237ec05e8dc5027e050c0808d6321ca3c0c2548415134e395a080c0bd1b8a02dc6c28dfb08ea037c46d890907d6396472b84b5230a425471340cb8956051a05ec0b70832361205bcdfb016e37841c4818d1b8a04fc0ca8e63019603340a180bd02f205ec6d28d6301de021c35a8e5d07de04040ad866c8203394c6fd80cd179e394205ece531bf602dc6f08389031a371409f81951cc6032c0668143215e1df43bf876b0ec2040433381771cba369405e89b70aba396472884a907ca25f2080cdfb016e37841c481951cc606346e2813f1cc242bc3bf89d30efa2f8c06580cd1ac606240438939231a45dc05181011cba113c72b840907de39642648e1e8203050c0bc8177134e39846b18e57010e45da065c0b71bc237ec0668e5f076605340658e63031e371408084a902f213c46d2410981de483a080c0b71bc237ec1d9817b1ac6021c0658e63032a39540c78dc50a32397c0a680cd028605e46d28e5301de1804790911f1c72099c16e85651c3a3dfc4c340cb9bf6397c0a680b71bc20ecc857877d17c6032c629865c819737ec72f814d215e1e04400877f13a61df45f180b71bc20ecc29280cd028633c46768e5d02f6358c04380a3014226548c6860f045618ec22788351cb20f741f19055095212b41e78dc502da0dec4ea40b79bf6032c6e2813f02be02dc0d08101019a050c0848377035615943be850b0eee26ba084c0cb1b8a37ec09f80cd095238a2065c101021237ec67980fd019605340a58e5f1ca20c840e18ae8819704040cd8e63021203f46798f11002a0c8c0be8d63071642741738ae9081e0f446fe80ca87170424191817d1ac63c4416681010336398c07e815106ca37ec6798cf119da394490b8d2b0c621dfc22782fb13a6396409c913d09a2135c2ea840e86470424788808b1bf604040cd8e630d6a39740a8804f02be11d40a18e6124aa42bc3bf8d2b13a6113c72c83e3010614740738ba71786358a080c1090202057c05b8cf31caa06940cf826f1c720e2c19180fd099d04266d280f1011611946d28dfb019a2d72080cdfb10fe04046e2813f17c61df485741018b8e37ec43f8be30efa33cc32b85690b86394408081091cbe0534857410981fa20cc084832108f5170e5f1877d242e37ea2b4c6570b8e37ec43f8be30efa057c06680b7034a15a419180fd19e6133e0808bed099e170c23d46579bf621fc5f1877d019a19ba2e3c0b723ee171a328c3d9028d181618285208b8f37ec43f8be30efa19446fd80cd10fe38e432b8e1d0eb219cc5f1877d0f1a050c30282cd002a411c207817d1cc21c6c2e389c71cbe059c8d4467397c61df43378dfa8caf37ec43f8be30efa033432b866f96ba369232bcdfb10fe2f8c3be80cd0c0a0bac328d2171ca118166fd8f110b8b48646e245699ca2052c0d54521827e413a278cc430ab910d621884351cba2e3472b44759f0211d226ac7bb059a0cf225bc04b007612c61ea8f6a88eb))) (q (q (ReplayFast.packedGroup 6 0x11ac0dc81e30d92070431c872910ea21c43f18809009e014c4a686430c8e23aa029c1e3038206cc22c83f71f06114456e8068809f078c0e0893f15ba3e0c4b14017802e0d949274017924606cc033846b0372078c0e0801712e6254486e887110123e0c56e89b8802f06e40f186c903821c0c0298051009a013c34d903f002e078470b8dd91c9e3a9c6a58873019a486427284b310261df437688490ed60c1407b88aa80cf01b40d9806708f2082c45c840903c6248c029804f00d608542b581e71f6e018410482b7047202cc10f8956842b01b40d9806708f2082c4b888b9037218e420481e30382019c029804d009e01ac79e801703ce385c6ec8ea71a9621c4030813f089a226c15b80b30925082e0dc81e30d9207040d984590c5617fc85b8f62841304fc0a68dd483cf013400b81e30382248c0d9805300a2013c555826b1c9e390c2b584af1c910086010892283c7078c48c41c183c606e40e08549123107060e0891c83c7014c02781e306fe136a0f1c55912450786029804f1d62254c75341c18a8a2b720dcc1b9038224ea0e1ce3f060a39920e0c24d262e1b6c035806d0b9106e60d9806700da272c23e8a531c3101a64da83bf12c500860348067004214fc9668f851d76305a0d9c911038206cc026801700a63f0c32a813f03561df45f1876b038606e41b7837311ce0c140a1838100c209ac45241c386160a548b541c1809a005c029804f1636373a0dcce8f088e3a320d9c04d002e014c0288e43088e391a0a1ce71088e39b2094c051009a3aba080c4890e161b5c4d540c5830a401c0c440b581ce02d2053c0c51dc5018e84892f907d202cc84582f90f8201ba012c07b0ae1008e2c989c50ba9007e07e81390f5a070a00bcd891afe014c6c680511b06008c035801f002e36040f082290472161c0128d4f187611dc6b981890b26362c1c8806304161d4c0308409082a36440d981690ada364a031c0531b1a362c1ea8239009e35d409f80631b0e001c43690a1082a050c6c84025803e005c6c0806b004607840288d830166094c030820b01b2079c0278d75027e014c6c68007006e00942588d8a804b009403683b0802f007c0278d75027e014c6c680511b0601a403580390412005c6c580a708ee35cc492810104721d94329868d1b21029e0288d83003e013c6ba8d4f048e24940f3401780a2360c1048039009e35d409f80531b1a001c1ea80171a9e30ec123886d0e82249420d89d31ae6365489e81791aed005e00b8d73003e11da00bc0511b06082401c804f1aea04fc0298d8d00d2019c035806d124a040411c8765002e1a3420481b91b21007e0298d8d00a2360c0278d7500d2019c035806d014e35cc0948c3b01b21954030801f1b02249411c86530382005a0dcc4310371007e0298d8d009e35d4034801f00d6094c5c18653038310242188d8b037318646ca4129859a013c6ba80a71ae61a743b287cd0e9e1d8401b813f00c6361c0298d8d00d2019c012806b00da001c0948d8105ca06e43a0907d1b160e440e08587203a0eb41d581430812364400b84151a9d07060288d83041601840318d8700a63634011806b03c6411411c8d4f09c206cc90486fb1b2506e60298d8d004a0f541444129859a013c6ba80a71ae61a743b2878f006e04fc0298d8d00a2360c034806b000e08240dc878503a61a347b48d4f0b0e36441ea91f11b15029e166804f1aea04fc0318d8700a636340288d83004a01b41758d81025207046a782470f0a0e943c683d50e9a362c13280a6838304a40288d8300c6361c1758d81041200e40278d75027e014c6c68025000e429c6c8821513c6362a0b2c77b02c904a661d80d902ee01840318d8707020c32031c051009e35d42fd80630382098c0948d7284c707040318051009e17ec6c1820d1aea050413181771afe35dc35c8e2683830cc4011806b059a07046c081e104c6094c1c642639afe018c028804f0bf635d461d8cfa83830b5c6c44063809e35d40298d8d00d201b425484af096a364c6cb8fd300c6013c6ba80531b1a12bc6c984a900a217ec6c1820d028201a403682870f72141c373834280c7013c6ba80531b1a12bc6c984a914ca070403182cd004a1b9c36c84771ae60b6c1318d81051341f46c5406383820a240278d7500a636342578d93095201446c181c1050e1ee403186e714c90a1e0298d8d1b22014402785fb10f635d46c1820d02820a1a144c04f1aea014c6c684af1b2612a46c88a6500a636340278051066235d46c1820d02821b9c36c806306561ee41608879050d098e6c8804f00a235d40298d8d1b0608340a0803b04c6018c3dc82878d1a35fa131c03b00a636346c883d7009e35d41988051065617ec6c1820d0282007c01280071b120b5c6c08f0f0592320c6bc82531a9d079e23b8d728383014c6c6804f1aea12bc6c9806d00d212a425a8fd31b2d04a6821812883670fc410381b3041608246c380611b0203a40208d75095e070424f849d1b163654215905c83830fc4074804120da35d20d9c3d91afe05141318035000e08347b487410eca274c3c581b3093e362c0e08d8105b645740898587001646ec86a41c18442164c82e907d081200c483d886c8367001c1318d7f028a00d43a087c913a63da43b291fb0e8a32044518d8100160b342048221014208e444281e71b16) (ReplayFast.packedGroup 6 0x300a1d5c5270a562f721d4c2210b26479c83e43a78afe031a1ced07d005e163a1b4c0ff03090cee36a86e10a0d0cae17d8cfa857f459c84a82be85bb2b3c28142bf895e3912020c22307d203a4020424d844a04a2011c3ed0176008c11085930db246d210ac255042a0e72125c4150e6508d61f7907683df085c13541cd867a06ee3db9270816f113c05b4131a5d6033c098417380ce01ec0344149839e108a098c55b065615ca02cc05916b6015c046c13124b9015e0a480fb011a2dcc02b8b78811b05cc0a4808d01f606ec0e68a7d183d07360b98a9703760d8414c81cf0b0e0e348818e24837706ec54b8173011a07341b08ffd10ce33fc125822b022d07360a480fb16f106ee0a480fb166a14a45bc41738292016451c91dd147e28f454b808d0e1a2cd42948a5b143e3afc0b94057811a016452d862f01662cd429485870886015a0a4c149011a2cd402c8b7316f2296c5bb85290c5e06ec5fa9347143e0a640e680b304b505ce7fe886b079105260468a9716e60e0c2fe8a5b143e2bcc929408d80b23e1454b8b3500b22de42948ff912b2287a02ccb3500b20e0c5878b79011a2c3c0a484850a4e01641c18b79046a49ac0af83a70d56161c25381ef0fb21f6c3e7886702e6407a0f7c52703dd08d61d386ab0b0e20344058739188e1fc4434901f094e05ce16e83f480b32c3c59a848502920fe430383a70a4e2d6c50f81cf037a428c5a98059103e151427287dd083e2de422c8fbc82c3073c29390a30b1a207c0af87dd0fe607ba0a4c587153a2ab422188872072205c40f88070fe649ac4448149011203c495d81610ebd009632580248293121429383a7111205242514117949e29240b98a59022e292c12682351f32291211ac17314b208d452a82bf0a520f4215fc5ff049a045c52584e70d860c4a11ac17314b20934373823524ba291211ac24d022e3e64525417382e60054126811714961b0c29192f31f4e29545248a51046a29120b9c1730aaa0afa190c5290a750afe526855b148e296c15f832114b214a452443219e7229142938a48857f045c5b48a4a82e7045c5258173057e29342a38a46857f08242998573005a496442b4173948205cc52c8a49057e14f42998a4512de293215fc1171496093437385732056056415f908524de29347c98a44857f27ac1b08e8882e7045c12686e70a7e0e0c9258573206e03146d089490719045e08b8a5902e6296c36e8a4f0aae2d1c3954173949e291c08b8a590ff62934524824d0d7e0e842938f391489045e5278a49049a05cc35f832114aa17fc34d84a90ff62934294870f10ca217c40988071d6e045c1b283a905f60afc09b929506d229040af87c30f7e0cec935876f0efa291409581af0a7a36ea0b9ca4914b6155c52386dd049a0c8452a869b1fae09d40b987310a4a14a48e88a4c82e70934360832114aa18b42ff869b10ce2194414881b102616640b9889109122932190c3ab149e4ad452d8321148a291c765929914990c861268a4f256a296c86083208757093452792b514b61224190ca49149a14a41e68a46849b293c52b83ab14ae00f41d98a4b06420f541268a4d0aaa4a6488492a510ae124497f8120849b093452d926914910f561908a410d4e295c12683b314b6292c364803d148e04c452283bb149a4bc4243852b06c247f435989ea8777190c2aa929903be05b49528573092200a423992d313c10c8652b83d514aa0eec19043d594ae093452d8a470766292c2a686c926b60d641c383650e5221d440d838d053210dc5248a4524d20f468848a4c8767295c01e84f525b109361268a4e875b14a485a43ab81f629621d4c3ab075229321d5c3ad0dce0eac4cf43ad875229345278a5b0d3e290c36288931496156419184e50dd2291c50b8850875729241b284851efe21f42608a4704ea292c1df854722090ea652783650fe90e5633d91ce871708bc733410d897204340bf43838c4203ec1bfd2a71c310dee1f8924686d712e4090434ba5fe15e2195d2eb1762033c0fc432186420d64195434383822f1219fc2b504c5018e0aa826a802f005c0314025802e0092195c0170bdd0ca600b84388647005c2ec4321802e0d2a18ac017092903ae00b80ea861b005c19f430b802e0f9a173c017065101ee00b807a83f3005c0fc403d802e00f2052c01701490b9600b85b285b7005c2da42c9802e1a82152c0170cf1003600b800c852b005c2374293802e3a7a146c01705250a2e00b924c80cb005c032410f802e043a144c0170a710a1e00b84bc84d7005c4594265802e1422131c0170a6105c600b81708453005c485421f802e1f8210ac0170e25082e00b89008413005c47d41e7802e23a20f1c01708cd078600b88e483bf005c47141c1802e237a0dcc01703bd06ce00b88d88087005c0214129802e3db2041c017091901b600b82a480d7005c4654069802e1eaa033c0170895014e00b885a80a3005c463404f802e3be2019c0170065013600b80828043162400bc0170372078c3648021038206cc22c8051009a013c1b9828d05320a8444e862b1bf1013e00b8373025224b200bc017004224d200bc911124606cc033846b121a005c49181b90aaa3b2c48e4017924606cc033846b03c607040dc8459002e16b49278365009e22b445488b70c6e43741fb83bf21a1013e2d689230366)) (q (ReplayFast.packedGroup 6 0x46a4732814b01ae06b4729877d1ada01945f181371acd038e0208e8501bf055400792030dce381468a91a90086041c732806102720bec06b4041801e023c70280411d1213940a680df0aee0c8c2b9807b044611cc23880f1025a06b41e7804d0f063a0410383d90956456a06fce05029a1394007808f00823a240b78e19017e36bc97e849d1d0e3f2474083d9095609dc3fe88030fa21f4c1e0838f22a2038c74140bf9046409c788400f9a2a037c05f800f1d02135c2688105027605bc97e8f1116ae03f400a85130df904ee06f8b28826f023c8c68d88820b003c74084d109ae010470280bf1d0a037c254808f1a2a04dc204813b1d0610bc2158185031204145948a670a26058a09dc14d01b613b40b7898a826f003c8d18e80801f381405f8e85029a037c254808f07b241543fe87ff0fa2274c44083c11cfe0e3c00781371d060fa41d88e05081210bc0fb8d66826f12a404780bf1d0a0f64702814d01be41543fe87d107820e3c4408e7f10061f4c071c0db08c2102493b40bf81c602fa048c0d30122359a071c137003d02fe06f8b2902de2d5c27c808f1c0a04ec74181991bce34ac6c480e3032e02fc06c8e5303660e1a05fc13b1d0605540478e050332037c2658e81165205bc6f38d2b1b12245c10380e316ae02fc25b8e871cfe10ac131847e833304ec741808f1c0a062c6c480cd017e3a1c0bc817b0a3636ba09dc4a90996066474040df9c0a04ec6d781450082037c2bb84cb1d023a0c254819987ae023c7028bd10f0e1df420487d1238a466473f838f24fd04ee06f8e83008215dc2658e8107ae012c26184cd1c0a036c2ba8d1501fa144c788817d026e39942ea8d67003e389401a8bd681bf010406f81370645037e70282230ada3a1c05fc155095204dc05f801f82aa381468a814b028a399400f8dae817f023c70280411d1206b43be8be31022153c2868de7031a062c73e8d89017e09b40218e52811f0104744819901be023c09d81f3099615b4740844f1b12062c0c141f39c0a04ec1118199011e12a406f80411d0a0c8c2b9807b0dca3ea423890e11cfe4bf41ee873c811f037c70281991b5e05140208e89011e06340c58e7d1b120334224844f1d063a047e483e3079e42bc73f877d17c603c46bd856d1d0e47d4005818922d6039c71f81f30f8903c6191857300f604b42d881c0811f037c70281991b5e01047448de701e204ec1118f05030615b497e817f0a7a3f240478e81089e362209dc0df00823a247418577088a11247408d89001201540cb902e81bf06646d78e0500823a2409d822d1bce05fc0c180f104ba3a0c06d844508923c147408d891f92037c97e89df0f8909766d782230f8e2f2c78283ef25f908b609d80411d120634082818b02da3624203844906fa3d5c7418077027104ee09b812f033201047448b2902de2d5c11684cb02763a046c484451d06038c1318b8e845b1b5c6d78e8525fa1274743822d225216ac785422d9d123a0426c84450916454474142239a2a036406980cd1ca6359c6c4808f225e109c219857e831f036c0c7419982a203f470280411d123454788801503323a140f788230646386436b86fd0a261344740844501963a0c064826483df010409b90271c3215dc2b9807b08e611c40e08bdf044202ea0cccf1102a201047448d1503323a04222844f1d0636240cb8917070e0d2400f4199899600248c5805507360a720c7c14d07be172a09dc0411d12113c02a8e8082333f2497e40d5881247e2020c0d51c0a01047408119031e066c6f38e7d027606646c481ef028a36bc4118f11069a00220f7cf1f04de38fc18b80548277381406a8119031e379c0cd8e7d02763a140a681ad0efa2f8c0cc8d8901163c7c497916b04ce394c71f8223062e43c45f6411983360e1a020c041031e379c0aa80d50336066473e8d892352022c7028e65029634ac7908625088e09bc7298e8303de38fa020ce0502763a140a6804102a2066c0c781991cfa379c0d68d890efa3c7c5f1826d195a394c0218e8280833a141ec8e05009604ec6d78119031e379c078819b1e0a4bf4702813b1d0a05340c78de7035a1df45f18e7d03323624656892f1d06010472941199b5e00dc7028e85029a046497e8f6b041f3994108820e8427192c03d41199c0a00dc0a68f6b1cca38140a681b506720462107c2131c49035670280d5027703340cc8d8881ab131c74284d31d020f6470284a90ab2051a047c08f01be035406340cb87b2032a084c07b0ae5035606a905b0c2e3f8474086af00c2023c7738e25041e037c4a785a5021239fa06ad05b045a099c35780df1a2a097413c80d482133a1470280d9029a12da06ac6af00c2416c11c83f10442236c702813b01b203540d68e650efe056c0ab81530ec236bc97e81091b9509e61f4894f0b06164c8b9409181b203347298d891de203346c4808f01b2394c06d8e83019234542138433074d00fe0888e65029634541668cf9073a39f401f876b0efa486478080c901b603640668d671d06394c6c4825301220a1413c8590873b099c0a5839d1c7e0c1410687950f02486406681911b110e76133911704f608e41ce43d5837e445c8658f090472099c1cec0d500c1084e7328d15041a084c71f839d1ca50f467e48e8087930f641ee8e81072639fa1d9c40911090eae1d58b270a5a) (ReplayFast.packedGroup 6 0xaa415780fb038209ac330865b052a16042e9803f006e230201fc00d02f202fc0cf402b856a00ac2de8020806f05fc700818880570e1c15a82b305b6098c015812f105900ae15a82b305b6098c8ed802b03360b7a015c291055216b42de82af0796350c0158031046e179a017cac914fe0d844f9401f8166096c4b582fd07d201aa007d0f505c50026020801f1d0a00246e5800f1b5e03bc09e8d131a2200bc01b8497007e3a041ec804b0ec61dbc400811321021b8c277404b801e36bc0048dcb027a1e040d68e04807f00bc007801f006e4bf47428daf093a3a1c8d1842b1d06381429e818e806f00246e5800f20da36ba017ce05005e00246e5800f230e36ba017c01f1d0a00246e584af1d0212a40078118803f00246e5800f1b5e04f47028091003e06b43be877f0ed61d8442291450d3a12a419991a91cc9007e00f8e05012200246e5800f1b5e03bc09e802f006e3a0c2b5856d1d123a1c0d691f50efa39fc3b58845095212d435e8e80806f381404880091b96003c6d7813d07ae3a040d6877d0ed621148a284a9009500be70280910012372c0078daf027a00dc8ba401f87e6007c74180091b96003c6d7813d1c0a036c01f8de717a21df43b58845095200ba01fce05001e36bc00f8e8301b600246e580ef027a00fc2548d39024d00fe702801f1d06036c0048dcb12fa457c0048dcb1c0a003c6d78e8301b639941818e7d05f60c1471f92b9059a0f5467c401f801e0fbc00f803f179605fa01fc01f001e060a00fc03f0952003c6d780091b963814836804f003e359c0bd842f1d0e128473f404f807e12a40048dcb001e36bc077813d024e1dac3be8e0507de31245b68d66807f381404883ef005f25f473280091b96003c6d780ef223e486467c803f0efa1dac8a282fb060a432c71f401f8012372c0078dc71b5d003e00780091b96381409f8047003e3a140178de700ca02448cb915f035a12a425782fb0efe1e043c18e810652274c3e488011d0e15e47e483e31cfe0f7424d8c7d0f36454c19b8d67040e3994073804e80cb381400f802f1bce0194743817d1ace022406980091b9603d409f849880cb00246e58e85027e2ca424d8e7f00ca026471340659d0a00246e584a9095e0f42017c00f1c0a00bc0bc8e871652299c0bb89031ace034c0048dcb027e06b40b681930efe2e9c06a8d88805f05e47028091003e3a1400780091b9604fc6898d111d0e15e40c98d89035a1df43bf87810fa22f8c3b589d3100205dc6b391c711e2021c8c6840908361074208863b014239fc11583e923460ec43a48e81071e0f24257894522ce1cf467d83c30d3e03e407b8ffa803f007c73f83eb1c0a02440ac80091b9604fc68a802f1bce465c0d684a90f02141c3db86e700ca46a437a8e65041e1614166834480cb02440048dcb232e12a42c5401f9c0a02440048dcb003e12a48cb8de7005f05dc017401f801e007c2b58e830ace3a1c20983db1c0a02440ac80091b9604fc01781771bce457c3c389ad040e012c7408447020a3622017c00f003e15ac74185671d0e38140488d67030a00246e5813f035a1dfc4e991c90326362200fc1590012372c702813f003e05e40be8de71ace034c87281ad09521dfc4d3823513a639fc3428e82803f056400f8e05005e3a0c06d8e870012372c25491971bce05dc6b38417011d00be5948a6702de056400780091b96381409f8d1507de140c16e84a9097e00bc732806524b203fc6f38223232d01960ac82cd0baa010c030873501b23ad2017c50f0a25003e7028e89005e003c594816f16ae0194743890300e612a40b38ba708120244047c0091b9604fc0d691971c76379c0bb8d6680e7019474381590012372c09f8503134e0f4c1f283ef1cfe3a047418445017901960048dcb02f2379c0be8d6701a6439426e915f09520192017ce05012200246e58e89027e06b43be877f0ed6274c01784a9096a3a04039915f024a379c005817902ee3a1c2ba8d6722ee1af473f4073801e00bc2548e890012372c25a80659d02012e17d80091b9646a477581c2805f00246e58e05027e02440d687810f6e1dfc4e9877d0ed6003c0ac919719f63e8c6f380ed001600440bc81771d0e15d46b3917707de38ec73f840924fe048416a9233059a00bc8d485071cca083c3738344805f10248d191e11dbe161c93f80310efe1e2c00484e309ea1b841d5802f03a646cc712402f85f6081c0f582011c7d003e0048dcb1c0a1c5c007832301220caa007c0090e2e3a1470280091b9604fc0c780991d0601cc713800b1bce05e40bb8e871ace227c069877f1c76051c4e9840908360f240508e7f22de05a42074009801e0024411815101fa00bc0f78f10801301046d78e05005e3a140a68009011e012c6c490af0eaa3c12025ce05001236bc02091370316379a020c0911c0900be004800f1c0a00bc4118d7b1b5e02546f3402f801203c45944009801e010474281550012007e1f98502801301047428155001e023c702801f07ca0024373805505f646a483480df1cca39fc741814b01ae0f6c3c38e53082a01946b3401f9c0a02440208e8502aa003c0478e810096038c74183d701e2208c6bd8139003e36bc6f3802f0f0e00dc69584091ed6362493f82071cfe10546b3810587e6236a078c155001e469c17d8e050122055400786e709fa)))) (q (q (q (ReplayFast.packedGroup 6 0x147c297827484f32bfc133894b161d053e0b482790a52053a13ccafb02d21a941338b0f0e62217c4039315029f2c043fd8b0282632c0c57e8afb04f204c413a8267161e3dd443a882910e61b2c0b48fcf16021fec57f83bf029e13aa13cc267161e152c2a68b010ff62bfa13bc2a905a20c2c1c6413182622c247a482768263099c587816915f61b2c57e8fcf16022c0c3fd8aff090604c4142427784ce2c3c57d86cb02d209e4584828b16162bf47e78b0316021fec13b8afe85172bec0b486e704ce2c3c3658afd1f9e2c0c142d085160109e658182790b5a2c2a13cc267161e05a408b836715f61b2c13c8aff0ff62c047e78afc84f3099c58787df10e64cb457e42679606099c7bc8b0084cf099c2ad8b0284cf099c98d816916161a6c58485ff15f609e457f80cf090e151c87c8b030a4a3b8a13cd2eb1605099e13391131611099e581816904ce2c04098848515f909de241813084cf1b4c77e413195fa04c4587827709ea099a13bc131161e192c13b81090aa2099e57d826715fd09de58785ff160214a418842678d4a18b42ff87010d92153479e8267220221d44398275188e16ac582857b109209dc16487cb141109de5828a8305a610ea133c3bf0a9a0a9c56142658a9607ea131c403043d097e5088a0d21da282a088c51116822cd408884e504bd04465a0818f0222098c5a74111831e1a6c29484850e62219442f87f1100e12940888265161e2c8c93e815f16b614f40c142659646063c34d852905c1098e1318b0f240a219c40d84bb1645098e8608b5a84bf192c048425d854a0abc469425b82b209aa12bc3f302b60132122c5610abe003211bc55503c1035e3809008803b007406b40e7803a039a017c01d005d08d600e85ae845b007452c4069803a01a2111c01d1e45086e00e89c6841f007475f420b803a2e9a103c01d18dd080600e899083ff007456441fb803a2c820fbc01d16e907ce00e8c1483df00745fd41eb803a2cfa0e9c01d1529070e00e8b4c8367007460941a7803a2d620ccc01d1771064e00e8a74831f00745bc4175803a2dc20b7c01d0a8505a600e8b0c82cb007451b4163803a28720b0c01d16c5052600e8b32816b1d0c0b240a79526225c0b08a91016a2a5c0a480cf014d058605a8a970c7e3af45464149816a2a5c36e8be9154902d6543801d1526091454a80b5151249a45458a8d003a2a548848a831a3e2a1205ac01d15262a5435f8a670ff62a2c7e78a8481330d44554836d0729015e02b8161140d015e02b89fb016a28044fb8f3d10e6204c4fc89ff0132280c02b886f13f502d64ff80b50262281a05ac01d00ae27ec50280b5158621c439b89ff13f249a490289fd221227d205ac05713f615344fb4057803a281402b89ff0ff627f429489f880af00745028161140e015c50085ff13fe02d44fd87fb13fa19a44fb40b5803a28140b08a0700ae28044fb8f3d10e21cdc0a4873080af27dc4ff805713fa058450380b51406086c01589fb0d92121c49891fc816b058450383cd13f1015e4ff87fb0aaa3d3c191853304124a940b683bb005202d402b818082c327fc0b093171401058609889fe82931a944fc40fb82aa069a07bc4831651038e0aa85c080eb311c2a9401d803a01d2062c485090e2a8a02bc1592405012e73c8e71082e359200ed24b1e7214fc1c1801d01f64b342bc8575018a15646d388d302c605d200ec38300ae3e1400e93070772012c9258b08809714fc00e804b259a0584983924b21ae2cbc54881fb16bd012e9258a18803b11649668161260e2bbc07b80e3003a28540258a0c81c71164543804b151d007698392cd08b225ec34c862b01ee1afc577853f02c21c140a48b2b090a007456082bb1e72435c0048b0507f2149c6a28e35047a438a00ec53f06de3ce4071801d030a3d2c887817480971afc2428705251a20fc41e87cf1026012c4048535262a2a120b1c1590695038e92a838901c60e1a0b0c057259a3e945458fa5260e14fc1c18a11168a03dc593924b0d5618245a486bf0c56154c5b387cf188e151441f82ec815b1b34056407b8ace01ea0a3c2531291042e34a82c70216082a0a2c16b1b5504f66d486230166078c1c5828a827717b40ff915504bd04de1ef9156824b05640354119a55e074208ac3f1002611f2089c6632189041e2ce8822820b05149a740f994920d9c55d4057820e192c08280f901f63b7c5b280571c323e945a7410781f22dcc07d861306fd0416966807481fb05b414940f9a61201d207bc71d1dbe0e0c7c280fb16962cc450d8b0b16c22d5c29f816123a5013e027830881e313d419140ed89ea0242075c1f90af101de325807681cf2a7c5688b9d173e19245d040e39f0a23b406fc157250103660ac83f300a1035e06a8b4d0a4e2cca06ac52b0a5a2c9a05fc07b0af102f67fb8362813300ac1c6809584360d741ad81c1235215e404781f881231564084408f80561bfa044c48f073d00ae529802a80e703bc10c406998da2de2011c02304ad019609e8114809f1a3c2ef404b8f9e0b3a020c5b717b100de2428726805700ac1598037055e010408f833e807f17ec6c3403781f60abc15a82b30fd200fc01b40418b6e275a01fc06701d60ffa015c7e905660ad4015803f00ce07e4034403f86b20abc07d80379e460022015c35d070200ac3f482910566) (ReplayFast.packedGroup 6 0x358412882ef1e3605f41498e4d003a04c2053c33d0f661ed43b5878b03a2411c00888ab1b8501ee0a585011b82377470d804b860a1ae43024045855e0ab415082ab04720064004838106de011402580650296019c6e08ddd008e03d41828e1b038a405c1018031005a165c03d82d90666367c09092591e3601fc71883b11c5600ec1ee82bf1fe638b477d8e2e80f70dbc15582a1040603d41568019014e1b9c03d805b257248642d182e51b3e1df471681590ed6459c718407b829606ec1a240678032052c1b782ad055608e4004838105ae084405386e700ce0d143da87b70f161e040e890471e0206ac0db80db202e391c0818d6080cb00246de8df30df2050416b8211202e029c0db86e70231012e1b780190702065c788804b1bb637cc6ce8d170bd206dc6308df6809700240a5809105ae084405386e7068a1ed43b0878b00f607440db9016808b0064004804b032e3c440228065012337746c08dd71b3d012e1b780090542006404880651b8237740259093225e357a032c2d700c902466de8ddb1be6050407a82d704224644042c6e7014d01ee0e890470022451c6d140459b3a376c0228df280cb08440a581cc809737cc6e08d8125ea377200cc3811bfe00646b2804b032206540c68d871cf6363c6e480cd03561df43bf876b0ec2015473680650aba05dc6d64065895205dc0bd8dad1cf201940424055819a06ac3be876b089e12d4764800b1f45012e1b783811bfe378c0258dc9032e066c6c38e7b019a01ec02a90652099015622780551cd901ee1c08de3009637240cb8d87011637fc066819b1cf601ec1b780191aca39d4191814d14ce032c35a91371cda39c46d682bd07c60544028404b8702378c6ff813f01ea012c0ce8d87019a022c24c40859f9239aa025c381024600647768d6480330e046ff80d3013e00241b98113035e39c43be877f17c6274c0a382471c4208740258019047200241c0864b1e1a099a00cc3811bfe044c73881af0efa2f8c025877f13a61dac1b9801901c20ad46c38c53231a05945aa8e7b02861314048404b832e066c6c38c531cf500666ff80d3013e372400c800b01ea03bc0518de31b5a05e402540199b9237fc6c78e7101a6027c09384a902ca361c0c8819d018e378c73d80851e06137400c8409234639b20b2ce71013e021c8c680191f92050a089c38106e637fc06981af0efe274c0a3823923d901ee1c08dff06e600241bb802b022606bc6ff8d6501a6341468083650efa1dfc5f189d3028e08e41238541052e388410e8043064a39c46c3840b238e314c7e888750812012c73d903300f62e4a0a3d13b0142378c04381911b0d044e1128373005603944a4811300cf00ac1b7817300ce0c8c021819525064bfa089c02b06e625241c08103022639c209dc21d028d044e059828e8207039408940938bee17b42f2842f012503de1978efa819f009c06782c91671033e0138f7f019e349436990150a8a472c0d98c110bfe2ed45fb88911651033e0c982c90da61cb431390150a8a3e246928f7f004e03dc0f98199019e0efc0818e8d10aa2094415882710121f9441f81c702ca04ec32785cd0ba217f422f8457137e09bc3588e430dfa472c98c83171c1607bc17d8dcf22be145209dc5dd04d209b47218d8d225e04ea081c2c91efe423a07bc2c91efe423c0138f7f1a4a40542a286d30e5a189c0c380f704361c043848b2909061a9429482cf077e18cc216849d05721bdc6da810308f50b3e80a80270ac22ea210dc6d30e120ac44ae91db13562ca45e0831b060e120c3fc849b093a3a646da885d025103de16490150a8a349401384e5019e2edc07b8632830f064c16486d30e5a189c2f68d251efe009c10d8e950d9a423c75283bf176e033c2ff81870f32166c56b8269204e41843538aa08437009c10d8b28830f20944138737107e3f7c0c3864f038e2ecc5508299218e28b210dc6a503261b4c80a8d25004e1c2410d8bb70e62219c4148799205e2b5a10dc6a50e0221541a088250e6e3f7c216873105722fe460585171355064e3698f891efe009c167819314e229842ff8855104a1cdc10d90b51651086e36980271f1240542b0821a859f1b4c7c48d25004e29ca164c56320290b1e1868df48033359400c8e6a858310a49394233878e2ce20d1c12f034506b60a681ad04661e0a153cfa903f223b2152c3f305610a7635f852906420e84515428b94220a2c507429596962ddc2a58b1e852348144838b2685171a948848a0b1a3e2822143c20d26b10a160b48a1a84f30b0438840f189ea0a1c07842678472192c6ff8d871aca06bc6c78c3b010e091c3bf8ec91c42274c10e80a3056e11740748e7082d30d840fb40fb9d8e219c40d81c680f30ddc013d34310fa156c3978f5717623dfc0b48109004e13942b68d5114aa09d403c826715b101e613a81ed163a0dd403c80fa84cf14943448bb115d602b494c8b4881f7393c72184451c8d009e0848575004e03ec46040278bf247bc0d180270f5905a643e80cf0ab604220a7c131156e053c584808f02d2421458141699602099c58781690a962bea0b4cb0115fa12140b48529029e2c240988ab704ce2c3c761808f161507860578b2c829f2bf40b48267161e053c57f926916022c0c3528131156e2bec79e88710e6e1cc4292855503c24a640b6868904f2)) (q (ReplayFast.packedGroup 6 0x8349ac82cd05b2046c6cc80d900710116000813b0036006401d804502ee47b45b585a9130e19540238105243233ec6b98da31b6e1df43c184a9041a470c8ea8db311fa22fa022c13b23da19548af8045020a03646cd40458caa457c6f4813b0c9601141668ded023610240d640458caa16a48af8987050e377a01dc02b0702273c5d580d900522e0c01ccfa91c31006e00c8b6b00020e046de800506e604ec8978d7f003605dc6ed80f511561dcc3dd80391ee23bcc1668df7041a0cf201cc01911561dc400080130b2647b4704888d1c19006e000813b003200241c08d9d1dde03bc10c8013841a37dc2d48986800b0bec58386f8800300640048381000a006c6588df305ae084401c805d00be00046ae804b1b3a0dbc00980451b7a03bc3b386f9042e09ec0fe81c5040600ec4a480290c7a383416083db1c11004e00d83810032001401c805d00be00046ae80e5196238441ef83dd07b238347048e0b0ea247b404980130c3e03da022c01900360e0401c805d00be00046ae80e507a60554022404b86de006c1c08019000a00e402e805f0002357407283d31962012c02886f9042e09ec0fe81c5040600ec6728949005218f4706815905820812028c005001200bc00d8381003200e402e805f0002357407283d3023e0112025c01b0702006401c805d00be00046ae80e507a60544022c225009900066f9821100120b5c12380010f6a0cf417d8054807301141c080090032001400d8df305de02ec17882c3202e00e437c819b06e606346ed81971afe385c0a882250086383406889dd08921d5c3ae80010fda3574231864b129100e600d8381008a02ec17882c3202e37dc024869505de4a7c00c8df30422002416b8039000a015c08f82471aba039411280430ce209340268e0d118a0fcc6bf8e1101a2263a022c36f0032006c1c08055008a0064004801b1be60b5c0e94045803637cc004823d00320b5c002837706ca0a640228373041e00bc08b872310ea1e7c13980b915090116004801b1be6091c6ae801905ae084401c80051186011470a804b046a215c0b681671046376c5b580b48097002400d8df300320b5c2948a86808b05ec0be8ddb00e2367200dc0190012006c16b804b008a0dbc108814b03561e043db80850689012e022836f003600641c082f105de0b0c80b804b00ce0f4c08f805080970dbc1c082f10586405c02280190036084400482d702960014025829703561dfc3c0878b00021edc1a2806d1ac208944a4406d8dce45742c3920680cf052c0d58783042200e47b5832d0092001c0cb8dc280970a0400380450032006c108803902960e041778f6b07a6047c0364045808a0a040c880c906de065c0ce804b03fa00a44f0404b808a065c140819101b6006400d821100120b5c00291ed0296374c6f4804b1c8d0116002865506e647b201dc751042e071427d894880031e2c4e982d7048e0004050401b86de0dcc01d8e1b003214040a5800500120e0400d8dc1060a00bc16682ef00f60cf40bb81910f6e30ec5c4401b800a006c14b8019029600240c68197033637740488d81078a38dc0458d2b0d6a113c71782f91c5a132c191401b8032002415a82b3008a06340cb819b0035011601d8e1b000a006400483771b820c1401782cd00f606440ca8044807709ec1c083fd03d200ec002800906ee0d9414c820f005e1b2c08b8639261a08ac789406582d22a4a01dc00500320ddc1c080651c360dbc1b98057060a37040a58009143e045c0f6818d032e066c13a80911bba00ec1e28e371e2234ac370854b062a2842032c36f0702085c13d89bb03d200640a5800500120ddc1b2805703fa00b40328d9f00ce3e7c4f7406780561504090406585b202f44f489f101de03cc39186cb061d00ee0048d8105ae0d8c3de878d0076411c0db90171b0501560048df305ae0d8c3de878d0076411c0db90171bed00ee16b821103a1006e0a58d811bba024471b808b1a56054435a844f009a38bc1f18e2c800b0a841558239003200241c0801b000a36f46f9814105ae084401d833d0f661ed43b5878b03a20044455403b85f61be44dd8064800b00140c88239003200240a5803b00aa0bec0bb8c3b036a1dfc3c089d30f6e019c16b82110679019e6c090191abd015601d80190296006c0028191000e0ab415082ab047200241bb8381032a011401c82d70422019c4dd80a7007e047c06686df009901160a58dc11b0238dc0668055243238b43be80451c360c1467d91d50a9a2b2a022c5a3040500ee00d800503220064004838105de019c6e08d811dca367a00dc18d000b0ab415082ab04720e0402282cd253e218417890c913760bbc34a811f009a006c09c8197033600146ed8df31bee35fc70b90470f122f8c4ee8e0d00c60f8c26c400585420114430801b032e001c1c0929f05de047c09c84a903360bc415582ad009a0a941e98019137614040a580cb1ed600ec01c80051c5637746c08e37016e0f8471640cb987619540be806314dd006e150804500320e0415589bb0a020b3411c801b1b7a37cc37c8141014d006e15582ad008a0e04177811f009a0f4c1508019137614041668239029601ec01c80a70036012418283a5250a3554066912f007d006e00c8239008a0b341c082ab054226ec280814b00f6029c15682ef023e01341e98dc30036) (ReplayFast.packedGroup 6 0x186c0ec826280371c0476390f510bd006635384f68017002c5974013871a00041c3400b96aa002c0ba852d0a522d248848b0880230dbc21e87f5068e06a2005cb5500162dbc0ba885300221afc5d1401180f22dca005c07902ea00f4008800b16e5004600392dd046e15540b6837306de00a401692a5021247bc96981a08017001c07687e916922cf456285490d9212140ba86a51fe203742e78ed71fea045c1b381d5106e1ca40af803725062a6a004c377019d00162aa8004800f24cc00089d08007000c015808d1c31000e01580031c3100160b681a480070acc00180110025000e00180eb000a0ca4000838702b60b9c15782a9268a001c4604005855e036447640038002002c157802b05663d2c81881c10032006c11480050006149447680d90af1001600082b31e960704114800b003240c41c382af056a15142bb80051212001c00483751d2608d2001c023004e000c54980c51d85000e004836100060a741d14027846a090c3bc8b4a804707ac0e1814903ee008c0fd84e70b5202b413a402383d6053c0e1814903ee35340b0401b8552045a003d05b0316001c1a382f68027004c0e0400b8056386400582b305ce004c0e08228801700ac70c8009056a00041c3801b04ba11c40058578803700041c38027055e0aa415a801b20b6031c0b5817f041e40c441183292689006e0008027055e006c0a9820f20620ca4460401b8002009c15782a9268a0ca41a3820e8033000415487f4802700041c382af1e96055c1534011800202941c3400b85660ad40008257070d001615480012689000e0328a1a80030dbc0088015000a000c0c6800104a6001c097806b026608740bf818505d2002c03184cd07d613cc08384530e0d00460018001000a094c0c69322800f208c0bf4005800600041c0800702aa004402780050271004600880030002087400380630336065c00c800909960dd40098023150a0cd414240138032000c0c681970336000410e800700c6132c1ba801b098613341b985d502fe04ec11480128037312c65885f1192d004e70c8011800606340cd8007000208741b9802b12920adc0bf81851046133426180f11e220c542ea816f075217842f9910c800f000c0cd83230012001c111800b8006066c191838105e6208c8058e18800f000c0cd832307020ac470c4005805a482a001c0130002001c12982af054208e400c8b6b00120ddc1c0801b15f2000c65880051aba35fc04380a10e9a1d8c3b789b702563674254800b1f6e167c8d2839904a9002e1f981248007011c1298239001248643be877f0ed61e4c4e98761136e00bc01a800b186e354c07f803919f622ac2548003002200ec6b081bf21960c6418f87910b42085423d403b895208340f88f6b0b2e0ef41e983cf1ad100e617d830521963582005c77f13a61df43b580a10016021c45582fb219600fa01acd57203235da017c96522be44ec017401b802600040038253054200640c8801b006a034c6ab836f219635842368604806b000400382530036319402d8013049e0abc15682a10032087400483811962001470680731b3a0674063825b0136042408a401b8322004c000800704a60a8411c80190702006c0028d5d1bb603d489d8f971155006e00d8d5712ca457c017c3011ac1006e90c877f13a61df43b580a1227a002c455836f060a432c6ef40138002001c129823900322dac6de8d5501a606ac3bf89d3014244f40438db9032235d2003c0190026006c6e1820d009236f40038d5501a600d41b98b6b0002087400481ab250a1dfc1e989d30ec20dbc0178d75010e3b248e3845b23da374a017c191064a06746dc88831b320564191811f0445006e1b9801b0001004e1b980010026006e1b790ca8027006400d820d00b6004c1b98007000235848f68e47005e360c90c80870efe274c8ce80a307663902017c019003608341b98cdf0002087407082b723fe19642c0401b8026001c00c8b6b00020e040178f711de6273c00d83051ac2034c01a8cdd19b2011c000821d00120e0490c92850efa1dfc1e98be313a600e46c180871fa246348e380a1049218ec1fb823f0bb61cec1384039823e0c92017c01306e600645b58001043a002401782b7019203a401d92190f021edc01c403b808e2dac17d83052196391c67585931c8100be009804706e6001c00c8b6b0002087400482b500360bec18290cb1ac200d40699219250a1dfc1e98761009a26dc6d181591c920f7c8f68e468037004c003801916d6006c57c9057005e002200dc0190012064400d8039867a00be166802386de00ba00dc7b30f6e1dac3c085211e02355a009c373000e00645b58001043a00241c08005003603840c882b71bb603d4009836f115600bc26a8772802708340098ef31bed006e6ae8cb1000200641c08af923da383400d820d1bee06fc86591171de629a401185871c163f0c70483910495006e6ae8af923da38346bf8087008e000400c801b07ae0f6c7058e09072641f200dc0350e821d1c4e982cd233a09f4704400786e6006c000801900120e0409d912f007600e417d90cb007e47b406682fb0056001c1828e4724321dfc3c08761136e368c06c80eb1c92247c5ab8337026d001e0038b6b1b8608346e98ceb0b26373201cc001027644bc01d802b0036006400480451aea03342d489871b86))) (q (q (ReplayFast.packedGroup 6 0x7600083510512448c04c8089025a010a004c03f0015000600481f7004a00240b186030016002400281c3003a1afc000883b1d6e30040fd4001801600240a4869f004a000400281c3003a0bd414c8385066200aa012c009004a0522015c265064d0096004800b000a070c00e86bf0c5607ec2a583a1263a00da00ec0510013002400580050066011400780570bfe1a2c03d40098066002442f8eb71ec21514432881310ce206c35f862b00161a6c2ff8c590a4a00cc004885f1d6e3d842a288651026219c40d86bf0c56002c34d85ff0626007462c4009806624540058009029e008e00280d4801300cc48a856f0d7e18ac00580050d3617fc380800d004a097c004806f0846090411e813500562c9c1fd8b10801300cc48a800d0a4a3464012805300ee000435f862b0016001434d85ff0c9a20fc41d88131d6e0b14374833109ca0e14011804302ba0184004407780663d8443a881b08d1014e0198915001a15bc005800500a5009622c8033122a003400580050d3617fc03b829901260e1412f833105360c9c08b8545004a4a8c01c407788b200cc48a85250ade3464006800b000a01dc1988053122a0034292856f0d7e18ac2ff825f004601bc453813510ea2c9c6008b108047213c011407780661afc315869b0bfe43aa037cb1916563f3c5a24053846a14a41d14037801a053a019c00b0bfe00145a58b1f00f22244598401f800a002a00ec4e5042500360598525003a01f4040800d0556007c0ee803302420622019c6230166356c1da8440803b02cc292801d06d2062200ec0b30a4a00740c48003006e0034090807f00ee188c0598032806f02cc006852524de061406f801280670a0c4b584030129007631180b3001a14946ad82c7075e01ba006c525006600346d48f5b003e04740ed813c801b003400e814e80670034292820b1eb6047c00f82eb00250036002852500a6059c0b6800d023a047c4d38503235206141f28097015600dc01940538a4a215a004c00900a5020e004808680f70024088407980120a5202cc00900b101d6004837080d30024034400d80120032036c00913b1019e004820e80c70024103405f8012287a02dc0091681015e0048b2280ab00245bb404d80122b2a022c009169d00c60048a96805b00244f84029801228c2010c0091469006e0048a32802f00245b2400f80122cd2005c009001e002c0d38b5b16523f1c58b400f968638640168029001e002c0d386a300422afc2bd8fe3002e34742408a1300362ce2007c02900422afc01682bb059a002c0d386a30e0215ec02d82231426073c7f18d1d165212040078b38805300240188003029e00b41668021157e2d6c0d3800b0b0e05b459481bd14260134014808f022e2c5c057827500ce191c59c4031829e002c0d38055165100b600581a7151a00b45948057151a018c005802d06b2005c20085370b0e017c77989cf043a2eac08f803102da3bdc7f192ef008a09ac14f8b3909021a2458b854509ca499493385a70c5209d2031ca8d005a005c000838880bf0d6407e40218016161c0108a8d10c2386413c805f1de5008670c800b034e0084509805f810a069c00580171652015e0a780559e762c5a010cec700ea219a005c00b0fd23862005ce19034e001c5a880550bfe015c02f80210b560edc594806d10e21cdc90283ad029e002c0318aae80db18ac11987208043015c30e86b10dae008415680af04c217d41178231021a020c0e489aa80c717fc5948abf09d22d0c13a83ad01ae219202bc00916b6002455f805700aa17fc365862b04462a343538d490f62440442f836515e2151475b80631686300458b40639d161ac4080897702da45e42f181a5034616ec2ca80c30251015e004805500da2bd402b8ae715021b24031406d9672017c50980550d962a34031c62b0bfe1a9c1b083c72201017e0048b5a80a72c4c591880f1629005e84892f907d202cc29b870b02da00147f186810d120e5c03b81b9002d008600985b9004101460c78009801201e2026c05100da017c03d8c488077022c009402d800624ca014c06300250046026843e800b15543fd8005041200a400892a523de4b02008c00502da42fa002c70b000a077c299816d25321a0434a86890aea15cc0aa83ef01c6480c1bc81e703ea0d4a002c0050e1614cc94c85710d021a2400880e2800b14cc11b8573005200b40aa91ef027200ec0b680052406147c574831d0bee072c110818300a63bd404b800080f301e470c409583ae087a030c54b0361008e01182cb043d0006000806101270dcc08b809306de0d9414d8057220e21c439b8163141a17fc85a9205142614a40a7828b1a3a2842049c37706e600045798060802f0dac0c0400b8c96005a001c003001502460f0800a811f16b4005408d84ee002a045c0950015022632580be810f192c0734085811e002a03dc37b001501ce1a1800a805f00bc00540718616002a036c2a300150106020800a80d72b5400540679562002a032c5eb0015018e0f2800a80bf08ec005405d9f52002a02dc1710015014e029800a80ab16dc00540518c82002a027c63d0015013630a800a80971844005404988d6002a023c665001501162aa8244807f1564078403b82160a3201cc22704ad00de2028088806b18d4212402f800609fa015c5fd0841009e2a582588047) (ReplayFast.packedGroup 5 0x5402380730082178419d91e1021e11ec240800f002e316c4cc8bbd14f228540138bfe802f002c0008003001e00541c6807126ae03ac1f9801d06ae0d5400380730676011c2f0806500d600e400d802f0a7a01048f0810f08f61204299852507120d945718b2723fa2c42007c00f00060004005838d00e24d5c07583f306aa010400a801d06ae001c039833b008e1784032806b0072006c017853d23c2043c23d8481029e14942728999002d0076001800b00020e34038857526ae0074075401f8e020036001800b0002007c9ab838d00e203ac0068575003b1564017400d8006002c000801f071a01c4035935701d600e404884e5003a053c2928533038605242428999001a0584025808c803f00240e9401d8006002c000853d0092017403280110072004a00dc0a9018205ac04e40038002000a006c06900190026005801300120d3c0ad815703f20c8c90a800100060e22004c001059a0024009822706be000c1b7838880230004058801080330144031805500be015c022811704ea1b0430683fb045615f432f400d80a208b40e1816303f6183c0134009800200ec00540018002006402840018032003c006801900be006c29486a50bfe008c006801900ce1c54433800100b2002408b8017045616ac13a89a500ad006e00f801900890026000800900160014012800d0032008c03385ff003a00b4353871510be201c00d8021269200a200ec0250016008c00c801f003a01b4018805b008a015c02686a71ffa121c2a382fe804b002c0028019004a14a402240258032003a011c007000100360058001001a006401f805a801b0094006814f0046002a012c001000e12a42ff801900023fd4005803d0026003c1ae835b2352120c2b980890a8a11640f1814f000a00ac0ca8025030900ae000801306ba0d6c25491a9011215cc0a291ef000a078c0a784590a8a120c0158f112502067a015c0190312009604f87d7008900660058001000e006401285ff000a00fc5458b370d4e1b24593802b029e2c542a68f3d134621c411a8737001a42d2015c019000200fc0128005166e001c54586a701aa31d458a4025803200140e140198016000401f802503d600ac2858001007e00941008019000e18ac38186c9101e2da498e887510e2053c00681d3090a0fec0b186030066211c4aa81ff003a045a019c0010af615f45368160805707ec012c019000200fc934852914d62c4a00cc62b0002052400c814f13023b2c0048b98803300043f480190292000400380f9004a0034506811701f62a1a012ca6b0105006601281490bfe18ac00080071fea0e8c5888abb150e152c00c40258016)) (q (ReplayFast.packedGroup 3 0x429e804900ba01940088038801f001c0048030800f000c0058001001a001c9ab838d07120cc4038806b01d6139401c8091003a14cc1b9800f0c4e013c00a807500310056005800d003a14f40a78533002a2c9c7658b11002b00040058003001a007c9ab800f009e001c363801d0a7a053c305838d00e203ac01c838906e61494035809106ca0cc462d86a5002a0fe435d8485148e2b6c5df8035145d00560058003001a0e34198801d0a4a0e241b28c5b0a66001c5a5400f8016000c000800d003a14f40a7860b071a01c4032806b26ae03ac01c801b07120dcc01785330a4a02441f984e506ca0d5c1aa8331000e) (ReplayFast.packedGroup 1 0x4c00480070002002c007800d0006053c198808b081a2a4c00282c51f660a42001c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29016 : (runProg 6 (evenMask 217) (s29016,get4 s29016 0) p29016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h64 h78 h79 h93 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29016 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z5098,Z967,Z967⟩,⟨(R u117 Z1905 117),Z5827,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),(R (R Z7447 u80 80) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4130,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R Z5320 u48 48),Z1163,Z1163⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4358,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,(R (R Z5524 u29 29) u93 93),Z1346,Z1346⟩,⟨(R Z2289 u106 106),(R (R Z6529 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4558 u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1637 96),(R (R Z5665 u48 48) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5129,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1948,(R Z5970 u80 80),Z1948,Z1948⟩,⟨(R u117 Z2788 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4196,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1210 96),(R (R Z5366 u48 48) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2154,(R (R Z6310 u80 80) u94 94),Z2154,Z2154⟩,⟨(R u57 Z2950 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4394 u29 29) u48 48) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1386,(R (R (R Z5540 u29 29) u93 93) u103 103),Z1386,Z1386⟩,⟨Z2346,(R (R Z6600 u64 64) u128 128),Z2346,Z2346⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4604,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1712,(R (R Z5716 u103 103) u106 106),Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R Z7097 u94 94),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R (R Z5194 u29 29) u93 93),Z1087,Z1087⟩,⟨Z1975,Z6074,Z1975,Z1975⟩,⟨(R u117 Z2836 117),(R (R Z7611 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4258 u29 29) u93 93),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R u121 Z1265 121),(R (R Z5425 u29 29) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z6386,Z2217,Z2217⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z554 4),Z4478,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1418,(R (R Z5558 u29 29) u93 93),Z1418,Z1418⟩,⟨(R u78 Z2394 78),(R (R Z6686 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3352⟩,⟨⟨(R u65 Z843 65),Z4648,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5748 u103 103),Z1787,Z1787⟩,⟨(R u116 Z2713 116),(R (R Z7214 u64 64) u128 128),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3608⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),(R (R Z5261 u48 48) u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u48 48),Z6160,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2901,(R (R Z7684 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z366 68),Z4302,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R Z5465 u106 106),Z1311,Z1311⟩,⟨Z2240,Z6450,Z2240,Z2240⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R Z4522 u103 103),(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1518,(R (R Z5574 u29 29) u93 93),Z1518,Z1518⟩,⟨(R u79 Z2443 79),(R (R Z6817 u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3413⟩,⟨⟨Z911,Z4722,Z911,Z911⟩,⟨(R u68 Z1848 68),(R Z5787 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z5103 u29 29) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4150 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R (R Z5331 u29 29) u93 93),Z1172,Z1172⟩,⟨(R u121 Z2121 121),Z6246,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4368,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R (R Z5528 u29 29) u93 93),Z1355,Z1355⟩,⟨(R Z2294 u106 106),(R Z6542 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4572 u106 106),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5680 u48 48),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R Z2581 u52 52),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5137,Z1023,Z1023⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u53 Z2807 53),Z7542,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4208,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1217 96),(R Z5379 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,(R Z6330 u80 80),Z2189,Z2189⟩,⟨(R u57 Z2954 57),(R (R Z7839 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z517,(R (R Z4402 u29 29) u93 93),Z517,Z517⟩,⟨Z1390,(R (R (R (R Z5544 u29 29) u48 48) u93 93) u106 106),Z1390,Z1390⟩,⟨Z2354,Z6638,Z2354,Z2354⟩,Z3237⟩,⟨⟨(R u79 Z757 79),Z4616,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1734,(R (R Z5725 u48 48) u103 103),Z1734,Z1734⟩,⟨(R u116 Z2693 116),Z7123,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1096,(R (R (R Z5225 u29 29) u93 93) u106 106),Z1096,Z1096⟩,⟨Z1986,(R (R Z6098 u64 64) u128 128),Z1986,Z1986⟩,⟨(R Z2857 u103 103),(R (R Z7626 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z334,(R Z4272 u103 103),Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R Z5429 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z561 4),Z4490,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1422,(R (R Z5562 u29 29) u93 93),Z1422,Z1422⟩,⟨Z2413,(R (R Z6700 u64 64) u128 128),Z2413,Z2413⟩,Z3359⟩,⟨⟨(R u65 Z854 65),(R Z4670 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u103 103),(R Z5759 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2717 116),(R (R Z7247 u64 64) u128 128),(R u116 Z2717 116),(R u116 Z2717 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z5270 u48 48) u106 106),Z1134,Z1134⟩,⟨Z2068,Z6178,Z2068,Z2068⟩,⟨(R u57 Z2917 57),Z7708,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4322,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,Z5476,Z1322,Z1322⟩,⟨Z2256,Z6474,Z2256,Z2256⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4532 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R Z5578 u29 29) u93 93),(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩,⟨Z2482,(R (R Z6868 u64 64) u128 128),Z2482,Z2482⟩,Z3420⟩,⟨⟨Z917,Z5057,Z917,Z917⟩,⟨(R u68 Z1857 68),Z5795,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5107 u29 29) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1933,(R Z5843 u48 48),Z1933,Z1933⟩,⟨(R u117 Z2780 117),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4166,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z5336 u29 29) u93 93),Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z6273,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),Z7788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R (R (R Z4380 u29 29) u93 93) u103 103),Z440,Z440⟩,⟨Z1369,(R (R (R (R Z5532 u29 29) u93 93) u103 103) u106 106),Z1369,Z1369⟩,⟨Z2318,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2318,Z2318⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z745 79),(R Z4584 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u1 Z1663 1),(R Z5691 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2601 116),(R (R Z7026 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R Z5147 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z6014,Z1965,Z1965⟩,⟨(R u53 Z2817 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4220,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1224,(R Z5401 u48 48),Z1224,Z1224⟩,⟨Z2202,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2202,Z2202⟩,⟨(R u121 Z2974 121),(R (R Z7847 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z529,(R (R Z4412 u29 29) u93 93),Z529,Z529⟩,⟨Z1394,(R (R (R Z5548 u29 29) u93 93) u106 106),Z1394,Z1394⟩,⟨Z2377,Z6653,Z2377,Z2377⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4624 u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R Z1760 u106 106),(R Z5731 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2699 116),Z7149,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R Z5229 u29 29) u93 93),Z1105,Z1105⟩,⟨Z1998,Z6122,Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R (R Z7642 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4280,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1291,(R (R Z5454 u103 103) u106 106),Z1291,Z1291⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z574 68),Z4504,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1427 96),(R (R (R Z5566 u29 29) u48 48) u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2428,Z6736,Z2428,Z2428⟩,Z3378⟩,⟨⟨Z885,Z4682,Z885,Z885⟩,⟨(R Z1817 u103 103),(R Z5766 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),Z7279,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R Z5293 u48 48),Z1151,Z1151⟩,⟨Z2073,(R Z6194 u94 94),Z2073,Z2073⟩,⟨(R u57 Z2925 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4330 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),Z5487,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2268 u48 48),(R (R Z6491 u64 64) u128 128),(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u116 Z3086 116)⟩,⟨⟨(R u78 Z634 78),(R Z4540 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1586 96),(R (R Z5582 u29 29) u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2502 u80 80),(R (R Z6882 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3427⟩,⟨⟨Z941,Z5087,Z941,Z941⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5813,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2748 117),(R Z7405 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5111 u29 29) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1940,(R Z5852 u48 48),Z1940,Z1940⟩,⟨(R u117 Z2784 117),(R Z7491 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4178,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5354,Z1182,Z1182⟩,⟨Z2145,(R Z6294 u80 80),Z2145,Z2145⟩,⟨Z2946,(R (R Z7802 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4388 u29 29) u93 93),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1378,(R (R (R Z5536 u29 29) u93 93) u103 103),Z1378,Z1378⟩,⟨Z2325,Z6581,Z2325,Z2325⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u79 Z749 79),(R Z4594 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1698 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R (R Z7052 u64 64) u128 128),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R Z5177 u48 48),Z1076,Z1076⟩,⟨Z1971,Z6036,Z1971,Z1971⟩,⟨(R u53 Z2821 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z291,Z4240,Z291,Z291⟩,⟨Z1235,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1235,Z1235⟩,⟨Z2210,Z6366,Z2210,Z2210⟩,(R u121 Z2981 121)⟩,⟨⟨Z543,(R (R Z4419 u29 29) u93 93),Z543,Z543⟩,⟨Z1409,(R (R (R Z5552 u29 29) u48 48) u93 93),Z1409,Z1409⟩,⟨(R u78 Z2384 78),(R (R Z6672 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3337⟩,⟨⟨(R u1 Z814 1),Z4640,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R (R Z5736 u48 48) u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2706 116),(R (R Z7187 u64 64) u128 128),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,(R (R Z5233 u29 29) u93 93),Z1121,Z1121⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨(R u116 Z2892 116),(R (R Z7672 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u4 Z351 4),Z4290,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5460 u103 103),Z1300,Z1300⟩,⟨Z2236,(R (R Z6445 u64 64) u128 128),Z2236,Z2236⟩,(R u121 Z3029 121)⟩,⟨⟨(R u68 Z587 68),(R (R Z4514 u103 103) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),(R (R (R Z5570 u29 29) u48 48) u93 93),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u79 Z2434 79),(R Z6779 u80 80),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3385⟩,⟨⟨Z899,Z4702,Z899,Z899⟩,⟨(R u4 Z1827 4),(R (R Z5772 u48 48) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3910,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,Z5300,Z1158,Z1158⟩,⟨(R Z2079 u103 103),Z6210,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4344 u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1340 u94 94),Z5500,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2276,Z6508,Z2276,Z2276⟩,Z3094⟩,⟨⟨(R u78 Z685 78),(R Z4548 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u79 Z1596 79),(R (R Z5586 u29 29) u93 93),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6934 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3443⟩,⟨⟨Z958,(R Z5092 u106 106),Z958,Z958⟩,⟨(R u53 Z1879 53),(R Z5819 u48 48),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R Z7430 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z5099,Z968,Z968⟩,⟨(R u117 Z1907 117),Z5830,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),(R (R Z7449 u80 80) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4134 u29 29) u93 93),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1164,(R (R Z5328 u29 29) u93 93),Z1164,Z1164⟩,⟨(R u57 Z2086 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4362,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1347,(R (R (R Z5525 u29 29) u48 48) u93 93),Z1347,Z1347⟩,⟨(R Z2290 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z4562 u48 48) u106 106),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5668 u106 106),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5130,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,Z5974,Z1949,Z1949⟩,⟨(R u117 Z2789 117),(R Z7523 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4198 u29 29) u93 93),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1212,(R Z5373 u106 106),Z1212,Z1212⟩,⟨Z2157,(R Z6318 u80 80),Z2157,Z2157⟩,⟨(R u57 Z2951 57),Z7827,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R (R (R Z4396 u29 29) u48 48) u93 93),Z493,Z493⟩,⟨Z1387,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1387,Z1387⟩,⟨Z2347,(R (R Z6626 u64 64) u128 128),Z2347,Z2347⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4606,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1720,(R (R Z5718 u48 48) u103 103),Z1720,Z1720⟩,⟨(R u116 Z2649 116),(R (R Z7106 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R (R Z5208 u29 29) u93 93),Z1088,Z1088⟩,⟨Z1976,Z6076,Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4259 u29 29) u93 93),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1270 121),(R (R Z5426 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R (R Z6398 u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z555 4),Z4480,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z5559 u29 29) u48 48) u93 93),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2395 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3353⟩,⟨⟨(R u65 Z845 65),(R Z4652 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z5752 u103 103),Z1789,Z1789⟩,⟨(R u116 Z2714 116),(R (R Z7226 u64 64) u128 128),(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3609⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),(R Z5263 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2055 u48 48),(R (R Z6166 u64 64) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u116 Z2904 116),(R (R Z7686 u64 64) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z367 68),Z4310,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R Z5470 u106 106),Z1313,Z1313⟩,⟨Z2241,(R Z6454 u94 94),Z2241,Z2241⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4524 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R Z5575 u29 29) u93 93),(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R (R Z1521 u14 14) u29 29) u32 32)⟩,⟨(R u79 Z2446 79),(R (R Z6828 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3415⟩,⟨⟨Z913,Z4726,Z913,Z913⟩,⟨(R u68 Z1851 68),(R Z5788 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5104 u29 29) u93 93) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R Z5839 u48 48),Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4152 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,(R (R Z5332 u29 29) u93 93),Z1174,Z1174⟩,⟨(R u121 Z2123 121),(R Z6254 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z7772,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4374 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5529 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2295,(R Z6546 u94 94),Z2295,Z2295⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z742 79),(R Z4578 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5683,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2582 u52 52),(R (R Z7015 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3791,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5139 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,(R Z5990 u94 94),Z1961,Z1961⟩,⟨(R u53 Z2808 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4210 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1219 96),(R Z5380 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2194,(R Z6334 u80 80),Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R (R Z7841 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4406 u29 29) u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1391,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1391,Z1391⟩,⟨Z2356,Z6642,Z2356,Z2356⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4618,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1735,(R Z5727 u103 103),Z1735,Z1735⟩,⟨(R u116 Z2694 116),Z7124,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R Z5226 u29 29) u93 93),Z1098,Z1098⟩,⟨Z1988,(R (R Z6100 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2859,Z7627,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z335 4),(R Z4274 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u93 93),(R (R Z5430 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2224,(R Z6410 u94 94),Z2224,Z2224⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z563 4),Z4494,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1423,(R (R Z5563 u29 29) u93 93),Z1423,Z1423⟩,⟨Z2415,(R (R Z6705 u64 64) u128 128),Z2415,Z2415⟩,Z3373⟩,⟨⟨Z859,(R Z4672 u48 48),Z859,Z859⟩,⟨(R Z1814 u103 103),(R (R Z5761 u48 48) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2718 116),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z5275 u106 106),Z1135,Z1135⟩,⟨Z2070,Z6182,Z2070,Z2070⟩,⟨(R u57 Z2920 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4324,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1328,Z5477,Z1328,Z1328⟩,⟨Z2258,Z6484,Z2258,Z2258⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4534 u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R Z5579 u29 29) u93 93),(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R (R Z1577 u15 15) u29 29) u32 32)⟩,⟨Z2485,(R (R Z6873 u64 64) u128 128),Z2485,Z2485⟩,Z3422⟩,⟨⟨Z926,(R (R Z5059 u29 29) u93 93),Z926,Z926⟩,⟨(R u68 Z1859 68),(R Z5800 u48 48),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z7388,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5108 u29 29) u48 48) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,(R Z5845 u48 48),Z1935,Z1935⟩,⟨(R u117 Z2781 117),(R Z7483 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4170,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R (R Z5337 u29 29) u93 93),Z1179,Z1179⟩,⟨(R Z2131 u106 106),Z6278,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4382 u29 29) u93 93) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1372,(R (R (R Z5533 u29 29) u93 93) u103 103),Z1372,Z1372⟩,⟨Z2320,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2320,Z2320⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 Z746 79),(R Z4586 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1689 65),(R Z5692 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),(R (R Z7030 u64 64) u128 128),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z5164,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z6020,Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z7561,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4222,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1226 96),Z5407,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2204,Z6350,Z2204,Z2204⟩,⟨(R u121 Z2976 121),(R (R Z7850 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4414 u29 29) u93 93),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1396,(R (R (R Z5549 u29 29) u93 93) u106 106),Z1396,Z1396⟩,⟨(R u78 Z2378 78),Z6654,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3263⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4630,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1761,(R (R Z5732 u48 48) u103 103),Z1761,Z1761⟩,⟨(R u116 Z2700 116),(R (R Z7151 u64 64) u128 128),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z5230 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2001,Z6126,Z2001,Z2001⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R (R Z7651 u64 64) u94 94) u128 128),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4282,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1293,(R Z5455 u103 103),Z1293,Z1293⟩,⟨Z2233,Z6430,Z2233,Z2233⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z580 68),Z4507,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1429,(R (R (R Z5567 u29 29) u48 48) u93 93),Z1429,Z1429⟩,⟨Z2430,(R (R Z6747 u64 64) u128 128),Z2430,Z2430⟩,Z3380⟩,⟨⟨Z888,Z4686,Z888,Z888⟩,⟨Z1818,(R (R Z5768 u48 48) u106 106),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5294 u48 48),Z1153,Z1153⟩,⟨Z2076,Z6206,Z2076,Z2076⟩,⟨(R u57 Z2926 57),Z7723,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4336,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1337 u94 94),(R Z5492 u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2273,(R (R Z6492 u64 64) u128 128),Z2273,Z2273⟩,Z3088⟩,⟨⟨(R u79 Z638 79),(R Z4544 u103 103),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5583 u29 29) u93 93),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6900 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3428⟩,⟨⟨Z952,(R (R Z5088 u29 29) u93 93),Z952,Z952⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5814,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2749 117),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5112 u29 29) u93 93),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1942,Z5855,Z1942,Z1942⟩,⟨(R u117 Z2785 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4182,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5359,Z1186,Z1186⟩,⟨Z2147,(R Z6298 u80 80),Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z7812,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4390 u29 29) u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1381,(R (R (R Z5537 u29 29) u93 93) u103 103),Z1381,Z1381⟩,⟨Z2342,Z6582,Z2342,Z2342⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u79 Z750 79),(R Z4596 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5710 u48 48) u103 103) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R (R Z7067 u64 64) u128 128),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1077,Z5185,Z1077,Z1077⟩,⟨Z1972,(R Z6042 u80 80),Z1972,Z1972⟩,⟨(R u53 Z2822 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4242,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z5421 u29 29) u93 93) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6370,Z2212,Z2212⟩,(R Z2998 u106 106)⟩,⟨⟨Z546,(R (R Z4420 u29 29) u93 93),Z546,Z546⟩,⟨Z1410,(R (R Z5554 u29 29) u93 93),Z1410,Z1410⟩,⟨Z2388,Z6673,Z2388,Z2388⟩,Z3339⟩,⟨⟨(R u1 Z817 1),Z4642,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z5737 u48 48) u103 103),Z1765,Z1765⟩,⟨(R u116 Z2707 116),(R Z7198 u80 80),(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),(R (R Z5234 u29 29) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2031,Z6146,Z2031,Z2031⟩,⟨Z2895,Z7674,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),Z4294,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5461 u103 103),Z1302,Z1302⟩,⟨Z2237,(R (R Z6446 u64 64) u128 128),Z2237,Z2237⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4516 u103 103) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R (R (R Z5571 u29 29) u48 48) u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u79 Z2437 79),(R Z6787 u80 80),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3386⟩,⟨⟨Z901,Z4704,Z901,Z901⟩,⟨(R u4 Z1831 4),(R (R Z5773 u48 48) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3914,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,Z5302,Z1160,Z1160⟩,⟨(R Z2080 u103 103),Z6214,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2930 121),(R (R Z7731 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4346,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1341,(R (R (R Z5521 u29 29) u93 93) u103 103),Z1341,Z1341⟩,⟨Z2278,Z6510,Z2278,Z2278⟩,(R u116 Z3098 116)⟩,⟨⟨(R u78 Z687 78),(R Z4550 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1597,(R (R Z5653 u103 103) u106 106),Z1597,Z1597⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6940 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩,⟨⟨Z961,Z5093,Z961,Z961⟩,⟨(R u53 Z1885 53),(R Z5821 u48 48),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2753,Z2753⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5100,Z969,Z969⟩,⟨(R u117 Z1914 117),Z5831,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,Z4142,Z175,Z175⟩,⟨Z1165,(R (R (R Z5329 u29 29) u93 93) u103 103),Z1165,Z1165⟩,⟨(R u57 Z2089 57),(R Z6234 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R (R Z5526 u29 29) u93 93),Z1349,Z1349⟩,⟨(R Z2291 u106 106),(R (R Z6531 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z4564 u48 48) u106 106),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5670 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5131 u48 48),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨Z2805,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4200 u29 29) u93 93),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1213 96),(R (R Z5375 u48 48) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2159,(R Z6326 u80 80),Z2159,Z2159⟩,⟨(R u57 Z2952 57),(R (R Z7829 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4398 u29 29) u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1388,(R (R (R Z5542 u29 29) u93 93) u106 106),Z1388,Z1388⟩,⟨Z2348,(R (R Z6628 u64 64) u128 128),Z2348,Z2348⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4610,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1726,(R Z5721 u103 103),Z1726,Z1726⟩,⟨Z2658,(R (R Z7117 u64 64) u128 128),Z2658,Z2658⟩,Z3553⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R (R Z5223 u29 29) u93 93),Z1090,Z1090⟩,⟨Z1982,Z6078,Z1982,Z1982⟩,⟨(R u117 Z2845 117),Z7619,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4266,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R (R Z6400 u64 64) u128 128),Z2220,Z2220⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z557 4),(R Z4486 u48 48),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),(R (R Z5560 u29 29) u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,(R (R Z6697 u64 64) u128 128),Z2401,Z2401⟩,Z3355⟩,⟨⟨(R u65 Z849 65),(R Z4666 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R (R Z5754 u48 48) u106 106),Z1799,Z1799⟩,⟨(R u116 Z2715 116),(R (R Z7237 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3876,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1128 u94 94),(R Z5268 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2056 u48 48),(R (R Z6168 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2909 u128 128),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4314 u29 29) u93 93),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,Z5473,Z1316,Z1316⟩,⟨Z2242,Z6468,Z2242,Z2242⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u29 29),(R (R Z4526 u48 48) u103 103),(R (R (R Z622 u14 14) u15 15) u29 29),(R (R (R Z622 u14 14) u15 15) u29 29)⟩,⟨Z1553,(R (R Z5576 u29 29) u93 93),Z1553,Z1553⟩,⟨(R Z2448 u103 103),(R (R Z6838 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3417⟩,⟨⟨Z914,Z4730,Z914,Z914⟩,⟨(R u68 Z1853 68),(R Z5789 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7358 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5105 u29 29) u93 93) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1929,(R Z5841 u48 48),Z1929,Z1929⟩,⟨(R u53 Z2762 53),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4154,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1176,(R (R (R Z5333 u29 29) u48 48) u93 93),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z6258,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),(R (R Z7781 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4376 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R (R Z5530 u29 29) u93 93),Z1363,Z1363⟩,⟨Z2299,(R Z6550 u94 94),Z2299,Z2299⟩,Z3158⟩,⟨⟨(R u79 Z743 79),(R Z4581 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5685,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2585,(R (R Z7021 u64 64) u128 128),Z2585,Z2585⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R Z5141 u48 48) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨(R u53 Z2809 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4212 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1222 96),(R Z5381 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,(R Z6340 u80 80),Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z7843,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4408 u29 29) u93 93),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1392,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1392,Z1392⟩,⟨Z2365,(R (R Z6650 u64 64) u128 128),Z2365,Z2365⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4620,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1736,(R Z5728 u103 103),Z1736,Z1736⟩,⟨(R u116 Z2697 116),(R (R Z7127 u64 64) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R Z5227 u29 29) u93 93),Z1101,Z1101⟩,⟨Z1990,(R Z6110 u80 80),Z1990,Z1990⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7629 u64 64) u128 128),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4275 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R Z5444 u106 106),Z1288,Z1288⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z564 4),Z4496,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1424,(R (R Z5564 u29 29) u93 93),Z1424,Z1424⟩,⟨Z2418,(R (R Z6708 u64 64) u128 128),Z2418,Z2418⟩,Z3375⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨Z1815,(R Z5764 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2721 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,Z5284,Z1137,Z1137⟩,⟨Z2071,Z6184,Z2071,Z2071⟩,⟨(R u57 Z2921 57),(R (R Z7717 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,(R Z4326 u103 103),Z387,Z387⟩,⟨Z1330,Z5478,Z1330,Z1330⟩,⟨(R Z2264 u48 48),(R (R Z6489 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4536 u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1584 96),(R (R Z5580 u29 29) u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2491,(R (R Z6877 u64 64) u128 128),Z2491,Z2491⟩,Z3424⟩,⟨⟨Z935,Z5072,Z935,Z935⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5801 u48 48),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2745 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R Z5109 u29 29) u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z5848 u48 48),Z1937,Z1937⟩,⟨(R u117 Z2782 117),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4172,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R (R Z5338 u29 29) u93 93),Z1180,Z1180⟩,⟨Z2138,(R (R Z6290 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u121 Z2944 121),(R (R Z7793 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4384 u29 29) u93 93) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1373,Z1373⟩,⟨Z2321,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2321,Z2321⟩,Z3183⟩,⟨⟨(R u79 Z747 79),Z4590,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1692 65),Z5703,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R (R Z7033 u64 64) u128 128),Z2611,Z2611⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z5171,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R (R Z6026 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R (R Z7563 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z277,Z4232,Z277,Z277⟩,⟨(R u96 Z1228 96),Z5410,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,(R u121 Z2977 121)⟩,⟨⟨Z535,(R (R Z4416 u29 29) u93 93),Z535,Z535⟩,⟨Z1398,(R (R (R Z5550 u29 29) u93 93) u106 106),Z1398,Z1398⟩,⟨Z2382,Z6658,Z2382,Z2382⟩,Z3317⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4632,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1762 u106 106),(R (R Z5733 u48 48) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2701 116),(R (R Z7157 u64 64) u128 128),(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,(R (R Z5231 u29 29) u93 93),Z1115,Z1115⟩,⟨Z2002,(R Z6130 u94 94),Z2002,Z2002⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4286 u48 48),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1296,(R Z5456 u103 103),Z1296,Z1296⟩,⟨Z2234,Z6434,Z2234,Z2234⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z581 68),Z4508,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),(R (R (R Z5568 u29 29) u48 48) u93 93),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u79 Z2431 79),(R (R Z6763 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3382⟩,⟨⟨Z895,Z4688,Z895,Z895⟩,⟨(R u4 Z1822 4),(R (R Z5769 u48 48) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,(R Z5296 u48 48),Z1156,Z1156⟩,⟨(R Z2077 u103 103),Z6208,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2927 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4338,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5493 u48 48),Z1338,Z1338⟩,⟨Z2274,(R Z6494 u94 94),Z2274,Z2274⟩,(R u116 Z3092 116)⟩,⟨⟨(R u79 Z640 79),(R Z4546 u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1588 96),(R (R Z5584 u29 29) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3430⟩,⟨⟨Z954,Z5090,Z954,Z954⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z7419 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z5113 u29 29) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1944,Z5856,Z1944,Z1944⟩,⟨(R u117 Z2786 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z225,Z4184,Z225,Z225⟩,⟨(R Z1203 u32 32),Z5362,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2149,(R Z6302 u80 80),Z2149,Z2149⟩,⟨(R u57 Z2948 57),(R (R Z7816 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4392 u29 29) u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1384,(R (R (R Z5538 u29 29) u93 93) u103 103),Z1384,Z1384⟩,⟨Z2344,(R (R Z6597 u64 64) u128 128),Z2344,Z2344⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u79 Z751 79),Z4600,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1703 65),(R (R Z5713 u103 103) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2639,Z2639⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1081,Z5189,Z1081,Z1081⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u117 Z2833 117),(R Z7589 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4248,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1251 57),(R (R Z5423 u29 29) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2215,Z6372,Z2215,Z2215⟩,Z2999⟩,⟨⟨(R u4 Z548 4),(R Z4470 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),(R (R Z5555 u29 29) u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2389 78),Z6674,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3341⟩,⟨⟨(R u1 Z819 1),Z4644,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R Z5740 u103 103),Z1773,Z1773⟩,⟨(R u116 Z2709 116),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R Z5248 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u116 Z2897 116),(R (R Z7677 u64 64) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u4 Z353 4),Z4296,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5463 u103 103),Z1305,Z1305⟩,⟨Z2238,(R (R Z6447 u64 64) u128 128),Z2238,Z2238⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z595 u80 80),(R Z4518 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1439 96),(R (R Z5572 u29 29) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2439,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2439,Z2439⟩,Z3390⟩,⟨⟨Z903,Z4706,Z903,Z903⟩,⟨(R u4 Z1833 4),(R Z5781 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4122,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,Z5312,Z1161,Z1161⟩,⟨(R Z2081 u103 103),Z6218,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2931 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4352,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1342,(R (R (R Z5522 u29 29) u93 93) u106 106),Z1342,Z1342⟩,⟨Z2285,Z6514,Z2285,Z2285⟩,(R Z3101 u128 128)⟩,⟨⟨(R u78 Z696 78),(R Z4554 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1598 79),(R Z5661 u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6942 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩,⟨⟨Z964,Z5094,Z964,Z964⟩,⟨(R u53 Z1891 53),(R Z5822 u48 48),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),(R Z7440 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z5101,Z970,Z970⟩,⟨(R u117 Z1917 117),Z5833,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),(R Z7463 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4146 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R (R (R Z5330 u29 29) u93 93) u106 106),Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z6242,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4367,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5527 u29 29) u93 93),Z1353,Z1353⟩,⟨(R Z2292 u106 106),(R (R Z6532 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4566 u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5678,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2560,(R (R Z6991 u64 64) u128 128),Z2560,Z2560⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z5134,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨Z2806,(R (R Z7538 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),Z4206,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R Z5376 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2161,(R Z6329 u80 80),Z2161,Z2161⟩,⟨(R u57 Z2953 57),(R (R Z7831 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4400 u29 29) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1389,(R (R (R Z5543 u29 29) u93 93) u106 106),Z1389,Z1389⟩,⟨Z2353,Z6634,Z2353,Z2353⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4614,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1729,(R Z5723 u103 103),Z1729,Z1729⟩,⟨Z2665,Z7120,Z2665,Z2665⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R (R Z5224 u29 29) u93 93) u103 103),Z1093,Z1093⟩,⟨Z1984,Z6092,Z1984,Z1984⟩,⟨(R u117 Z2847 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4270 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1276 121),(R (R Z5428 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6402,Z2222,Z2222⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z560 4),(R Z4488 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1421 96),(R (R Z5561 u29 29) u93 93),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2412,(R (R Z6698 u64 64) u128 128),Z2412,Z2412⟩,Z3357⟩,⟨⟨(R u65 Z851 65),(R Z4668 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5757 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2716 116),Z7244,(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R Z5269 u106 106),Z1129,Z1129⟩,⟨Z2067,(R Z6174 u80 80),Z2067,Z2067⟩,⟨(R u57 Z2914 57),Z7707,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4316 u29 29) u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R Z5474 u48 48),Z1317,Z1317⟩,⟨Z2245,Z6470,Z2245,Z2245⟩,Z3052⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R Z4530 u103 103),(R (R (R Z623 u14 14) u15 15) u29 29),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨Z1571,(R (R Z5577 u29 29) u93 93),Z1571,Z1571⟩,⟨Z2481,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2481,Z2481⟩,Z3418⟩,⟨⟨Z916,Z4732,Z916,Z916⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5794,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2742 117),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5106 u29 29) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,(R Z5842 u48 48),Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R Z7479 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4158,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R (R Z5334 u29 29) u93 93),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6270,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R (R (R Z4378 u29 29) u93 93) u103 103),Z436,Z436⟩,⟨Z1367,(R (R Z5531 u29 29) u93 93),Z1367,Z1367⟩,⟨Z2316,(R Z6554 u94 94),Z2316,Z2316⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z744 79),(R Z4583 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,Z5686,Z1659,Z1659⟩,⟨(R u116 Z2600 116),Z7023,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5145 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u53 Z2810 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4216 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1223 96),(R Z5390 u48 48),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2973 121),(R (R Z7845 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4410 u29 29) u93 93),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1393,(R (R (R Z5547 u29 29) u93 93) u106 106),Z1393,Z1393⟩,⟨Z2376,(R (R Z6652 u64 64) u128 128),Z2376,Z2376⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4622 u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1744,(R Z5730 u103 103),Z1744,Z1744⟩,⟨(R u116 Z2698 116),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R (R (R Z5228 u29 29) u48 48) u93 93),Z1103,Z1103⟩,⟨Z1995,Z6114,Z1995,Z1995⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7631 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4278,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1290,Z5453,Z1290,Z1290⟩,⟨Z2228,Z6424,Z2228,Z2228⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z566 4),Z4502,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),(R (R Z5565 u29 29) u93 93),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z6730 u64 64) u128 128),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3376⟩,⟨⟨Z882,Z4678,Z882,Z882⟩,⟨(R Z1816 u103 103),(R Z5765 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5285 u48 48),Z1146,Z1146⟩,⟨Z2072,Z6188,Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z7719,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4328 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),Z5484,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2267 u48 48),(R (R Z6490 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3076 u52 52)⟩,⟨⟨(R u78 Z632 78),(R Z4538 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5581 u29 29) u93 93),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R Z2501 u128 128),Z6878,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3425⟩,⟨⟨Z938,(R (R Z5074 u29 29) u93 93),Z938,Z938⟩,⟨(R u68 Z1862 68),Z5810,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z7392,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z5110 u29 29) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,(R Z5849 u48 48),Z1939,Z1939⟩,⟨(R u117 Z2783 117),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4174,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R (R Z5339 u29 29) u93 93),Z1181,Z1181⟩,⟨Z2140,(R (R Z6292 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u121 Z2945 121),(R (R Z7795 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,(R (R Z4386 u29 29) u93 93),Z464,Z464⟩,⟨Z1375,(R (R (R (R Z5535 u29 29) u48 48) u93 93) u103 103),Z1375,Z1375⟩,⟨Z2322,Z6578,Z2322,Z2322⟩,(R Z3205 u128 128)⟩,⟨⟨(R u79 Z748 79),Z4592,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1694 65),Z5707,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z7035 u64 64) u128 128),Z2613,Z2613⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u93 93),(R Z5176 u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1969,(R (R Z6028 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,Z4236,Z281,Z281⟩,⟨Z1231,(R (R Z5419 u29 29) u93 93),Z1231,Z1231⟩,⟨Z2208,(R Z6362 u94 94),Z2208,Z2208⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z538 79),(R (R Z4418 u29 29) u93 93),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1403,(R (R Z5551 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u78 Z2383 78),(R (R Z6670 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3331⟩,⟨⟨Z811,Z4634,Z811,Z811⟩,⟨(R Z1763 u106 106),(R (R Z5734 u48 48) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2703 116),(R (R Z7162 u64 64) u128 128),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1118,(R (R Z5232 u29 29) u93 93),Z1118,Z1118⟩,⟨Z2003,Z6134,Z2003,Z2003⟩,⟨(R u116 Z2891 116),(R (R Z7666 u64 64) u128 128),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4288 u48 48),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R (R Z5457 u48 48) u103 103),Z1299,Z1299⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z586 68),Z4510,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),(R (R (R Z5569 u29 29) u48 48) u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2433,(R (R Z6778 u64 64) u128 128),Z2433,Z2433⟩,Z3384⟩,⟨⟨Z897,Z4698,Z897,Z897⟩,⟨(R u4 Z1825 4),(R (R Z5770 u48 48) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z7287,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,Z5298,Z1157,Z1157⟩,⟨(R Z2078 u103 103),Z6209,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2928 57),Z7727,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4340,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1339 u94 94),Z5498,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2275,Z6502,Z2275,Z2275⟩,(R u116 Z3093 116)⟩,⟨⟨(R u78 Z683 78),(R Z4547 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5585 u29 29) u93 93),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3441⟩,⟨⟨Z956,(R Z5091 u103 103),Z956,Z956⟩,⟨(R u53 Z1874 53),(R Z5818 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z5114 u29 29) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z5871,Z1945,Z1945⟩,⟨(R u117 Z2787 117),(R Z7512 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,Z4186,Z228,Z228⟩,⟨(R Z1207 u32 32),(R (R Z5363 u103 103) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,(R Z6306 u80 80),Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z7819,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4393 u29 29) u48 48) u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1385,(R (R (R Z5539 u29 29) u93 93) u103 103),Z1385,Z1385⟩,⟨Z2345,(R (R Z6598 u64 64) u128 128),Z2345,Z2345⟩,Z3211⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4602,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1706,(R (R Z5715 u103 103) u106 106),Z1706,Z1706⟩,⟨(R u116 Z2645 116),(R (R Z7094 u64 64) u128 128),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1084,Z5192,Z1084,Z1084⟩,⟨Z1974,Z6052,Z1974,Z1974⟩,⟨(R u117 Z2834 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4250,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1256 u29 29),(R (R (R Z5424 u29 29) u48 48) u93 93),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2216,Z6378,Z2216,Z2216⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z551 4),(R Z4472 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1417 u32 32),(R (R Z5557 u29 29) u93 93),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u78 Z2390 78),Z6678,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3351⟩,⟨⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5744 u103 103),Z1782,Z1782⟩,⟨(R u116 Z2710 116),(R Z7205 u94 94),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,(R Z5260 u103 103),Z1125,Z1125⟩,⟨Z2040,Z6154,Z2040,Z2040⟩,⟨(R u116 Z2898 116),(R (R Z7681 u64 64) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R Z5464 u106 106),Z1310,Z1310⟩,⟨Z2239,(R (R Z6448 u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z3038 121)⟩,⟨⟨Z599,(R Z4520 u103 103),Z599,Z599⟩,⟨Z1444,(R (R Z5573 u29 29) u93 93),Z1444,Z1444⟩,⟨(R u79 Z2440 79),(R (R Z6805 u64 64) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3412⟩,⟨⟨Z908,Z4718,Z908,Z908⟩,⟨(R u4 Z1836 4),(R Z5784 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4126,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,(R (R Z5313 u29 29) u93 93),Z1162,Z1162⟩,⟨Z2082,Z6222,Z2082,Z2082⟩,⟨(R u121 Z2932 121),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4354,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1343,(R (R Z5523 u29 29) u93 93),Z1343,Z1343⟩,⟨Z2287,Z6524,Z2287,Z2287⟩,Z3105⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4556 u106 106),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u79 Z1599 79),(R Z5662 u103 103),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩,⟨⟨Z966,(R Z5095 u48 48),Z966,Z966⟩,⟨(R u117 Z1903 117),Z5825,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29016 ok29016)
