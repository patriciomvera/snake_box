import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s17305 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022405086275698708) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 1044956072177893432) (lf 1450033) (lf 1450033)) (lf 14564384979) (lf 3227913)) (node (node (lf 9731956877) (lf 124809335144496) (lf 9731956877) (lf 9731956877)) (lf 1107989974287270038) (lf 1013430876934635680) (lf 3408231)) (node (node (lf 102264984453258) (lf 7231817309306648477710) (lf 102264984453258) (lf 102264984453258)) (lf 8338874188302428700867) (lf 893005) (lf 131955086458956)) (node (node (lf 12416589993) (lf 14765178902) (lf 12416589993) (lf 12416589993)) (lf 130306960629901) (lf 16712114357) (lf 9150548933142830039098))) (node (node (node (lf 1253521) (lf 1022435872735952918) (lf 1253521) (lf 1253521)) (node (lf 1482931) (lf 14765555780) (lf 1482931) (lf 1482931)) (lf 8120967257) (lf 3309861)) (node (node (lf 12013707411) (lf 1022431477373730878) (lf 12013707411) (lf 12013707411)) (lf 11584834534455804051498) (lf 9076870068535266394310) (lf 3424627)) (node (node (lf 15033704592) (lf 104463134605326) (lf 15033704592) (lf 15033704592)) (lf 127008023109831) (lf 7449927759) (lf 139654889193596)) (node (node (lf 26941055131685) (lf 7969930273233320935450) (lf 26941055131685) (lf 26941055131685)) (lf 14027448519) (lf 16577781975) (lf 136354877866086))) (node (node (node (lf 13624270987) (lf 1022424878290599968) (lf 13624270987) (lf 13624270987)) (lf 31339638464533) (lf 23220273178) (lf 3457357)) (node (node (lf 14429659287) (lf 124809335472216) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 1117024664621465800) (lf 3539325)) (node (node (lf 94569275629730) (lf 96766955749396) (lf 94569275629730) (lf 94569275629730)) (lf 14027399367) (lf 13577312605488510992464) (lf 138550143057966)) (node (node (lf 103915728511117) (lf 14765260832) (lf 103915728511117) (lf 103915728511117)) (lf 101553901283135817486237712) (lf 1121531563521933496) (lf 9150621006130030886998))) (node (node (node (lf 95667176464522) (lf 124809335046180) (lf 95667176464522) (lf 95667176464522)) (lf 12416606375) (lf 139653010866382) (lf 3359067)) (node (node (lf 12416393367) (lf 7674638245168773726220) (lf 12416393367) (lf 12416393367)) (lf 69823216705583) (lf 1941675) (lf 113262180548666)) (node (node (lf 3288670247) (lf 7010483406417541988374) (lf 3288670247) (lf 3288670247)) (lf 13893197963) (lf 2056437) (lf 113261777895476)) (node (node (lf 34637904994319) (lf 14765309990) (lf 34637904994319) (lf 34637904994319)) (lf 8855378520966094717072) (lf 1139548161054572732) (lf 1022435872064864268)))) (node (node (node (node (lf 1204363) (lf 1022418280415428628) (lf 1204363) (lf 1204363)) (node (lf 11216124826914660876304) (lf 990899682778054716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14564384919) (lf 3195149)) (node (node (lf 10805715085) (lf 1022420481854636088) (lf 10805715085) (lf 10805715085)) (lf 1515577) (lf 7046996005) (lf 3309929)) (node (node (lf 2214780943) (lf 6493974567954688507918) (lf 2214780943) (lf 2214780943)) (lf 630853) (lf 7315497005) (lf 126457662455886)) (node (node (lf 3959791659) (lf 7674566195271317061658) (lf 3959791659) (lf 3959791659)) (lf 8707854109071898132620) (lf 8121147495) (lf 139651667968076))) (node (node (node (lf 1646745) (lf 1022405086678351898) (lf 1646745) (lf 1646745)) (node (lf 1532083) (lf 14765719640) (lf 1532083) (lf 1532083)) (lf 136903762043081) (lf 3309873)) (node (node (lf 14161207443) (lf 124809335308356) (lf 14161207443) (lf 14161207443)) (lf 105016045559987) (lf 7584161895) (lf 3408249)) (node (node (lf 2617548835) (lf 990906276760911886) (lf 2617548835) (lf 2617548835)) (lf 1035945575865450695) (lf 16175194343) (lf 117659287601196)) (node (node (lf 33538393350157) (lf 127553684439066) (lf 33538393350157) (lf 33538393350157)) (lf 14027448463) (lf 66527500640313) (lf 138554572243056))) (node (node (node (lf 1155085) (lf 124809335013408) (lf 1155085) (lf 1155085)) (lf 103915996995749) (lf 15034196172) (lf 3490127)) (node (node (lf 1677910037) (lf 127558584336488) (lf 1677910037) (lf 1677910037)) (lf 68723570810925) (lf 9150666052579047833768) (lf 3441023)) (node (node (lf 1368103) (lf 990896381558767636) (lf 1368103) (lf 1368103)) (lf 14564270277) (lf 132507191877809) (lf 8486430111093989425198)) (node (node (lf 130304812884133) (lf 101166076067876) (lf 130304812884133) (lf 130304812884133)) (lf 132505178595533) (lf 1121530463204868280) (lf 9298276032309361573990))) (node (node (node (lf 113261375774858) (lf 1022413883576811558) (lf 113261375774858) (lf 113261375774858)) (lf 16577454265) (lf 193520556769360) (lf 3490139)) (node (node (lf 14563877013) (lf 5534689832924518449166) (lf 14563877013) (lf 14563877013)) (lf 17114325179) (lf 1958059) (lf 1671244)) (node (node (lf 3825541157) (lf 87970996813846) (lf 3825541157) (lf 3825541157)) (lf 12249124497688531386436) (lf 2056439) (lf 113262180548666)) (node (node (lf 97318524477583) (lf 990896383437815856) (lf 97318524477583) (lf 97318524477583)) (lf 14430134467) (lf 210015244697710) (lf 16845471756)))) (node (node (node (node (lf 1597587) (lf 124809334915092) (lf 1597587) (lf 1597587)) (node (lf 132503030833297) (lf 990910677894496316) (lf 132503030833297) (lf 132503030833297)) (lf 16577650887) (lf 3277077)) (node (node (lf 14027071633) (lf 1044959920468590648) (lf 14027071633) (lf 14027071633)) (lf 11511308765289616048152) (lf 1892455) (lf 3285391)) (node (node (lf 4228079639) (lf 990879888481452046) (lf 4228079639) (lf 4228079639)) (lf 13691846853) (lf 16980484301) (lf 126458199326806)) (node (node (lf 11611234443) (lf 990888685379911706) (lf 11611234443) (lf 11611234443)) (lf 44535523106831) (lf 7986798679) (lf 138552290541646))) (node (node (node (lf 1006739467) (lf 1022435873004388378) (lf 1006739467) (lf 1006739467)) (lf 12550824083) (lf 1117015867454570696) (lf 3506491)) (node (node (lf 1220629) (lf 1022435875957178438) (lf 1220629) (lf 1220629)) (lf 103916399648923) (lf 8121032777) (lf 3187075)) (node (node (lf 12013838499) (lf 5682272796012252938260) (lf 12013838499) (lf 12013838499)) (lf 5973286983) (lf 17114718439) (lf 7600896323561772761134)) (node (node (lf 103915728511147) (lf 7674638256163890004000) (lf 103915728511147) (lf 103915728511147)) (lf 16040714383) (lf 1693419987324829752) (lf 8486466156383682871372))) (node (node (node (lf 112711552835723) (lf 1022408385884373028) (lf 112711552835723) (lf 112711552835723)) (lf 134702591025301) (lf 15101255887) (lf 3342673)) (node (node (lf 2214797333) (lf 5903597691702104670220) (lf 2214797333) (lf 2214797333)) (lf 139100905971885) (lf 909387) (lf 1409068)) (node (node (lf 1324114368627277863) (lf 127553281785876) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 15638143177) (lf 1085498367919587504) (lf 8855401021365870575662)) (node (node (lf 8707709976289488486564) (lf 108862657576996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123709085556937) (lf 25502392428) (lf 1022405085738827788))) (node (node (node (lf 3288473615) (lf 1022435873809694758) (lf 3288473615) (lf 3288473615)) (lf 12819259543) (lf 15101304993) (lf 3408225)) (node (node (lf 7969822190145161576596) (lf 5682272792713718054926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1597507) (lf 2056363) (lf 1884262)) (node (node (lf 7046897705) (lf 96767089967126) (lf 7046897705) (lf 7046897705)) (lf 121509793849485) (lf 2056419) (lf 138550948364346)) (node (node (lf 131403519221903) (lf 108863462883376) (lf 131403519221903) (lf 131403519221903)) (lf 22817734724) (lf 1720444884563640382) (lf 1022408384407977998)))) (node (node (node (node (lf 335889) (lf 1022401787874983958) (lf 335889) (lf 335889)) (node (lf 1080961229026295952) (lf 990906279982137406) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1777753) (lf 3211553)) (node (node (lf 1812111379) (lf 1022425979681292348) (lf 1812111379) (lf 1812111379)) (lf 136901614280873) (lf 131407277777095) (lf 3457393)) (node (node (lf 1297089471455625232) (lf 96766553096206) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 12027736546106405347394) (lf 8523751535) (lf 131956428636256)) (node (node (lf 12550758563) (lf 104463939911706) (lf 12550758563) (lf 12550758563)) (lf 12322920481182758551566) (lf 2040055) (lf 131956428636256))) (node (node (node (lf 11476770955) (lf 1022407286104293408) (lf 11476770955) (lf 11476770955)) (lf 31339638579221) (lf 9150593986187843141784) (lf 3162439)) (node (node (lf 12080816274) (lf 124809335406672) (lf 12080816274) (lf 12080816274)) (lf 9224227824150620029082) (lf 132506789404873) (lf 3416479)) (node (node (lf 3557138469) (lf 5903651739295679725588) (lf 3557138469) (lf 3557138469)) (lf 5973352521) (lf 17114718383) (lf 9297996778346138517550)) (node (node (lf 103915460059277) (lf 104464342564896) (lf 103915460059277) (lf 103915460059277)) (lf 62127843434573) (lf 136905641238713) (lf 8855401038958056620110))) (node (node (node (lf 112161729937549) (lf 1130506871569350692) (lf 112161729937549) (lf 112161729937549)) (lf 9002839869819446395028) (lf 139653010866382) (lf 3424599)) (node (node (lf 5972959257) (lf 6493974566855176880140) (lf 5972959257) (lf 5972959257)) (lf 138551150198956) (lf 1958125) (lf 102266661453876)) (node (node (lf 15503581351) (lf 7674539171474529533974) (lf 15503581351) (lf 15503581351)) (lf 13893214411) (lf 1085497268139327664) (lf 9298194936729743179822)) (node (node (lf 8707709976289488437388) (lf 96768163708966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 132506252353737) (lf 139104664395965) (lf 1022420478901846028))) (node (node (node (lf 5435957261) (lf 1022418282294476848) (lf 5435957261) (lf 5435957261)) (lf 16577454231) (lf 123709890961617) (lf 3391845)) (node (node (lf 10403070090) (lf 990874390923231246) (lf 10403070090) (lf 10403070090)) (lf 14161584323) (lf 8389533805) (lf 2080894)) (node (node (lf 15637749927) (lf 990899680227917846) (lf 15637749927) (lf 15637749927)) (lf 121510062301325) (lf 1859763) (lf 9150512904345811009594)) (node (node (lf 8781505959783715651750) (lf 127555160834096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48934106488855) (lf 3514795) (lf 124809334865934))))) (node (node (node (node (node (lf 548875) (lf 1022407285298987028) (lf 548875) (lf 548875)) (node (lf 62125695688749) (lf 14765457464) (lf 62125695688749) (lf 62125695688749)) (lf 119311441748119) (lf 3260681)) (node (node (lf 10805715087) (lf 1044959919931719728) (lf 10805715087) (lf 10805715087)) (lf 1107986675349635222) (lf 1892579) (lf 3424615)) (node (node (lf 2214813719) (lf 7674539167076483022862) (lf 2214813719) (lf 2214813719)) (lf 1613893) (lf 892973) (lf 136353133035596)) (node (node (lf 15637815465) (lf 127553416003606) (lf 15637815465) (lf 15637815465)) (lf 8707854109071898132676) (lf 16980549813) (lf 9298122885732774887482))) (node (node (node (lf 1384593) (lf 124809334931478) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 14765572166) (lf 12550840499) (lf 12550840499)) (lf 8120901657) (lf 3162407)) (node (node (lf 14161191059) (lf 1044959920871243838) (lf 14161191059) (lf 14161191059)) (lf 11584834534455804051482) (lf 9076870068535266394278) (lf 3506547)) (node (node (lf 123156108083344) (lf 990899679691046926) (lf 123156108083344) (lf 123156108083344)) (lf 963883583378350274) (lf 8523735119) (lf 98967589650476)) (node (node (lf 26941055131661) (lf 114359544709146) (lf 26941055131661) (lf 26941055131661)) (lf 131405666967751) (lf 2023655) (lf 138553901154406))) (node (node (node (lf 11476885643) (lf 1022425977802244128) (lf 11476885643) (lf 11476885643)) (lf 33538661720085) (lf 23220273178) (lf 3490125)) (node (node (lf 14429642899) (lf 1044959922616074328) (lf 14429642899) (lf 14429642899)) (lf 33539064504365) (lf 1117024664621465768) (lf 3359103)) (node (node (lf 98967322140834) (lf 101165002326036) (lf 98967322140834) (lf 98967322140834)) (lf 14564270279) (lf 13577312605488510992432) (lf 139649654702126)) (node (node (lf 130304812916909) (lf 127554087092256) (lf 130304812916909) (lf 130304812916909)) (lf 101553901350691461298454544) (lf 1121531563521802424) (lf 9372026971011221946454))) (node (node (node (lf 113259362508938) (lf 1044959919126413348) (lf 113259362508938) (lf 113259362508938)) (lf 12416606359) (lf 17047404750) (lf 3391835)) (node (node (lf 14563877015) (lf 96766418878476) (lf 14563877015) (lf 14563877015)) (lf 8523341883) (lf 1958115) (lf 117660227125306)) (node (node (lf 3825541159) (lf 7231844335302459260950) (lf 3825541159) (lf 3825541159)) (lf 927853687049044106) (lf 2007267) (lf 131953475846196)) (node (node (lf 34637770711055) (lf 101166881374256) (lf 34637770711055) (lf 34637770711055)) (lf 8855446076609906966672) (lf 1139548160517701820) (lf 124809334849548)))) (node (node (node (node (lf 1335435) (lf 1022420479438716948) (lf 1335435) (lf 1335435)) (node (lf 132503030849709) (lf 107764756545596) (lf 132503030849709) (lf 132503030849709)) (lf 119311441649815) (lf 3244301)) (node (node (lf 11879456909) (lf 1022431476971077688) (lf 11879456909) (lf 11879456909)) (lf 1405154423310975000) (lf 195720318353476) (lf 3359083)) (node (node (lf 4228128791) (lf 7010483402019495477262) (lf 4228128791) (lf 4228128791)) (lf 112163609419970) (lf 16980517101) (lf 131955220676686)) (node (node (lf 3959808043) (lf 990879889286758426) (lf 3959808043) (lf 3959808043)) (lf 8707854107422429315212) (lf 8121147479) (lf 126457662455886))) (node (node (node (lf 1646761) (lf 1022407285701640218) (lf 1646761) (lf 1646761)) (node (lf 1466531) (lf 15571058792) (lf 1466531) (lf 1466531)) (lf 136903762043033) (lf 3227961)) (node (node (lf 12013756563) (lf 15235317828) (lf 12013756563) (lf 12013756563)) (lf 105016045559979) (lf 8121032807) (lf 3424633)) (node (node (lf 2885984291) (lf 990910674807488526) (lf 2885984291) (lf 2885984291)) (lf 1035945575865442498) (lf 17114734831) (lf 138550008840236)) (node (node (lf 59926672416781) (lf 90170691190816) (lf 59926672416781) (lf 59926672416781)) (lf 131405666967695) (lf 1693419988264484952) (lf 139654083887216))) (node (node (node (lf 1206988890464952330) (lf 1044959918857977888) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 103916265447589) (lf 16913268957) (lf 3211601)) (node (node (lf 2214797335) (lf 1859804) (lf 2214797335) (lf 2214797335)) (lf 103916399665325) (lf 1117024664621220008) (lf 3473791)) (node (node (lf 1324083581899038754) (lf 107762072190996) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 15638012101) (lf 132507057660081) (lf 8855364992568851546158)) (node (node (lf 130303739076749) (lf 990895283120865316) (lf 130303739076749) (lf 130303739076749)) (lf 132505178595529) (lf 2072827) (lf 1022395190134030348))) (node (node (node (lf 1187857) (lf 1022418281623388198) (lf 1187857) (lf 1187857)) (lf 12416508055) (lf 193520556769312) (lf 3539291)) (node (node (lf 12416458905) (lf 5682263785514463297550) (lf 12416458905) (lf 12416458905)) (lf 140200551866543) (lf 1859787) (lf 1687630)) (node (node (lf 7046766629) (lf 6789149499130388987926) (lf 7046766629) (lf 7046766629)) (lf 12249124496039062568972) (lf 2023651) (lf 117660227125306)) (node (node (lf 131403519221927) (lf 104465416306736) (lf 131403519221927) (lf 131403519221927)) (lf 14430134419) (lf 1720444884563640382) (lf 1022399588314824718)))) (node (node (node (node (lf 1597603) (lf 1044959918052671508) (lf 1597603) (lf 1597603)) (node (lf 797232803100295312) (lf 118759872987196) (lf 797232803100295312) (lf 797232803100295312)) (lf 14430036119) (lf 3293461)) (node (node (lf 14027202705) (lf 15235219512) (lf 14027202705) (lf 14027202705)) (lf 16711622837) (lf 57731273252903) (lf 3375473)) (node (node (lf 4228079631) (lf 87970459942926) (lf 4228079631) (lf 4228079631)) (lf 1630279) (lf 16980484269) (lf 131955757547606)) (node (node (lf 11745452195) (lf 96767358402586) (lf 11745452195) (lf 11745452195)) (lf 43435743043599) (lf 17114800375) (lf 139651802185806))) (node (node (node (lf 1812045835) (lf 124809334964250) (lf 1812045835) (lf 1812045835)) (lf 1482805) (lf 1008925627905540248) (lf 3522875)) (node (node (lf 1243022086067363858) (lf 124809335324742) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 103916399583387) (lf 8121032745) (lf 3219847)) (node (node (lf 11476983971) (lf 5903633724897170210836) (lf 11476983971) (lf 11476983971)) (lf 7047028807) (lf 16040911055) (lf 7896044228741662457902)) (node (node (lf 97318390292621) (lf 96767761055776) (lf 97318390292621) (lf 97318390292621)) (lf 8781587041621250719886) (lf 136905775456473) (lf 9371909871923351961676))) (node (node (node (lf 112711552868493) (lf 1022413883442593828) (lf 112711552868493) (lf 112711552868493)) (lf 6936804533563976614036) (lf 17114603735) (lf 3375445)) (node (node (lf 3825410069) (lf 6493893502061884063756) (lf 3825410069) (lf 3825410069)) (lf 103916332548268) (lf 909355) (lf 126455380754476)) (node (node (lf 11745419427) (lf 5903651740395191353366) (lf 11745419427) (lf 11745419427)) (lf 5302231115) (lf 8892402629997261095088) (lf 9150548926545760272430)) (node (node (lf 8707655931444491223180) (lf 1044956070835716132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 132505178579145) (lf 208915598770236) (lf 1022407284762116108))) (node (node (node (lf 5435957263) (lf 124809335062566) (lf 5435957263) (lf 5435957263)) (lf 12013854871) (lf 15101272273) (lf 3490145)) (node (node (lf 1269787) (lf 5903633721598635327502) (lf 1269787) (lf 1269787)) (lf 4765294659) (lf 1663147) (lf 1966192)) (node (node (lf 11342766245) (lf 101165136543766) (lf 11342766245) (lf 11342766245)) (lf 121510062301381) (lf 2056403) (lf 139650460008506)) (node (node (lf 105015105904783) (lf 114361021104176) (lf 105015105904783) (lf 105015105904783)) (lf 22817734676) (lf 17114718399) (lf 1022413881966198798)))) (node (node (node (node (lf 598033) (lf 1022405086409916438) (lf 598033) (lf 598033)) (node (lf 1080961228892078224) (lf 14765506622) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510288983) (lf 3244321)) (node (node (lf 3422724115) (lf 1022431477239513148) (lf 3422724115) (lf 3422724115)) (lf 136901614280857) (lf 131407277777063) (lf 3482023)) (node (node (lf 10805772432) (lf 101164599672846) (lf 10805772432) (lf 10805772432)) (lf 12027736550504451858498) (lf 7584211023) (lf 131956831289446)) (node (node (lf 12550758539) (lf 990899680496353306) (lf 12550758539) (lf 12550758539)) (lf 12322920480632667160590) (lf 17114783975) (lf 136354475212896))) (node (node (node (lf 13624254603) (lf 1022408385615937568) (lf 13624254603) (lf 13624254603)) (lf 33538661834773) (lf 1117015867454455960) (lf 3211591)) (node (node (lf 12080840853) (lf 1044959922079203408) (lf 12080840853) (lf 12080840853)) (lf 9224227824150619963546) (lf 136904835915977) (lf 3441021)) (node (node (lf 10773132750418941878306) (lf 990876590349172756) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 7047094345) (lf 16040714415) (lf 113261375242286)) (node (node (lf 103915728511141) (lf 107762877497376) (lf 103915728511141) (lf 103915728511141)) (lf 62128917192783) (lf 136905641107641) (lf 9150548944137946316878))) (node (node (node (lf 5301985295) (lf 1022421580024102948) (lf 5301985295) (lf 5301985295)) (lf 9002857884217955877012) (lf 15034138830) (lf 3490135)) (node (node (lf 5973155865) (lf 7674566187574735667212) (lf 5973155865) (lf 5973155865)) (lf 138551150149804) (lf 1941731) (lf 1474612)) (node (node (lf 1035923583082487970) (lf 990876590483390486) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13758980291) (lf 974899) (lf 9298239972726016966702)) (node (node (lf 1433647) (lf 101166210285606) (lf 1433647) (lf 1433647)) (lf 132506252353681) (lf 139104127525053) (lf 1022421578413490188))) (node (node (node (lf 3288604689) (lf 1022424879364341808) (lf 3288604689) (lf 3288604689)) (lf 16577257623) (lf 123709890961569) (lf 3424613)) (node (node (lf 12483518610) (lf 82472901722126) (lf 12483518610) (lf 12483518610)) (lf 13624729795) (lf 7584194637) (lf 113263388508236)) (node (node (lf 11879653541) (lf 107762206408726) (lf 11879653541) (lf 11879653541)) (lf 130306155323533) (lf 1728691) (lf 9298086856935755857978)) (node (node (lf 8781442908838841073806) (lf 103366441533496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1540295949653041222) (lf 3383707) (lf 1044959917650018318))))) (node (node (node (node (node (lf 286739) (lf 1022408384810631188) (lf 286739) (lf 286739)) (node (lf 11215841098488869093392) (lf 127555697705016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564384967) (lf 3293449)) (node (node (lf 11879456911) (lf 15235153968) (lf 11879456911) (lf 11879456911)) (lf 1107989974287171734) (lf 1859779) (lf 3457383)) (node (node (lf 2214813711) (lf 990876589946519566) (lf 2214813711) (lf 2214813711)) (lf 565315) (lf 8389501005) (lf 139651667968076)) (node (node (lf 15637881001) (lf 7010483408616565243930) (lf 15637881001) (lf 15637881001)) (lf 8117504253868195217548) (lf 2023543) (lf 131955086458956))) (node (node (node (lf 1646737) (lf 1044959918186889238) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 14765654096) (lf 12148170915) (lf 12148170915)) (lf 103972048137830297584074776) (lf 3309863)) (node (node (lf 10403111059) (lf 16845881406) (lf 10403111059) (lf 10403111059)) (lf 11584834534455803985946) (lf 9076870067985174806694) (lf 3252619)) (node (node (lf 123156108083344) (lf 990900779202691086) (lf 123156108083344) (lf 123156108083344)) (lf 1035941177416278210) (lf 8523735087) (lf 102266124582956)) (node (node (lf 33538393350181) (lf 990910675612794906) (lf 33538393350181) (lf 33538393350181)) (lf 114912858267791) (lf 2023639) (lf 139653412798566))) (node (node (node (lf 13624369291) (lf 1022431475360464928) (lf 13624369291) (lf 13624369291)) (lf 103916265447603) (lf 139103322218701) (lf 3440975)) (node (node (lf 117657945956498) (lf 15235481688) (lf 117657945956498) (lf 117657945956498)) (lf 68723570860085) (lf 1080992019110232232) (lf 3383707)) (node (node (lf 98967590576290) (lf 990895282047123476) (lf 98967590576290) (lf 98967590576290)) (lf 15638012103) (lf 13577312605488510795824) (lf 8855355985369596788782)) (node (node (lf 130304007577741) (lf 96768029491236) (lf 130304007577741) (lf 130304007577741)) (lf 101553901350691461164236816) (lf 9187586568371679461560) (lf 9298276023513268551766))) (node (node (node (lf 927837190414786698) (lf 15235055652) (lf 927837190414786698) (lf 927837190414786698)) (lf 12819308711) (lf 1843297) (lf 3440987)) (node (node (lf 10805780629) (lf 103363488743436) (lf 10805780629) (lf 10805780629)) (lf 8523341871) (lf 2056431) (lf 131953878499386)) (node (node (lf 7046766631) (lf 7674566193072293806102) (lf 7046766631) (lf 7046766631)) (lf 1679437) (lf 2007251) (lf 138550545711156)) (node (node (lf 97318524510351) (lf 7010609521500759752752) (lf 97318524510351) (lf 97318524510351)) (lf 8855446076609906933904) (lf 9335178535360133824700) (lf 1044959917515800588)))) (node (node (node (node (lf 1597579) (lf 1022431474555158548) (lf 1597579) (lf 1597579)) (node (lf 132503030849681) (lf 108864268189756) (lf 132503030849681) (lf 132503030849681)) (lf 14430134471) (lf 3162383)) (node (node (lf 14026940557) (lf 1022435875017654328) (lf 14026940557) (lf 14026940557)) (lf 1405189058262892568) (lf 195720318353444) (lf 3391851)) (node (node (lf 4228128783) (lf 7231844330904412749838) (lf 4228128783) (lf 4228128783)) (lf 13423386818) (lf 16175177933) (lf 136353267253326)) (node (node (lf 11745468587) (lf 87971265249306) (lf 11745468587) (lf 11745468587)) (lf 8707854109071898083468) (lf 8523800679) (lf 131955220676686))) (node (node (node (lf 109962438312080) (lf 1022408385213284378) (lf 109962438312080) (lf 109962438312080)) (lf 1466515) (lf 136904298930377) (lf 3277113)) (node (node (lf 14161240211) (lf 16845930564) (lf 14161240211) (lf 14161240211)) (lf 105016045559963) (lf 7047274537) (lf 3449251)) (node (node (lf 11208532131) (lf 14765113358) (lf 11208532131) (lf 11208532131)) (lf 4899528773) (lf 16175194319) (lf 98967723868206)) (node (node (lf 33538124849165) (lf 6789149504627947126816) (lf 33538124849165) (lf 33538124849165)) (lf 13893197967) (lf 1693419988264484920) (lf 139654889193596))) (node (node (node (lf 1207006482650996746) (lf 15235022880) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 103916265447573) (lf 16913244364) (lf 3244369)) (node (node (lf 3825410071) (lf 2056412) (lf 3825410071) (lf 3825410071)) (lf 139100906021045) (lf 909421) (lf 3506559)) (node (node (lf 10847144907794660253730) (lf 1044956069761974292) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 14564335817) (lf 132506789224625) (lf 9150512897748741242926)) (node (node (lf 130304812884109) (lf 103365099356196) (lf 130304812884109) (lf 130304812884109)) (lf 132506252353743) (lf 2089211) (lf 1022399588180606988))) (node (node (node (lf 1140973581) (lf 1022421580158320678) (lf 1140973581) (lf 1140973581)) (lf 16577405079) (lf 15101305049) (lf 3318163)) (node (node (lf 14563942553) (lf 5903624714399380570126) (lf 14563942553) (lf 14563942553)) (lf 17114325167) (lf 1859755) (lf 1753174)) (node (node (lf 3825606697) (lf 990883187553255446) (lf 3825606697) (lf 3825606697)) (lf 121510062301387) (lf 2023635) (lf 126456320278586)) (node (node (lf 105015240155279) (lf 990899681972748336) (lf 105015240155279) (lf 105015240155279)) (lf 117661905731730) (lf 210015244697662) (lf 1022401787338113038)))) (node (node (node (node (lf 106663500726410) (lf 15234924564) (lf 106663500726410) (lf 106663500726410)) (node (lf 1080961229026328744) (lf 14765490236) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16577650839) (lf 3326231)) (node (node (lf 7674638256168252850316) (lf 16845832248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711622825) (lf 13208400242012188368966) (lf 3408241)) (node (node (lf 4228046863) (lf 990883187016384526) (lf 4228046863) (lf 4228046863)) (lf 56630687948871) (lf 15906480301) (lf 136353804124246)) (node (node (lf 12550791339) (lf 101165404979226) (lf 12550791339) (lf 12550791339)) (lf 61028197523471) (lf 16712130791) (lf 131955757547606))) (node (node (node (lf 9597722763) (lf 1044959918455324698) (lf 9597722763) (lf 9597722763)) (lf 33538930286643) (lf 1117015867454570648) (lf 3350935)) (node (node (lf 10201768082) (lf 16845946950) (lf 10201768082) (lf 10201768082)) (lf 105015911276699) (lf 108807751488355205487591464) (lf 3375485)) (node (node (lf 8338730055520019054755) (lf 6789077440436839301140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436416069) (lf 16040911023) (lf 8855274920576303972398)) (node (node (lf 103915460059301) (lf 101165807632416) (lf 103915460059301) (lf 103915460059301)) (lf 1712209) (lf 136905775456441) (lf 9150621000632472748108))) (node (node (node (lf 94567664820362) (lf 1022418281489170468) (lf 94567664820362) (lf 94567664820362)) (lf 9002857885867424759972) (lf 17114603727) (lf 3424597)) (node (node (lf 5972893717) (lf 82472767504396) (lf 5972893717) (lf 5972893717)) (lf 1135011022429913260) (lf 614443) (lf 1425454)) (node (node (lf 127005338427555) (lf 7010456384819777716246) (lf 127005338427555) (lf 127005338427555)) (lf 630859) (lf 1085498367919390896) (lf 9298122879135705120814)) (node (node (lf 8707709976289488486540) (lf 127554355527716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 132506252353741) (lf 25502392380) (lf 1022408384273760268))) (node (node (node (lf 2214731789) (lf 1044959919260631078) (lf 2214731789) (lf 2214731789)) (lf 12819161239) (lf 15101272225) (lf 3514795)) (node (node (lf 483355) (lf 7010438366023221690382) (lf 483355) (lf 483355)) (lf 13356277955) (lf 9224444023323630321834) (lf 2031736)) (node (node (lf 11879653543) (lf 103364159832086) (lf 11879653543) (lf 11879653543)) (lf 114912724033677) (lf 2056371) (lf 9298077849736501100602)) (node (node (lf 105015105872015) (lf 118759067680816) (lf 105015105872015) (lf 105015105872015)) (lf 22817570836) (lf 1148555360443678910) (lf 1022420479036063758)))) (node (node (node (node (lf 335897) (lf 1022407285433204758) (lf 335897) (lf 335897)) (node (lf 1466419) (lf 990906280384790596) (lf 1466419) (lf 1466419)) (lf 8120901719) (lf 3178789)) (node (node (lf 10134659219) (lf 15235252284) (lf 10134659219) (lf 10134659219)) (lf 1116994424494424216) (lf 128108608413863) (lf 3359091)) (node (node (lf 123156108083344) (lf 103363622961166) (lf 123156108083344) (lf 123156108083344)) (lf 118211393151171) (lf 7584210991) (lf 136354877866086)) (node (node (lf 6862972516324592599178) (lf 107762474844186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114912858300615) (lf 17114783959) (lf 138553498501216))) (node (node (node (lf 10403045515) (lf 1022413883174158368) (lf 10403045515) (lf 10403045515)) (lf 33538930286629) (lf 2834506) (lf 3293511)) (node (node (lf 1237015) (lf 15235416144) (lf 1237015) (lf 1237015)) (lf 9224218816401005428890) (lf 136905372803273) (lf 3473789)) (node (node (lf 99517413531813) (lf 6789122476433113088020) (lf 99517413531813) (lf 99517413531813)) (lf 7047159881) (lf 1974385) (lf 117659421818926)) (node (node (lf 97318390243469) (lf 108862389141536) (lf 97318390243469) (lf 97318390243469)) (lf 62128917192781) (lf 136904835801273) (lf 9372026966613175435342))) (node (node (node (lf 9961593105863934074890) (lf 1022431475628900388) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 9002857885867424645268) (lf 17047486678) (lf 3227993)) (node (node (lf 10268893333) (lf 87970325725196) (lf 10268893333) (lf 10268893333)) (lf 1564735) (lf 2056429) (lf 113261777895476)) (node (node (lf 1384489) (lf 84672461881366) (lf 1384489) (lf 1384489)) (lf 13758980235) (lf 24831246386) (lf 9298276001523035996206)) (node (node (lf 34637904994343) (lf 103365233573926) (lf 34637904994343) (lf 34637904994343)) (lf 8855446076609906966728) (lf 1139548161054703836) (lf 1022425976460066828))) (node (node (node (lf 5436088337) (lf 1022431476434206768) (lf 5436088337) (lf 5436088337)) (lf 855785096216887446) (lf 123709890896033) (lf 3457381)) (node (node (lf 12483518602) (lf 5903651735997144842254) (lf 12483518602) (lf 12483518602)) (lf 14161600707) (lf 7584194605) (lf 117661435084876)) (node (node (lf 12416524453) (lf 114359276273686) (lf 12416524453) (lf 12416524453)) (lf 130306960629957) (lf 9224480056518695862450) (lf 9371873833230728282170)) (node (node (lf 8781505959783715651726) (lf 990896383974686776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1540295949653041174) (lf 3178761) (lf 15234875406))))) (node (node (node (node (node (lf 548899) (lf 1022413882368851988) (lf 548899) (lf 548899)) (node (lf 11216124826914795094032) (lf 104466221613116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 16577667287) (lf 3326217)) (node (node (lf 14026940559) (lf 16845766704) (lf 14026940559) (lf 14026940559)) (lf 1107989973884518550) (lf 1859747) (lf 3506535)) (node (node (lf 4228128795) (lf 84671925010446) (lf 4228128795) (lf 4228128795)) (lf 598085) (lf 8389500973) (lf 123159127523406)) (node (node (lf 3154485291) (lf 7231844337501482516506) (lf 3154485291) (lf 3154485291)) (lf 8707800064226900869260) (lf 8523817079) (lf 138552156323916))) (node (node (node (lf 1384601) (lf 16845553686) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 1044956074325377112) (lf 12148170899) (lf 12148170899)) (lf 136904298930391) (lf 3211569)) (node (node (lf 12013723795) (lf 1022431477776384068) (lf 12013723795) (lf 12013723795)) (lf 11584834533905444192282) (lf 1908841) (lf 3375481)) (node (node (lf 1335331) (lf 108861181181966) (lf 1335331) (lf 1335331)) (lf 1035945575462789314) (lf 7449731119) (lf 113261241024556)) (node (node (lf 26941055082509) (lf 14765211674) (lf 26941055082509) (lf 26941055082509)) (lf 16040730831) (lf 2039929) (lf 136355548954736))) (node (node (node (lf 7453250302387237781643) (lf 1022435873407041568) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101716973740181) (lf 138553499295948) (lf 3457359)) (node (node (lf 1253401) (lf 16846094424) (lf 1253401) (lf 1253401)) (lf 68723570860077) (lf 1117020816129196200) (lf 3408255)) (node (node (lf 98967590600869) (lf 103364025614356) (lf 98967590600869) (lf 98967590600869)) (lf 14027399365) (lf 132507192074417) (lf 9150503890549486485550)) (node (node (lf 103915460010125) (lf 990893084097576996) (lf 103915460010125) (lf 103915460010125)) (lf 123709085573325) (lf 1121531562716496056) (lf 9372026976508780085344))) (node (node (node (lf 113261375783055) (lf 16845668388) (lf 113261375783055) (lf 113261375783055)) (lf 12819308695) (lf 53332287299617) (lf 3473755)) (node (node (lf 12416393365) (lf 14765096972) (lf 12416393365) (lf 12416393365)) (lf 12819325103) (lf 1958091) (lf 136351925076026)) (node (node (lf 3288670245) (lf 990879889018322966) (lf 3288670245) (lf 3288670245)) (lf 44535388872717) (lf 2007219) (lf 112162668904506)) (node (node (lf 105015240155303) (lf 103365904662576) (lf 105015240155303) (lf 105015240155303)) (lf 8855446076609772716176) (lf 2089087) (lf 15234859020)))) (node (node (node (node (lf 1335443) (lf 1022435872601735188) (lf 1335443) (lf 1335443)) (node (lf 132503030833321) (lf 114361826410556) (lf 132503030833321) (lf 132503030833321)) (lf 14430134423) (lf 3195157)) (node (node (lf 11879587985) (lf 124809335210040) (lf 11879587985) (lf 11879587985)) (lf 1405189058262794264) (lf 195720318058532) (lf 3457387)) (node (node (lf 1812127759) (lf 7674566188674247294990) (lf 1812127759) (lf 1812127759)) (lf 13691822274) (lf 16175177901) (lf 139651802185806)) (node (node (lf 12550774955) (lf 990883187821690906) (lf 12550774955) (lf 12550774955)) (lf 1695823) (lf 8523800663) (lf 136353267253326))) (node (node (node (lf 1138699) (lf 1022431474957811738) (lf 1138699) (lf 1138699)) (lf 12550824099) (lf 136904298930329) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 1022431477910601798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399648939) (lf 8121098345) (lf 3506553)) (node (node (lf 11476967587) (lf 127552879132686) (lf 11476967587) (lf 11476967587)) (lf 5436416071) (lf 16175194287) (lf 102266258800686)) (node (node (lf 97318390292645) (lf 91270202834976) (lf 97318390292645) (lf 97318390292645)) (lf 13893165199) (lf 1693419988264353848) (lf 9371873843126332932172))) (node (node (node (lf 1207006484530069517) (lf 16845635616) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 101716973625493) (lf 138553499295948) (lf 3260753)) (node (node (lf 5972893719) (lf 15571116136) (lf 5972893719) (lf 5972893719)) (lf 139100906021037) (lf 893003) (lf 3539327)) (node (node (lf 1324114368224616482) (lf 14765162516) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 15638077641) (lf 1085498367919587536) (lf 9298086850338686091310)) (node (node (lf 6936768500368374268044) (lf 990896382632509476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 132505178595473) (lf 2056379) (lf 1022401787203895308))) (node (node (node (lf 2214731791) (lf 1022431475763118118) (lf 2214731791) (lf 2214731791)) (lf 12819259559) (lf 15101305041) (lf 3375457)) (node (node (lf 14564139161) (lf 990873291411587086) (lf 14564139161) (lf 14564139161)) (lf 139650796044462) (lf 2056395) (lf 1835104)) (node (node (lf 7046832169) (lf 990888685111476246) (lf 7046832169) (lf 7046832169)) (lf 114912724082829) (lf 2023603) (lf 131953878499386)) (node (node (lf 131404458762415) (lf 107763951239216) (lf 131404458762415) (lf 131404458762415)) (lf 5973254165) (lf 210015244632126) (lf 1022405085873045518)))) (node (node (node (node (lf 204817) (lf 16845537300) (lf 204817) (lf 204817)) (node (lf 1080961229026328720) (lf 127555966140476) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9076770979996205891734) (lf 3178785)) (node (node (lf 1543675923) (lf 1022424880169648188) (lf 1543675923) (lf 1543675923)) (lf 16711622809) (lf 13208400242012188368934) (lf 3441009)) (node (node (lf 1318945) (lf 990888684574605326) (lf 1318945) (lf 1318945)) (lf 12027664488512367419458) (lf 1957999) (lf 139652339056726)) (node (node (lf 11745452171) (lf 103364428267546) (lf 11745452171) (lf 11745452171)) (lf 12322920481182758551622) (lf 16712130775) (lf 139652339056726))) (node (node (node (lf 10403029131) (lf 16845586458) (lf 10403029131) (lf 10403029131)) (lf 31339638579237) (lf 1117012018962432152) (lf 3547567)) (node (node (lf 98966248267922) (lf 1022435876628267088) (lf 98966248267922) (lf 98966248267922)) (lf 9224227824150620029098) (lf 136905372803303) (lf 3391869)) (node (node (lf 1351717) (lf 990874391325884436) (lf 1351717) (lf 1351717)) (lf 5973286981) (lf 17114718415) (lf 9150422825756193669166)) (node (node (lf 95119232770189) (lf 103364830920736) (lf 95119232770189) (lf 95119232770189)) (lf 53331750412365) (lf 136905641238745) (lf 9371981929517390020684))) (node (node (node (lf 112159850864778) (lf 1022420480512458788) (lf 112159850864778) (lf 112159850864778)) (lf 9002857885867424759956) (lf 17114521807) (lf 3490133)) (node (node (lf 3825475609) (lf 7969687071156861091852) (lf 3825475609) (lf 3825475609)) (lf 138551150198964) (lf 1630363545496010794) (lf 136351119769646)) (node (node (lf 15503515811) (lf 7231817313704694988822) (lf 15503515811) (lf 15503515811)) (lf 647243) (lf 1085498367650955440) (lf 9150620984139798331438)) (node (node (lf 8707709974640019669132) (lf 990888686185218086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 132505178579089) (lf 139104664527069) (lf 1022413881831981068))) (node (node (node (lf 3288473613) (lf 15235072038) (lf 3288473613) (lf 3288473613)) (lf 16577454247) (lf 15101206689) (lf 3375461)) (node (node (lf 102264984453258) (lf 7231799294908138962958) (lf 102264984453258) (lf 102264984453258)) (lf 13624713411) (lf 925805) (lf 2064508)) (node (node (lf 12416524455) (lf 104463671476246) (lf 12416524455) (lf 12416524455)) (lf 130306960662733) (lf 1859795) (lf 8855364999165921312826)) (node (node (lf 131404458745999) (lf 14765391920) (lf 131404458745999) (lf 131404458745999)) (lf 1761367) (lf 3416479) (lf 1022431474152505358)))) (node (node (node (node (lf 1188989886728962064) (lf 1022408384944848918) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3959857203) (lf 1044956072983199812) (lf 3959857203) (lf 3959857203)) (lf 66526963769431) (lf 3195173)) (node (node (lf 10403094675) (lf 16845865020) (lf 10403094675) (lf 10403094675)) (lf 34638710399003) (lf 131407143297191) (lf 3391859)) (node (node (lf 15033704600) (lf 990896381156114446) (lf 15033704600) (lf 15033704600)) (lf 127008023044291) (lf 8523735143) (lf 136355548954736)) (node (node (lf 1417261) (lf 108861986488346) (lf 1417261) (lf 1417261)) (lf 114912858300559) (lf 2089207) (lf 131956831289446))) (node (node (node (lf 11476787339) (lf 1022418281220735008) (lf 11476787339) (lf 11476787339)) (lf 33538930286613) (lf 2834458) (lf 3342663)) (node (node (lf 1252047977019793426) (lf 16846028880) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 9224227823600260169882) (lf 136905372803241) (lf 3506557)) (node (node (lf 810742502202319010) (lf 87970862596116) (lf 810742502202319010) (lf 810742502202319010)) (lf 13490512069) (lf 62129454063665) (lf 131953073193006)) (node (node (lf 130304007577765) (lf 114359947362336) (lf 130304007577765) (lf 130304007577765)) (lf 101553310987325458780586000) (lf 1121531563521933528) (lf 9298276019115222040654))) (node (node (node (lf 113811198697611) (lf 1022435873675477028) (lf 113811198697611) (lf 113811198697611)) (lf 12819308723) (lf 17047486670) (lf 3277145)) (node (node (lf 10805780631) (lf 90169349013516) (lf 10805780631) (lf 10805780631)) (lf 4228341807) (lf 1941707) (lf 1523770)) (node (node (lf 2751782949) (lf 6789122477532624715798) (lf 2751782949) (lf 2751782949)) (lf 13893198019) (lf 2023669) (lf 102266661453876)) (node (node (lf 26941189316623) (lf 990896382766727206) (lf 26941189316623) (lf 26941189316623)) (lf 8265082710607389065360) (lf 1139548161054703804) (lf 1022431474018287628))) (node (node (node (lf 5436219409) (lf 1022435874480783408) (lf 5436219409) (lf 5436219409)) (lf 1107989974287270054) (lf 123709622460577) (lf 3506533)) (node (node (lf 102264984453258) (lf 7010456380421731205134) (lf 102264984453258) (lf 102264984453258)) (lf 14161633475) (lf 1024109) (lf 123158993305676)) (node (node (lf 15637749925) (lf 990910675344359446) (lf 15637749925) (lf 15637749925)) (lf 121509793800333) (lf 16980582645) (lf 8855401027962940342330)) (node (node (lf 8781505959233624260750) (lf 107764488110136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1540295949585793046) (lf 3211529) (lf 16845488142))))))
set_option maxRecDepth 524288 in
private def p17305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b41e685548fd312dc29485508c8f1a6c323472588f629d2352c4e90aa91a0e24488ce8cfb057c43a4661958a007a027c01f158a013a32ec52d079a153a322c52b0be9180629484a28be31984362866f08d115d62cb84270b7d15a634186ad0c891396114827e89371a6c33e44598b9a173c0f682ee87871a94300801e841b0f0c0fecacb003d049e22c85610ad22b6456a84bf09ca17c42aa81fd159e12dc25385750a7a22fc427849b0b7a0834016842b01c603a440b87e9116a0cbc3ff889501ae22fc03e84e50aaa1c940cf820b0cba049c452886702d2090430fc01f0c3e04ea452c5750ad2097414147ff89fe096412b8137058212342e9867b8cf61ab435d47258b9e1c923f4c5750b9e158419380130cba082c0a082590e4b0b54359889e8cbb15d42b4815b05050836042820d0ffe17342e7810d05de229224dc8bf0ac215a4567884f00fa169c2e188c70672036423383c30c9a1a9432e842507ee126c193801105ea22b41f788170ae7039c05a449b87ee173427784e5116a0fe441380e1005a02141d9846288b315842b48ad915aa12fc27285f10aaa2b3c25b853d0b4e0e3c45f884f00fa11642e188c701b2119c24d83290e4a0214566449b917e231c19c838f0ae615a41fb84250cba1a9432683c509361c9420b808501c200b224dc365064a126c00688ad06ce293c3f4445988b210ac0168085080a1c9222cc38f0b9a0ca43928085005a10bc22c4ad383ce056a567cadd159e170a568c42f00592b3e0758ada8d3f1ae434f855c8e4b22fc45a83910ffd17c656a8ad9159e17c2359c6b30e4a0b1439146b3858e0b243af45f18ad215842f885c3097e2b32307c6b30c1d2b3e1ed8ad2958b18242ff48598c3604622f8c54d0b4e16f42f8806b01220f6c1e783d7159e0c4442c84051169216644a8887115a213c0b6832d01ae0a3a2f8c4bf0be22b441e485cd005a10ac22c41fd95aa12fc56c85cd0ad213942b088590aaa07f42e185f115a600b42158ac515a12b4e1eb8ad08be310bc278c3db005907f627288590aaa2b5425f8ad909e217c416e8297005a021c0fe85cd0b9e1dc43d682e10e8117c656a84bf15b217c4566c297005917c627288590aaa2b5425b85cd079e1eb43d187910a3e16341ab83e30be11a8635686a10ab91836358860c90b32b5456c85690ac22b342e18297097e15a42b085c3052600b42e78211028e1dc42e782d50e561d94161813910b12b365698acc8c97192c304c6b30c112b760768adb811e00b256acad90ad213942b085510a9e170456a8181012600b256cc56909ca158425e854f15af0d342df4ad58ad215842df80ef0b812b4e23688cc95a3111c4664acf8b9a1162566c44b1199187e30f85fe95971804352864c959308440164ac7810e00b207ec0ef005903ee07e800901f52b161e484589587082c29781fc958310f426785d0957f0a1c13f8abd814a03840624aa9846208bc54842eb8b9a14e41754a478b9a166c29885f48cb3291c33046498d5a19621f1c3e3155118de33a86488c6718dc31946858d361a1255dc32109412ae62ad82a0956f19c42354ab58a8608040fc4ab38056086a558c58d0a3e17a2557c08500c52ab618a84949557060414e4aa98cc610f2301c603003d18ae30d86a50c5518be336862e8d6f14342a7468f8a3217a226bc68f09ad17de2fb86b68a8b0ee42a246c38a0a1b0a553c19509e92a0621f8a779502198251bc6c50cc119ce19081208bf3148c2f744358bf219ca218c5cf146d0a4600f8a770521085e21880290869085610b802304292a9629684f495470d841af80149543163428f85ea953f120c29983210b42129254ec35914c10bae17585f495370bb42fa468b8906121c0ad45fb8bf61a2c26b4a998a1e298c0e8820b02b519a62fc8668952f174454ac6b50bf619845214a938d72198a548c35d06b60052547c5e9151b0f8c3314a8b802203e217fc04505fe02b400a4a89859e144c0e84a87890a121c00a4a858b1e17a2320c69b0c812a0e22285110bc5298628a8a608d871b0c540c5fb0d6a174253dca7b0d851a3634684d694ff03bc14e4a7d8cc229ee36286b494f301a4033800900420312147c28f003e29de31686038d22180a24dc2f5064907ae24d81eb02b509760b9812d0285094e129856704b929d604781248147070402a40a1814602842be4a7384460ada538c5a5018929be297805900aa143401d819709e929b62c080ba8243168c0904a6b88ee1552534c401080e15f2533c0e70059127e241849f09e92996096814094c705d40b981d094c3173c0c784f4882314cc1ac84f4881b1044206857c94bf03ac08d4a5d86820e841f24a5b938614fc4df4a598382086a52bc4830b9a166c2be4a55838e015230fc6b30c3d294e07581228c731ac431c4a518c6217e4334843e949f022c02b4a4d869e00b2525c09d017129260108432948f1b1433743e38bee1b1a1eec3dd004a0f8a51ac5031469096e111825a948b16942be4a4386ae10f2520c3490b7d28fe07a82a6947b08a42be4a3b8b9e08a415b4a39843e0a8251bc229032a0ada51ac139091d28ce33086630bf617dc35a86c70ba213342f4468d8d721a32518c2f5067e0c32517c0f5054928b636286c28243120c29a81590949047e08f80210241130e010802704351306260802b0985) (ReplayFast.packedGroup 6 0x14ec5cf440b81c6102c0624bbb89b2139c1c34b1f898a2c7c265438d871a137c1c2438187020dc427a4bb9845e066415e461381660a2c3178612829b124c0a64bb780fa19341df838f1705052e311814b03b601825dac4e109e60e225d9c4790aa9185631f8614976314f45d7c69104312eb604983e697570de41f34ba9811a0f925d3c02b004e10ca5d2c28507cd2d8e0138b6297471a4410a4329868a0ca25d0c4d909ce0e225cfc51516552e76015802307c913262de84c89737027405a4b9986660f0a2b7c5a30a6a056425142b18a26160c2f1428586de0dec27a427d82d2033430140ff850a15bc13e40ab815600dc15880fe972f02ac2be4b95844215f2098c13102852e4e059800100952e461fb8432971f027c05a4b8d84da098c2be427384e615f25c5c3a108260c8a5c4c03700ad2e1e3108612970b0bd4186422d845a005202ec03100b92e0e01a808100c52e062bc856b05052da60bd814295472a8c5b4476582fa050213fc59904fd1cae3b2872b05861dc25bfc1b900a92df62d184a496f70ce445d4b79810a07b422c80408d570cfc3554b778caa1b225bac129027506f60de814096e71b7c16186d096e3063c5b68b5a96df03a405d4b1b81da2c6c2194b6d8ace0af25b0c22916c12dae044805896d314cc27a4b67807a03e25b2c08100b1242e087890a969708a41748b4b169d2ca62808b2896c7008410c4b6185ce065415f4b5f8b0e17b25aec0ad07da003407c4b5b8a260b3c2ee4b318b322cc25acc159050d2d5e05280c496ab134421e4af585262bd25a9c6cd0d7e17bc26685d096a314dc5a7c59f169b0ba42f24b4b89d20afa5a4c5130bb92c0620c8b00966316045984b238b0e2c8a59fc66b0cd218cc3668b3e968f04dc2464b458a66168419084a096870d442654b418272123259fc2e30bde0a9e2f684d30ab60a9a59ec2e5167714942f74af584422bd259cc5f90eed2cde2c185dc8f0b1a1c3c246918b3e14e43484b358456056a599c2df031628fa598c2930b852cbe110829304a92cb60c681d49657063427a4b298612123a593c2b10af92c9655184f49647174453d85ec964300d400a4b1f8b2a129258ec5250e95174e20e83f08a0b14142e945278c0e1ad21ccc0270875016e1ab805b0a4e0e6258dc02502452c6601083e6962f088c12b4b15855a03ea0e4c1c909e92c4e30785fe962314ec27a4b0f844615f2586c6510caa1a841f982390b5d07f619d817103fa0f02585c58714652c2627f85d0960f00e402a4b0381d600b2519cac1146610f43638b02960b28b421e8b0389a217a2580c4a70b7d2bfe253831309412be617a832295872b0c35f49678b162be420e843d062619944b384a095fb11145794afb8a62166c25284a102f2132a25dc42d097616fa55bc10312ed259e32a84a70b551a1e18489668d0300f403046378afe2a6c1a885c28bef17dc35443ff95822ada1cdc3570d021a1c54986370cb6110c1cd810f07fd2be620e843d15ef0fec3248664856f065415b4629807a01a2103c6050c52081a35cc5010d71259e4b3869c8ba729f42e94ac1952617dc5604af58b02095a579c51103512bc601e806295df11240d44aed8a0a174253bc50514ee1a72575c08700cd2ba6323866695cf14442ee4ae5884211a2565c09102392b0e21a8468955b244c08588fa953715fc2e04a59830613124b3c3f1118f194433246c5884216aa104c6050c52082235cc30909151ac60c184c88d5b021403346ab85ea0c9a351c41d0b551a761aa843c8d37164455646998ada231a348c5cd15351a262cb89668cf3022c52c46758d7219e2303c6c50c0d193e348864e8cb719d432d46578cea195a321c6750c85135e34d84d68cdb1a6c34c46558d5a1aaa328c6ad0ca918d631a86508c7f18d431f46638cda1a22314c66d0c51189633686248c4319b431046238d62188a2aec6a30ab9181e34e855c803f181c00f46058c0a007a2ffc5ff003d17f62fe801e89ab0b8c07a82a3054a13542ad84d30bd61b1c35c866308850f3e28783ce915b173445646458b9a1912544c50d1595049e2e581269507063456141eb82ea07aa051c08b014529ce0c78a8894cb172c54148df8a462a122fac5cf14e505ce0b98a648bcb17342fa42bf8b9e0afa2f0c5cb0bc104d624381348603121418044a589061292251c4830945128624184a0856f173c15b42b98b9e0ae215dc5cf05750af62e782bc8bc7172c2f245df8b96178a2eec5cb0bbd06a62e585dc834b06a40d288de841b0cbc106404180c200fc02084f495c724bc08289a895b715f40578ada95c313b40cd81990afa2b7e1f483eb00292b764db8a0f08ce284a56dc4ed09d6011c54344978a3e125a56cc087073e2aea56ac2fb06492aee02080628c03120c0ac860092c7165c2968483096e2aea3acc48709da050c0e943cf84220f3a14bc29712c51726292851f0eb1171e2e3855f0b912b464c58480959b03b4092498b885a2b424c3c0e301c2170a4b3c42b082d258e14a802c921b24344b1810f130d24464c58967021e2442565c52d079215521e7c52d079e15521e5c52d097a0f2c2a74ac5945a19da51cc0d3051d231e2b284030b8522fe27f85d2916b120c30048ad8b261912452c59305d522564e68947048227ea433c18b1471180625b85950c01213e0d884f4902f)) (q (ReplayFast.packedGroup 6 0x23462246158752021c031447b806601e43308c7e83b311ec076843a839f073c27081d8817f02fc30a831a991b00446364c8b871e018a5fccbf9023132260048054990f0d141934c8586fe015a538c0ef0b7a0d4421b463b94e218ea641c08900a9320617a833f061531fe03c83670099048e0768083024531f65df80c484e309c413c857c98f70d0c19146198c320462040c0350102015a63cc09d018909a6134825f0af90a760c2829c98b7027c62d4c778b02088c5344a6d94da02d2050c0a101692e4e3048b9298eb0084012843a85ef0bdc1854c73816e29b653680a084a306142634247816e091c128857c98e300e401d84f498d310246344c6f869a038c204843298db0d2c1864c6b83860852617c50f185d31a60718b56873f020402a42b1873e0eac27a41f185a20ac20f2c1e503e213d2633c099048202ca632c4710239318e0718409018918be302862f0515053e312814e98c3004c0a14c5f881e02a40624c5d875a2aea62dc0e9016931661d78322949300945244a4d8126293262bc3370c0531561288c2098a7160c0a14a4f83a2293c0eb4a6394c62b4c1404a87807a2a1a444c83108ce20ba404c467111908f611e88551112090c4044c5180de1fda627c2930ca5200640080d5108d214611f80d301651ed625487b48cfb214433e8862989b090c5ba480f81b203444074c478102311a625c48716d13126074843a973702d412b485780fe01c43fb480b84ae0a04401c0dd173504960728124847b215c405823d1005215e11f824110ad0e66289856307321772623c03500c131161bc80569887121461b485182d60594428461f8252187a620c485061d30fe03a807d0fbd2e4e3078b92987b002405a4c3786fe0c3a127c24f0ca521d645d8467118521a6434888302c221d2434c16f02ca21a25d5c80f08ce20321cccbab0732158c289846d03512eae1688bab0732158c57e8c21102a2314242830f186d30d638f88ce9863008c010829c984f00a4015829c97572eac1cc85630a2611c40d44bb381ca02ea5d5c8931862309c289839917662eac27185630a9e06a423c8c1498632ecc2b585630b821bd2615c09f01711c7e5d5871e984f2ecc4674c2386121ba25d9cc230732138c24185630a26067c0d48c2d184e1304263853d02ba060c5d9884d01ae22ac4628885066e0822613c56b0ac611b42e14c2386960d4401482d1017630d2608c8c507de2052600c3471859194e2438c0c87331bbc32985a709063004608834d18460e64263484189122102611c6530a26308c4678c271755082603d82089823194c21088c4981715ac2bb8483090a105c1d083249803194c2d382d10906144c6088c0b18022b340928029004e131c60ac8cf118a16a44494c118ca6169c2898c291822169c24184c11756233a608c4e30906153c2aa820f06a2131a5d5c4af09062b5e255871a94cf10245c048a79172119c460465385a2144c37786f5185630546188ad70a2613b41688c3118761bbc61186f51856158c2b58c2d14ce170c329818303a612fc3798bab02f2009c45384330dd20144543856b0af23042329c2d10db60b3c36f821f09061bc420c8c2d09d6144c262802d08561bb42c886a10c0e199432983f106121ba452186eb07922a240e083869877121c61cc17f02852eae2768483098a29645d5817f03a5229e1de8309114d299e0c285bd14ce30d661a8814986f0fbc4554c3591560fbc4624c3387522e0a618c6f50ad6158c2e08c33005605f46184c338dea0b442b58563090e050c2df8c3106921a0a618cc2d0d07219434188aa985f08442aa4c2b804a30b445586ef05a2121c01181430a2630ac4328c010dea30a45b788150db6090424488930b7a233a616c485061930ae011808d01261d6256bcad706a230a2331c6630c0930a646288bd08ce2132613c4e3090a153c2a888cf0376219424488ab184b0dcc1a3830a9847158c28981a88e3f120c38f871d89521c72610c0e70175307e1208860983b0d1c046837507cd306e2428c1986920c3260bc08d175530562b585631816304e56685c29823030c1414c0f897a153a56bc56b0ac60d3c56b4c0d82fa050a605cc0114a5302604f8c07806e2a1a602c483180700a401384c49803008c04780890eb12ffe3358633054511061ab844097fb024c1f24bfb8a32161c2f54bf98c3229c630780b284e729c41394bf7811601525fac51503ad2fce0458093070d2fc62a5854909e92fbe0478acc97bb22d43f48bed02ea2f725adc57f16b52fb629484b70a9d0ffe21083fe97d7142c5f4c2cd166d156635385ae8a0b141434e45578ab213642ab4be78a1a0f542a74be58a562d3a5f1c65915c921661e1885897c316643134bdf895e16aa208c4830821189e2e78a3c840b01dc102804b0c12189a5eec09304251a5e2d686550d2d2f6e1b483b50a9d2f665bb85ea8cff126c33346438c8619fa520c311069629025ebc17f028d2f562e6859f17292f4e0c482a097a3129c1008542979f13e42e84bc7978e1b2a2b9c22304b615cc12a46758cea1a525e5cbcb0b592f36257848a979719d43544b4789362d1a5e4c0ed15952f1e336854297872f0c07180c5080609c42d94bc5897e00b25e1c0a7015216ce2db85b30af92f06120813a977f02a4053857c977b00d4040805500ae2e0c0308b9f86b2) (ReplayFast.packedGroup 6 0x1dd434e43e181260f824b3c4ff152d133e2af896715fe133c35d85d09a9b11ac23480d700fa18ba6a5c50d154d352620482168eeb2ba402d46638d0e1dd225ac663096908de11b8d1e96531a7433f8b289a8f043449641f986860c9a0a9c153032607e2080c03d020135162c385e88c3f17bc56086c6826704cc141415f82be187a6a1c1c1192935062bf81a89a7f16ec201857c9a7b27d44a083ef13dd34ee1e4852d0d6d2c460ca8b109a73332c33d8b089a6314346984d0786aa135a553c5cf154d2f362e58bcc845f06641174b418a1a341a595c5cb1655140e2818b4089930d442644d378a1a154269ac4d90bb912862cd84a09a670f541c4838d17420d6c6368be69a630f542aa4c9f8b062bca2fbc5f716111d8e18487628bef12ac2fb4763876e327a362c51b077615022fbc5f70d891cb63b1872d04061c8a3d5c4af0f550a860c582a08a8b13ec2a24d2f8a16177a696c52d076514262918508964b14b45924d2b8b06178229dc5cb0a7533062898cc09a530634297820b03f11d3e29185ea837f14943a741af835e06fc27a474f8a461d3a693c3d50aad096e224825a891b0d642464d258162094a29dc53b165519d62578674999f14a457f4527999e129218ec52716110c0618e83009a47157c32240f7801e03da0aac19302a9348616685f509c22fa2284c3530a11347e2c3868e950b14645424d1d9a3a17a2433c4830982233a2d6c1730505123629683c910ce28c41c14237895e13dc2c386cb0d92347c24d8655091a08dc2d6443d8d42199421e48c787e6231c21e4d1f8b0e347635086c89a37167c68cc5e50a6e116a68bc59f0c89345629185e895ff162c20e86490caa0fec57f86a28d830b143604d138d521a8a116c22b0459344665d8cd50aa92fee28581a8849309242be4bcd8b062e524f2c21513c92a3e547869c958b2fec5628bcc967f03d459f843e95df160c5774bdb8a020c241aa852b0a161a74333849b0c821ae42538bda99fb19a434e4a29929e28a41f78a2090cf0f2467e8ce28d831b044334aa78a5e2a9a687ca1314160fbc4a34bf58a5e2fd2686c17504252f461f789fe857f2f4415f4d0b856613d2671c50d0792338a684c0610765341e1e48d0586b20e1a681c3470621110e07a844294770b3c51d4cdf8086337a12dc1f10b060b3411185e309c2096a5f1c3bb17c6290a676ccbd06a233b2250c53109412cae2898399165534061a483108be30edc2f8869c8cb3196434e4cff8c820da267ec39f076533ee53e8b0899cf0e24673838a97a3063c16d415582aa2f4267cc5990b020a4c2e242bb857e0aec11182da99ef0cec1e14cf58b2a1282679c0d307e5192e32583be965f03d422046578b022cba2aec6570ab92f361848bcc99e30c341c643458ade0d1409046a38b161a8a677c02919db009c2654ceb8a3612bc27b8309077219d65e686750a8133a6298859b09451a6e350866487370c541cd869a99c300346704ce787a20c32672c3c719c70d641c44ce18022040266fc0ad020133766188a5e8a13142426b4cdb8302084a66cc18f04460b2c15e45458a361512221c3550885335e638805683af293c01b81d68c0f181c33b4cd581160162669c4d909ce0e0a12dc25b057910c61738430951700345454cd1804a00a408d4ccf863e00520bbc17702b52f5e07180c4978f023c08d4b598b462d6209ac53502aa04d45eb84a2973702b407c4b4783f22abc0ff422f845e2f4c15f43e387c62a1212dcbd304b51a4e2fd86928ae712bc27b8bc717f608043658b4703a1096e1118573013e096c3b282568ae7088c2b98141004e05f45cd4345830a0d142654ccd8a1e15525e8c53503f22f442514ccb89fe1232664cbd317712f1e28c84f717f612bc5e34cc78b26179255ac5350ade05642538ab49477063c51d4bf5831a143c27a4b698a2a2fd45b481d497a7002c00780f88d2f1a5c2a144f187b213c2161c21f05862f4a5d2c08d17492f1625e8bc49547120c551424781ce091a309c0d30c252b862e78ae0995f0cf46574c778b9e31da3acc4db0eb1319e0698c66989b057c626414d82ca05325e0c169178113260c284c8970b0d2c5c24cc585861b6a164c2c90da112ee2ca84ba99870ea45754499868a12625cbc35d172d31e606e8c7898df11cc6374b7582be2dd25e6c4f717991a6e290869a97170d045c54b71859e2dc202ec06d00b906f60bd81bc892f163424b4ad382ea2b4a33cc1810cf10e7e01a839e95f303945c7433f867e2be2093c4dd024d32a61138ca8965b082c59646c18c661b042ea4cc185a22cda65fc59f0bc932f61a8843a81fb060407e4c5581ce315265dc08d00b1315662a80a099732bc429d8680996f00ac0128218996b00ac01282130a5e086a659c08707522bc2658c53b076532be0b880db078504f605a80bb001200b409e8054992b022c64a4cad811a0de45c44cab95f61302526c1831499010e022804309e9126624c83a3064932a61128014994f14b41ac8ca58a1a13d2587c5cf161d328e0f28ca1810a010264fc35306d132762bf8afc993715942b685c299330d0419246cf8d9e17ba1c2cb850709325e0448c95806e01525cbc0510322011a32fc41301891096301865f084902b60568b96992700c4036804c992306dc27a4c8f850a015a63fc3350c053116238811e8cc3))) (q (q (ReplayFast.packedGroup 6 0x20ac06c816b10b130f63388c3d18a220d261ec671187a314667c871e987b121c2428c3d013a2dec00a80350ff502d63388a870ad6121c24285630b8a319405a8c510e3e027441a8015006a04143fd40b591561ebc271857909b6121c2b18553037a095405180090169319655c80ba98a31c7c61ec7b7150d2ae655c88aa984b01ec03a87d6983f03640658820980f03645bec0d711192dee0828a8696db01f46284b2d8ad615e4241848702b607d414046718ce222aa594c365061d2c7e0ba856b0af20a1a579c4e309b6120c26088190aa92bb62a78c348ceb13dc33a4ae3946222ba56bc485061e22e41b2837f19261f7a2a6c4830a9a2962569c8c107f2208a563c089158d19b6467866d11792b1e23a8acc957300a461647af890a0d1c3d74a879156213461680250052319446540b5985a00a405a4a7d8792117a522c4db0ac609342ee4a1181ca3192345c37919750c9e61e805483d3120c242832682eb05d40f4868a94130e3c18b414d83da1a02003c14d0926001c18d49cb8af2158c3278257189525ce0e08214928b00d4051491b80de01ec3f94897912e040c08287ea917f15ac2b185c10b8603a45e246438ad6120c2b186430b81046e013811a912f206c08787ee8e4b03b4392484b912e22ba19ec84b10850cee45f833d067622da45fcb7b118522a62428c24912f22ec249886e909720ec249884a90f70fe4212424d849a30823bec77d10951aee35d887e90c30d4440c484190061e5a414c1850bc520660c1831c902329d4614480799b62d8416c47ed8fb2225c1b3889a812302442aa47e78282092c0ea47c790321fb408488288f8705e40ad47bd814a301a3dbc825020620d223fc47f17911ece2048c788f5f0dd418547a5890e05ec56481408f2f15ac2bc8483090e0a045698b808efb210441c47219022307c44746138482184a38bc16910b11c3e1a88b1e8dfb090442f462b80f618aa35dc80707de21ea35bc865110a069c3f346a390ca224c12088148cf7120c0128023098919c62428c6c8cdb14fc442464f890e06ec0bd81408c9b218424488a88c930e2418746438b860d4452c463b814a2a1a310c351098917ee11f8241139517de63a85eb869a0f922f1c34f063916c62c38a8c8b130d34563458389f22a5a2c0c9ab11ba069c4d94325887e29f42ea42bf857e0ae20abc01302ae0c922acc58717122c142ac4545971216ba2a1c22d148915062918d4489ff15fc57944cf95c6270a259c4b719e912c602b80590a1e31c2246ca09128a0fbc50844238a260b3c0c78b6d0bc50c9e1a0832687f7163c2f543f382ae2df21f8c2030a890c7624184c6860f05fc0a0430598e2028a095c9750212247204dc2330b0204ac2c5841d157213fc584831d0d7a1aec35a849b0ca2192432a8a37060e0fc41f985af0b560c1404d80d30956290c1fd863b06310ffe2578ad68343246c4b98109136904ae0d086ef0dda114c0954307860e12c424543c18a561ada0d0c5810b0608cc37b84ff16122a5c35d84210ca20fc418383f30d0e2c241ff8ac10d6a03443388a3715ca10fc03e80990166184432783c1095e1bf20b3c0f5087d04ee28086430d7104de2878b2c82572ca409585830e4104ae58484ff026e1e94594858104661af435d86b50d7e126c32a8a37086a122c3518307025612343e38b890b6212cc6a6412b8d6a28dc5aa85810d7a19b43d284ff099e150c2a0807f0936332c0b3848b060e1aec32a86b50ca208cc21186050c4204ac1ab85fa8257059c0d0812b0275133e2c087a50d76195432886bd0cda126c119842309fe150c2a0807f1996059c24583070cf60f0c32683bf0842133c2d84423884633cc2d844cf89fe150c2a0807f1996059c2458c7f0c5a0a2a246cb290f8611443de413795da04dc3d28b290b022c2435e86bb0d6a126c32a8a370d721a8c26787b30f6e290c2c487af0bee11443774137965204dc160848d117e2bb2246c1370efa1e9459485810b061c3c225848c8e1f11443d687971582344a246c50d19c606e4246413799f61c3c3d28b290b022bb409b8ac10d521a8c22887168e1f2ca4387477d9652159c2b18561194e333c5768cfb16121ad451b843f01e603d415e877c99f7259c5764137971213fc2e886bd0d76126c3288655199616c409b82891a4a0fca667c58316521eb416085630ac2329c59488bf917e1ad451b8cce8cf719ec35c47ab8a9e154404983de8f4b2bb42538b290f4a2c243d586b50f2e28dc5a28ccf94861e4a3deca430f791e962c084ab16521e92576c58316521eb23d5cb290b02157c58486bb0caa1a8c66787aa8dfb108458486bb0d7e10d432a86bd093613fc2458ccb0b620c1c0b48d4c899f160c3c38b290f1213fc2c08531099e2a5c37d84570df90a2e259828a8cf719ec57644b3896605a46654b05946e2c12546ca43151a34525c4c4210ddd2dde24d86b89653160c59486f68e63148c292873096532c2c2c0462b81ae0464315828a9573160c37b47638b0e347c5bb8bde8eab15bc3aa46438c861d8a320c0fb1712063c0ea44d78bde17b42698ab8896b33ec21f43f5898e155a1b5c30907e90da61aa850106122ca434e86870cce199424d864109ae194435c836b06d2147c1fa816b067601e406a84b48b03160437a4d4f8b1e28ca57fc5190bdd0e6e2c8839a8eeb) (ReplayFast.packedGroup 6 0xc5a08ecbc1170e319a05fc74300e70b8c397403596de026c050401b82da18aa00cc1b3160d001600c800508ee047c00c400580320014039803500d6006a039c001060613ac26d8383010222e403987f8816b070416d40358f2e00640028035073e0e64238844a806b215c3f9807310f9006e2388a528033001400e85770af2121c01a8019003a001400d801d000a005c3f78071107a121c0de8001060600bc3be4035803a02d44228035000902d600e806b00e601fc3f7883d029a2c7a01accad1091006e004866110910066422807300fe1fbc41e8035002e0e7c0de80af033e006c00e883902ea20ec094801900d608cc0a58b74803730843cb4017890e12145904005823a02d40b7800500ee007441e806b024a01dc00083030d7500163cb80b5023a01b400e806b000a05d452987ee800b1e5c195802f02de04dc0f480b5003a005c00d801900d6000414f8a53108e20ec19e884305e60fe418d80bf0c7a00140a7429f8f2e02d400e806b14a6206a09bc56b0aee04dc20b416f816a01ac566801d109902d608e80b508e60a7a05ac11d00f215ac2bb816f082e114405a88bc82df047400e816f06560dfc1d0834108ee206a1d0c477108d0dfe000830309d6136c1c5847d10990d0603b806d003a000424184770fde20f4421802f02ea0fe419e83090f610cae08e829f80f222f20b7c11d00da01e4241848503d20cac1d787f6826f0d04605411d803a1f4409b87df00fe1f5c0b7811d08e21f8a0b7c0eb0f2d047600e87d100d6047209bc01d0fa211dc08f401d80ea01bc09b8c3f0f9600743e68cb302061f3a00ec075026e01bc3e5863b026e01d400e806f0f9605d43ea8c3f005e1f940b787dd092613b42bc84830f9e0e843ec82bd0eda0a7c1bf43a1826e01d400e8c3f005e1f94000864f09121f4a1bfc7db03da330a09bc01d00fa01ac09b8b6d128a00d40ba889b10de0dfc1d0882f009a041c45043a1890e06f442e8c09101a31340cf8c9486ff01f409b8487003a06f442e8b6d02ea21bc0948035003201ac0a5c14b0c3904de03781370ff90cee1d080b482df0e9405a4137806a00741d48aae816b120c2428c98809b07b4030402f869e153200ec07b00fa246c612887d006a19844404003865e180a000c8ab183622ac2428c6d0906121c000800302ba0074461802f02de059443f8871037a04dc0ad401d915602d42428c37003900ce2438869037a19f200ec003009a05940198001115602d44548a87067621bc233801c8677000c026816b000205740b7837f04d60cea1bfc4ed09b6121c42987e70ca50cee241848702b60994543813710b6042c40e4137890e05043278c4f026e1c7a00ec01d10d2207c081882d0212042c3f8833b10d9007600e801902ba121c13588050faa19f432981410466067c1bf404d8066000c00e801902ba000445580b511522a1c24388751026013432981410466067c2d487e506ff2e4c30c433b810a0532026ca870cfa099413588a302162092019c00300022a1c12780e70cfa2e3c13587b7049e19f4135816b103a040c415402f918605ac42f400380022a1c001802f01ce2e3c418810310062082017c003095a22c40178a87115602d445488b700fa230c4078b990b8900be45580b511522a1c08b8c28800722ac05a88a9150e0efc54384ab115602d4454833b005e036424285ff003e182431f830f115602d445484ad150e119c457846501b215ac2bb836506fe1f7c019804d1926000c3fb863b0836105c504845a895722ac05a88a9150e0efc05a88ab11520cec54380d90955171630d8119150d0efe0358b6d187e00d4642402f950e22ac05a88a9117601f443a80d9067612142d487e50bfe007c3048635185a0c3c0128365009a324c1df802f19161fea2d4c8ab188602d2000c8ab016a16a40008a87180e22a419d8485061e0dfc3f087df08ce01f425545a98ad613b42bc84db0906121c0ae85a902de05c40b5816510f2215443581410c9e272c4018a628b5322440b681691106218c42089ca89572164543400180022a1c03a8c07115602d4454833b10b100065438c07115602d4454833b10ea12ac5d585a9111a000451888b0800305c4543807511562e6430585ff0c1e121c2428c2d061e00ac1b2804d009e00040cf80b302821bf22d4ca87115602d4454887500ea15ac2b185c5180e15dc2418467111616a40b88033095a22bc5cc860b08362b5c61687f7005618ec596841710961f02256ca31115500ce54388ab016a22a403a888915c600cc2428b990c162ca402644ab950e01d460388ab016a22a42428c2d061e28c40148365171e2224019804d0c1612ac5cc88b108ce22ba255c4ab02e2202205ac8ab180222ac24284db016a13ac32444ab82e205ac445824f10b902d654388ab0f5e02d403e88b8816b19c446488ab0aee02d45188a87101e1ebc338833b114e15ac46088b3095a20cc3de841715a612aa256c8ab016a28c445988c10f5e22e46208365150e203c338833b114e12b408287f9176e2e646578165111e09ac43944ab890612ac38844ad8206208a255c4ad0956109205acab9171e2ae405d80b5049e22ac3d7867106762a1c4538c3d106a1fac4018c1e8fd7138c26d88ab0f5e154c1278a8716f61fac33e885898a300d41cf820b00c11fae0ba826b02061faa41ac8351062)) (q (ReplayFast.packedGroup 6 0x4a636685ed0d9a17bc23285e708be04d43668aa115fe2d4c094879f0b1e19cc3ca41358d9a2a8457f8b5302521e7c5af87a70b2a145c291852509a6163c2ad84830c621d6c3a8874b0b9615fc19083f3147e066c0cc862707d60da455185110e8904a615981bf02521b3409a42b382521b3455087a2826b17b42f7858f026906fe09486cd16be1afc0df412982521b345af8aa103d21e840f485ef0a4a17b42c785f905e50a9e2ca857f096e1fa45f68a9b0b7e0d340778092837f17b42c78aa10bf217bc26685250ba20aca094c4650252112a09ac525096e1d544b18601037d04a636685ed0bde14942c785f9054e04d40948b5f062e0bcc5af80f50c0d0bce38687150ce61b5a159c7110f910a9e36685ed0d9a163c57f8aa10f3e17e42f785250f1a1e54339873e826b0a9c35f82c10baa04a407986cd15fe2d7c550863109ae17b42f785850b1e04d4159876d074a180437e42b396be11945b084490a1a0acc2e485d908190ace224850d0b9e149428b84830896104454e85d9055e2f745708752826b149428b838f15fe2d7c55084650f3e120c0cd85cf089204d422583590bb6066427a419b83361cd2153c6bf058217543668aff0c620a9c15984d716710ace5508aff0f3e04d435d42a78d7e0b042ea812901e61b345af8aa10c62135c2fc85ef0a4a0a9c15982f316c21d22179c46508922d7c09a82f30e990ace3b687790c021cc2153c465089504a6232844b0d9a04a435f82c10baa0a9c38f84ad08ca11242e785d90bb612cc355841105560acc4cc46ab8d9a04a435f82c10baa0a9c38f84ad15fe1aac35dc5f9163a17ba355c129054e1c7c23284490d9a1afc16085d5095a17642ed84b316be0bcc2fc878e89671b3457f8aa10f3e17e43c5840d859e173c2968359079234ec5448183042600940428bf30d560ecc6168ca7055e1032256c4650892173c57f8aa1032a04d43cf852f0d76329c1ac83c91a762a2425684b28d7704d455085f90f1504d635d86010d762bfc23285350b2a120c0ca85cf0bf217b42c7844b0bb2176c16782cd09ea11241ae8aa906b610442be8135002a0fac3dc46bb95fe2d7c3d38b5f08ca120c0ca81db0b9e17e42f685850b1e1c442ec82cf059a1aec224835d15520d6c653857d026a00541f587ba8e3f1b345af8aa10eda2bfc2fc85ed0bde163c1d2819b0c021c7a37ec6730f010e9629287310e661cdc4b1873485e70e941794129854e1b345af86fd16be2bfc2fc85ed0bde16142c784cd0a4a2a04094872f0f061ce4339877a8e5f1cbc39b83170e691cbe0cd83170e3f1e04339877883371ddc339877e8253145c29284d308ca112c21881290e960c5c3a641298b9e120c38f85110822066418b83c90ea604a42aa41998332066c2e787a70ea215fc56f8a3c8e3f1c7c1b487448e3f0c5c1b487468e231f143ae86730f7d1bf63668aa1054e119437e85ef0a321e7c18b844a8dfb1b3459d860795421db42188756854f1b3431882a70d9a17ba247c2430476181c24742f38a16172c2bf831705e607a235dc5cb0a52142c27a43ed87da2f32179c2f317b91aae1ac8bf3010a1aac1d946b98a1e0f3c5e2865c8cff303c0c18ace8cfb173c07d436395f22c5457a4125865a04920d3c8e5034e2732022c04506c519c662985dc8c972ab408a810d12d1156623285588c93165c69f462b813618aa1f4c5cf162101ce1728072873714841cd40b3819202ca1b0c09910a1017e1b0805e809b0214026416f85ce05ba180c3e9060118fe04d8b168c7b026c58742558136095212bc09b04ad18ee04d8c38848f15842b185650abe091a315c221101518762868d32826b064c09a461981361ffa059c0970165183e17c8c6c84bb026c12e400380fa000a304c2cd086117fe28884108bfb2694495810f12fd17164c0892d021227022d4c981021e24b22d1c10511f115be08189808adb136426f83b28ad30c2450e454d821a04544b244f381b2035c2d744e58d3a19fc35c44b9979e29ec54244b39a762a241e4850d06b214b424284830002321c18183b316822fcc62844ad8a1a00041818bf3095a2bcc0148351102112b62b585630306303c5e28acf085630a2094c5cf06b20f24286852d09060c84553848907650476094811c89570ec41d684f484b3026c12c449581c2317c5c644898d5a0ec465043df95b2019c03183e507be00fc2978ca485930b2436d429580da17f213fc29504fd11f668d845c888312542b48396882f15b42df8c9b030a2c0a07fc0ff166a0a0201ac0e90069102e149809b04522bd412c82cb02e507860f081df13bd077648b891503ba247a06ac0d500fa119c5fc405f832e017c02343f98a26073c0ea812f02850f4e01680fd03061702049c093149a03f42e043bf80b62ba422043a58a1a14a41e984b90a9d0e8622a8322873b13cc1c343918a6e32fa1bfc59f05d213920d6c9e711c606b44e2436d8352144c169434188da1a742df8667094e2dda19eca5704de1292195c09b17a90c6e285852b0aa10c5e285857f0bb90bce29484b70fd2165445a84b317da06c42df849f08f20e741b687aa853f1a3c53d8bce83d3142c6a041758b3215bc09081590b7a102c141416f96c208a433981590b462afa0a7c985121625820a6cbff087d052e1848a34826f324c1c8864a824b0bcc00f863f1722) (ReplayFast.packedGroup 6 0x14f45248ba704322b3410b85931a32112c38c4385974e14f452482190e92085c2c980a90b9a0e142888a9b08b614dc1ac8041070e2e141d94385974e14f452482190152292422d860b089614dc1ac8351070a1cec6844493892627e2305c44b0e8911ee4dd88dd13662634305847a8e2f0e3438b835b18da1d123a8c5630af215dc56d449f893e0b6a37ec8970f8d0f961f286d780f61b5a249c9d9092627c22f0c57f16910f0e2238744815302a429e86fd08e611b41e185df0bc2144c38e87271686086c3a246fd8892085c29e8a490ea2164c5d386fd1a322ec438cc5cd0e8a1d245e184d68bc315fc2f046fd88ea2c6a31bc91712de043c4c845a98b52269a2cdc1ed0d590ede1db82670e31134e04583d2887308ac26981030e0e15bc29f8982874b0e944cc810b12b90e960838ab681530e94054846d042d0cf6523859b06790e9605483a50a7a1c9c38e8bae874b14f405483a5042e11d4393871d0e8a0d4401680e309ad0e961a68473074a10e2054c0a90b261bf4074846d049a10cc31b844e8dfb02a42c985cd0df91d1651289f70a7e28aa37ec8cb006902a6054847508da1bf42bf8d4109b60edc26b414f921a053c082810311ed1c3e0e08cd48e1b1d3438846fd815211b423a84550dfa135c3488a788dfb02a4236847508aa14f437e85f303c6318c13a8011014e2d2c63d82d709660da438746fd815210bc23a8cc709c6044c62f870c815314f45d38a49175e112405441cd96ca311c0e6818d095502a629e8a490ea2164c5d380a90afe350437e85130e8902a658d853d14921d445d380a88ea30d341f340a98e92135c63180a90e1b2d2c38646018206180446a847b12f51d2629e84830c4219b237ec0e3076e00b41a8866c8447088c3a486fc8e9b1d243a5c907021225723a4c105020623ea3a3c08507a5135e26b89c08e8b1c545a582d28e2b0a4c3a245a3842a0bac16c422392ca243c087898883c314f416d82d90c7a088c24181e08adf1c544c944d78ade269a0f1c4d7017a168c48841e18cda0da426241dd83c207740f189e88da70aec16c422b94b626ca05bc0b718e6002402a8252833b12a43694133833a08ac099439d89c20e723a2c3f3044216b23a1cc1b07151cee1c68739801a0c321c5c4db09d60e0a129c4db09d60e2a112c257044a094a39bc6d104061b520f1c1e313ad1cd611082568e6732a412b41cb84ae094c2bc81ca8d831b7c36a86db0d821bda398cbd301f60b2c0a1471d80561c72393c025004210da38ec027086d135e05e895a8943070c42743b781c60eda24fc2d70eb229820f0c1e103b90f0e37b8a770dd10a4606b8290838b06cc0e284f4876f1734062859f177d03361e180cc839314f426b83b707761bea0dac1b503910bee2e68ce909420bec24f47178a2a0e2204ac09500591c3619582d68397072c648460d8e76080c39340f7801603da098c14302621832277c4ef0e190f9603583e500d9033638b8933019a24f2277c07b09dd1c36277807f00ee236a311c359076505ae0b5816902e2274a089c6230225182e0b6816113590f961d483e4864712bc38e414f920204244ab411580fa0c8a089c14f022623f408a895287870344386404b80620f0c02e860b0406012a021c04300291836243857c86470cd442c42fb85f60c8a02ec2950c1a01720b5c9c702d62802397c9b3123204244b847159366040c4b8464b8c9624844dc810912ed1bfe38a86fe8e3f12bc3cd471989c6179238bc0d301a203244af47158e2a041408188e88e2b24cc08788ec8c47044c311810d021623c2277c4ef00ea01f447044ef91b201e44d8406d89de242403688d8800f0ccc0034711931a244c087896889671664259470d81ae032c49a44ef80ea01bc46944dd89ba13bc1c44707934626fc081897c8dff23ac49c810912611bf6481810912b11b5e038807711a11aee4c18109125d1ad604683e68d57038c21c447b866a11ea350c4db09d60e1a339c9db02c2278a32cc0d70e2d189e0b88cf68c4725544c2810911fd044e3118113020e04444794623829e041408188f48c2703d436f460794a6304a300c16102da25aa2fcc11f08e2047c2c9857f0352178426c8513198e11d42e182930bf106b651281ad11cd17e617482d2835b0d9c51041a782d205b44e241a5835a06940d3419b833634722f6cd350bc90bde57b8a428493092456085d50d8e1ad42f78a3716a9092617182e51466353c2ea858d0d6a28dc21f8a4301e61b545b0876d0ed219cc3b541eb813609220d7c5351655001e3118639000d05ce09681eb069605cc0d78a9105ed03b607684328ba3273c4fe8241129102f605e89110206042448245c989b606a22d5c66f08d516560bc802c8ab7282c6818a0e8a2f15fc2f084f395ce11221dbc3bd076e1c2a26bc7190dfe0ee438344d39326268c29f89a8899b07cc56c84f4844b08940a044b381360a4c2e044ad87721dd221ec16d10b110462bf8ae687e70884149825887d7027c07c41ff8cb22b920b7c535032a0b9c0ac8b6102de2d1c01e81fe874b00a458c436982fe061412c4321843e1a8209fc24b027d0bce285852b0a9d026604c86128567025c42841b7811a06dc6388c8e84630af45dc857904622c920feca2d1a3d06fe03e85af0b5613cc0fe419b89a210f20ccccfd025104d62728b010d0d)))) (q (q (q (ReplayFast.packedGroup 6 0x17c29e8351006e131402385970b6e04942de85a70ade100420280d30896172c534811508be14c419e40bd8896011a01bc40900be011c2cb85b7017a00dc08e870c806f00dc084411d87ca112a05ec047017a04fc38640bd808e165c02f85b7024a0534277817902fe16f42158707080a02f449f89b5131a26bc4d585810239053601e8108824b1acc225411584de2a7a05ec17902ba008c1a883a5022a0df4636800d00c2018c0f980bd095504562b780cd0c0204544cf899d0776049204ac109006e0252088c0f502990256084803d0129042633e8b9a817b20dc081882680bf011c088853d069a042421d80e303b204dc02f8b150c95017e29e8111069a011c60b810903b2312463a85f70876038c09b83e706e602f422b844b0b9617640898401080e074c02f403f87560dcc05e837706b2112c2e582b1008200fc5cf83e903262b7c00a82d3044e02ba088c047080e10040848c75159a044422585d900ed042608f8409021204fc02341098a7a042411581cd826e1c42084c53d022207340818109026e241a0e6c53d12ba041409b88fa827f165c200844b0afe01da09bc3a90a99011e204804682470d241c64047808e048c29e85ea8247011c08f853d0bee33b45a2832307520682088c409087101c619780708203142c15340c782fa04fa05ec35f0601024e1a6809281570a2c14640798a421102038c079026d012e2d08526808f011c2de8745119610ac565853d0096115c2a680470b9a01c42e2404b919a012a038c2630c91012e023842b1596117c2dd849507521712023c8cb0b2e011c4668034808f100402580470b2e01c401b80ab17a619f42d184110c1609642d987210db501c6204804b008e01c405e8457018d02f656388cd08be260446581cd017901c6023804b08121d0c563807081a70e9424f4071919a26045de80bc809701c4023859702020f0c2db81110096232c20080778a6e03ea025c9f7140605b44a780d311ce0e3c4d389f700ee2894202840914462604197804b020624b409189c0822301c415a410183c215fc6a085c90b96011c2cb8401080a15b408880ad0a6e0402088c5cb0b9215fc534840903d60aa408841eb84420be20f0c5971a8213642bf85c90b96102422f8a690bf2179415480fb09ad074e56d82a90225017e177805f0a8505ae2c68a8e80e313fc023838d09ba1d0c2cb84290e2e078416d857b03d60962023c047085610a429e837b0ac2158c04d85b705b6074c60e86b506de2ea45de81c7070a0e3c1d1816b00e1074e023837b01360b5c16d818f08562b2c29e82c10d7615345ce83dd0a2a074c39885fa86f7165c21584290a7a1704358808d183a1ad41b78ba906f61654180838f119627844fb88cd02c22ef423d849900e11ac6023853d05821aec35883dc8d77115c37b82490df11ac62cb842b15961ac429e854d0d7617ec29b84030b891aee07d85fa808f10a429e85cb0b9213fc6a0857f1a021ad41f383dd09be1384180808714d208a417c80fb008e32a205fc0bf00e60b7c3b9447b98e211ea038c94f140627dc4968a231442034c03881248b93158c2e446b38b9600d2358cc1b04a517ee4d389c1020a24b22f5cced0e89168e2e58a9b1a82136c2d9454d810e17aa29bc5cf164d127e06689b5137e26f40b6807f065e0a3a088c981143604444d3447b870a01521a4c349036e3402208c1c714aa008c0a043ed895e1ed21f2cb83188e02041cf83590a750896112814687731acc39543b786a21ac21c3c56705050db6266804085f30db416b41eb83d60be460c406d8dae01b2168c3b90dd50456066847b0c0226544ce816d02290ad629e83dd018d08662e685f3043104ae09589b6843315f415a8cde83431aec4e140a9834203ec05442178392085a085c971021627aa0d0c2e9034202a423a845518d2192c3488628842f28642a689288343085c0548c69034211d422a82190a7218a42f9864a855707d4314421b847a1b6a10cc0a901f6164c5a641a1826602a417480fa8267164c68c40c783922892054c0a90e4e1c74063845503422e0c236847308ea14f438680e3005a1a441a88cb70e8902a6063842f085a02a464e846d08e604cc6318c5f00221a445a5830d19a60e2c663832b05ba1b020e5c1c10b4506de1c6851107120d6c18641a18152031c239846d071a0d240998c6300220c32099c0c708da11d426b40c7815214f45248219069a17ac219853706b203bc07480c706f60de42e6853d11962e945838a03129e06dc0dc81cb0bf61b6a076c71103421d2c0d3828f020a0cb449340c784320d3421980ef042e14f45248ba70152031c10d8b62818f085c10c834d0a7a29242f583a918de02a40768a5d07ca04cc34880c68267104422581e2818f173410b8593069a10cc07487510a7a29242f58d1901de031c1ac853701da2e9c1c385b70556078c2c983590a6e17341bb844b09ea0b441668133001a00241f642ab86b214dc2d385cd093e14440d484f506e60aac16981b50dfe053c0d086db034e0a3c120832d13a10e1e2e08a9b0136127a1c2c515037213d21b8c35919610866348821884371734321821b173e116a10cca49159a085c2c98ba70a7a08641b88a710b760edc21c4371974e14f452482190e92085c05485cd070a0e1c208857f0a2206a422d83710a6e31c45bf84f4870f) (ReplayFast.packedGroup 6 0x131a07ec42d01f909261ea850d07110916105852f1a61080e101873c845703cc15f4227889207a2111c50b0afe0c5c5ee840c843b05dc1434219895e140a03cc31500f100ee01d8382818f031c2aa42178a5e082c666420589be139c2a741d9862a0bda018c03103be07620f9cb790a16144c10a41ef96260d820f5c16302da27620f3c00106061a820f2c32307fe1e9a0f0c63f19c21cca0ecc16d0409074e56c854b0a92328a0e6c599070e170a0e5c5b90b6a15f20e4c02716ad070e188830f005631820d9c08d19762c1c14240ff8b3203fa0d8c09b172906b65b98cc50e45067611082930cae16642d64115853604520c9c2c90ded05ae36f86d1058e1bda0a7cbc50b7d05361e48ca719c613a40d98ccc827f143c552413789be139c2aa40ed8a5a0f240768a8880ef014c1eb8076818f14a406383f4824b021c1ef40f781de2aaa021c0f719c20294021411d86a20d342a940c786a20d342ab40778a1a047201bc125006e17240928429006e30b427184eb09b6158c21585970892031c03b8bf307a5049622588cb006d04463a385890aa903b665183b2817b18cc36740378b2e031c01b857f017a07a42e7844901da29a4154864508bd00de05e80c7006e10ac2148c77008e0b6a076c5cf194e0abc57040bd806e10ac21480bd018e011c2cb84090b9a00d438a82d2817b031c05e81e9006e10ac2cb84290afe1d1c2248a7d080a117c2968622817b031c01b842b08520b64023c20f159100de2cb80ed0b9a011c01b852b0c8a115c45282a9055a10042048a690b6615fc05e404781da10ac2cb80370c8a100420480470afe142c10c852b0a16155418d84bf0b1217e4386404781da00dc20484010b2e1914295842b026e15442aa85b7097e2f2410c85890e1900de02380370f31011e07685cd0b2e011c088857f018e19141548a688223011c07685cd0b2e031c295864508ae229415482ad080210242d980bd8aae34dc5e48aeb088e078a023c0ed008e15fc2e6842b0b2e02f4534821d024a191416e82c102210496295841900ee05aa05ec0ed008e165c2e6857f006e29a410e876f0582044416e82df0bca14e439f404781da1734215859705821064092852b0c8a0b7420081370aaa02f41da8046826f1004287832b05a902f605e85510b66087408840bd883202f43314125806e0b043b787a901ea0c92076c0c70326031c09f80ed058205341248137029e258c54487a3024a1e1a09bca430cd21b3409482e50e8205bc55887a281db0b040c987ad01da04da09fc0c70df204fc0c9c1e908922a2422f416b8d0e1d9a09fc13f05820536124879c827f0b040a6814f1512092409f81990f0d053e1248790829b290c33486bf0252175409fc2e30ee104de3d687930a0a2a243c440778a1601da092c51f02d504765dd8554822b0a6401640ed952a1752066cb050cdd031e01b86f2817b143403bcd370aaa0f5c5e240479586175201bc53d006e011c241864f00ee0edc036407780ee011c0008303006e193c29e80bd0c8619e435040bd890614f445e80bd01da219a05ec0010606120c29e842914b21a0a04ac25905b501de01b80470c9e00bc036c00106061a0a023c07708ae01dc03685cb008e00dc29e8419012a033406380bd03822e7c68081ad0e0a1d8c38140cd80ee025401b806d008e10a42cb842b0afe10143a3857f0ada06a204ac07700da172c01b853d012a031c05e8b9f0891025603685d9006e2fbc03b80470a7a10a42cb842b0e8e1024202813f08920dc410a82cf05de044a03bc45f081201b42e58047006e14f45f7809500ee31d406380bd038606c4167853909ea03ec62e80cc80ef00dc04a806d080e2fbc2048401008e10a4215857f0e8e01dc066c1c90445025629e803700da117c04a85cb008e144406683050245025603685cb080e176422f840100ee00dc39284090a7a025463a80c7017a14e42508c5d0e19025629e803700da101c22f84490b961764534840100ee1c942028409085210ac04a8747172e044c2f984a106b608b204ac21505d614e416985e5048a025452c8a9a821313dc34b40d39576079205ecb63196e10ea049c0bd071101b60498037021210041d883ad01a6112c0364109821200dc5f784090c95042601b853d021207b422c8c6b0911042601b8bef08122c5438640ed8e3e0ef41f640d3806e14f416d82d9018e165c31e40cd8a7225cc5d04093889600dc5f780470a7a1024203845f039603342f2853917421ab404940cd8896166c58a81e2818f130c63a8ab3087502f61ad8cf0812b07bc0f384a48127113c10b405f89f22a02023c53d006e0d345fe8bad06b2017c04a834d008e024c21d4095898614ec5b1405f881214f402f8bc9026e192a049c5970856024a02fc47f0a7a00dc1a68bfd00be112c58a85fa80db2334250405f83da11641d58c6b1941011e2bf843a806f00dc2b58483090e158c023853d00be19b41a68c17017a0e644678323033a170406386b680bf00dc29e83510cf6301424184c90b2a299a01fc6b70da100de08f80370a7a33b402f4037806e11240234037808e04fc2048037012a011c09f8047006e0dcc29e8b9d00be05fc0118597024a0d4460b85bd0b4e102401f80cd00d9025621585890a7a1d340e6406d80da053c20280ec806f017c2db842b0b2e0d4401b80950812)) (q (ReplayFast.packedGroup 6 0x40e9414d800205320e2c001038906ce00081b2827f000409f41b1800206c2021c0010085086e000847a8423000463e42098002335a101c00106d906d600081b483f300042664173800205ca0f3c0010929075600083e8839300046a541258002049201ac001006906fe0008304837b0004553419380022e7a0c1c00117e905fe0008ca6815b000405640a1800202820bcc00104d105de0008a6c82df00045f8415f800209ca09ec001177904e6000838082630004142404180020102088c00114dd03b6000857c80331bdc00c845500db259c37540198dee113437c8019022228cc2c6806d0a1a2fb4378406d81da01b404a861e81db11440764019889a006437c411d8de6160c375401996161bd42e7811d0a1a2fb400c8a330b1a259c384401988a2006208ecd4f15821b1c08e806d0bde0b74379805f04522cc4115411d88a21bb2088cb3f16161b9a076cd4f167e1b8a00cc0010a1a118c1ac8ca70a5a2a24076801914620e72074c2e9045e08a4174859f08a61a445a58a47157e08740e4815a81b71a442c98b4f16960ba4114853117a62afc0bb87c30b8d034e2868bec819f1a9c0df40bd8a56114c287854f094e0caa00fc50f031e007a04fc09f16cd02de17586d4810b000404280d2815f025437c40ab84061ca204cc0010b6a315204ac2e30dbd01fe000827080ef00045f04071967a2ac436a816f0de101b628c85230e1500fe00085b9092900ce29280bc805f084403b401f8b9e08c200ec565082d005e0b48098800b0c2438140019196000426d85630009000600080170c9e01b2002c5dd000a112a00bc00100e22064014802f10c2001453a8c290ddd000603f8001073201c424184c109c6136c2aa868b0732121c183803e8003005c00f800500e20004624835100fd000603884e309b600cc03884e309b6120c260853d0aaa0b642f1833b02ba0b1c06d807f094e000437b8b091a72221442688c511261af400e820918ae126c09c862d0155007e00f807f80e2138c26d80338aa230d200fc07106020d4418e8179000a120c260811d04a22e0200bc11f000b11bc236800506022914019400588e201fc18088030602302400b801f0f2e01c427184db15da005c1808c09003e022c0738c210466121c0de80cf000a13b4192807109061304193819f1532057a00fc4ed09b6007c12781d1073e1bf200bc01700ff079c2264017802e0934019c8030f2e007e03884e309b6120c2aa84c10cda30543d3401780e2138c26d8483089a005c6a185550982092a00bc4e30af2005c32781c10116007c5f386790129007e40382f8802f0d9418d832508ca01c427184db09061554260866d0f4e305400b826b006601c424184e309b61554260866d00fe007c31a83c51179005e2bb8579015e005c37e4071816e15ac2b1813d0b820c541a88643026203a403888ca81d315e412b825501d21e92038c0b7027a190c09884db00020c0c2758c4b00e22fcc45f821a80e30cb405b856b0ac604f42e08183005e0c541a886430262136c2ee84e30af2120c2428465084e10bc0fc81110f4a011c2698255032601c209ec315027a093c1bd413d852602dc62581310db6227440a824310c902de098831500020c0c2bc833d02fe0e2c129834d011a075405b825704aa03a409e40b78262075419e8001060605fc1c58253011a0c5426d856b09da15c42b185c11876074410d80e9016d075619e8001060605fc1c58253011a0c541a68115062a16f40bf865306c105fe098825909da136c19e817f06f2075418a856b0af2121c2b185dd0b820c1c12a823d18b60dc211ec57904aa136c27681d5047a06943914259826213b426d833d02fe0de40ea83150b7a09620bfc131062a15e4153834904aa15ac27184db0906158c2aa817f0b810a9e098837d067a079c2b584ed09b6158c2e08c3b03a20a9c10d437d8ca60c541bdc5bd00d90dc615e83b911390d8600083030c9a2322196c4db0262158c2ee844e84b30cb4036413191960c540988037884e00da098c131062a0934074856b0ac611b421983510b8104c62b58563026217042538579090e096461d83070732186437b4259826215e412c86a30db50d6e05486f282630c542de813100d90d2618a85bd09c6136c2a7824b8cda1bca098c56b0aee15c42b1817d049604c219ecc2300010cb6243876480ff0074422807f10790b1e163800080e3000418187ed11361f643fa80711131057e432815f10ed0cae37886ed07361baa067cc1f019d036e06d8b7d108d0c960008335066e22da18dc80f10010c56598856b0ac6170c6108301982200020bfc17f0c41036e06d80d9107d033e42380cf10350be62bc8487060e025217bc08b003212c216fc50b0bb9047627184db02390b6627184db0aa220a42aa4137826e34b2140c3a907b90476204811c83d707ac339411d823a1aaa10ec21d05010b566918bfa8323002c004819116490b26287852b19ae023461742c7865a0cdc45842bf84de155215ac58717b216ba158c4450a223392120ca0512a209044ea42af89c21a92154c49d0f850a9e05d80b900423222150c5cf1a150a7e4a68a2707de287a00cc08b00320e0214dcb050b5502f617080bd05410a362c3829e835b2dcc0d6875e85172c3436442878a5a0d642e583170732128454440f381e610fa137c5570a52) (ReplayFast.packedGroup 6 0xe00189b3023e005400189b2802b11c44fb4013858a1b7a001c9f7022e000c397888700c6000c4b881170ade1cbc04f894102162c544f38015196627cc014803d0196011c00989f90aae01a442c86030c2202cc12189c502fa08cc37983bd009e067c0a34013800625c408b856f0e5e027c4a0809702162c544f38015196627cc04e89f51a7a03541198243138a31b40098c38813b03bc23685bd197901a60b2826513b1005600a89e3022e000c2b7872f12e232cc4f98029007a032c085804708ce27d462d8b15128207844f382b30c2209f430189c503d605c40968c3913f1018e09e88e2802b000c08b872f0ade00f406580470232185c31c89e3196627cc0148659138a186c085888710b2189c0ae81eb13f204b40fa82ab04ba056c154838f04ee12444f880ad06320bc400a402986720cbc19a89f513e227bc1d78405067d000e05a800313ea00a420989f10662018c4c98803128201a423389f31966246408689eb04ce2c544f189e7047e0274210829080d3000c4fa802907ee104c4f880b50662011c0348425017a2e2205ac07d00ea01bc4f988e318662462034c029081e01a444380b513c607ac0d3825d0182057a05ec0f513ed02d6014840f110e03840f3826b04c6026c4ec816513f202c60e5829c80c7000c014841313e210542078887020e27ac133809d00c625040d88a4a80c7041448c89f5110e02c44fb806308ce02d2031c9f513ee02c4023888700c602d669e806113e5027613a81ea80c701f4198885880c30ea42378347024900a60348887018a00a403089f300c60ea4092846f13ed018e00189f500c227cc0318c7900d2031407089e31282011c48c806f020a04344c989eb04ea07ac317823f162a279a031c337066227bc4f882f51715018603480c501c2000c4fa804708ce0ce405e800d00c2246408680b513d501864fa833908ce01f407089e30042009c0148047110e0184031838f075e0484068827b013a05c40d389f904ba084426340d193e204840ed89f5067227640f58605041a189429e81511806124a05ec069018a008405e89eb020e04344c98919007a32e43408153002902f600189f50672119c03480c501c2011c05ac27503d6027603e885880d3000c4fa8117014a264c082891900d20ea44f9846704621bba034c0a51326041448c809d001200440018063004a0c3469e4003808e221c07180b5017a27ac4f18c6918c6102462f8993001e002404e827904ea06c4082894103d62464065800300d21a44230846d13ed000e44383b107520ebc1d689f313e20cbc00181ef0c22279c63389c5036a0512065c06b00fa018c1d489f2817b02d413389ea816b041c6348992808f221c06c80d7019603444fa89e312e2250404e8c7904da098c123840301d900062878000805f0f6c617401d884e00742e3804701d600bc049cbc70aad011e2138231005f109c07f801d884e00bc00e80190f0e0064228801d12ce1bea017c0f503d100b60b5848c803b129c2724019803a011c25e83d50a1a3274016802f003100b600e802c805f11c4049402d88da187200ec047193a0f5400e84bf005a0064213808b1a6214ac297802101a600ba00cc019090100b664e8ad11316006200ec047097a12fc1ea80d3011202f405a8d31151214ac4c5801d005a0a5c06f81cd0f86055c3448462817b02240938245022102d62cc8047097a12fc56780470a8e022425e84bf07aa034c0938565005a084c11780df038a053456a8689017a118a023c3d5040a09c41248c9d1a4e011c25980b50b32022c286854f0a5e13a41e080fd0ace09cc1098c971a1a09fc15e82ee84e7349c1ea820504e209240458047041e262c52f85c681fb16fc07e85c0808f349c1ea8271090210bc2168047040a09242868383061a00345fb427188da0f5464e801884d314e42f2425999861c3212bc4530741024612b8607011e024212bca6b08ee19fc2a74211930e084212ac03504ad094e01b8b3084a3106c0c8423d85a60c5a118c0f50901036e05480da83f711141ea8d310c3a334c2ab852918da0d2c00684c7004601520dfc50b0b9629942228d31037e18720c8c669086a196c21f846b02060ff20c1c21f166505de15781fa81ff0f6c1ec823080ef11b407a402f824e16640bb8557055e12fc2db85bd178a084407f82ef0452060c03b8b5d0c1e0af401782da830708a42cc809b0526102c108828282f7085c0c18ad9150503d60c884450dd206440bd823d04a203ec2e584450a1608ac22986df01ea110c332865104a61bd4376841d0ba6235c23783671341094e2bf8593068108ae295822b1a21094622286e904a61bcc221866709f61a4412886d484a71b9422a86910dc212b436a42518a3a062a11ec0e902f7064411e817b04a2330436f80f50df210fc335863309aa0b0418b86db043e1a6c2c386f484a3142c126824f8dbe03d437c8a5109a909361608b37035905ee0c8823d088a1ba40bd8beb02971a7436d86670936052c368424b8da20b042f0423d8322111437c86e90de61a7433486cd1a3e1bd40ebc5990afe04d20bdc2cf1992144c0c78b7103ae19c4011817b0c8107e628c83090ce9062e0c58d0683ef2bac0fb81f884630a5c2e3419188de0062000c001032108be00082f684570004164421d80020a820f9c00103e5072e00081ca83a7))) (q (q (ReplayFast.packedGroup 6 0x2c2d3828914e6144c0e781d10dbe00e40c686d50a4a0b8405e8a651862015a005c5a702fa051c28985df001629fc031400b82fa051c28985df005630340058661025e172c2d385e71862309c02b836500a204e4137805280d701dc0074069868a1c6a02ecbcb091500fe29581be807710c40d6402f96d6320c288803a805b00bc0758127003a00fc1e6852d14be023c0418557026e12dc2dc85b5190e01dc17e8a8b02f200b201fc077005e01e4093801d08ca01ec1ed808f0106155c01f805d04c2072c5ae85a880bb023c2ab84b70652020c0938069007e020c047806b01d6169c36a81dd00fa0d8c5ae805c80fb18dc03e896d122a043c4c7407d82c2077c495892511de021447c407b94be00be017823080f301e411883db07b20454610407981ce049c6108099053213c4049402f87b60f6414b402d83d2049c00c814f0122290401784e101420aec369802c80eb09440944029862e07a4224828700520b4a037c59f016d01860df8cb5011501660078b6f090100d60d9805901121202007cc9f0dd2018469582cd006a1be4037800f0de901be04a8ac4806b07c404d81a90a161a44033400f8442026c0d4850b03e2172c2cc84b3166200d41b4862107e60504007817500cf0854012800280c3026c0d4850b0de5017612f80b0809b026c0bc87348083019c29680408097007404f404981561e52021c5cd045500c6126816a805733041fc402388f203d200dc597006e170a00bc0230235001e003801b0056005c56e401b876a001c509801b128e343c1f78a1506e6156a015c06f000f001c2368a14800f001c4ba811f136e040c4cb812b0056227c09e8a150896009c22485171516175c63a8c191a0a2bc2015c031132e11fc01540319792001c659812a8037006c00389750062265c0218083021e2472021ca151422006a018caf90037006c4cb802b936e001c0818974803700ac00d80f5142900ae615809b142a009e279844a803726dc003897518b6040c4cb4007800e005e6228a14800f26dc0188007157a01d44cb40078036005c50a8add08ca00c444f802716ae32b465988e508fa116c22e800704ea0e9c1bf869116c6152c0214027806231e44db801b08ca005c56e8a15113e265c082891d186601e403088e4802f006c2328031136e012444f80e318d2265c01387b30096251c6318c5f141a003c004805d13f6041c00b8a07139a09d403f804d0c7607ac50b83331472169c6a44027936e31a40158996803700c44db801b141a009c55e899700de012c015c1051239009e00d8a0d0056284c01389b70062012463c807a8057006c0158a0c80970d0c62c801118c500ae6348997068600c44db810518c600ac48e401b936e227c03780e318d2265c03e80a313f604140838c6318be2474503800f0012029c13c80ed009a000c025801b0666225431d8a16814701bc02ecc6900b901f60188c7880eb041c03a407b9a1e01ec4fd816900f901ee50989b701b22162018c409006201ec037407d8192273203dcadd142a01ec1b98d0e80c3285456e889f000e0184687407b9a06343a02ec05d00eb099c503406f942a018e07a86ee80bb26dc0838996809301f403a806f141e2394619891c8063103c44f80b31495009e19c80b51716283a003c91d136e27ec0018049020a04ac4cb80a518c6284c06589dd0062067c0d28007141a197c01380dd0449001e01881ab0346077c0b680d700f60cc40518295040e0174147841f000e1b141ca8062819726dc0868275140d03264fd889f02c605b40b889dd13ce285c6468172816b0cc419b8a0d05ea282a051c33100950216064833110f501e60e9828119860ea41bb80848057004462c40258e6e1bca00ac6eb002a13ec54b86f6802b1bac67586f50afe00540d4802500ee1bba012c46506ca112200ac6eb0a261b4405186f9002a06240c386df0daa00942ed8430804b009437783650a7a0f7426c86eb05a204ec2b484a70952320467a86f0802b0d4c28d84fb0a121a34365869511be2bfc55883f10dda0b7400a86f0804b01dc03c82d106ca0c24012831114390096012802b19a2032a03cc57f0dd60d4c1688473016a0d3c25d85750b7e1bc4376858500f102d61b28d030a7a0f8418484fb016a27b2051c5130a7a2e8c3488737000501e6254807881171c3c28880a306ba003404581c1160e05bc18683828197262c07a8ad081870d640ea40b586120d5434e84e50cce14fc67f40538f4e161c2108a8d00a60a6a056cb6f01e9025e1de81fe807b142c01e80ad0aa9014e58280cf012d014602980b5193a0d9437c86f500a2144c06182cf031e28ec16e85728187347c3638a93046e1b7459786d8818306e45da40bf837204c2029c36508be014637480530b9614f405f82cf031e08a415e85ff023e2d6c6608cc909822da4028813d01f2029419181a0817f1ba42e5819305de02fc07d86131331014e53285cb0562144c1ac8053043614cc02880a3078e111464e853d09821d1205ecb89056902d603b81f0816716940d840ad810e080a04fc50b15dd027608e86f6802b005436a4097819a11a2034c52f02ed018e1c986928027004c37b404f8a4a0fea009c0130db5012e06b807b0879011e10a8002807b07b40f9402988be0d640e48222802b169455a8159024214d40aa8197063e012c11680c316b1) (ReplayFast.packedGroup 6 0xdc12a80271199003e4e08d471435000e001809c801b000c009400b80061bda004c0030895001616b8003800600443684003800a000c288857f0bba005400786ed04a61b6a002c0150dda001437a80030a22003436d801117d200c400b824e800b1bd452186690d9a150437c80050dde290c33586330cce2f8c3798d1717ca0b74309802a8007000c00780248007002400186e90df202540cc4003800a1bbc37480150022172c014857f0d2200bc019800b000602cc149801b0d320672001c011000500ce0178011009608f2017cbdb0d22004410a80328053005437686e90dea00140068b89012e1bcc01484570be21d82014c005013d0096002825b0db50056002801505ba1bbc1fb8025148e1bc42c880290dea107c0ec83910dd500a600786db05ba22b437980a91661009600786db002a0b7469080ae802b00a400786db002a0884012802f0dbe0b3407982b8805f00a400a8167004b001437786690252345c37c40158052005400886d1001e1b6c0c481870dbe088436a82cd056d0056002800f0db600a437780250c621abc09486f9002a0b041668a2f0dbd00562cf8005001e1b6c04d80150c561bd4144858b0a890096002800f0db61bbc0148025058209442c2858b0c560a4c37a4025801e1b6c0148011005e1b7c30482cd004a2792017c66902cd00a600286ef0052163c03a402980521be41748612805300a437c843f0cd618cc333802b8022003c36f86db0da2026c0c482a505820bb416f86d50de6147427e818b15ce1ba2014c2e90df1008617f83eb009900466608010802b164c2f64011801e1b6a001c2150e5a000a005c19f0466002a007c00d0dea15fc00886e9001e165c09a400f800a0044374800f0df21bb434e858f0cd21b3434782270de5004600280110dd6003c11980290a22003c11986f300a2002c06180668023290c1ab8005001e1be4291838f0dde199c334849b0c8e1a14366812911be1bb400886f102021bcc00a83bb072e0144189812100cd00462cb82dd001e1be42bf858d0d1e1bcc18b80370b7e129c24b850302921b446948b5b00e5003e007861314a2004200bc4570dd50046008800f0c26005c16e86df043e0b0c12582a2802f00143778593026609a445684570daa1bcc37583bb077d004600686f4801f2f9437980050dde003437a88a516b6003c008860d08ae036a008cb5b114a011a007c3bb001e167405b805b15d2290a007c38f000a116a006c0050dde0034007801108ae2f8c37540118dda003c2c5841f03221abc5ef400f8de60034007843f0cd618cc5f286910dbe060c36a400f97ca184a006c6f9000a161c2ac8b89033608e401c84d1118d0026377800580ee001400786db001217e4006851114ca2ecc22a845308ee33746688017036e00bc06081c1038e0afc26582fb007500360048475001233440078bb3062228a2004c011004200fc00285cb08a6002426c8513006a10640548784801300840028011007e114c01e802b0102172c6a080430412015c2f98531001a002408984c103ca0c3c5eb829e808702343938480807f0014285804280430044002800f004200fc229804506b61202022c47306ea28a2008c005002200f42888afd14ca157c5458b1519ce139c2f2403d800a012420c845308aa03ec54580a9008a00f43c24049801e30ac1188d03145100f6285852b043a34ba008c011005600f46818473145100f600880050b96120420c845301521e1429581e905aa012401e80e303c5012600280a9083210dc1a882f30f09004600881230901004657e82b1193a00ac002804900a60f4430e845308e603140088257061a2bec65581e5053d014e3868afd0abe144400285cb198607dc13440498abe0124070869104b10126239861d19de03c4348805319860122029c531148e09d4251404983ca133a015c00f00b2292c05c80090c2a1c32005c2d3035a001a002c005088a299437c805d00a601ac02a85870db6002c16786d1009200ac379400b8db6172c16986df00a2030419086f302fe1b2410b86eb0daa0b843a7400580c2019403580530df21b6c37486f50a020c242c3800b000e001424782350aba0daa002c0070db601a412189c9038627fc002858700c501a64a18c2700160c44002894a80cb017403580ad17660162031c23b04861a7c4e486a903862f442d7406180d60184167814b0dd10186160824e80bb1be402a83b50b621bac1e683c70de607e437440558dea014e64e81d70dd101262e58a65088a07ec030861c802b0054374403b83ca0902017cc830e7200ba019c0490005008605d80210172002402b8c9d185602b402a842316de172c525848114ca0dbc1ea83c70dbe0b0405f803b00ca1b5401985f3022500ce36d821f00661be201dc0bb19de06bc0f28a2a8073161c1458d44805708640fe86768047173c56c8087037a0102005c00b001e01dc005809b15ce1124007400b8016008c01580070302169c1448c31007200ec10940398b0e082c36a85250bd21b2432a85448057008c697800b0b4e03dc07a4023801608042d38289004600ac292851f0a3201a436a402b94ca161c2d3802b0e021404184805d094e07941aa85b107c61c2c5a28712805712bc084400b8016008e37782890ab1002e2d3800b0a1634bc07a80230aae0614063400b8016001c01d80668017)) (q (ReplayFast.packedGroup 4 0x341af830b002e005411886db149e01dc07280df0ba20ab401140118b9e0b9c01e40098012001400985cf0bce000c008819500e21b0c374803508c5004600480030daa004400c86ed000a006c3638a930d3a1ba2008c00505ca1b442838b230de9003e00485e708b900260028a33000a00242f380030b0e163437a86f10066117a004c0050006007458586f48007002c00186ed0972001601280128007000c00280030016003c08f800913821be428c805f020e187a002c01f00220012012c00f0df1007e01d86f900160a3437a400388a2000a00bc025003e005a01dc00f0025008e01189791336043c49140238bfa0fbc49b88ef021e24ea010c00f0df21bd42c38a33001500360c782cb0bea33642e78bd30041001e01485cf007e008c01d4005800a00340034017802e1bca00ac0150de5008e01186f2807f0104379401980321bca00ec01d0de500f60bd86f2800714f4001403b842e1bca000c0010de500e609f86f2806f1ae4379403582fe1bca019c9630de500c632e86f2805f0f3c379402d902e1bca015c3cb0de500a628786f2804f0f343794025841e1bca007c00f00dd007e5e98142801f2d440ed80e905d22d2c08f86290012003a00dc2e5009d005e0dd801e802b16f401640138016184c25a40118b2e026c59882930442) (ReplayFast.packedGroup 1 0x2c000800f0009000600180130012008400c818f0052173c00280110daa01b41728027006e00bc0008039005a00c4015842f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17305 : (runProg 6 (evenMask 217) (s17305,get4 s17305 0) p17305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h109 h111 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have u45 := (R (R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96) u109 109)
  have u50 := (R (R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96) u114 114)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s17305 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6110,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R Z7728 u46 46),Z1182,Z1182⟩,(R u111 Z2216 111),Z3353⟩,⟨⟨(R u68 Z361 68),(R Z6478 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u91 Z1390 91),(R Z2506 u128 128),Z3786⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6924,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,Z1706,(R u53 (R u50 Z2759 50) 53),(R (R Z4845 u14 14) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1970,(R u121 Z2976 121),Z5556⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6214,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u42 Z2254 42),Z3495⟩,⟨⟨(R u65 Z421 65),Z6578,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1469 u61 61),Z2660,Z3837⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z7008 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z1808,(R u53 Z2818 53),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨Z1077,Z7383,Z1077,Z1077⟩,(R u111 Z2008 111),(R u121 Z3039 121),(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6318,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1302,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3675⟩,⟨⟨(R u91 Z529 91),(R Z6674 u46 46),(R u91 Z529 91),(R u91 Z529 91)⟩,Z1500,(R Z2713 u114 114),Z3879⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z7117 u64 64) u128 128),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R u68 Z1851 68),(R Z2880 u64 64),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨Z1116,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1116,Z1116⟩,Z2053,(R Z3100 u128 128),Z5808⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R Z6386 u46 46),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R u91 Z1369 91),(R u111 (R Z2452 u79 79) 111),Z3733⟩,⟨⟨(R u68 Z580 68),Z6823,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1568,(R u117 Z2741 117),(R (R Z4815 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),Z7193,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u117 Z1913 117),(R u121 Z2931 121),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨Z1137,(R (R (R Z7629 u46 46) u64 64) u128 128),Z1137,Z1137⟩,Z2079,(R Z3207 u128 128),Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6126,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1208 u32 32),(R Z7744 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u111 Z2222 111),Z3373⟩,⟨⟨(R u68 Z371 68),Z6494,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1394,(R u50 Z2576 50),Z3799⟩,⟨⟨(R u15 Z710 15),Z6934,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u50 (R u42 Z1729 42) 50),(R u53 Z2763 53),(R (R Z4854 u14 14) u78 78)⟩,⟨⟨(R u53 Z1032 53),Z7301,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1974,(R u57 Z3001 57),(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6234,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2276,Z3550⟩,⟨⟨(R u65 Z428 65),(R Z6614 u46 46),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1474,(R u50 Z2667 50),Z3859⟩,⟨⟨(R u1 Z814 1),(R Z7023 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1816 u67 67),(R u117 Z2833 117),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1090,(R (R Z7397 u64 64) u128 128),Z1090,Z1090⟩,(R u111 Z2012 111),Z3072,(R (R Z5648 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R Z6334 u46 46),Z228,Z228⟩,Z1319,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3686⟩,⟨⟨(R u4 Z548 4),(R Z6694 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1518,Z2717,Z3883⟩,⟨⟨Z917,(R Z7141 u46 46),Z917,Z917⟩,(R u68 Z1859 68),Z2895,Z5263⟩,⟨⟨Z1120,(R (R Z7521 u64 64) u128 128),Z1120,Z1120⟩,Z2059,(R Z3104 u128 128),Z5866⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z6402,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,(R u91 Z1374 91),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3739⟩,⟨⟨(R u68 Z587 68),Z6884,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u91 Z1592 91),(R u117 Z2745 117),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z984 4),(R (R Z7201 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z1945 u46 46),(R u121 Z2935 121),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨Z1161,(R Z7656 u46 46),Z1161,Z1161⟩,(R u121 Z2123 121),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6028 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6154 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1224,(R Z7759 u46 46),Z1224,Z1224⟩,(R u111 Z2232 111),Z3417⟩,⟨⟨(R u68 Z378 68),Z6526,(R u68 Z378 68),(R u68 Z378 68)⟩,(R Z1420 u32 32),Z2613,Z3823⟩,⟨⟨(R u15 Z717 15),(R Z6942 u46 46),(R u15 Z717 15),(R u15 Z717 15)⟩,(R (R (R Z1764 u66 66) u106 106) u114 114),(R u117 Z2787 117),(R (R Z4871 u14 14) u78 78)⟩,⟨⟨(R u117 Z1059 117),(R Z7339 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1984,(R u57 Z3013 57),(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6274,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u121 Z1280 121),(R Z2289 u106 106),Z3595⟩,⟨⟨Z440,Z6634,Z440,Z440⟩,Z1479,(R u50 Z2680 50),Z3866⟩,⟨⟨(R u65 Z845 65),Z7037,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1827 4),(R u117 Z2843 117),Z5224⟩,⟨⟨Z1104,Z7428,Z1104,Z1104⟩,(R u111 Z2023 111),(R (R Z3078 u58 58) u64 64),Z5675⟩⟩,⟨⟨⟨Z264,Z6350,Z264,Z264⟩,Z1330,(R u111 Z2432 111),Z3696⟩,⟨⟨(R u4 Z557 4),Z6716,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1544,(R u53 Z2728 53),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R (R Z7172 u64 64) u128 128),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,(R u68 Z1864 68),(R Z2907 u128 128),Z5281⟩,⟨⟨Z1124,(R (R Z7551 u64 64) u128 128),Z1124,Z1124⟩,Z2067,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z5970⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6430,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u91 Z1379 91),(R u111 Z2484 111),Z3759⟩,⟨⟨Z595,Z6901,Z595,Z595⟩,Z1659,(R u117 Z2750 117),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z990 4),(R (R Z7237 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1959,(R u121 Z2939 121),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1165,(R (R Z7672 u64 64) u128 128),Z1165,Z1165⟩,(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R Z3237 u47 47) u61 61),Z6050⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z6170,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1233 u96 96),(R Z7783 u46 46),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2242,Z3470⟩,⟨⟨(R u1 Z392 1),Z6542,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1435,Z2645,Z3829⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z6981 u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R Z1788 u3 3),(R u53 Z2808 53),(R (R Z4885 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7369 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2001 u47 47),(R u121 (R u91 Z3029 91) 121),(R (R Z5634 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6294,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1291,Z2293,Z3642⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z6658 u46 46),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,Z1496,Z2698,Z3875⟩,⟨⟨(R u50 Z882 50),Z7053,(R u50 Z882 50),(R u50 Z882 50)⟩,(R u4 Z1836 4),(R u117 Z2847 117),Z5233⟩,⟨⟨Z1110,(R (R Z7460 u64 64) u128 128),Z1110,Z1110⟩,Z2033,Z3093,Z5721⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6364,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1338,(R u111 (R Z2448 u109 109) 111),Z3719⟩,⟨⟨(R u4 Z564 4),Z6781,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2737 117),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨(R u91 Z961 91),Z7182,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u117 Z1900 117),(R Z2911 u128 128),Z5305⟩,⟨⟨Z1128,(R (R Z7577 u64 64) u128 128),Z1128,Z1128⟩,Z2073,Z3203,Z5990⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6450,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u91 Z1386 91),Z2491,Z3776⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z6913 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,(R u65 Z1694 65),(R u53 Z2755 53),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z7268 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1965,(R u121 Z2943 121),Z5539⟩,⟨⟨Z1177,(R (R Z7687 u64 64) u128 128),Z1177,Z1177⟩,Z2198,Z3337,(R Z6086 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6114,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1186,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1186,Z1186⟩,Z2219,Z3355⟩,⟨⟨(R u68 Z365 68),Z6486,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u91 Z1391 91),(R u121 (R u117 Z2544 117) 121),Z3787⟩,⟨⟨(R u15 Z706 15),Z6926,(R u15 Z706 15),(R u15 Z706 15)⟩,Z1712,(R u53 (R u50 Z2760 50) 53),(R (R Z4846 u14 14) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7292 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1971,(R u121 Z2979 121),Z5557⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6218 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u42 Z2258 42),Z3498⟩,⟨⟨(R u65 Z422 65),Z6594,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1470 u61 61),Z2661,Z3840⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z7012 u46 46),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R Z1813 u67 67),(R u53 Z2820 53),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z1079,(R (R Z7387 u64 64) u128 128),Z1079,Z1079⟩,Z2009,(R u121 (R u91 Z3040 91) 121),(R (R Z5645 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6322,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1305,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3677⟩,⟨⟨(R u91 Z535 91),Z6682,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1505,(R Z2714 u114 114),Z3880⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R (R Z7127 u64 64) u128 128),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R u68 Z1853 68),(R Z2881 u64 64),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z1117,(R (R Z7488 u64 64) u128 128),Z1117,Z1117⟩,Z2055,(R Z3101 u128 128),Z5813⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6394,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,(R u91 Z1370 91),(R u111 (R (R Z2453 u79 79) u109 109) 111),Z3735⟩,⟨⟨(R u68 Z581 68),(R (R Z6828 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u15 Z1569 15),(R u117 Z2742 117),(R (R Z4817 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),Z7194,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z1919 u109 109),(R u121 Z2932 121),(R (R Z5348 u32 32) u96 96)⟩,⟨⟨Z1146,(R (R Z7642 u64 64) u128 128),Z1146,Z1146⟩,Z2080,(R Z3208 u128 128),(R Z6014 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1212,(R (R Z7747 u64 64) u128 128),Z1212,Z1212⟩,Z2224,Z3375⟩,⟨⟨(R u68 Z372 68),Z6510,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1415 u27 27) u32 32),(R (R u50 (R Z2581 u49 49) 50) u58 58),Z3801⟩,⟨⟨(R u15 Z711 15),Z6937,(R u15 Z711 15),(R u15 Z711 15)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2781 117),(R (R Z4855 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z7303 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1975,(R u57 Z3002 57),(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6238,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2278,Z3583⟩,⟨⟨(R u65 Z430 65),(R (R Z6626 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1475,(R u50 Z2668 50),Z3860⟩,⟨⟨(R u1 Z817 1),(R Z7027 u46 46),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1817 u67 67),(R u117 Z2834 117),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1092,(R (R Z7410 u64 64) u128 128),Z1092,Z1092⟩,Z2013,(R (R Z3073 u58 58) u64 64),(R (R Z5649 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6342,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1325,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3690⟩,⟨⟨(R u4 Z551 4),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1531,(R Z2718 u114 114),Z3884⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R Z7151 u64 64) u128 128),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R u68 Z1860 68),Z2901,Z5264⟩,⟨⟨Z1121,(R Z7527 u46 46),Z1121,Z1121⟩,Z2062,(R u121 (R u117 Z3136 117) 121),Z5954⟩⟩,⟨⟨⟨Z334,Z6406,Z334,Z334⟩,(R u91 Z1375 91),(R (R (R Z2477 u46 46) u47 47) u64 64),Z3741⟩,⟨⟨(R u68 Z589 68),Z6885,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1594,(R u117 Z2747 117),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z986 4),Z7216,(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z1949 u46 46),(R u121 Z2936 121),(R (R Z5512 u32 32) u96 96)⟩,⟨⟨Z1162,(R (R Z7659 u64 64) u128 128),Z1162,Z1162⟩,(R u121 Z2125 121),(R (R Z3233 u61 61) u64 64),Z6034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6162,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1229 u96 96),(R (R Z7762 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u111 Z2233 111),Z3418⟩,⟨⟨(R u68 Z379 68),(R (R Z6530 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u91 Z1424 91),Z2623,Z3826⟩,⟨⟨(R u15 Z719 15),(R (R Z6945 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,Z1765,(R u117 Z2788 117),(R (R Z4872 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7342 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1990,(R u121 Z3026 121),(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6278 u46 46),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1288,(R Z2290 u106 106),Z3596⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6638 u46 46),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,Z1481,(R u50 Z2681 50),Z3868⟩,⟨⟨(R u65 Z849 65),Z7038,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1828 4),(R u117 Z2844 117),Z5226⟩,⟨⟨Z1105,(R (R Z7433 u64 64) u128 128),Z1105,Z1105⟩,Z2026,Z3086,Z5679⟩⟩,⟨⟨⟨Z270,Z6354,Z270,Z270⟩,Z1335,(R u111 Z2433 111),Z3707⟩,⟨⟨(R u4 Z560 4),Z6719,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2729 53),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u91 Z954 91),Z7173,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u53 Z1874 53),Z2908,Z5282⟩,⟨⟨Z1125,(R Z7562 u46 46),Z1125,Z1125⟩,Z2068,(R (R (R Z3180 u58 58) u61 61) u64 64),Z5974⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6434 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u91 Z1381 91),(R u111 Z2485 111),Z3762⟩,⟨⟨Z599,Z6902,Z599,Z599⟩,(R u1 Z1663 1),(R u117 Z2751 117),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z999 68),(R (R Z7247 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1961,(R u121 Z2940 121),(R (R Z5520 u32 32) u96 96)⟩,⟨⟨Z1169,(R (R Z7677 u64 64) u128 128),Z1169,Z1169⟩,(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R u111 Z3257 111),Z6054⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6174,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u42 Z2243 42),Z3471⟩,⟨⟨(R u1 Z395 1),Z6546,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1436,Z2646,Z3830⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z6991 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R Z1789 u3 3),(R u53 Z2809 53),(R (R Z4894 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z7373 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2003 u47 47),(R u121 Z3036 121),(R (R Z5635 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6298,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1294,(R Z2294 u106 106),Z3644⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z6666,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,Z1497,Z2700,Z3876⟩,⟨⟨(R Z885 u2 2),(R Z7064 u46 46),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u4 Z1837 4),(R u117 Z2848 117),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z1113,(R (R Z7467 u64 64) u128 128),Z1113,Z1113⟩,Z2038,Z3094,Z5722⟩⟩,⟨⟨⟨(R u15 Z301 15),Z6366,(R u15 Z301 15),(R u15 Z301 15)⟩,Z1339,(R u111 (R (R Z2449 u79 79) u109 109) 111),Z3722⟩,⟨⟨(R u4 Z566 4),Z6787,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2738 117),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R Z966 u67 67),(R Z7184 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,(R u117 Z1903 117),(R u57 Z2922 57),Z5308⟩,⟨⟨Z1129,(R (R Z7587 u64 64) u128 128),Z1129,Z1129⟩,Z2076,Z3204,Z5994⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6462,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u91 Z1387 91),Z2493,Z3778⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z6916 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,(R u65 Z1698 65),(R u53 Z2756 53),(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7271 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1966,(R u121 Z2944 121),Z5540⟩,⟨⟨Z1178,(R (R Z7696 u64 64) u128 128),Z1178,Z1178⟩,(R (R Z2210 u41 41) u47 47),Z3341,Z6094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6118,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1203 u32 32),(R (R Z7732 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u111 Z2220 111),Z3357⟩,⟨⟨(R u68 Z366 68),(R (R Z6490 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u91 Z1392 91),(R u121 (R u117 Z2550 117) 121),Z3789⟩,⟨⟨(R u15 Z707 15),(R Z6928 u46 46),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u50 (R u42 Z1720 42) 50),(R u53 Z2761 53),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R u68 Z1016 68),Z7298,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1972,Z2999,(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6226,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2267,Z3505⟩,⟨⟨(R u65 Z424 65),(R (R Z6600 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1471 u61 61),Z2665,Z3854⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z7018 u46 46),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R Z1814 u67 67),(R u53 Z2821 53),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z1087,(R Z7388 u46 46),Z1087,Z1087⟩,Z2010,(R u121 (R u91 Z3041 91) 121),(R (R Z5646 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6326,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1315,Z2388,Z3683⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z6686 u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1507,(R Z2715 u114 114),Z3881⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z7133 u46 46),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u68 Z1854 68),(R Z2883 u64 64),Z5254⟩,⟨⟨Z1118,(R (R Z7511 u64 64) u128 128),Z1118,Z1118⟩,Z2056,Z3102,Z5814⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z6398 u64 64) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u91 Z1372 91),Z2454,Z3737⟩,⟨⟨(R u68 Z583 68),(R (R Z6847 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u15 Z1573 15),(R u117 Z2743 117),(R (R Z4822 u14 14) u78 78)⟩,⟨⟨(R u4 Z980 4),Z7196,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1924,(R u121 Z2933 121),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1158,Z7643,Z1158,Z1158⟩,Z2081,Z3209,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1218,(R (R Z7753 u64 64) u128 128),Z1218,Z1218⟩,(R u111 Z2226 111),Z3382⟩,⟨⟨(R u68 Z373 68),Z6514,(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1417 u27 27) u32 32),(R (R u50 (R Z2582 u49 49) 50) u58 58),Z3803⟩,⟨⟨(R u15 Z713 15),Z6938,(R u15 Z713 15),(R u15 Z713 15)⟩,(R (R (R Z1762 u66 66) u106 106) u114 114),(R u117 Z2782 117),(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7306 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1976,(R u57 Z3010 57),(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6242,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u121 (R u91 Z1277 91) 121),Z2285,Z3585⟩,⟨⟨(R u65 Z431 65),(R (R Z6628 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1476,(R u50 Z2670 50),Z3861⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1822 4),(R u117 Z2835 117),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z1093,Z7412,Z1093,Z1093⟩,(R u111 Z2018 111),(R (R Z3074 u58 58) u64 64),(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z6346 u64 64) u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1326,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3691⟩,⟨⟨(R u4 Z554 4),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1533,(R u53 Z2721 53),Z3885⟩,⟨⟨(R Z940 u3 3),(R Z7168 u46 46),(R Z940 u3 3),(R Z940 u3 3)⟩,(R u68 Z1862 68),Z2904,Z5265⟩,⟨⟨Z1122,(R (R Z7530 u64 64) u128 128),Z1122,Z1122⟩,Z2064,(R u121 (R u117 Z3142 117) 121),Z5962⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6414,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u91 Z1377 91),(R u111 Z2481 111),Z3756⟩,⟨⟨(R u68 Z590 68),Z6886,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u91 Z1597 91),(R u117 Z2748 117),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z987 4),(R Z7223 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1952,(R u121 Z2937 121),(R (R Z5516 u32 32) u96 96)⟩,⟨⟨Z1163,(R Z7663 u46 46),Z1163,Z1163⟩,(R (R Z2131 u106 106) u109 109),(R (R (R Z3234 u47 47) u61 61) u64 64),Z6038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z6166 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1230 u96 96),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u111 Z2234 111),Z3430⟩,⟨⟨Z384,(R (R Z6532 u64 64) u128 128),Z384,Z384⟩,(R u91 Z1429 91),(R Z2634 u49 49),Z3827⟩,⟨⟨(R u15 Z722 15),(R Z6967 u46 46),(R u15 Z722 15),(R u15 Z722 15)⟩,Z1782,(R u117 Z2789 117),(R (R Z4873 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7352 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1996,(R u121 Z3027 121),(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6286,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1289,(R Z2291 u106 106),Z3613⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z6652 u64 64) u128 128),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,Z1485,Z2691,Z3873⟩,⟨⟨Z859,Z7042,Z859,Z859⟩,(R u4 Z1831 4),(R u117 Z2845 117),Z5231⟩,⟨⟨Z1107,(R (R Z7443 u64 64) u128 128),Z1107,Z1107⟩,Z2030,Z3087,Z5699⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6358,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1336,(R u111 Z2435 111),Z3710⟩,⟨⟨(R u4 Z561 4),(R (R Z6763 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1548 u96 96),(R u53 Z2735 53),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z956,Z7179,Z956,Z956⟩,(R u53 (R u45 Z1879 45) 53),(R Z2909 u128 128),Z5283⟩,⟨⟨Z1126,(R (R Z7566 u64 64) u128 128),Z1126,Z1126⟩,Z2070,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z5978⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6442,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u91 Z1384 91),(R u111 Z2487 111),Z3763⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z6908,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,(R u65 Z1689 65),(R u117 Z2752 117),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7256 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1963,(R u121 Z2941 121),Z5530⟩,⟨⟨Z1172,(R (R Z7681 u64 64) u128 128),Z1172,Z1172⟩,(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R Z3259 u128 128),Z6062⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z6178,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1235,(R Z7804 u46 46),Z1235,Z1235⟩,(R u42 Z2245 42),Z3488⟩,⟨⟨(R u65 Z415 65),(R (R Z6566 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1446 u96 96),Z2649,Z3833⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z7000 u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1802,(R u53 Z2810 53),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨Z1070,(R (R Z7376 u64 64) u128 128),Z1070,Z1070⟩,Z2004,(R u121 Z3037 121),(R (R Z5636 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6302,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1299,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3649⟩,⟨⟨Z493,(R (R Z6670 u64 64) u128 128),Z493,Z493⟩,Z1498,Z2709,Z3877⟩,⟨⟨Z901,Z7071,Z901,Z901⟩,(R u4 Z1838 4),Z2859,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z1114,(R (R Z7473 u64 64) u128 128),Z1114,Z1114⟩,Z2044,Z3098,Z5749⟩⟩,⟨⟨⟨(R Z304 u3 3),Z6378,(R Z304 u3 3),(R Z304 u3 3)⟩,Z1340,(R u111 (R (R Z2450 u79 79) u109 109) 111),Z3727⟩,⟨⟨(R u68 Z574 68),(R (R Z6792 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1553,(R u117 Z2739 117),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨Z970,(R (R Z7187 u64 64) u128 128),Z970,Z970⟩,(R u117 Z1907 117),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u61 61),Z5310⟩,⟨⟨Z1134,(R (R Z7596 u64 64) u128 128),Z1134,Z1134⟩,Z2077,(R Z3205 u128 128),Z6002⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6470,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u91 Z1388 91),Z2495,Z3780⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z6917,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,(R u65 Z1700 65),(R u53 Z2757 53),(R (R Z4840 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1967,(R u121 Z2945 121),Z5541⟩,⟨⟨Z1179,(R Z7701 u46 46),Z1179,Z1179⟩,(R (R Z2212 u41 41) u47 47),Z3351,(R (R Z6098 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6122,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1207 u32 32),(R (R Z7740 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u111 Z2221 111),Z3359⟩,⟨⟨(R u68 Z367 68),(R (R Z6492 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u91 Z1393 91),(R u121 (R u117 Z2551 117) 121),Z3791⟩,⟨⟨(R u15 Z708 15),(R (R Z6931 u64 64) u128 128),(R u15 Z708 15),(R u15 Z708 15)⟩,(R u50 (R u42 Z1726 42) 50),(R u53 Z2762 53),(R (R Z4852 u14 14) u78 78)⟩,⟨⟨(R u53 Z1027 53),Z7299,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1973,(R u57 Z3000 57),(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6232 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R Z7844 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2274,Z3546⟩,⟨⟨(R u65 Z427 65),Z6606,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1473 u61 61),Z2666,Z3858⟩,⟨⟨Z811,(R (R Z7021 u64 64) u128 128),Z811,Z811⟩,(R Z1815 u67 67),(R u53 Z2822 53),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z1088,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1088,Z1088⟩,(R u111 Z2011 111),Z3052,(R (R Z5647 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,Z6330,Z225,Z225⟩,Z1317,(R (R Z2395 u106 106) u109 109),Z3684⟩,⟨⟨Z546,(R (R Z6688 u64 64) u128 128),Z546,Z546⟩,Z1509,(R Z2716 u114 114),Z3882⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R (R Z7136 u64 64) u128 128),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,(R u68 Z1857 68),Z2892,Z5255⟩,⟨⟨Z1119,(R Z7518 u46 46),Z1119,Z1119⟩,Z2058,(R Z3103 u128 128),Z5849⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z6400 u64 64) u128 128),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,(R u91 Z1373 91),Z2472,Z3738⟩,⟨⟨(R u68 Z586 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u91 Z1590 91),(R u117 Z2744 117),(R (R Z4823 u14 14) u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z7198 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1937,(R u121 Z2934 121),(R (R Z5509 u32 32) u96 96)⟩,⟨⟨Z1160,(R (R Z7651 u64 64) u128 128),Z1160,Z1160⟩,Z2082,Z3211,(R (R Z6026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6150,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1221,(R (R Z7758 u64 64) u128 128),Z1221,Z1221⟩,(R u111 Z2228 111),Z3413⟩,⟨⟨(R u68 Z377 68),(R Z6518 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1419 u27 27) u32 32),(R (R u50 (R Z2585 u49 49) 50) u58 58),Z3806⟩,⟨⟨(R u15 Z716 15),Z6940,(R u15 Z716 15),(R u15 Z716 15)⟩,(R (R (R Z1763 u66 66) u106 106) u114 114),(R u117 Z2783 117),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z7328 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1977,(R u57 Z3011 57),(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z6270,Z175,Z175⟩,(R u121 Z1279 121),Z2287,Z3586⟩,⟨⟨Z436,Z6630,Z436,Z436⟩,Z1478,(R u50 Z2677 50),Z3863⟩,⟨⟨(R u65 Z843 65),(R (R Z7036 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1825 4),(R u117 Z2836 117),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z1103,(R (R Z7422 u64 64) u128 128),Z1103,Z1103⟩,(R u111 Z2021 111),(R (R Z3075 u58 58) u64 64),Z5662⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z6348 u64 64) u128 128),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,Z1328,(R (R Z2400 u78 78) u106 106),Z3692⟩,⟨⟨(R u4 Z555 4),(R (R Z6710 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1535,(R u53 Z2724 53),Z3886⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R u68 Z1863 68),(R Z2906 u128 128),Z5266⟩,⟨⟨Z1123,(R Z7535 u46 46),Z1123,Z1123⟩,Z2066,(R u121 (R u117 Z3149 117) 121),Z5966⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6426,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u91 Z1378 91),(R u111 Z2482 111),Z3758⟩,⟨⟨(R u68 Z592 68),(R Z6897 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1603 u79 79) u96 96),(R u117 Z2749 117),(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7234 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1954,(R u121 Z2938 121),(R (R Z5517 u32 32) u96 96)⟩,⟨⟨Z1164,(R (R Z7666 u64 64) u128 128),Z1164,Z1164⟩,(R u42 Z2151 42),(R (R (R Z3235 u47 47) u61 61) u64 64),Z6042⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z6168 u64 64) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1232 u96 96),(R (R Z7768 u64 64) u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2239,Z3469⟩,⟨⟨(R u1 Z389 1),Z6538,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1430 91),(R Z2635 u49 49),Z3828⟩,⟨⟨Z758,(R Z6978 u46 46),Z758,Z758⟩,(R Z1787 u3 3),Z2806,(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7361 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z1998 u47 47),(R u121 Z3028 121),(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z6292 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1290,(R Z2292 u106 106),Z3620⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6654,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,Z1495,Z2697,Z3874⟩,⟨⟨Z864,(R Z7049 u46 46),Z864,Z864⟩,(R u4 Z1833 4),(R u117 Z2846 117),Z5232⟩,⟨⟨Z1108,(R (R Z7452 u64 64) u128 128),Z1108,Z1108⟩,Z2032,Z3092,Z5701⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6362,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1337,(R u111 Z2444 111),Z3713⟩,⟨⟨(R u4 Z563 4),Z6774,(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R Z1549 u78 78) u96 96),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z4781 u14 14) u78 78)⟩,⟨⟨(R u91 Z958 91),Z7180,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u53 (R u45 Z1885 45) 53),(R Z2910 u128 128),Z5304⟩,⟨⟨Z1127,(R Z7574 u46 46),Z1127,Z1127⟩,Z2072,Z3201,Z5982⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z6446 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u91 Z1385 91),(R u111 Z2489 111),Z3775⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6909,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u65 Z1692 65),(R u53 (R u50 Z2754 50) 53),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7264 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1964,(R u121 Z2942 121),Z5538⟩,⟨⟨Z1175,(R (R (R Z7684 u46 46) u64 64) u128 128),Z1175,Z1175⟩,Z2189,Z3331,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6182,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u57 Z1242 57),(R Z7813 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2248,Z3489⟩,⟨⟨(R u65 Z418 65),(R (R Z6568 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1450,Z2658,Z3835⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z7005 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z1805,(R u53 Z2817 53),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨Z1076,(R (R Z7382 u64 64) u128 128),Z1076,Z1076⟩,Z2007,(R u121 (R u91 Z3038 91) 121),(R (R Z5643 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6306,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1300,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3651⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z6672 u64 64) u128 128),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,Z1499,Z2710,Z3878⟩,⟨⟨(R Z911 u66 66),(R (R Z7081 u64 64) u128 128),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u68 Z1848 68),Z2878,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z1115,(R (R Z7478 u64 64) u128 128),Z1115,Z1115⟩,Z2052,(R Z3099 u128 128),Z5750⟩⟩,⟨⟨⟨Z323,Z6382,Z323,Z323⟩,(R u91 Z1368 91),(R u111 (R (R Z2451 u79 79) u109 109) 111),Z3729⟩,⟨⟨(R u68 Z577 68),(R (R Z6805 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u15 Z1567 15),(R u117 Z2740 117),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z973 4),Z7191,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u117 Z1909 117),(R u121 Z2930 121),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨Z1135,(R Z7601 u46 46),Z1135,Z1135⟩,Z2078,(R Z3206 u128 128),Z6006⟩⟩,⟨⟨⟨(R u4 Z353 4),Z6474,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u91 Z1389 91),Z2498,Z3782⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6923,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u65 Z1703 65),(R u53 (R u50 Z2758 50) 53),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z7283 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1968,(R u121 Z2973 121),Z5555⟩,⟨⟨Z1181,(R (R Z7711 u64 64) u128 128),Z1181,Z1181⟩,(R (R Z2215 u41 41) u47 47),Z3352,(R (R Z6100 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17305 ok17305)
