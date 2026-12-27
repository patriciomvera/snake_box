import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39181 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 990888684977258516) (lf 90117)) (node (lf 11476983971) (lf 139647037456496) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9371783757939645825076) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 124805710331942) (lf 827491) (lf 827491))) (node (node (lf 1646725) (lf 3424615) (lf 1044917583901868054) (lf 1646725)) (node (lf 12550791339) (lf 963883575726948380) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 9298086866831360507980) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 124809469624400) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 139646903238684) (lf 7674692301558441803812) (lf 3288473615)) (node (lf 62125695672337) (lf 9371864810638310735902) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412305) (lf 917594) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023603) (lf 7674674273965792755724) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 918836587491065914) (lf 999913479102660668) (lf 5973155865)) (node (lf 1405154423310975000) (lf 1144008871808548908) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311441649815) (lf 1022408384810631188) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 7674638246268285353998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335429) (lf 3350935) (lf 120956211675156) (lf 1335429)) (node (lf 810742502202318980) (lf 1035914782559158300) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98530627489893313900199942) (lf 98963563429940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 936845487771353136) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476770955) (lf 3539313) (lf 990883187821690906) (lf 11476770955)) (node (lf 103915460059301) (lf 7516930076) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 13691125836) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371571884) (lf 7969633027961332547596) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1543675923) (lf 86868935032837) (lf 999907980068044838) (lf 1543675923)) (node (lf 12550840499) (lf 1035914782559731742) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 15435956326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 990900779068473356) (lf 8523800679) (lf 8523800679))) (node (node (lf 837756402512576650) (lf 113257214492679) (lf 127558113624126) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 98967723868206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348761) (lf 1130531059751780372) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260685) (lf 122055320649742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3490125) (lf 6936669408524805292054) (lf 565253)) (node (lf 3288670247) (lf 95663551791132) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 936852083230507068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95117487743115) (lf 3383707) (lf 936833390257618970) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 139646433361948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139655) (lf 13825245262) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718383) (lf 8559955859918876213260) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182728842672787832836) (lf 1008900880973791239) (lf 122057602351152) (lf 10182728842672787832836)) (node (lf 93091568025196665124454420) (lf 7896017206044386557996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352149) (lf 1022420478901846028) (lf 14564352149) (lf 14564352149)) (node (lf 2072701) (lf 990873291411587086) (lf 2072701) (lf 2072701))) (node (node (lf 2080595991) (lf 1106010) (lf 990910679236673616) (lf 2080595991)) (node (lf 68723570860061) (lf 963865983809404974) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 1022413882771505178) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 1044957168870948878) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3391835) (lf 8560081966206000955414) (lf 204807)) (node (lf 12416589993) (lf 1144013269854748700) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 123157785346106) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 127550328954942) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 98959536390151) (lf 1044957169676255258) (lf 96216999387275)) (node (lf 97318524477583) (lf 9297942726354516951070) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 117655261184086) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007735) (lf 6789140486433576091660) (lf 1007735) (lf 1007735))) (node (node (lf 14429659287) (lf 11678048302) (lf 7674728341350577111096) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 9371864818334892130348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854691476) (lf 1022413881966198798) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1720444884832141374) (lf 7674539167076483022862) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 122056462254230) (lf 126452897726564) (lf 122056462254230) (lf 122056462254230)) (node (lf 69823216705583) (lf 1135002771931299886) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621381278) (lf 1022413883442593828) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440941) (lf 999883789603913748) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 7674674278363839266836) (lf 155655)) (node (lf 29140078370853) (lf 17046741118) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 927840485325258804) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022435873809694758) (lf 1859779) (lf 1859779))) (node (node (lf 1384601) (lf 3309929) (lf 999907978994302998) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1035941170838618140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 9298122895628379537484) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 1044959922616074328) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 783713205641134110) (lf 1044925280483262500) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 963857187716382750) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192721) (lf 1144052852273938522) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 7674692288364302270476) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 102263507779642) (lf 122060556173372) (lf 12416393365)) (node (lf 1405154423310975000) (lf 11543543852) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 118211661586583) (lf 1022420479438716948) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 7674674275065304383502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3227973) (lf 8560172037099036901396) (lf 1335431)) (node (lf 10847144904496058220550) (lf 1144001175226662940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118210990497987) (lf 123157382692916) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608413863) (lf 1044959919931719728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624270987) (lf 3252619) (lf 990888685379911706) (lf 13624270987)) (node (lf 97318390243469) (lf 123152013983772) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 963883575995449422) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 5534689831825006821388) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 10603446277) (lf 990893084902883376) (lf 10403094675)) (node (lf 1466531) (lf 126454441230366) (lf 1466531) (lf 1466531)) (node (lf 1008921229187940496) (lf 16912449648) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783959) (lf 990910674673270796) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 1144027563976278094) (lf 8560181070686570725444) (lf 102264984453258)) (node (lf 102816351084699) (lf 837765195719196718) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272279) (lf 1022418280549646358) (lf 15101272279) (lf 15101272279)) (node (lf 3244303) (lf 999906878945787918) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3457359) (lf 999883789738131478) (lf 1613957)) (node (lf 3825541157) (lf 95665028186140) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 9298086856935755857978) (lf 7047028807) (lf 7047028807)) (node (lf 15638249640) (lf 138003474776124) (lf 15638249640) (lf 15638249640))) (node (node (lf 774698310208405636) (lf 3506559) (lf 1044919782925123610) (lf 774698310208405636)) (node (lf 26941189349391) (lf 6641602572536254922782) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551622) (lf 1135020364117442638) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722695761) (lf 990874390789013516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925139) (lf 11543814188) (lf 999913478297354288) (lf 12147925139)) (node (lf 103915996995733) (lf 98967589650476) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836805) (lf 1022431474018287628) (lf 14832836805) (lf 14832836805)) (node (lf 1711436586065756220) (lf 6493929531958414721038) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 4228112407) (lf 1035951068658057312) (lf 1044956073788506192) (lf 4228112407)) (node (lf 68723570745373) (lf 9371909855430677545006) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 1022424877887946778) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 675621312126959636) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3539291) (lf 7969822184643240591382) (lf 598033)) (node (lf 1400875) (lf 102262098051100) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1144016568390025274) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1022435875822960708) (lf 1941731) (lf 1941731))) (node (node (lf 96217938911371) (lf 117656670355484) (lf 6936768495413189017636) (lf 96217938911371)) (node (lf 131403384938639) (lf 9297969747952281223198) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 14362214486) (lf 131406606491791) (lf 131406606491791)) (node (lf 811091) (lf 990882087370522636) (lf 811091) (lf 811091))) (node (node (lf 14429708439) (lf 927840484519739399) (lf 8560226100085774745656) (lf 14429708439)) (node (lf 12416508055) (lf 113261241024556) (lf 12416508055) (lf 12416508055)) (node (lf 1761367) (lf 1022424877082640398) (lf 1761367) (lf 1761367)) (node (lf 17114783967) (lf 8559982882616152113166) (lf 17114783967) (lf 17114783967))) (node (node (lf 6509797401) (lf 1106020) (lf 6509797401) (lf 6509797401)) (node (lf 1432213954964701214) (lf 11677859886) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 193520556769360) (lf 1022424878559035428) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408175) (lf 6936714443421567451156) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 846758097967349780) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1144052852877934716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 9298086853637220974644) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280612) (lf 1022418282294476848) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3539307) (lf 990910675344359446) (lf 1138699)) (node (lf 26941055082509) (lf 1144027563506122780) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1135019264605634636) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 127558584336488) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 927828393717252126) (lf 8560226089090658467876) (lf 9731956877)) (node (lf 11879686313) (lf 1008893184392773662) (lf 11879686313) (lf 11879686313)) (node (lf 114912858317001) (lf 138553498501216) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 8560136003903971360780) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 963882479369502796) (lf 122058944577598) (lf 1269787)) (node (lf 1531963) (lf 1135001672419770412) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 936830092997951508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 990895281644470286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3162439) (lf 999913476418306068) (lf 1597579)) (node (lf 15503532199) (lf 1008900880973791260) (lf 15503532199) (lf 15503532199)) (node (lf 127007486173379) (lf 126455917625396) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 138001057824824) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3375485) (lf 990893083426488346) (lf 1155085)) (node (lf 103915460010125) (lf 1135030259721961500) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 9371909873022863589454) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 6789068428839538032652) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1134993976442454046) (lf 7231970450385677025328) (lf 12013723795)) (node (lf 1482805) (lf 139648580960286) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1022395190134030348) (lf 6107586579) (lf 6107586579)) (node (lf 2023639) (lf 5534689832924518449166) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 14362402902) (lf 8560262135479863541828) (lf 4093878299)) (node (lf 9224218816401005428890) (lf 918829987535618094) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 1022425977131155478) (lf 15101272217) (lf 15101272217)) (node (lf 3195157) (lf 8560181040999756775438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3424599) (lf 6936714444521079078934) (lf 319495)) (node (lf 7046897705) (lf 927840484519739420) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 117660227125306) (lf 5973352521) (lf 5973352521)) (node (lf 15638003880) (lf 108858295500862) (lf 15638003880) (lf 15638003880))) (node (node (lf 918828891648401540) (lf 126452897726469) (lf 990900780007997466) (lf 918828891648401540)) (node (lf 34637770743823) (lf 94568603549726) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920480632667160590) (lf 9372081009808703979598) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 111225344864161882050265136) (lf 6936669403027247153164) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10256524826167014998022) (lf 963865986695086126) (lf 1044956071641022512) (lf 10256524826167014998022)) (node (lf 101716973625493) (lf 8264979109117012951084) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 124809469067276) (lf 14564237461) (lf 14564237461)) (node (lf 16980549821) (lf 7674521152677973508110) (lf 16980549821) (lf 16980549821))) (node (node (lf 34636696870927) (lf 15033475168) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 11677679662) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862815) (lf 1022435873004388378) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 8559964871516177481748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 7231970436092025864214) (lf 79791760605869320014184452)) (node (lf 3020251147) (lf 927853678659469340) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 1144016568390123578) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1022431477910601798) (lf 1958115) (lf 1958115))) (node (node (lf 6420178585566483398790) (lf 126450682527751) (lf 8560081973902582349860) (lf 6420178585566483398790)) (node (lf 1071953480082866318) (lf 102265185058846) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297806) (lf 139652339056726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023669) (lf 990883186882166796) (lf 2023669) (lf 2023669))) (node (node (lf 204823) (lf 98962757812231) (lf 936852081955291196) (lf 204823)) (node (lf 16577257623) (lf 963864885774172204) (lf 16577257623) (lf 16577257623)) (node (lf 12618104419007622332438) (lf 1022435872199081998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089213) (lf 7674584203072756809742) (lf 2089213) (lf 2089213))) (node (node (lf 1297089471254331416) (lf 15435874309) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1548473) (lf 139649654702126) (lf 1548473) (lf 1548473)) (node (lf 15101321433) (lf 936838890701586468) (lf 15101321433) (lf 15101321433)) (node (lf 3211569) (lf 8560027921910960783380) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 999902481301864468) (lf 548899)) (node (lf 6641602578041397330052) (lf 927828389891653660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 9298122882434240004148) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 1022424879364341808) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885804043) (lf 3441009) (lf 6789140494130157486106) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 14362001436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 112157703045196) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 6124958620587021942796) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 1008893184392282119) (lf 6936768496512700645414) (lf 14026940557)) (node (lf 3959857203) (lf 1144001175227154462) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 139646433362020) (lf 123709085573265) (lf 123709085573265)) (node (lf 2072821) (lf 122055186432012) (lf 2072821) (lf 2072821))) (node (node (lf 50031738740763) (lf 1144026464464650316) (lf 122059749982270) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 9372080991117006307372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061472918) (lf 124809334915092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 891790796243058702) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 122060555845652) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1135001672419213340) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 139650057355316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 1022435875017654328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 7969840201240773361690) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 126451354222620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 1144027563506221134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 7674512144379207122956) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 1144001175831429150) (lf 990895283926171696) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9297942734051098345516) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 666610814337318926) (lf 1007675) (lf 1007675))) (node (node (lf 4093878293) (lf 9060614234) (lf 990910678565584966) (lf 4093878293)) (node (lf 33539064504349) (lf 8265069182209072152622) (lf 33539064504349) (lf 33539064504349)) (node (lf 1558312547386998810) (lf 124809469149206) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326229) (lf 999917874062229518) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3277145) (lf 792716001950433302) (lf 1368199)) (node (lf 15637749927) (lf 1035926877187244060) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 102262098313274) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 124809065988158) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 94566925828124) (lf 990910675612794906) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 783713202621235230) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1144031961552732246) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 990876589812301836) (lf 974965) (lf 974965))) (node (node (lf 10268893331) (lf 1035923580733145134) (lf 8560136028093227171896) (lf 10268893331)) (node (lf 6936804533563976614036) (lf 918828888023990316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482261) (lf 1022399588314824718) (lf 16443482261) (lf 16443482261)) (node (lf 9335178535360133824700) (lf 8559964868217642598414) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606218076303) (lf 1135030259721961479) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091061) (lf 123156980039726) (lf 16980091061) (lf 16980091061)) (node (lf 140202699514015) (lf 138003608715290) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162407) (lf 693635710636474388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3457381) (lf 8560136009401529499670) (lf 1646727)) (node (lf 11611234467) (lf 112157702848540) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 7896134317226884448332) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1044959921408114758) (lf 1859787) (lf 1859787))) (node (node (lf 7600842271574514024582) (lf 1089564) (lf 7674674287159932289060) (lf 7600842271574514024582)) (node (lf 62125695688749) (lf 8265060166213724373022) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 15033172058) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 12080021511) (lf 1044938474622795836) (lf 3825410069)) (node (lf 1107986675349635222) (lf 1008900880974168108) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881991) (lf 1044959917650018318) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 7674593210272011567118) (lf 3187075) (lf 3187075))) (node (node (lf 3422855203) (lf 1089648) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 8264979113515059462196) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 1044959919126413348) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 792714902438805524) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 999895884231999508) (lf 155653)) (node (lf 12013854883) (lf 16912449541) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 7600977391653600460852) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875))) (node (node (lf 1253521) (lf 3457383) (lf 7674728322658879438870) (lf 1253521)) (node (lf 11745452171) (lf 113255738097692) (lf 11745452171) (lf 11745452171)) (node (lf 927853687049044106) (lf 9371873843126332932172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 139647037456412) (lf 990895283120865316) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 8265069173412979130398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 138546787516506) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 990893082486964236) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 963872583764852794) (lf 8560226102284798001212) (lf 10268893333)) (node (lf 171527639564328) (lf 123156845821996) (lf 171527639564328) (lf 171527639564328)) (node (lf 135804250415255) (lf 1022413882368851988) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 999895883829346318) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3547567) (lf 122055723302932) (lf 1597573)) (node (lf 1368103) (lf 86868935032860) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 12080332852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1022435874480783408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3359091) (lf 6936768489915630878746) (lf 13624254603)) (node (lf 95119232770189) (lf 737308) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 138552156323916) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 990869992742436876) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 86870344990750) (lf 8560226090190170095654) (lf 1812111379)) (node (lf 12148170915) (lf 86868935606302) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 138553901154406) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 990906276626694156) (lf 8523800663) (lf 8523800663))) (node (node (lf 86871821664394) (lf 13825515598) (lf 7674737355146901635140) (lf 86871821664394)) (node (lf 103916399648939) (lf 9371756733043346669614) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210438467608) (lf 1022401787874983958) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293453) (lf 1044913185855356942) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3359055) (lf 693636810148102166) (lf 1155205)) (node (lf 3825541159) (lf 1008901980485435420) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9371864826031473524794) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 1022431477239513148) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787531) (lf 3408255) (lf 972862187813453850) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 16912449564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139599) (lf 126457662455886) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040714415) (lf 6936651388628737638412) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836929063844724740) (lf 1008900883591462956) (lf 1044931877553029168) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 810742496966901804) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787653) (lf 124803965501452) (lf 14832787653) (lf 14832787653)) (node (lf 68727329366077) (lf 8559955861018387841038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2080595983) (lf 138547391594586) (lf 999917878491414608) (lf 2080595983)) (node (lf 33538661785629) (lf 963865985285799982) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353229) (lf 1130500273828397082) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 6493929535256949604372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598023) (lf 3440987) (lf 6936804516513626652694) (lf 598023)) (node (lf 15637815465) (lf 918836583665713180) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 9298167921729048674362) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 127558583386174) (lf 614443) (lf 614443))) (node (node (lf 96217938927759) (lf 98965106622492) (lf 7674593222366639472676) (lf 96217938927759)) (node (lf 131403519221927) (lf 6862999530218191224862) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 14362116182) (lf 122609439694991) (lf 122609439694991)) (node (lf 974947) (lf 6936714439023520940044) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 1135002772535476270) (lf 8560172056890246201400) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 7896134299634698403884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070428668052) (lf 1022418280012775438) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1720444884832075838) (lf 7969687072256372719630) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 122056462254222) (lf 819205) (lf 122056462254222) (lf 122056462254222)) (node (lf 69823216705567) (lf 1035923579323858990) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144036915261587614) (lf 1022418281489170468) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3457325) (lf 8559982885914686996500) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 7969822183543728963604) (lf 286727)) (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 8265069185507607035956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 124809335062566) (lf 1859747) (lf 1859747))) (node (node (lf 1646745) (lf 3359083) (lf 990906277297782806) (lf 1646745)) (node (lf 1417261) (lf 113257214492700) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 9371909871923351961676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 14899970147) (lf 7584194637) (lf 7584194637))) (node (node (lf 401425) (lf 837756401035460638) (lf 7674728330355460833316) (lf 401425)) (node (lf 11879702701) (lf 963857188387471390) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 15033204832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 7969840193544191967244) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 12482723845) (lf 1044956072446328892) (lf 14563877013)) (node (lf 1515701) (lf 1144008871808630828) (lf 1515701) (lf 1515701)) (node (lf 135804653068487) (lf 124804502372372) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 7969822180245194080270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3260741) (lf 990900779605344276) (lf 1597575)) (node (lf 10847144907794660253702) (lf 810742494416699420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127007083520195) (lf 9298167918430513791028) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 1044931878828441648) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476885643) (lf 3449251) (lf 999895884634652698) (lf 11476885643)) (node (lf 130304007577765) (lf 1035951066443415580) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 963883577471844430) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 5682263784414951669772) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 10604290078) (lf 999900284157624368) (lf 12013707411)) (node (lf 1466515) (lf 10604118046) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 17046683760) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 8560262104693537964044) (lf 2089207) (lf 2089207))) (node (node (lf 837756402512576650) (lf 117656670568534) (lf 7969930296323065118788) (lf 837756402512576650)) (node (lf 1126003273486450858) (lf 102266258800686) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564384969) (lf 1022420479572934678) (lf 14564384969) (lf 14564384969)) (node (lf 3260687) (lf 8560172033800502018062) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3244369) (lf 8559982887014198624278) (lf 1105927)) (node (lf 7046766629) (lf 11677319196) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 9371873833230728282170) (lf 5436416069) (lf 5436416069)) (node (lf 128108541313192) (lf 124809469460540) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918813498284261508) (lf 3539327) (lf 7674728324857902694426) (lf 918813498284261508)) (node (lf 34637904994343) (lf 6862963501421172195358) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 1144027563506401358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 8559964867118130970636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 11543085063) (lf 8560226095687728234544) (lf 12147957909)) (node (lf 99517816152213) (lf 9297969755648862617644) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482329) (lf 1022435872064864268) (lf 16443482329) (lf 16443482329)) (node (lf 1711436586065690684) (lf 6936651389728249266190) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228112399) (lf 123154228707424) (lf 1044957173300133968) (lf 4228112399)) (node (lf 11658900734476825231388) (lf 1008901980485795886) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123710025162911) (lf 1022425977399590938) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 7674521155976508391444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3318163) (lf 990893083158052886) (lf 335897)) (node (lf 3154485291) (lf 12482723868) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 126456320278586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056429) (lf 124809335308356) (lf 2056429) (lf 2056429))) (node (node (lf 113810124955787) (lf 8926216220) (lf 792723698531827748) (lf 113810124955787)) (node (lf 792729753094504590) (lf 7896044219945569435678) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125297862) (lf 1135024762163953750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 999889286625263628) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 927840488345157684) (lf 122060556140600) (lf 7895918115861830975622)) (node (lf 16577405095) (lf 9298086849239174463532) (lf 16577405095) (lf 16577405095)) (node (lf 48934106488855) (lf 1022425976594284558) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718431) (lf 6493992582353198022670) (lf 17114718431) (lf 17114718431))) (node (node (lf 6509797393) (lf 138547391594596) (lf 6509797393) (lf 6509797393)) (node (lf 11732696719070832476190) (lf 1135002771931398190) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025212121) (lf 1022425978070679588) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440943) (lf 7231862348601457147924) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548875) (lf 3195197) (lf 7674692292762348781588) (lf 548875)) (node (lf 88255274414894044227608580) (lf 810734797835190300) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 112713432342723) (lf 9371873829932193398836) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 846773493613166640) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3285391) (lf 122060555862038) (lf 1006739467)) (node (lf 33538393350157) (lf 117653784674332) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531337228) (lf 1144026463994593356) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 127558584352872) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 963857190736281630) (lf 122060555976740) (lf 11879456911)) (node (lf 11879686289) (lf 86868935524382) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 139653010145376) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 936825693676224524) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 112159112249420) (lf 122059078811710) (lf 32437673631771)) (node (lf 34638710399027) (lf 1144008871808729132) (lf 34638710399027) (lf 34638710399027)) (node (lf 8191327264458147414166) (lf 1022431474555158548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 999902480899211278) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8560226080294565445652) (lf 1335443)) (node (lf 11745419427) (lf 1035922479140667420) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 12080513076) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 24740957888523) (lf 3391869) (lf 8560117997202043240474) (lf 24740957888523)) (node (lf 130304812884133) (lf 7517011996) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 113256409284686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 6936642381429482881036) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 1134993975837704199) (lf 7305757426680649449520) (lf 14161207443)) (node (lf 33538930286629) (lf 9372080983420424912926) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 1022398488668962828) (lf 1761491) (lf 1761491)) (node (lf 1024123) (lf 5682263785514463297550) (lf 1024123) (lf 1024123))) (node (node (lf 15944730714125) (lf 123154362794074) (lf 990906280519008326) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 8265060175009817395246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627905540248) (lf 1022431474689376278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227925) (lf 990906276760911886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3178841) (lf 8560027923010472411158) (lf 581639)) (node (lf 11342766245) (lf 98962086723612) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 114355853721662) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 9060614149) (lf 990906277566218266) (lf 1171471)) (node (lf 34637770711055) (lf 9297933719155262193694) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945547) (lf 117655261102166) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510795824) (lf 693631312589963276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517438318590189256710) (lf 95666437832750) (lf 1044957171152650288) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 102266124582956) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449493) (lf 138003608600588) (lf 16443449493) (lf 16443449493)) (node (lf 16980484317) (lf 7969669057857863204878) (lf 16980484317) (lf 16980484317))) (node (node (lf 34636696838159) (lf 15033171975) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021045) (lf 1135002771931217966) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 124809334964250) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227941) (lf 6493947549655459119124) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3514795) (lf 7674692293861860409366) (lf 1187975)) (node (lf 3959808043) (lf 112156226453532) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 138550948364346) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1022435875957178438) (lf 2056431) (lf 2056431))) (node (node (lf 7600770206283894702214) (lf 8926396444) (lf 6936804524210208047140) (lf 7600770206283894702214)) (node (lf 1071953480082833550) (lf 9297996769550045495326) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 9372081014206750490710) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056437) (lf 6936768482219049484300) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 1035926879402246196) (lf 972880879511126076) (lf 3825410071)) (node (lf 101167016493206) (lf 117659287601196) (lf 101167016493206) (lf 101167016493206)) (node (lf 122610110882003) (lf 124809334865934) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089185) (lf 8560027918612425900046) (lf 2089185) (lf 2089185))) (node (node (lf 1297089471254298640) (lf 15436128358) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1548465) (lf 9372080992216517935150) (lf 1548465) (lf 1548465)) (node (lf 15101321425) (lf 1022435873675477028) (lf 15101321425) (lf 15101321425)) (node (lf 3244337) (lf 747678906165018644) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 8560136008302017871892) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 963857187447488540) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 918844288368394372) (lf 9371909858729212428340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 1022425978875985968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5033287691) (lf 3457393) (lf 7674584209669826576410) (lf 5033287691)) (node (lf 90673421238057828838834188) (lf 1135024762163740700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 13691027532) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 6493893502061884063756) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 1008893187010068510) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 3557187619) (lf 1008893185466564638) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 16912449636) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549813) (lf 1044912086343729164) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738707979) (lf 963883579015348302) (lf 1044949469739221054) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 810743596478529582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 138003474448404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 936826793187852302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3342663) (lf 1044956069761974292) (lf 106501)) (node (lf 8486285992611741450374) (lf 918829986595848220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9372080995515052818484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 124809335210040) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 990895282449776666) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 15435874332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1008919573745631310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 7969660049559096819724) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 927836086473162759) (lf 999902483180912688) (lf 1220629)) (node (lf 64324987297813) (lf 9371729710346070769708) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 7231790287708884205582) (lf 2072827) (lf 2072827))) (node (node (lf 4093878285) (lf 737285) (lf 999917877820325958) (lf 4093878285)) (node (lf 68723570860085) (lf 8486430111093989425198) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 1044959918186889238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 8560262105793049591822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3293529) (lf 7674638250666331865110) (lf 1630343)) (node (lf 11879653541) (lf 98963563118620) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 12482986042) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 138003205521470) (lf 909387) (lf 909387))) (node (node (lf 81605370651179753903570950) (lf 95666437472284) (lf 8560262112390119358490) (lf 81605370651179753903570950)) (node (lf 91277957943850287122137102) (lf 8264925058224903012382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606508239) (lf 1008923970986836054) (lf 131406606508239) (lf 131406606508239)) (node (lf 958563) (lf 999883789067042828) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 95666438012974) (lf 891813885987242040) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 918828889500385324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 1022401787338113038) (lf 16443285653) (lf 16443285653)) (node (lf 2089087) (lf 6125012664882062114830) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 1135030260460388448) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091053) (lf 9298167915131978907694) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621446862) (lf 1044959918455324698) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211559) (lf 7674539170375017906196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3539301) (lf 936831191234363414) (lf 1187973)) (node (lf 12550774955) (lf 13690830876) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 927853679464792140) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 1022435876628267088) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 229383) (lf 990893084097576996) (lf 1187857)) (node (lf 62125695688745) (lf 918821192918990878) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 126450683117658) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 12080701492) (lf 7674728343549600366652) (lf 5972893717)) (node (lf 135252279607446) (lf 94565516918828) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804653084887) (lf 1022399588717477908) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 6789194530728616263694) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 1106032) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 837768494254080052) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 1022413883576811558) (lf 15101272273) (lf 15101272273)) (node (lf 3424565) (lf 7231916391796985692180) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 8560081965106489327636) (lf 548869)) (node (lf 12013887651) (lf 16912523388) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8265060178308352278580) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 1022425978204897318) (lf 811075) (lf 811075))) (node (node (lf 1384593) (lf 3178857) (lf 7674737329858134196246) (lf 1384593)) (node (lf 12550758563) (lf 1008919572671741980) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 963882476483821644) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 124809335472216) (lf 1941613) (lf 1941613))) (node (node (lf 139277) (lf 774706006386376734) (lf 8560136017098110894116) (lf 139277)) (node (lf 91882494582086001678942224) (lf 113260301500446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 16912449626) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 999900281741705228) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 102263507599418) (lf 990910677894496316) (lf 12416393367)) (node (lf 1405154423310975000) (lf 9298167914032467279916) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976631495) (lf 1130500273425743892) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 8560081961807954444302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 3178821) (lf 1044916484390240276) (lf 1138823)) (node (lf 10846892702916925472774) (lf 10603446300) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 1135006070466101300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 124809335144496) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403045515) (lf 3391859) (lf 792718200973688858) (lf 10403045515)) (node (lf 103915460059277) (lf 138546787336220) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 139651667968076) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 999877191997177868) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 86868935032839) (lf 6936804530807277813808) (lf 1812127763)) (node (lf 12148170899) (lf 10604019742) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322190992) (lf 139653412798566) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 999913475881435148) (lf 7986798679) (lf 7986798679))) (node (node (lf 102265185853586) (lf 13825531982) (lf 990900782826569796) (lf 102265185853586)) (node (lf 103916399648923) (lf 837765194242801710) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549287205854838808) (lf 1022407285433204758) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162383) (lf 7305793436785970806798) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3408207) (lf 7674539171474529533974) (lf 1220741)) (node (lf 7046766631) (lf 95664222879772) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 7896134307331279798330) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960214593576) (lf 1022435875286089788) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552835723) (lf 3441023) (lf 120956614328346) (lf 112711552835723)) (node (lf 1433647) (lf 17046683676) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9371981930616901648462) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712428351662) (lf 7305586270103599759372) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10182836931263069331460) (lf 94566926385196) (lf 990899681972748336) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 8264952087519248678956) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832787605) (lf 1022424876948422668) (lf 14832787605) (lf 14832787605)) (node (lf 1711436586065756268) (lf 5682272792713718054926) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4228112411) (lf 139646903238746) (lf 8560262142076933308496) (lf 4228112411)) (node (lf 68723570810925) (lf 117659421818926) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 1022418280818081818) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326231) (lf 6789077440436839301140) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3473755) (lf 7305739397988488773654) (lf 204817)) (node (lf 15637881001) (lf 1008908577555300380) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1035930175722520634) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1022425980218163268) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124972175) (lf 102263507337244) (lf 8560036937906308562980) (lf 113810124972175)) (node (lf 131403519221903) (lf 810734801861902366) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 126458199326806) (lf 131406606491847) (lf 131406606491847)) (node (lf 974931) (lf 7231862344203410636812) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 1144009971790233646) (lf 990906279579484216) (lf 118208171532435)) (node (lf 12416606375) (lf 927836087278747692) (lf 12416606375) (lf 12416606375)) (node (lf 1098999269451923604) (lf 1022420479036063758) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14093884496544902529086) (lf 990876589946519566) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122056462221454) (lf 1089636) (lf 122056462221454) (lf 122056462221454)) (node (lf 69823216607263) (lf 126455514972206) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 1022420480512458788) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 6493992585651732906004) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 990893083023835156) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1144052852273938437) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 927840486801653812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 124809469280294) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3391851) (lf 999913476552523798) (lf 1646761)) (node (lf 26941055131661) (lf 13825064988) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 112157702963276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194605) (lf 15235530972) (lf 7584194605) (lf 7584194605))) (node (node (lf 663569) (lf 837756401169678366) (lf 990906278237306916) (lf 663569)) (node (lf 11879702697) (lf 117658348077086) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 126458870415456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 990895281510252556) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 12483338298) (lf 1044957171957956668) (lf 14564139161)) (node (lf 1515689) (lf 126455380754476) (lf 1515689) (lf 1515689)) (node (lf 122609976533143) (lf 1022424877485293588) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 7231970431693979353102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3293509) (lf 8560181044298291658772) (lf 1204363)) (node (lf 11745435815) (lf 837764092583575580) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 98963563511860) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394310) (lf 1022420481854636088) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3187075) (lf 8560081968405024210970) (lf 13624369291)) (node (lf 103915728511117) (lf 123152819290140) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 117661569302606) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 6051198665889813790732) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 10603446279) (lf 8560118009296671146032) (lf 14161191059)) (node (lf 12550824099) (lf 1134993975838375966) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1144052852273938544) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 122060555780108) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378261) (lf 14362001413) (lf 999913479639531588) (lf 1946378261)) (node (lf 1126003273486450842) (lf 9371783754641110941742) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384921) (lf 124804636590102) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 7969885230639977381902) (lf 3293455) (lf 3293455)))) (node (node (node (lf 122887) (lf 3260753) (lf 6493992586751244533782) (lf 122887)) (node (lf 3825606697) (lf 837768490630152220) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 963872580879171642) (lf 5973286981) (lf 5973286981)) (node (lf 128108541313192) (lf 1044959920737026108) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7527046280383705464964) (lf 86870478536709) (lf 990899680496353306) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 7895981169550786134046) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 138552290541646) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992464) (lf 6493947545257412608012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 1135001673023848492) (lf 990910677089189936) (lf 810731505810817156)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836757) (lf 124809334849548) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050675347516) (lf 675618013592076302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044242358287) (lf 123154362925152) (lf 122060556402776) (lf 17044242358287)) (node (lf 12685107381) (lf 95664223240238) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862863) (lf 1022431474957811738) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 7969669061156398088212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3375457) (lf 8560117995003019984918) (lf 598041)) (node (lf 3020251171) (lf 1135009369000722460) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 12483166266) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 124809469526084) (lf 1941707) (lf 1941707))) (node (node (lf 113811198697611) (lf 123151744991239) (lf 7674638258362913259556) (lf 113811198697611)) (node (lf 1071953480082866342) (lf 8264979101420431556638) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191291231262545068174) (lf 1144031961552912470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 679987) (lf 8560027917512914272268) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 98964972716084) (lf 1044956072177893432) (lf 1253401)) (node (lf 16577405079) (lf 9371873825534146887724) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419557713788998) (lf 936826794463068174) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1148555360443678942) (lf 7231862345302922264590) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1297053187236364304) (lf 139646903238756) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 1432213954964602910) (lf 1144009971320356910) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101321437) (lf 936838889090973732) (lf 15101321437) (lf 15101321437)) (node (lf 3457327) (lf 7674584206371291693076) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3244349) (lf 7969840197942238478356) (lf 286739)) (node (lf 99517413499043) (lf 837756396002066460) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495683) (lf 963869283820683316) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3375473) (lf 1044956069896192022) (lf 1812045835)) (node (lf 33538124849165) (lf 117654455762972) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1008918474234003532) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 5460875833932270125068) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 86867458637831) (lf 1044956070835716132) (lf 14026940559)) (node (lf 797232803100295312) (lf 10603937822) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858316945) (lf 15435874404) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 972854491232059404) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 1008918475777507404) (lf 1044943972181000254) (lf 50029859676187)) (node (lf 34638710399019) (lf 138550008840236) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061571222) (lf 1130517865612050452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 8560136005003482988558) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3227975) (lf 990910675210141716) (lf 1597587)) (node (lf 127005338427555) (lf 94565516541980) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 1135006070466281524) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 24740957921293) (lf 3416479) (lf 846761396502233114) (lf 24740957921293)) (node (lf 130303739076749) (lf 819228) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 13825163342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 666609714825691148) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 1134993976576671774) (lf 7674692308155511570480) (lf 12013756563)) (node (lf 33538930286613) (lf 783720899202629676) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 1022399588180606988) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 6124985643284297842702) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025429) (lf 8926298202) (lf 999913479773749318) (lf 33537051025429)) (node (lf 1548349) (lf 7896134300734210031662) (lf 1548349) (lf 1548349)) (node (lf 1558312547387064394) (lf 1022435872735952918) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3277077) (lf 999913476015652878) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3211609) (lf 6789194535126662774806) (lf 1171591)) (node (lf 11879653543) (lf 1008905279020367900) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 9371909862027747311674) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 124808529051710) (lf 893027) (lf 893027))) (node (node (lf 43433863553039) (lf 86870344319004) (lf 999913476820959258) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 9371720695450234617886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 14362034262) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488242360368) (lf 7674539165976971395084) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256777027746147745798) (lf 1008901983103090734) (lf 7674692312553558081592) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 9297996777246626889772) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482309) (lf 1044959917515800588) (lf 16443482309) (lf 16443482309)) (node (lf 16980484285) (lf 990874390923231246) (lf 16980484285) (lf 16980484285))) (node (node (lf 87421577519247) (lf 15033491552) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 1144009971320176686) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609976598687) (lf 138003474497562) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260709) (lf 6789095454835348815892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3375461) (lf 990895282181341206) (lf 1253511)) (node (lf 3959775243) (lf 1008918473160097820) (lf 3959775243) (lf 3959775243)) (node (lf 5302214667) (lf 139650460008506) (lf 5302214667) (lf 5302214667)) (node (lf 1958091) (lf 124809335324742) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 7516422151) (lf 828752495550857252) (lf 7600842263877932630150)) (node (lf 1071952929991475342) (lf 7600977379558972555294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 123152013983834) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007267) (lf 792710504392294412) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 12080021509) (lf 120958896029756) (lf 5972893719)) (node (lf 135252279705766) (lf 9298122878036193493036) (lf 135252279705766) (lf 135252279705766)) (node (lf 119311441748167) (lf 138003474399246) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072801) (lf 6936723447322287325198) (lf 2072801) (lf 2072801))) (node (node (lf 1297089471120080912) (lf 15435874311) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1515697) (lf 7600896326860307644468) (lf 1515697) (lf 1515697)) (node (lf 123709890961617) (lf 124809335046180) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260721) (lf 6789194534027151147028) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 936830091722735636) (lf 1138821)) (node (lf 810740302977712260) (lf 86867458637852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 1008905279020679220) (lf 1630279) (lf 1630279)) (node (lf 108202919607636519910162470) (lf 936845486160740400) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9597722763) (lf 3482023) (lf 990882088310046746) (lf 9597722763)) (node (lf 97318390292645) (lf 123151745499164) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1035940071998275660) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 639588117061419020) (lf 16980484269) (lf 16980484269))) (node (node (lf 936845489248256140) (lf 86870479110174) (lf 7674674288259443916838) (lf 936845489248256140)) (node (lf 3557187603) (lf 123155906297886) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 17046683748) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 7674728317161321299980) (lf 2007221) (lf 2007221))) (node (node (lf 102815008776339) (lf 1008919572671741959) (lf 120960775290942) (lf 102815008776339)) (node (lf 94905178124558541550600218) (lf 810743597149618222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 124809469132820) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 972855590743687182) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3375437) (lf 1044957169273602068) (lf 172037)) (node (lf 1384489) (lf 927837185984806940) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 7896125300132025040954) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 1044959920468590648) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 999902481704517658) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 917532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 123159127523406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 990873291277369356) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 963864887183458348) (lf 8560136023695180660784) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 6862999537914772619308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836819) (lf 1022413881831981068) (lf 14832836819) (lf 14832836819)) (node (lf 2089211) (lf 7674512145478718750734) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 1089626) (lf 122060556255302) (lf 33537050976269)) (node (lf 33539064438813) (lf 113261375242286) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388194831515674) (lf 1022407285701640218) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 122060555796494) (lf 3211543) (lf 3211543)))) (node (node (node (lf 57349) (lf 3342681) (lf 990888685111476246) (lf 57349)) (node (lf 12416524453) (lf 12080021532) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1135009369000984634) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 16846127166) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 95666571690012) (lf 122060555894810) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 783713204097630238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 1008923971792142422) (lf 122609573945487) (lf 122609573945487)) (node (lf 958547) (lf 8559982881516640485388) (lf 958547) (lf 958547))) (node (node (lf 10671562903) (lf 11677319173) (lf 936849882932035640) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 112161729380396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691524) (lf 1022407284896333838) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1720444884832141422) (lf 6493947546356924235790) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 87421510402190) (lf 1144037459715145824) (lf 87421510402190) (lf 87421510402190)) (node (lf 1135011022429913260) (lf 1035923578652753966) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1008928926440472734) (lf 1130531060154433562) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 7969687075554907602964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3359079) (lf 120956345892886) (lf 1253509)) (node (lf 11611234443) (lf 1135019264605519900) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 927853680941187148) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 124809335406672) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 1105948) (lf 8560118002699601379364) (lf 1140973581)) (node (lf 62125695688721) (lf 112160789856286) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434569) (lf 819290) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 990888684440387596) (lf 2023651) (lf 2023651))) (node (node (lf 466969) (lf 1135006071070359604) (lf 8560172059089269456956) (lf 466969)) (node (lf 135251876954262) (lf 11543461932) (lf 135251876954262) (lf 135251876954262)) (node (lf 122610110881943) (lf 1022401787740766228) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 6936768483318561112078) (lf 3219847) (lf 3219847))) (node (node (lf 11476967587) (lf 138547391594608) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 102266661453876) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 1022418281623388198) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178809) (lf 7674638249566820237332) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 6936804515414115024916) (lf 90119)) (node (lf 1351717) (lf 16912449543) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 112162266251316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022431475763118118) (lf 1892579) (lf 1892579))) (node (node (lf 1646737) (lf 3211625) (lf 990900779739562006) (lf 1646737)) (node (lf 12550758539) (lf 113256409186332) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 117661435084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 124809469689944) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 783713205506916382) (lf 936838887815757860) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 9371873817837565493278) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192777) (lf 17046683738) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056371) (lf 846753699920838668) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1008908580172857402) (lf 999917877149237308) (lf 14563877015)) (node (lf 171527639466008) (lf 94565517000748) (lf 171527639466008) (lf 171527639466008)) (node (lf 122609976631447) (lf 1022418280415428628) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 828740400922951694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3195205) (lf 7674728321559367811092) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1134993975837704220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 1008905280094470196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 138003474677808) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476787339) (lf 3424627) (lf 7969786158045244817434) (lf 11476787339)) (node (lf 103915728511141) (lf 139646433181724) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 9372081008709192351820) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 8559928838321111941132) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 86870479208478) (lf 828759092620623920) (lf 10134659219)) (node (lf 1532083) (lf 1144001175227236382) (lf 1532083) (lf 1532083)) (node (lf 1008921229322158224) (lf 9372081023002843512934) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783975) (lf 8560226075896518934540) (lf 17114783975) (lf 17114783975))) (node (node (lf 102265185853578) (lf 1135020364721520718) (lf 999907982081310788) (lf 102265185853578)) (node (lf 103916399583387) (lf 837765194913890350) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549291054346862616) (lf 1022408384944848918) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3211535) (lf 990899679691046926) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3440975) (lf 990876590483390486) (lf 1351813)) (node (lf 3288670245) (lf 1035923578652311580) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 113262180548666) (lf 5973286983) (lf 5973286983)) (node (lf 15638249672) (lf 124809335242812) (lf 15638249672) (lf 15638249672))) (node (node (lf 112711552868493) (lf 3473791) (lf 122056125956122) (lf 112711552868493)) (node (lf 26941189349415) (lf 1144052852273938460) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 13825343566) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856716849) (lf 7969669056758351577100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876947) (lf 11543085061) (lf 990906279042613296) (lf 10268876947)) (node (lf 103915996995749) (lf 810742498443296812) (lf 103915996995749) (lf 103915996995749)) (node (lf 14161584277) (lf 1022425976460066828) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347516) (lf 6124994650483552600078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2080563215) (lf 123152013983751) (lf 122060556337232) (lf 2080563215)) (node (lf 68723570810909) (lf 9298122879135705120814) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162959) (lf 1022420479841370138) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 6936651393026784149524) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3490139) (lf 7674674279463350894614) (lf 335889)) (node (lf 8560118009301034123428) (lf 102261292744732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 12483067962) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1022431477776384068) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 112159112134684) (lf 6789194542823244169252) (lf 113811198713999)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 9298194958719975735382) (lf 122609439662223) (lf 122609439662223)) (node (lf 974899) (lf 7674584201973245181964) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 918833288956182580) (lf 999913478834225208) (lf 14429642899)) (node (lf 12416606359) (lf 927836088755142700) (lf 12416606359) (lf 12416606359)) (node (lf 1098999269854576788) (lf 124804099719182) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783983) (lf 999883789201260558) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509813789) (lf 819207) (lf 6509813789) (lf 6509813789)) (node (lf 1432179320012783646) (lf 9298194936729743179822) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510288977) (lf 124805576114212) (lf 6510288977) (lf 6510288977)) (node (lf 3359023) (lf 6789140490831622602772) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8560117993903508357140) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1144052852743716988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 113261777895476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3457387) (lf 8560226081394077073430) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1135020364117164060) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386380) (lf 13690945612) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501029) (lf 16846143708) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 918821194462494750) (lf 999913477492047908) (lf 5436219409)) (node (lf 11879702673) (lf 9298122870339612098590) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 15033303136) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9224480056518695862450) (lf 999902480764993548) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972878684850667668) (lf 1144016568860000314) (lf 936856480001851454) (lf 972878684850667668)) (node (lf 1515673) (lf 11543642156) (lf 1515673) (lf 1515673)) (node (lf 135804116066455) (lf 1022425976996937748) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7674692289463813898254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3342661) (lf 990906277163565076) (lf 1335435)) (node (lf 127005338443943) (lf 94564040146972) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 12080414772) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 124806918291512) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 6936804518712649908250) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 15033171996) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 9298122896727891165262) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 10604306462) (lf 846773491130138672) (lf 10403111059)) (node (lf 12550824083) (lf 138549069316126) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 139654889193596) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 1044956069225103372) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 14362386518) (lf 8560226106682844512324) (lf 1946378253)) (node (lf 1126003273486385306) (lf 7600977388355065577518) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101272265) (lf 1022424877619511318) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 990900779202691086) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3342673) (lf 6789140491931134230550) (lf 188423)) (node (lf 7046832169) (lf 918833285130780700) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 963872582355566650) (lf 7047028805) (lf 7047028805)) (node (lf 128108541313192) (lf 124807723647038) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828891447050372) (lf 113258757996549) (lf 8560172040397571784730) (lf 918828891447050372)) (node (lf 34637904994319) (lf 774706004842872862) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758518798) (lf 139651802185806) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992432) (lf 6789095450437302304780) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 1144008872278605868) (lf 122060556075056) (lf 1237015)) (node (lf 103916265447573) (lf 7600896322462261133356) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449541) (lf 138003474382860) (lf 16443449541) (lf 16443449541)) (node (lf 16980549853) (lf 7305586271203111387150) (lf 16980549853) (lf 16980549853))) (node (node (lf 34636696870935) (lf 15033171973) (lf 127558248792168) (lf 34636696870935)) (node (lf 12685107373) (lf 95665028546606) (lf 12685107373) (lf 12685107373)) (node (lf 123710025097375) (lf 1130517866014703642) (lf 123710025097375) (lf 123710025097375)) (node (lf 3178789) (lf 990874391325884436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3408225) (lf 846759197478977558) (lf 598057)) (node (lf 3959791659) (lf 1144016568389681180) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 1135009369001164858) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1044959921273897028) (lf 1941675) (lf 1941675))) (node (node (lf 113811198828687) (lf 6711115783) (lf 990888686051000356) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 837756399626174494) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 138552827412566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 747674508118507532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 1008905279020367879) (lf 1044957171689521208) (lf 1677910037)) (node (lf 12013854871) (lf 963864884297777196) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419557713690646) (lf 1022431474152505358) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114833121) (lf 7305649321597894688782) (lf 17114833121) (lf 17114833121))) (node (node (lf 10625756948515482959888) (lf 139647037456484) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 12685090993) (lf 138550143057966) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179345) (lf 1022431475628900388) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 990882087907393556) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3277117) (lf 990895282047123476) (lf 548883)) (node (lf 99517413531813) (lf 918821190502694940) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 117659824472116) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 1130506872374657072) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812062219) (lf 3408241) (lf 1044957169407819798) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 117655261069340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 123158993305676) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 5682236762817187397644) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 86870479028254) (lf 6789194543922755797030) (lf 11879456909)) (node (lf 1466419) (lf 1134993975838195742) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 917604) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852564533) (lf 120955674804236) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738724379) (lf 13691297868) (lf 120960238354494) (lf 50031738724379)) (node (lf 34638710399003) (lf 139649520484396) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 1022435872601735188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 882783596854099982) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3260743) (lf 8560262109091584475156) (lf 1597603)) (node (lf 15503515811) (lf 11543085084) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 138550545711156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1022431476971077688) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3441021) (lf 7674692296060883664922) (lf 42334217805837)) (node (lf 130304812884109) (lf 138546787418140) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 1135020364117262414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 1144001175697211422) (lf 7969840213335401267248) (lf 14161240211)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1022401787203895308) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 6493920524759159963662) (lf 1007707) (lf 1007707))) (node (node (lf 1946329101) (lf 8926396506) (lf 8560226107782356140102) (lf 1946329101)) (node (lf 33539064504365) (lf 927837186790375470) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558312547387064346) (lf 124809334931478) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293461) (lf 990910674807488526) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3227993) (lf 6936768487716607623190) (lf 1237127)) (node (lf 12416524455) (lf 98962757812252) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1008908577555562554) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 138002668585022) (lf 893003) (lf 893003))) (node (node (lf 43433863667727) (lf 86863432089607) (lf 8560226083593100328986) (lf 43433863667727)) (node (lf 91277957880799342247591950) (lf 6862972508620426952734) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609573945543) (lf 1135024762163773526) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312604388730732592) (lf 7969687071156861091852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777031044749778950) (lf 95666437914670) (lf 990895284463042616) (lf 10256777031044749778950)) (node (lf 134702322458773) (lf 9371783753541599313964) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832672917) (lf 1022398488803180558) (lf 14832672917) (lf 14832672917)) (node (lf 16980353213) (lf 999881590177972238) (lf 16980353213) (lf 16980353213))) (node (node (lf 122606218076311) (lf 1135030260326170720) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685058221) (lf 1008901981559586862) (lf 12685058221) (lf 12685058221)) (node (lf 140202699579551) (lf 124809469181978) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309861) (lf 6936669407425293664276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3424613) (lf 999902481436082198) (lf 1384583)) (node (lf 11745468587) (lf 1035940071326973980) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 9372080998813587701818) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 124809469542470) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574581174406) (lf 229381) (lf 7231952429390097743908) (lf 7600842271574581174406)) (node (lf 1450033) (lf 7896125284738862252062) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 123152819290202) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 204821) (lf 12080685108) (lf 122058407657532) (lf 204821)) (node (lf 135252279705750) (lf 9371909854331165917228) (lf 135252279705750) (lf 135252279705750)) (node (lf 119311441748119) (lf 124809469083662) (lf 119311441748119) (lf 119311441748119)) (node (lf 17047716064) (lf 7305658328797149446158) (lf 17047716064) (lf 17047716064))) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (node (lf 12617973936) (lf 837768492777685044) (lf 12617973936) (lf 12617973936)) (node (lf 15101305049) (lf 124809469263908) (lf 15101305049) (lf 15101305049)) (node (lf 3309873) (lf 6936768486617095995412) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 972858889278570516) (lf 1204357)) (node (lf 810742502000967812) (lf 1008893184392282140) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687948871) (lf 98962758123572) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022431476434206768) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3506545) (lf 747682204699901978) (lf 10403029131)) (node (lf 97318390292621) (lf 126450683035676) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 126457528238156) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 7674485122781442850828) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1035914784774340638) (lf 8560118003799113007142) (lf 1204243)) (node (lf 1482931) (lf 9298167906335885885470) (lf 1482931) (lf 1482931)) (node (lf 1008921229322191048) (lf 1144052852273938532) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 990899679556829196) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776331) (lf 113256409186311) (lf 14899970110) (lf 102815008776331)) (node (lf 94905178115550791936065562) (lf 810743597954924590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348809) (lf 1044959918052671508) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 120955809021966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3457357) (lf 6493947550754970746902) (lf 303109)) (node (lf 2751782949) (lf 963865983540641820) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 918836586081779770) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227529) (lf 1022424880169648188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 8560136011600552755226) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 138546787516444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 113257214672974) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 999880490532110348) (lf 17114718415) (lf 17114718415))) (node (node (lf 83417800140907063963435012) (lf 94566926204972) (lf 120958090723376) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 7600869300864496861228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352197) (lf 1022418279878557708) (lf 14564352197) (lf 14564352197)) (node (lf 2056379) (lf 7969660050658608447502) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 737287) (lf 1044956073117417542) (lf 1302559)) (node (lf 68723570860077) (lf 9371873826633658515502) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305037) (lf 1022408385213284378) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 1044956069359321102) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3359067) (lf 999895884366217238) (lf 139271)) (node (lf 15637749925) (lf 1135006070465789980) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1144016568389943354) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 16846143550) (lf 811083) (lf 811083))) (node (node (lf 81605370723245044590043142) (lf 98964972404764) (lf 1044956070164627482) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 95668115193886) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 123159664394326) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 6493992581253686394892) (lf 958515) (lf 958515))) (node (node (lf 118208171548823) (lf 11678031918) (lf 1044936275599540280) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679371776148) (lf 1022408384407977998) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 14093884496544902529086) (lf 693632412101591054) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999886538786652302) (lf 126452763508836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576082975) (lf 11677761582) (lf 34638576082975) (lf 34638576082975)) (node (lf 1144037465621446814) (lf 1022408385884373028) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3375405) (lf 990876590349172756) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3408231) (lf 122055857520662) (lf 1384581)) (node (lf 11745452195) (lf 1144026463994478620) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 113263388508236) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 122059750137936) (lf 2056363) (lf 2056363))) (node (node (lf 139279) (lf 138547391594524) (lf 846766894060372004) (lf 139279)) (node (lf 62125695672361) (lf 9298077834343338311710) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 15435874394) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635))) (node (node (lf 729113) (lf 1144013270325116980) (lf 990906279847919676) (lf 729113)) (node (lf 1515577) (lf 1135001672419590188) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1022407285298987028) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 792711603903922190) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 139646903238768) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 9297996781644673400884) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1022420480646676518) (lf 1859683) (lf 1859683)) (node (lf 3211577) (lf 7969786154746709934100) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p39181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130c16b5287845a2e82942c73501aa1a8c111822d174209ac9428bfd07c21e5417c8c32a50b0c9c1e89280a4ff22ac440524596920f6c9224e5184e60b52302c26b05f20b5206ac22301aa18145d082350d82394461c527b85b6186a728cc3318621c8430186a31ca21d728ecd1d90cc9482620f861e8c0b181461c86b91862180c61186bf181e11cc619873701aa07ec35187790ee61dc46148c3709fe1a24332888b0f1a225445886d30e960ed4730460581aa46546118737040607ec351822318664a141da927f0cc618143ca8f872411181606a9195044607ec1018c230e6e49ec60786bb250a49fc32b83b5186218143c288b307c22ff41e89272a50b30cc73086a30ef24a045fe83e10f29398633b866705ee0be473051958e42465293fc3b518461a8c93f9209a4122ff293fc0d5232a1a8c611927f16920354101860304d64a123cac7650f2a0b52942c7370d4619dc33983d1076630dc0c886970b724a0e3328865113a223a904d20914b94a0633b8673075549fe93f8a5ca4131cdc13983e1032e48243b2527f876a1d7445f88c30f1a1e14458886124fa30dc1ea8bfd032e482a93ec7370b6a1b743a4527b897e1d6c16280d5046e1b12939c74b186d465611b8c30a2b7196433186d305921332730c2bb16911d7639a875c81ab035435e8c310d8230e439087350c0630cc35182230eba394646287871102221630d87818c7230ba16dc73505b5181639087350d461812311c5b5091e217c460883c8c0b230c3ae42db91021e1c462875c81ab25ec11d80d50d7230e435d8c0f18661cbc31586230c2a2e8411182db0cee19cc30283e117fa0c9c1bb83f10755181639a86a30ef21e04351873512f20b5417d92810ade1d8c4618785111a199430086051cc239442248643084a489444247ed8cee19cc193915a8ef319dc339827304d62ff45a48327079e0eaa16dc6b918721c8c39a86bb181e1a8c11182db062e0c9c5fe827307c220c43b280d301ae230c573878510121de216dc6b918721c8c35d8c0f18661a8c33b86730fda2b9c06b83e510620b6c5fe915b9f0e0eaa3f6c6b918721c8c39a86bb181e30cc351927b0eca230c3c2880910c2223493e8bfd04e620c406992810ade19943758779874206440ee456f88e6308a06ac6b918721cd435d8c0f186618ac311861517421a8c111897912ea053c1b4836f0ef2305c391927301aa49ec3b288c3118a231c3c287870f122024430888d10a21fb493e8bfd04e60b5417b82fb24fe4a0433284c7232a456c2b78455030249c2940c687185d49fe3758399076a0fda93ec6bb181e1ae461c87350cee19cc1d98191184614b423985bca4f71cd433b867307c22ff41d983ab03220ed41e883cf184630dc5a4852d0d2e49e62db874b24ef217c93ac8c1116149ce35186770ce620c45fe83b307563e1c16d83e515ce075c0ea83f31f050b6e39a87650f2a0b6a7ccc89d0fd93e1e17c83cf169120c639a827307c20b743b287958fda227446347798e6a303c5d086a30cee19cc4bd897712f225d40b0816915ce035c1f2877901f202941d98bfd04e60b743c0c7ed0f12231c3b147798ad23e647c38fa31f421124128857d1f3a06041c287fd10061de43c088310f2a109403883fb01f6140c7cb808f08be3e6a938c38700e249be401926d91261e52935c32b0e1e04cc1bb526987fa10e21b1c04704a607ec10e435986b21be41b140c980860ab4064526782ee048c09f81f124cb1ec4931c8af0f91498608281eca4bf04b4095870ea4bb0c841d5525b8e6205aa92cc31f06ed495e022831f065605328e9c72f23a54956380870d0b21494e2b9857b0e1d49460228189011d493e303862b0d0549360fd821aa4971c741ae524980b6100c23c8436a48f182420d524584aa094c15d524389c2100c21b524184020a2291fc73f04f61a0a15ac6bb08f21a0a066c043056a12a4066523d80b2095c047523b8252053291cc24d070148de0948189029916162c585850e1d48d622c84d70a4d48ce02d845d011d48c6303873d0e4e1c3a917c2b1245148b691480cb0d3e0aea915c4670c9d48a602180c8a44f22bc3e85225915a20c2911c51b011d48863998807101e1e343c588b110ce16dc2dc86dd0cae1d3290fc39f0dda16ea90ec467011d195632a874d11621e3440388a30732198437746558caa19643778399114e22ac405521b8d8613d290cc8c1100d485e2a5870ea42b05740f245258f0a230a28fc51f010e1492909c4f908de123a908c73f04f60f3c1d7520f8e6a202440787850f16230c433875d0cb616e28f6c69923d9483634e83db057d482e39a83e10d6a09cc3b19209a3e20e728f3c6010e2e1a4c8f3520782d21652902c32106c1480e06981dca4030eb41d786f90cde1d628ffc7310e1d47f639a86b308e61d7437285b4a3bb06548ee51fb83320e828fcc3270e1d47de38a8697078a1d1a8fac73f064e0eaa8f9c7350ec21d8c36c86530e8d47c646191ef916a20228f6c0b7053547ae18c8398a3d30c9c14083aaa3cf082c30951e589f217a28f1c4630c9d478639a885f10c21e343c288b111861d14329875ca3bf066413985b70dda0e828eec4710b71476e19383aca3b322d444651d7918222fa8eac7190eb1474e30386bd047218d28e8c72b0ed91926237841f0991191e323808d0c91) (ReplayFast.packedGroup 6 0x166437f8592a52f120423f8038a52b1cd439086ad0ebd4a4e131864c8c3f180c30f52918c0e1aec21a872d0c694a3e23c8808a51b1d2c34a85bf180d4a2e303860b0475222e3c6888b0cc91d363a68665116223044455289816a30ca433c78b10cd4a1e4588744a50b1cfc1d952738fd62b9a8cac6951cc13e1e34b8e618e6a1e043a2878791621e3442f88bf23f91e0623986b30e6a1b6436e875d05b616d22ffc8b510c102d605a81fb12ee094c10c83cf016a07ec4bb82530432149613d91f4898711f423d803885b714944304211806a068a05ac22305b602d4134827b05022d245d08211186e0be434686a70e7e0f4419383ad0322308c23992730f1a225436984ff0eea30a2108c68d0e6a130c45f878d116207e4108874689870be434686a70e6a1d7436c86e304221d1c45888b30f1a1e143f3888b112e0b5c33284c30da502d616d86a70e6a1e045a480b5180e13ec345846f184617fc3c6889511621b4c17b8787186e1fa43ae86d90e891e1e1ea869d057517fe9398191242102d661182db08e61e045a4869f0d4e1cd439f80b5044625ec4bb85ff0d0611f423d8787117e230c3c68785116221847308f8704060cbc01c4f878e7e4a141d84e61876a0f5493e8c368f0f1cfc4bd89770eba46541e78039065e0eaa3c0c2db0d4e1cd439f80b5044625ec4bb8e61180e308c7c385ff0d0611f423d87810eba1d8c8ca8721007230c4197823907662e840ce83e515cd1e0616d8c2308e61a34353873511861e1444692870cca1e1c13587210f014a1e3008c2e8f0f0b6c7308c0718463e1c39f80b5044617fc341847b08fa11cc61786a711861e14446868d0e6a19941358ba1118a1e1c44088610e7e088c4bd897724f630c411a8039065e0ecc942c1910b7149ee31c861a8bff1a9c2ff8607185e30c4390863924f54a0693f88c49f0f1cfc7c38c070d3630dc239868d0d4e1cd40c892730f1a22c41089202a4e71cd442f88bf0b7a4916372875ca47f18243058038a4071a6c93950f58e7e3e1e19383b28f031e046184f858e461d72730c68d0e6a47d41da83d1186e29743a5887d8dc220fe45c87d1913a20fa370c68d09f611bc05b848e85b7303c16d8c310c0e02d43e882690d0209ec1408285050e2d24730887d0dc21c7c391862d086a305a370c32f04f62d2434686a70e6a1cfc11186e115ce06741d683b507a21b4461b487d97420be434686a7044618dc43e86cf07ca2254573878d033a058c3f3920305ad39865d082f90d1a181c35380b5044625ec4bb803908621cbc316863710fa1b3c1f2889515ce1e343f388bf05ae034c27a85d50eba1c8c60b47d1a3ea3e1405a873f0c0e39843538735076a0f441e78c3716921d2c45888b30f1a1e143f388970d9e18dc3e886070e7e02d44bd8977064e08dc11c872f07662e8431683e508622b9c0ce819f00711f4635382230fa13e168fa8f870f013986342868b0d0611e46034e2b8d9e25e645988b5112d2216128824b21e921fe8eb889490fb1a3430286cf0fce230444a48098d3e48fa3f6c4710e6a1fa23f5c19514b91fa6461878510c222fc3c688b10e8a1b742da47d18c0a1e0611c8ba08efb1a9c3bcc7350ebd1b86353873504d209ec1408b4917420be41f287948da31d2c16ec8b10f1a0b7230ec0ef098f0a0417842db8e421a9c16d87210c061a9c111888489830be436942dd917e1d7206ac73102d20dda05ac2230ce619dc35180d5098230dc39980b518721b440fc84c705ba2ff4118832718620eac30183b50e9a22c43c6887d0c3615be3c08c3285bb0b7405a8c3901aa0f8494344c78982131c61b42dd898230dc16e84c78d1e30ba1c1d275117d0b7633380d504a6130461b81f9016a30e4368873304aa1a8c33b875f117e1e344588747076a0aec5a48211879229720fcc713185d02d62608c3701aa094c12c825704aa08f40448085044607e461986890d7230c43608ba10d7e303c35186770ce625ec4bb897912ea1de41088ae701ee035c1ef8bfd064e4a043f683b3076a0f3c16b8f7b1f0a48ec5a48a5d0fce18ec05a8f3684231b045d087790d7230c43018c330d121afc60787330d461e04108887f0f0a22342b7866484231cac301861b0c3a1c9420e8c1702d2175c1bb870d0b3507e635c8c310c0630cc34486c117421afc60787330d4625d43bc87eb17fa084417c8e61076a1b8416e878122be44241c187ff0efa1f4410681f90732202440687850f1221fc447861d098e1992370c6890e661b82108c7332286449c87582d50c720e0c3f487ff0f0a1df440487d1042608441df81f907311fae3bc86a30cee19cc4bb897912ea0c9c94087ed07660ed41e79143224e0b545a48a5d247618ec3f38ff9016b1e340bc87df24e202d414c46e18fce1fa43c68785116220243a386df0731130606a86770cce491406a8e2b098230e4368c721046230c2260ce2b0dc230bc34986010d46088c35f86c10d72303c6198ba1186209ac17c87810e4a305c94287e70fd21fac3c687850f0e225444688810da21994260861ca50b035461986b918621e043608ba10d7e303c12c82550d46088c16b80d715ce175c8a94e2b81aa096461786930c0209543518223250a30e435f86c10d72303c6198ba1186209ac17c87811c56186c43e887f11021e343c28787112a22343f586d10cca)) (q (ReplayFast.packedGroup 6 0x212a3e9c7a911521f4a4f6c9ed13de023a971c115011d069e0c6808e834b069c01681a48b7b0e7490f85bc8acf0df41ba812f030a05aa2afc55f0dee159a96dc40507fa1572959c32f065a130a90fc811104621a2428c8ab10a1480e35484fb0cca4b6c26448bf8236023a447c739032e487a441c82310211e1618582ec8ec70c2c1784685913a220a05acc33016a30e4353878517fa1cd433786670d0a1d743b192e70e3e1c8c1f083e31862305c5d08ae7047205a417683f506f51a1605a8c390f0a2ff439a8685117e2304458888f180e1a7c34d920316920efc61b488f918e227444780b518721a9c611878517fa1cd434284710fda30dc34e8c2f169218041378664a51322fc403875f8e6a1d7c3738398816b02d46115273890a11bc28f84cd0396465a42fd219116107e636782f705d902d605a8bfd0ee230dc0fc88b11182217c39c927308e6303c94485d90ba62b9c60b8199254b14b42db52898cd6199c8e841f98e721a140fc52738e7219ac333878d15ce1fac60b85d70e521db23f5c52d0b691e3639c81990b7102d63378c230fd6303c239866d0f1a30dc39980b50d0a49cc94485b8a4e719b4337878d186e1ccc61186850cd606441d783b50e9622c4460885f0b6a14b460b85d724e51fae61180b50bb22b9c3f5866f184602d42e98c170a5a19b43c68c370e661a142db928990be230445881f983f21d123c6c78518721e343b78c288f1b29746118785187202d43c692890e7e1dac3ab86830e160eaa944cc2325121e3639b8785187202d4342869b0d3a301c6198b4908e2141405b848f0c4620f4296878d182e217c2eb85b9032a2b9a944c785187202d439f876b0d0630cc3038c2f1862191c31c8e90a41322d4437497b9162210e4608842911b180c9044785a5664a2495288610f0a230c4468ba1050202d44bd92e725c630c435e82f505da044c0ec80a501e54ace95288610f0a230c4468ba125ce30c495992c718654ace39192b2a5cf1c84356875ca5cb044c07952a5a54a4b8e4468ba1255f0a0487a4619883e1862952c191254a30dc611924590e24912956c6f9065a157420b8038a54b22345d092a185020ea2909c699016e484a446ca5d111a4a9457386b5184606541e883cf186e4abc5a451dd83724082446cc23254a2b9c95686b50e6a1d8c4618785111a4a8461b488da3ba4ab435a87350ec6230c3c2888d18461cfc8ea86850d361a746038b49185e11c413586010cc9477695686b50e6a1d8c461878510c2308c9528ae725c630dc2e18c0723ba2972971d2ad0d6a1cd43b188c30f0a308c9528ae725431fac95052e18f9a4b7e9368070a5bb1f2c400c8a910014ab61f28ae7254b1ad496e827b16924b7c60b87232512308c19380b5254a476c0c881d7255a0df296fc32725124a6296ec3270d6a1cfc8fa83b307a20f3c0c88c3714ba2d249578c22a5b7223445a884490b7216c402c86b10094afe2d492bea5b318a432652d58d4e4a1a969d27d0eb94b1e353875ca577223c33240b5816a308a95bc78511654a3627d86d2816b297495b8c37258e30e495d8191032a2b9c96a927d0e6e02d48ed92d3251a22c43c6885f23fa303c0f180ef17421ad43ae872307e2305c96bc32701a94b561e4921116914b4e95b92bb14ba065457392c7187206441e792d2a4fb1cdc45f88c30f1a1e14458886124fa195c3a552d3986e2d2434b83f31cc230cc8a781e3181e0be40778ba0a5a306448ed47e98e6e11c434a87e8a59f1e344588746a59b1cfc14083aea5970a0434152c989861a0a963c77301694b163b98c38a58721c445d886724894b0607784f0a50f1cdc438928724894afe2998594a57b1cfc14086c107561c043b652bb8e6e02d495b8c3710e21dcc61c8c33248a1a24353928790be1d743c686d9250d4ae6460885ea48b1cdc2dc85b70cb64912950c73710c222cc95052b78eea02d295ac7350ec54ace60b92b1886a474a955c6b30ec5480639f920090e31ccc45f88c30f1a1e144588861254102d661480b515ce079c52e478b8f1621c28f4c73f23d149be038926f07114a862dc85b70cae1b743a25279825e068a05ac0b50d0211b493c8191033a308c39b85b910be1e3445892a1075230da950c7370d0219d439f897b12ee4a841d58701065a4a6c26192971872301c8ca8c0ea5430ed41e792a0a4f31a0487a40b5816a1e26143819f21e902d605a90f5016a30a461187370e7e25ec4bb8191033a48fc9588c390f121a0c94d86850e021ca41d58c17076a1d542969279186d1e2639b86a30d7e1b0435c8c0f18662e84618847309fe180c2dc885f10c221943c687850f122254422888f22b6199434492aaa5631d6c1d48776a54f1c642b043a987a247d205ac67704f60a045a48ba1254e0e9c1d480b4a55f1cdc34b83c90e961b4445886e50f1a217c2db40b58e7e474461c86b51846064495692af186602d417c837507ea44ea957ca5d12ee30cc05a82f906ea48dc1fa81b920054ab639b871f0e62305c296875d05b616da955c771186d4a9e953929f182d4a9e61192a9254e30e2954c67725394a9e39192a723b71cfc8ed52a785022e8435a827b16924a9639b83b507a230dc368c6970da14a8e29a853700714a865a486970e954a7e0b481e0a53b1cfc8e8529b8e7e1db294cc73102d20df22ccc1690b27) (q (ReplayFast.packedGroup 6 0x14cc2ae40e185060384178537d91761d129bdc12f24b54de62ff85b4a6ef0f1c3a35375881620840385373915213ba452c8a511854dc614082f4a6df0294078536d84ca193a9b5c677075d4da62b6885110c54d9e3fb8790a6cb06240a6536385020eaa9b0d3590b714d7e05280f8a6bb497c0a6535b8f221fdc1835359a4ee1d1a9abc15526ab1eec3c15353814a03ca9a8c51308f213aa9a7c30f061a023a9a6c6950e894d2e93b87488c9313e4324534584e64d129a4c69526224d1e93b8744a68b0f043a3885f07394d0e08a80f6a6832124432533b8af216ca98cc78b0bd14c4629692bb88e216d23a6c73304e60f043a652ad849a49c2952c25b044149ce23985b4a4cf0c4c188808ea4c711c42dc522d8f221fdc184520784e60e82901c11301ed47ee135886a89db19d427651eb87fa10ea8efc4bf24e5456e19792ac918300ec98845bd8e7216f2457c46f240522b635b915a8f2b1cd43ca46238e6e188a455c3df23bd195639986549153015499d48a386564c62368c7330da1223e238888e8acf4be42b3489d835a499a44dc0432459186639286188fdb1a243f648318d6a20c2449c73923f5192635786488c37180c30d47658e6a1d92448c731240d0ece39f83b2911306e496748778e7247aa439c04f24c5213639a92a48fd71cdc3f546058d5618121cec7390739183e300860e827f00f409f420f807e083a106c03f04191036020840c88170104205440f8082103a05ec03b017902e601d80b8817700ec05d40bf807602fa0aac04f02a9054e027815282af013c0ab4151809e05420a1c03d0285036602680d881bb013406e40db809a036a06fc04d01bd089e028822684530144114422580a208920a2c03d028910460208410842700fc109422b80a208aa0a0c03d0281108e0298422884b014c212442180a61082213c053084d1d8639a87608ddf2304377482b912620aa3eac8930fa91e8644987a08feb224c3fa47ab91261eaa41bc893109920d644988368eff22a43bf4829915220a23dfc8a90f7d1ece45487b2904722a441a47e590461f92420c873108121ae44e92ba90bb227444d47fb91561fea417c8ab10ed2086410882e909f208442e483b9042213a413c8211075207e4358888903321ac40f47f790d61fda3eec86b0fb91f5e43587d68ef722bc3bd4813915e209a3ecc8af10251e6645688188f2f22b43ec46ef91461bba332c8910cc901c63cc80708f231e5c038478f8f2201c23c1c78f00e1006e3c1801a8eff1dfc00d477b8ef6006a408c811104649ee4658778916b1a94301927a90c30f8c0cc839b0dda1cd41ce86630dce19743bc88c3116a21842dd52ab8e6a4aaa1ccc73907310e8639c83a087371ce41cd439f8e720e7a3a2c7330e891d2e399874a8b731cdc2dc45b58e6e16d22dbc7370b6d16ee39b85ba8c23180430846138c02184a996c05526594c76304931ca5cb0154972525b80ae496a064c1170191475639d91d4a4d3016c934461d8d86187299fc6b31f09497639f925ca487016c921524d84a6493291bc045246d48ee022923a819b0464066533d84ca48aa11dc059047510ee02d843a887f016c21f443980b610e221bc05b086d10f602d843c8edb1cf43b651d18e7a474210dc0470435033e02180ce8197010c06544078c12101a0a6c045029903d602a80f481f3015407c46358c0e18d20b5c05702d503de02a80f681e3015407840f380aa03ca068c04301a118ce30386328c63181c318462f8c0e18ba316c6070c59086602382188443011c110421d808e087210fc047043d106e024841a87571cfc1d543ad8e7e0eb21d7c73f075d0ec639f83b0a3ef1ccc8fb47598e761d62997c055265d4c9e39993268053011c014528b80b24a2a923c049248d4cee07880a7267302a434153378e1e04e499853358cf60a1c142870f266714e429d8038a66319ec998485582f6010442a53318cf202bc91f461b8d5a186a997c11509aa4cb605480f2a6571a4c1058296a6530c9c94c53278e6e1cd4684532580b6164a3b2c6b10e421d92991c60b0cf6087415e532188de13e426652078b96481a98fcf17036e408298ec45b08c2101a98dc1ad036e3b6298cd2f9006604bc11d837ca33340e40db8f2c805301dc014821ca3273e848cc84c52325482601280270345201e39988069167482445952758e6649d298bc17924e14c56389868f0e8f1ccc3a35289a59e3f5a3f1c89d0fc51d263998748a3d709cc8f552758e8e49d49444849913a212278dd025036e3c6a967c1ad036e3b42403d2cf100d1f8643b88ab0fc11f9e46087e6a62708fc70752ffa5fe01c21d9c2df07654c4603892ff017d4c3e33b82bca61b011402485630b3a17a2440c8811156211a985c32706e921e644e88788a1b14340f9884d11261f323c9c8a90f2601c24f7c9ef00e14c2643b88ab116d4c1e2bc858103c94c1642987bb915a1eea981c68510c9229645a88a50ddd4c060f792f3a5e61efa42ad301028221543d8c8af0f614c0622685a6a5ff4bc43c8485790ae22a497ec7cb03e94bee3fb886b0f59498e09081528f3b498c3ce52f980ae01641be48a79156229c37752f79152215a97ac7c70f4b22b43d252f391521f2a978c8af0f394bbe02b805906f14bb62d3926d80e249b442c52eb80e2143c4f7c9ef0f254ba642b89ef9152) (ReplayFast.packedGroup 6 0x1af417654c38242050a25ec6670cea12da25ac4bd0cda12d2a60c4b1093a1a0aa5fc13f070220143db548f88860fec0a0948f081552f61749490844f185c11354bb8f761e5c0a88225037e0b1407854b9807604243c154b78942106aa5ac6250afe10eaa59c1050076013c090878f0f6252baa58c66f0d0212e205fc1b7017d52be0db8140a95b048c0d6814090af01bc035806710ae168aa55c4690c9d52a641387c4a94f0fec20544f38276158a276c4ed09e5529635c876c860b1e443fb8304a947193ca50c0890b65527e08d8528a93b020c2d9549b894e14a2a4cc1190a4d525e2548528a92b1bc437f8560a927199c33a84b8a9231a7c66e548f90421ee2a46c08d010a149a715c6891c55522e2248792a9131cbc35e82390c5d521e33686810575521638d875889531264254868286f7092401f804f02e64b7a1b9c37b0e020dcaa41c17b024215ac0aa54818a7e153c387547f8bf614a2a3ec135013e0e940d4547b8bf616caa3cc1350e1d51de35d872f0c5d51d609081408faf0c7c38747a383fe08721a5c34b02990d5e12f803324be0d5c10e406d80da01a4037820d0fae1edc3d19473827e003c05c546f80da01a4008801528dd51c6312864c86cf0db41b3870e86df0dbc387546f817250340a0546d89ae163421b546b813e032aa34c0ab0345519e3dd8154a8cb024c06d80bb28c74bc43d35461827e50740a9545f865600e206ec09301b95106a2087a8a8bb027408880f2a8b71c2c37e83788ebf21ac40688c70ebd51663bc9457a3e20e62a2ac1190195514e12d821c9c5738ac3a25451a52e506aa27c25d043551360e38171288604943d487bf02a5512e96f80710f82209c0aa80170841512638e92a30ac5511e39b87351a0d51163738398a887025c06d54418f7e0542a1fc03d008200fc7f5543d8e5e18d2a1dc4511d0550e60fb8228a86f39cc70486171d1150d63eb87908c8b1e4440f8644a86745342f39146a8634ccc2ca542f8e0250b63868594a3d7115c8f5542b83ee0832a14c2a90435509e6cf83391bf150961e494238d2e1d2aa10c73f064e47faa0fc6bb046e18d2a0ec7b10f79506e35d8682a833027c0d15417814a068aa0ac11101a10cfe3fd833ea8270c9c1bb541184964b7a54bca971a01503e1e891daa81b1e843da540b85024a12a04c4710921501696f88590b494fd611c837ca7cb1a543a553df825e05aa16cc26b05b14f6638e870e952f2a5c9fa94050b864f646958c6d07c64ff49ef86e50dda483c9f253fd90d2219c44188c927f950162e094048f2b1ad43ca5405837e177c1e8873b0e9e5012a03c6bb0e5a10d43165405864e1cc497c83ab13f24cd2a01c4690ca1500610587170c214ffe46191ef11254fd654b93f4a7fb0f8c95a87610cba1b9c1d053f787ca4fda9fdc38b063e492a9fcc3bb10ed4fde35a92b4a7eb17b43bb53c784b232ee303864a982b0f3c9d44a97952e32ea559c32904752a5e60a8c6d03324fd42e98ab327be1b74376852d278e2a5a559c86711762acc43388bb10d2220c36f8abd07824fda559c7450e921a3c1e08ab2a7eb31b40cc8d1727be16e436e93f49a2f219c45d8abd1a2e0f0498a53f7873e19643a553f58dda11cc9e38a8aa7e70f7c13988691106224a9f8c277057d4fb613b82f099c30bdc1fb4cdd84ee1a0a65fc199073d305660a8cbb8ee234a260ac32727de4fb445892b9116e1fec2f68741037e30541f88cbb197e065455e4cbf8b6e14b466e81e7152d32ee193872b06ee0dd439e92f90ba614cc2c68167197643d433d8681050a0a1c140870f0aaa101c01c808100fe4e0411d4cbb91624ae40c885b908e62a2c0f38cba982b0c9c395873d075a0eac0c8867b04f60a1c2db85b9034614ac376852d08e604bc38783770e3a0dfc65f85d3152e2dc467093f1182932fe5458b67197e30349f8cb9104160cf29f7c7131a2d4fb63a48745076a0eac13d8b8696b71a545ad4b878d1e1a5c5c353eb874a1c3a9f4c71526994f9e3a283830ec14f1e1e0819724420e7c9e38748a7371aec9cd465f8cbe16d29f2c5b90cc611c41d08c3ea7c71b043b653e18d2e1d129efd3d90b6d2f8e35a8be2a6ef1c549bb53dda44221829edc69526b1478638a91e124892d6e34b8b5a9a331a3c68c53d98332065453453d790e21d829eac6630b7147ee35b91faa7a70a1c1d753d18c6e18ba63ec47308e231f29e7c28127314f361e393cb8e2a1d2216cc0d70d6e0b629e4c8150f6604fa9e3c8b10cc64ae42dc52e1a5c207b29e2c7930f514f0e06b86b7264130d623980d70d6e13325fdcbfb186a0ee46374bfb878e0f045fd53c188f217725c8d3c1078e0f0c5c853c1986a0f245a353bf810e106a9dec41b0abd4eee2998560a77349dc2dc53b7882e15729dac43100714ece0418528a6d74dac3b653b185661a0a9d7c26f275b0c641cf53ab8d861a0a9d4c27b07554e9e190870ea74b1a3c3898744a747029c07c53a184f64e629cfc285050e4a8a9cec0a124514e6e21a84eaa7330f3492e5397a3c216d432b865b05ba1d12411c82310954e568eb85b50cb61d729c9c637083a18b29c8c8670b6d4e3e1c18746a71b1af4316538b83fe08629c4c6a10d054e1e1fe8436a6334c6445d53858e8e217c1cd53838d721c9c22d84690c594e0635c87270c6a18b412c8650a6ff)))) (q (q (ReplayFast.packedGroup 6 0x2946a28d31248f010402680ff24dd25c638586f505160aa4a35955506b635fc25684a72ba2367c6c38d931b1a0924199860d02fa04344b894349b8319ec385860b0dea0afc15d95552bd92056220808d010e57ccae2869d0dea0f6c3ac867b0c160a2c40a95db2bfa05f4b0082bf0576491c10e83312c0e06c46ed8dc11b92094408580410b86032c04e96031ab5581e0be8441010e020403c8e4d1c2a38fc128810b0082581c065923f094e049c7218dab0d96013c916560784a2110404e96059aca580e026926eac030f6c40a95db0116021caf995c50d3a1bd43ac870b2b46371c0d78d4105520d6caffc14d005a540406555a3abfa576c38586f5037606c469b8ddb0552155c1ad8dbd2b463722afece2d0362371240ac08d2be6571440a95fbabea57e61ed95f32b8a0a2c3a095750e1619ec1d8860b1c9a376cafc821d1bf20ccc52683971cc557e6726870b0c161bd4198835b079650a440b8d550f420414afbc0950171205633d83db011a57ccae2869d0c160a2c3a082bb043a0cc4afa817d2aea393471483cb102a200491c55f5aaea38f2af9c6070c8d514e3059452abe3043c0808d6eabdf170c20d55ed86ba0872923c67b0e16182c37a82bf057612b42ab924706ba023410e55eb8e161bf41ba55e98616541aaf3c1d7034915be303856e9b13579c6c483331afd579e19a83371bc9568e19995a2abcb17e4a4d55e39c86179c72255e1894e032aaefc24b048a377aa1ad43504255776229844f1ccd576eaed81b9036235f2aedcd89035a371aaecc5c328d5575e082810d1a9157563c9878f0f3e51ce3d89472aba703fc3c987a901b6070c0e381cb2085574601e80411b19573eade8d41036e3622adec1b92b79573601280730195572eaba8ddaab930d44ace55c79d06179c74455c58d3a19ec1ed83f50576570e1c5959cab8301440268d5eab7f027407a55bd837634caaddc84b0a150c1636583049bf737ec71482411c1d37ee12782451bf5238e22d88e2ab733a042f38e86ab6f365c2f38d92ab6b06b46e455b3835a3732ad8cd8f0ad635ea46fc8df0f9156be435880d073d56b61668d78ab5739f4ad4c6cb1c49569e0b881771b6a55146cb530582a64c142d1456f8ade30c2ad2c8590b4d568e3068c2eaa8b060caa255a18f4a0362acfc7c70f760542acec60b2ab11fe690c87f8ab3712ccaccc02d0195565e26c8438ab2b05c40a9559390561f02ac8c053009e36c2ac7c0cb2b1b00b40a6558b8dfa1c2430386090b2e165426b84388183023c060923eab13039427855879cfa179c74255858c16097c10e558389ba5172ac0c1972aff14b42db48e38c0e18242bc843a860b0b3418248dfa5e202e246ec8df11c6023a46dc8db11ba023aabec49f2af7117c20d52ef8dfa1c2c9775555808a5552abcc6fd0e160ddaabbcdf91b3e0cdc71e55758c0e55ce55a8abd0c722aeaab8c5d90bae55be232956da93a149a410c07110421042ab5c60714b6296431c8a56aad3117c08c84a30a51559e46191ef07355596303807900ee192aab1cd4d036e3662ab0cd4d036e06bc6cc952f1ba52aae55586391559526e08c949aa4b71e4c92d5367a6ce0c0aaafc36305d9557608c8520aab7116427a555984ba0872aabce771d0e15ac6dc55558252554e04f923eaaa311cc2dc554f8236149aaa6c6bf0bb24742aa0c45d2a8149b693685a2aa970e1c42d85a49047208c28555498f22201491c55478cce19bc1785545824e0532aa1c3cd23b5550612c92d8aa7f18344f34063801a018403185a3081e20ac42c553d8f921ec409f525b8f9607ca1b7d25b06dd54ee0fd8218aa73045c9145537864e1cbc1bb5535843a0d8c12f862eaa670cb414283aa975f141427f8baeaa631a7c160552f831648eaa96c533284154ae303872d27b154a62b184ad0ac14f6629993d8aa4f1c8c9cbc52d272d4f6e9ed9310aa4b4e3c3ae55238a5a547a00dc821003518663018618aa4349dc2dd551f8e8a547693b9272a5371afc2ec929aaa3713fc23986a90d121d1445c88b110924ae426681c30b715466433868926f9545e35f91d0aa2b22e442e86ccaa271afc94d5511886a1cb42c852fd8f264bf2a87c5c30eb1543604f83ae856b181c15a51f98e7e47e2a85c27b079e47d2a84c3d706b5541e11d83748b3317542cc5505863e1cc41bb55038f3e02e23f8d2f10fe154062e191d4a9ff1de432e8398a9fb222c3ef54fb883e4cfc4638849099153e62998890a9ef49cca7ac86729e722ec3a554f18e7a1cac3eb54ef8d4e1a2c28286cca9db09bc1cc54eb8c6e0bdc36754e98e5e1c3aa73c72b06e9539615d82c10626032aa71c417080d5386380835aa9bf1a243a54ba5823248a259ac7e51141291659a8689148a29045ce8ba4974f0b0c15f821504fa00e25cec3c10e95291659a86890d4e4a1c3a28713174e065c5224b358d122cd43a287130e2a2e72307c6390c1d2cd6344874b0d121a9c1da94df07920c841d68c1503224a1c59a54df876a0c8434486a714820eb40c89286a9bb1a243a254db8e2a0eec3a354d990fe1d72a6bc6890e2a1d12a6ac87f0d99534e28f852929a3045427a54cf806600b40ad9430a99b0b4c112541b81fe070c0f65249887610dc924941aa99704cc098870ea993027408892290196517407884790d865242a63c235298b) (q (ReplayFast.packedGroup 6 0x1f16b3a90e9047e092c88c913d2a8244ccb3a90e9047e44641b5824b227a0cac1b6905700de01ac11e811f005a009c00f80331c2a385c3e284692d0615a499981550e1e1f042a7883522620fec21286150c991f16899967521d208fc88c836b049644f4195836d20ae01bc035811f005a009c00f80331c2a385c89b856b02aa1ef43e087c5102620d442792a30b461c3cb4291310aaa44e2b42c06f047a0fec21084250816185427c864d08ce44d2b3ac36d20ae01ac08f80352cea1cbc1b587312232091489e9683226e5a14899856b02aa1ef43d8968706620d440a18ff6ad0f08f4019821cad0b117421d5683831a11a4b40d65b0b6559d611e80331c2a385c29b9674acf7139c0795677895a032a1b6c23d1c2a385cb3d912506d20db4b3b567bacf6090c124911906c643a2b3dc1272cf604c4925567f827e49940f6567bacf608f470a8e1706d21cbcb3bd1192cee08fc874567bacf644f4122825122320da4892567b8662049c7fb806f00d608f408f802d2cf61932b3ec0f31ef959ee043845d08ce118c89991352262050c3da882b294e59e6242848901963bcab3bc133006659d61a1821cace7071c0e19057025e428ab38c095017559be39485d32bf559b62228420a60305c40e0930102a559ae89c96698a9244c2b33c8050f8550ae0b7960528555996049966381fa036ab30d4cb02d5597e0c6923cacbb116c21b565b8be244eab2cc7c903e9595e70a8e17037e071ca648f7cacab027408880caaca70754b174937927224dc047565180a6522ab27c01f004e023a1a9c01d004a023a1a1c35306861c3ab1cc1d72c7151ce9789472ac9b013c0b783caac97532cb0d564987fe106ab23c46509ae15e421b564580a60fec9ba564386860872b20c3fd23d610dcb1fc6bb0c5d52b60bb94acac7b04dc0d4563b869e48da051c0a101461a0ab1cc57d2c5d58de01e81f50f921f2c3d8879300120502b1ac5a710b60e22a9dc2532a7558ce26280daac630b3406c43cb807a0f2a55bc03d02f611441e54a6794ce295c1dd8ab688470fec30b8422ac5f061c9ef562d822248a2b15c5330b35135626a84df0d0551fe232947eabf71afc3b642e589da11e427594930d8657ea16fc2df05ca1a0ab14c441010e2094a5384850195589e0eb93deac4b15ac0a9562382460cdc09f5621852202f296cc08901164b62b0fc243070158762318650ac37061c2be816aac3301449375617900a0e02b0ac0510892185c3c896138fba08a2b08c03f02ea013c22a9410ac1f161c099816aa65b138c996560d84920e02b05c4e7086d582611d802f01e1581e2739352ac0b50740a04005906a4b7c0028420a4b7042c92d5603814e0b7c07a560183de49940a055ff88ae139c9c3521d82364872afcc041089a4b7a755c09701b122264448eab03623acaaecd5d9037606c469b55f58ad636ea05fc105017d57b6aef81b12bc52aae052923e95532aac55455df9ba2179c6e65553ab9a554aadec67b2b7936266c48de31c5a0ce46c355dd81fe35baae2c4412bca4c4aadec2c128a60afaad1c7090dea10242b1543582de50ae0908150a83718e464f5313abba39bc2258e829acb577c9898df8902f00541064815867250aa3ecc17f02ee365a1e5d2df0f6a0502060c3db05161d04ae295f3102a3594ade95a3018257d40be94352aea38a46ed824d021657b46dd95f90796205c3ec87f50f920c0ca0d81ed058a35e40df95fd822257ee04e80f0abf30cc419a95efaa8a367aaf6c17d024a0704acfd59f03d9030634e867b07b60aecaed95ed042e1a7433d83db12e254040a581492b9a0302af6c3db0c161a7410e8085011257faad1d5bd0e1619ec1ed8d650762182434e86f50eb22054af795f32b8a0aa4af695a31c9a371c6f28e3f0c1a319c0cb8cfcabdb57146b295f32bea0c44afc55bd9aca57ccae2869d0dea0f6c3ac867b057e56f4ad195d99b8e06bc6a055bd8d3a0f6c33d82c1057e096c6b295f32b8a57ea6b2c3db0cf61a746b295bd0582096c15f55bd8d3a0f6c6b280850dea57643ac4d659aca009c01283db0cf61c2c9e4c3ab03513596304869d0dea0f6c3ac88152bde57ccae2867b12e21c2c305828b1b823594089811705820874198835d025248fc2a68091279236ac0be92471c9a391422a95ec9acb1a741ed86f50eb2205433d8971011e57640b6869d07b6571430486f50eb22054af795f30cf625c4385860b05160b0410e833106ba04a40c5923f012202949e48dab248e393471f8d411c8a359422a825100820414b015247837635546a28d4b1a62115412892469b5738b40dd8d3e92e3011c02182c0902b57ccae2869d0dea0f6c3ac867b0e16182c145874100f20204043808d088220546e08dab12e20b0410e833106ba04a491f809127934f24a1ad5751c994f263a083cb102e1e84aba8d55020a02e24b8c70b0dea0a2c154809f2aaa0d6c91f811f286a25c49e48e3d1bc60ce4ab553c982ee36249e483caa86b1c2c37a835b1c9a38b46c4956a9b57370414595bd1c9a38b4128817d2bda0aa404f946b2aaa379491f84ad094e57446c4812f1c7e390c6d5860d021a013ca1a55ed82fa094433d860b0582573c6a0821d025200ec0828331247e0294b0255bd9b8219ec30581bb037225c416095bd1aaa34fc10e812904a205f4198923f0aae) (ReplayFast.packedGroup 6 0x10da312d21704560414779913b0c4a03fc7be462583b6560a208c4dd22750b0e22c84d9086d08ae00c913d019a44dc22a81591fee01bc08f803520ae013c11583cb058615a42b5913b22660a8e1518459242d0b0e0a094670f5d08ae82b804f0032033489b81591fee08ac899856b05850d5eb3b9138858744f489b8455058508ae82b802d0456021c22c8457226a44c4b3c810d019a44dc7fb804f003244f422a8159007a01bc01992df0f1e1ed440994c308220cc4306821d21d108ae82b804f003244f4066913708aa05647fb822b0ad20b0e01e806f005a06b40db959921463bcc89c91352cb6179c936422ba0ae00d4161822b2276582c1ab8f7c858700d40278019227a033489b845502b23fdc01e806f0f824b7c89d82a3886e135cb05913502063df2115d05702b25152066c019227a08ac89a8453021a0334899845b02b23fdc01e806f006a51c421b84bf0586415c09790a305463df40269673278a510a161c10d226600f4037811f006a013c3c187bb2d1644ea151c4e7227508ae0669133006a591a066c159003244f47fb806f023e00b402984490c4a44d42329599019a415c0c382c32c9d03360168ff70c4a44d4acc846502b2006489e806f023e009c00f80331c2a385ca5395e101f6041407f808f1de605447be818d0f861ef489287dd0f6204fc198833721d2033410c82a309aa56fc162962905d208aab14c465095217ec29055e18c4a44d4a538ff7003244f4224805302b25a3aa53c1bf294d56660db8ef3227252e608c95e0a94f00b4b39913b1efa446626e811501e508ae88c86170455515608f8150956f06b40e081ee8c4b014c0378019227a11240ac8ff7021a047c31290572c020f2a312c05300de006489e844902b23fdc01e810d0f061eec037811f02a25a1cb26435783a644ba161c0fb079505660bb8ff680333fdc0bb862506ae0b0c0ac90e91fee00f4037811f004e007c00c913708d22adc047968101f6044408c85691efa44d4b39960510e6415c0978581214644cc04b8445278a58ca55bc187031a415c8928337023e04fc3d787bb2c51006631282c31fee01bc08f81410f5e1ed43cb882b156e1214a2a9131089a529c205913300321174aa0864d223218541144ab79fee0b0c1ab86252b3201bc08f80fb02322adc89a5455895a44e23dcc4a3083518967fb82c306ae3bcc31287b9226e05ec328806f023e110423394b907951ee608f854f22621ee482b816f02821ebc3dd9454a8e315e489d545582de01bcb469133088652ca3dcc46906ae01bc08f8027003e061c04780fb02ee0f2c22191330b025a02312cff71c2a385c312816f02f605e482b9137224a51c4a6546259de60414161811f1fee0d5c037802d004e007c01980351c2a385c1e5844128aa111c89992a30f72385470b87010c4a10ec2c2913aa8ab3fdc1618357023e01bc1e581410f5e1eec89b966b088200d470a8e17088644cca5a94cb2d1a415a313c3372c190d5e027862720ad0b0e7fb802d06ae580482b81ad036e428c7799139026e04d4b2b82c3226e596cb488451089a44d4898849f28a95a460b7804f2d1f00f4b41c06f023e4b7cb3dc7c102a1596e07d810d28d6129c89a42c3acae05bc027803d00de047c016854922620b0c89984432cf6032c04180fb25be596c3e085b30ad25652b3dc443090a129cb229217821a44d2161ce151c2e00d4a5a921685730ae433782c286af0d5c82b9601825e520e0d690a286af11a489b817b08c644c422e913307f6119c89a8441010e047c016856b06ae48943dd966d2c4a12fc2629482a8e3160cb414627806a014c02891332232059c22e862908750db602983ca82b30db482b8027003e5a3c313913508ce05640474627ad1e189c1b69057025e428c7fb810d2c0244dc0c3846928e1580608681ad02ee01bc08f802d0bce0f2cb008053009a06fc8998f7d2cf644eab47cff706da415c09790a3035a05dc313806f023e00d404380fb0796014c02691331efa44ec2c6960aa8e33fdc1b69057025e428c0d681770c4e01bc08f965b079616cc02985812265189e70a8e170c4e51c21b6ce151c2e0db4a38d4712265591eb23913aad1b117408f8035227615e4b45d60b1efa5a16b398150acfb15a40aa5629acae0542a24c02d004e007c0199448a8e311740168027003e00cc951821d064a1c74a38870ea973042489a5483837e59f2313c447088644dc313913086db00cc1b6821c8f8b129c89c436d9fee0db489b832508d2385c38e835d2d0654ac326462788d200cc70a8e17043a0c94a40872f0c990db60b7811f0066520c3de87b1043a0cc40a1435782de013c037802d08ce118c89a9131297258a4779406f806608f41b690570f8a4494124825121d244f41ab845d08d2118c89991372262189c7fb806f06620872313c36d20ae1f148928251227a0d5c22e913308d244dc2b58467226a01ac033811f0252428c0aa912f0f76073c3e385e703e50d5e3e2912504a244f412490e90486446411e8e151c2e5a141ab86270c99564e1fd94832b26103ab42c7c52d0a0c94925568580661f14892824921d208f410e54e9806608ec19594e88f730cac387406f8ad601bc03594c30f5e1ed43dc92251056213cb4285a2aa7b54f40f756898bce44d489d845909ae10dab43c1b72cae3bcab3ad2f303e5))) (q (ReplayFast.packedGroup 6 0x59a2b02c4dd2c0918a622e8628a96f119ca5b471b87a61c6a312c47d0c4951260a49448ac3b0974b21560784be5872adec6692b7956860ec96068c331abc30c546d88b251b2a0fc72f283d037607e80dca853096ca144b5b8d122d6a5c3c689170d186e390861a90e705bc43947ef82020c1cad087eeac5b0274b1655bf822256fab42c7272949540634d9500a70f115c9c3526988ae49a2926c04724995a0e36180ef05e94f1619293c4ad03065c2dc567984ee0bb2b39d21f073d59ae16d8778acd3175ca5241a784c2069ab2dc25b0431595e233964d84c61942b23c11901a158a62a3855b0e1d512e0ea93530d864dba9a9c1d526a50556029856b289600140018154ac0b076c9a15603809e05d43c95601822603d4b019338abc317542c946298c5210e2accc11509ba560e0ec9352aa131b0c27754cf84a206043c954c38302169aa5ac04110521e4c006840aa94f045c70b549d82264dbaa37c6770d0213d2036d46f00d951e619b81448f3b1e740fa54758232129ca355471a702191aa33c1c31d5551563338677057500ae015841aa89b1fd43e65441822a03d290ec263243950ae05680ab0d054f1619180388a43137408a8520a74f147c2e18776a6af1cfc9d3521786460c9494b51c388de122a4bcc9790da546ee18f9508a27b116421c51378f4a1eec06d800f02a10bce043949c85d70bcc33b82eaa26b180c352888a8e37497438d91338cde1d62892c2770616551c15f50e991964ad21c2c3850965428e3988596a0af0efc532460f8d0e183a7dcc38b24b13df637c83769c2f027c91448558d12536a312c0c5093309f405744119f72470c26291ba870b1a7c91484b482b30484a1540cd82de51d2037c58d02d500660ac80cd20ae049c7fb801900de047c1c281410f6e20141c6838722490e160669057024e58047fb4357866e0e120bdc28b043d05660669057024e3fdc00c8089011a05ec89b96810afa44ea066c01901120234066856902b205d41ab4159819a00640468569011205641abd681226d0a8e195813883e310dcb1f843a839b04dca3c4159819a15a40278019011a01bc08f80350ad644cc89d84370546582c26b8f7d226a11440ac90a302523fdc01e92df0f825a12096c09302590566066913b0ad644cc01a8019011a15a421b960b1efa12fc151811f039a5104a21412d81fa02ea066c04f00de047c01a8171019a428c09b813502523fdc01e812d226a04340ac935682ab1f040aa412d819a428c0948ff702e2047c01694a72b325814aca40cd82e2013c08f81c12b2a1f043dd87c7019a3df40968357226a126420881051de605c431281f08f8b07dc11246258bca0064042808d0f8a148224cc357226a013c0b8811f038256543e0812d019a3df43de92f1003201bc98085e5093244c402092df088644cc26c948c8933179400c8085011a44ec26e8521090a128cb388ef286af013c0b8811f038256543e0812d00de043498085e7226e44e4b3481478082112c96f412d80320214037802d006a06b40d78ff71de644e4095812d06ae032c89884a7008244d40868146819b047c0e095950f8205c40278019010a01bc016803501fe03340d681af1fee3bcc89c812b025a0d5c0659131094e010489a814782b24b7a066c0ff289a12fc08f81c12b2a1f043d587bd10264bc40b8804f00320214046806f006a4c042f2913b019a44cc21b8579226e179cafc9135226244e424f8520819b179404b8085011a056c89a8521090a02ec77984a322620fec221840a8033006406691370a9a44e2066c85509323df407f8019024e415c0b8812921460704027806f023e00d40a391332272155c8988041089a57e43c187c10f4a03320a3c4991efa03fc31291350032049c82b81710252428c0e0804f00de047cb1284470f824b7cafc803b22623bcc08c814690ab12647be80ff0c4a44d400c812720ae05c409490a30382013c037811f08b2119422f9133226e44c4b1295f90f81126631291350032385470b8115028e44c4874913710aa3bcc89e87bd1026126489983fb2caa1134242840a89330454016803508b21364b2a84392b7e126435e9491245144f600c8625226a04548749137024e415c0b881292146070408f803502a658942b4913322761164b0548558032189489a90e9226e051c898812720ae05c409490a30382013c037811f006a04140d7885503de57e43e081532c4a15a4b449132a1d3009c00f818b08ca023a42ac1472262010400c812720ae05c4027806f0f961f343c995f9088244dc0c5964e828f189489a801908be051cb2746258c4a010489880190aae44e2312c035003204ac0968159021a049c82b81710252428c0e0804f2d0508ae22d808e82b7025cb1941598882114c222913d2266385470b844b08a244c489b854f296a1c3a066d44302a612fc2b4843680331894115812f2146006489e80cd226e05647fb811f035a056c89a85e721d2215489850e9825e428c0d6845500de047c1e58053009a44cc7be913b0b1a57fa0adcff7045604bc85181ad0c4a006489e80cd226e11540ac806f023e43a422f83cb004e007c01a8053009a44cc7be84d9022a10dc0ad808ea1d318941158133003244f4066913708aa05647fb806f023e009c00f80350796014c02691331efa158c22c84d9022a1bc4047946d299e) (q (ReplayFast.packedGroup 6 0x11842b2414b8296023abd5c2772d6d5ea62048564968f5ea45a383b914695ea61db83bd14b55e9e077830b2f4b1b0c9f657a388aa1e4a2dec86123e216f2bd0c5330b525442bcfc6e90b755e760cb96d4af3710d42cd4c0d8d663032bccc72d0d7a18ba14ec29d05561a0a16cc2f905b15e5e0dd8f2882bf020c0af579587865e4e13582f92dc533763618cdc9623065c58857918ff60cf2bc6c6672f191d8e3608762af1f0764a0b578da92612ec22f8526af17020c18a442f885e101abc4c05700aa0772bc3c049008612ea19fc33f116d057e0af9748a8df00cc0d048118baa03bc408539388de1b349c984c88cbf22dc45888a72572197a408c6c3280e10d490d946f09da11e41788467293d0e8640883a0af0b1ce413796df88de5b7abc1c6b52f03213416dc2db1f095dfe3538f84aefb50ac0d456e7877a09bc34696e6a65715f41bb47e18d0e0be4a0087e126555c9e3979726aef74ccc2cb47f9863209bc105839f0ff20d02a2cc3e10d6a09cca2c556783260f8cab38778aef320dc2855777863e0e2c1ba577585060bd2bb9c6b708de222ab8fc4732e3d5dc607781e4a5e74bcc0ab576f8cee0afabb6c23306e95dae18582bca9ff22c48eb921929fd5da6359875c8c3f1ab430f5767a3d254cc11d57658e560f347dc939923b65abc09781d728d15d8e18c976184e60e7aaa4c24d2a915d7e13b86c106160bc4176945d045a08cc10e82b8aebb09dc18596baaeb71a1c435575987be44bababc3df2d115d5612a831498171bd4926835a980b302c602545f83fe1c3a613c32928bd302e61384fb18155d4e394870e868f0d1c38756a183065a827bfd059038e3dfaba8c0cf2d4e0a1c87a574fa50a1c043b6574d83324ff42db574b84a608eaba4c1e503c2029407a574788e647eaba2c5950b2614e421c52cb8e7a1b049655743874e1a0aba0c479096d5cfe2eb91d0ae7b4d540a9573b8bb257eab82d42b2e095ce635c862c99bb1a740608cdcae6f1ca43609736872b0e5443557378bae1db2b9ac637280d54f60b485d703c9407e0d6953c9e2b3c540db901ea14f06b4853448b8fa2122ab99c6030d5e11cc435573182ce14ec09c572f8e5e0dd2b96c6fd064e43d40cf92f9033a48fa99ac73126695caeb1684eeae53028c06756e7adce0e7ab68c5cf2da15c9e35d862cae4b06640c98aa6881b18342065723a5fe04b2b68c5132da15c86237886aae3f1adc435571d80b2016c31a571b8d020af2b8cc08d04755c5e0fd823aae2b4bd40f7553d824605dca9e52a9864e4aa2b7fc6032dfd470e27d91c2ae27180c357886aae23172c94f570f835e2222b86c09f03510de6397823906f15c2ea4496a523a55c2659a86d2ae0f04349805705839a06a2b81c08b01121942b80c19716315bfe39288a685ab3e6442e82d50d9e4f4611193d0adfb1ae4393862eadf709a443556f98b9a57eab7bc66d0d020b02b6dc4792db55bd6023804305715bceb428646ade31b048e856ef8326066455256ed8a265bae23c84b8add307340d556e78dd621aab72d62d03c55b8e05b869905315b8680b81b71e195b7e34c886a87ff0ffc24156dd88e616ea946c6a925195b6e28984f0a53b1afc94e52a9a5524a12257c49b095e1a0ab6cd0b1035e3c0ab6bc1b903763b02b6ac4710b755b4e05180ca90eb0f5429246ef8dde21d2b68c47925815b3e08b80d0ad9b199c33a84b2a26744cc1d856cb8d561b3a108c03104215b26038883b0a155b1e80081ad21515b1602d843300715b0e12b823aad831b0494e5283a50616eab5fc1191c2d4dce33b867b0d024dcab5ec18702d55aee11c94c4a7eb1cbc9fa56b9815a027c25c56b7857e59549f656b580ae01540f256b385da4b9417a56b1865a5a4c94256afa3ea19dc8e856ad8d1a0a62b55c5cf01de078a960c6c325811996238866510d6220c432888ea6f33e14296937911855aa643385b8ad4f027c06756a584ca117432854e18de25382b51c18502d553ae35e82ed29d618bab50c12702d54ee634787130c21488e23893b92749147628e9222ad3f065492255af8e7256bab4ec2650ca15a6e135932aa3db1a44300820b04d60f0c44587df23d907e635e9489047218dc0fc45bd83324ad43b0865d0cb61b942de5699a3a65224b4bc45d086d5a568fb838327ed5a4e017803303454d862389360ad231cd435a827307c221ac406886507421bb42dd54fd85f209aca7e8298a9cb00bc13c94e49dc702dc1e18ee2aa1b033c050950cad1f0f1413582f923ee5a36995968b8fca22f29c7d38f0ef15a26a6d885f27f153b618c83b729d958de0bb9636ac6b0604b1a554b8302552aa4bc119292d51463039450a2b71c348ad4155888e05529d3c5f9274d59162219644ac2b0914b0a4dc18cd23702002c053000952fe0bc94bea66b1cfc99a48af8d1622ba311c4710c4522ae39c88aaad0f06041c354cf88aa533a980c125260159a60b8960ca9d34a2ca745593888e564a55bc171156d52ce0b894b2a9f71acca7d54ab84ca52aaa51c46929454c8e3349322913b00f444e54c388aa530aa3cc17928f146ee1c591baac4705e4b11415b8206056ab10c1072c4158ce08196328847113c211564188ae5902b12c1752c49205611f8814ab4f05fcad355538086554aa57c177295d519607e9464844f091411356438e4e) (ReplayFast.packedGroup 6 0x1a24a79431799f22abc4e88c610dce30a41dc87711a260e4c1f18b1d07c22f6468786a7062e232444f880f032e3e141cf8cdf04d21964bfb81f9197a343439097688dcf1dc468989d118c20e4c1f18b1d1a1e1a9c464831f30190e4e3b88d131192275218bc9d118c20c5c1c986e71a2661444e88c6130420c5ec2a86df11760c5c3a38d10862f0c5c3b88d12862f614c4e88c61063230a418b8d0f11920f8c3538b1d301b60347c28cdeb0ab343c3438d0ab0a71b9c68988bb1a1e1b7cc2798518ee23442c27c6890e8d1b9e3738d0f11921df2bc8c3bf0d2e09bc40788bb032e1d1c36f839eae8f1b7c3a350ff86324fe41dd87152f211e1613b878493a343fc4e891da84bf097c10d56ad865a0a1494249d1879a30a41e88d112a162e0c8fb88b90fc62abc1da90ff13a25d1c5ec83f31a1e09ac17c96ad035e4292ba3d0ff255d5bee05180c8aa570c9c38e838b079a0d6a87fd0ff19f14a6eaa28376a1ff5bec68981912a162e0c39f87711a222abc87f83a5079a30a4ba391f7117222c495c929b0de21bfcc27529b8ee23444a858b830d2e1cdcc268b1d2a564a6c2dd84731979613e395870ea1ff1dc4688976521fd5e0e38c952ca1ff342ca9989d12a162e0c614821f078a082c87f574798522744a858b830c16087c685820b1bcd5bee4e889d5118617fc0c892450b7234442388c9725430f44a8049d5a5564ad43b092e7197a1ad43918d0d17b24ac466f488d8d5e22324e8d2a118520c8467c93cf17b2603c0c893990e3a27544e89765266a344cbc18cdea5435bec58e97471a262abc9508d112a162e0c67c91f711624ae4b4f5747adf64a84688950b17062abc8fb8b1d11624ae4c268cf8adf733e4a858b832542344434b873323ee22e445892b92df6344caa6952b24e632f2b7dd50b170647dc45892b911721a5c3999747197a1acc23995510b6a064437496fb21e95d1ea858b8323ee22e434287152e8e549c66f574782d21cc499485330baa166c111979b083a187c686552b8a5a337c37497372cde2f64ba38cbca5430f443b88d130e6a4a845ec86b507ca2c74a958c292a02542cc27552b864e1dc4689980d2a55613e67c8c9708e22e0c55791ed1a154dde34a93768f0b1b043c2584d832a16e42db84730a5a32f4b378cdeb0975f7caa68cbcb057027c01c552b99be33e439f83212a5614b4c25886711924f3cc158bd8b0970f4ca8092bb192d54ae39087231a1a54ac66f584983c202940f258178e3a011c022835eab131454ac4462fa49a18d4c0b862eb08f0c7cc0658458e3a474433894f0a7a31aac344874511723e6417c860527a238aa030c7b30efe018409f58438bae604265fc199197e610637685b6b07f5bdc25b474d8d6e11cc3a6583d88ba10e28fdc60123f560ee04280f0b07307f41445837879a0692795d037036e3caac1ac681096560ce14d8107052d60c60878109053160be0a89617ac2e1f0a9cad2b9272914360bf810d0a1947ee34991faa5bb05f40fa92dd07015ed623797b4b05b467c0e58fbcb0571ad43ae5829832e4912c13c723153160961ef839cb0470f8495a582187822abaa0fc4352f364e6ca0f8167252d511695a87610cba51129c7c2732e3d1d7e39a86b308de1d7a9c2c3c103264e3c3739384b03f18e45945813b02622d21cac39510c9607635392b4b03718e430c57c58c725f12c0cc68f2a3d59fe09181772cfd4ed635d823709e213ac07593b491574ae490c88aab02f117412f8650b02b0a04b5d5813859638aac08d3990cee1db2c07c3cd075960361c580d4acd759ac4264ae195c20be4569580b8d521aac5df58098c72346ac03c6bf09d5601622d843ab007136c34153478d2a1b9436c934725754f5e437886d0bfe475c95d86e50ec14df6438924527ae4ad443386d90ca64df2c00c12f2fff02940d557fd8f525fc2311c699016e188a459c4ff0d1217a4459874482bb05741c78376aff703bc960921b0a2e10eabfcc4730d664de2bfbc1690baa5dc2a7cc5a929f15fd62a484bcafe700bc01981a8afe3024c06c57ef855a529abf6c2a72a755fae230804900aa044c0d34ab7838e03fc55b92f51d555fa61ea97d0afcf11c434c80b7091e112ca0457e5805a5f8e041814cafc3045c25a53ab85024eaabefc52d24e54c269dc93092749498e0cb9262afbb065caa857dba4ca0512becc12107955f5e238886a8b7b0f8c2de4c0b8e16302a206c44f08195ac614296b0ad0f0944b4357a18b8e5e8230fc7210c3d5cb633d972ca8031a4ca00561d83fe5872923c17d248d574e02695d2ac3300fcb0c57d5810a1942be9c471091d5f4634e91d4aa6b07fca9a57cfae92044c0f2573987720ef45a648a78e4e5ce2330c86310d2229c4418661073d5f2e04597caa90b1a6ca4257cd81de486aa42c3d929095f2e0418522af9321bc2f457c78d5213fc36657c58d4a1b32a30c12128c15f0e1398398a51b1a2c94657458b261164ba2579b8e5a5e6abe0c3fd0835130627f84c0af7f13fc36957bd8a0a1a2c36957bb8d4e1b325afc68b16bd1fc63f88302af7306341fb530582ea4c12281c5030991052e38e855d0ac210640a557b783723f3ab90c6952e415ed630086912f615ece33a84baaf631ce435a827310d55e46bc8880aaf5f1754a8854e5842a5392601c5051805337639d8cdcaf5b))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5e37e870b05c20dd2968c12726610a9e30582a72587096c10d52c1ab563a4295ad24d28b54aae6fa860d1cd54a562308560a503003ca574aab825e2aaa93ad5ad1c1d440e19a8337220549c623285268fc309ac3f0520f88ce32ea8ffc81b0f321efc3e394351d96344e0828177036e07b24d4c789064e4b5c4d483f1075926a646e972d2652344c11b8731064e4be4999942102d24b5c0ce89a92d8a00e42a784070d020fc48fa51fb8b2e10744e151bd88ca4b8a689d2d72652095c1f8976693d71a2473049c3a5ce4a0430f49a98e6208dcb62977a934f1f040ab497f806e08dc21c48dd91ba47a41f892d691bb257ca858949308e4b5c9948257251601f403d808112fe2374bc1897d91fe0f0c4be48dd878a0f2446e497fa6524b5c4e189a70042095c11d9643141e611c4bf91f7117221e434b89c504d601f403d808113da344c10593b92e6a26a24e1d2d72652095c9459782934f4b5c010932904ae08ec8de819102d21cc48ff86f7138655042cd85d5134d270e0c89407134f1ad44d38697241d269e39a89a7138627ac239955123f62192907d287137947fe99492d704ae4a2ca9651bd864e05a4a05807b003a27e468b4d2b8a664a9a68bc0f503b90cfe19f87469a23309c8ff48818c92220430c4d01a38e3ef426291bc99d31afc23c84f499bf13e4663d7c9197b17fc95b92bb0dba4d32650c07900ea16ca636c3f106e530ce23794fa97d31ae4393971c97b3116c23284ea971f4b0444697cc97070f1cc274b2b80ae016c2cd4abd8e620ca438749fb85be22a24fcc5d503c108ae02d822a93a71a04337978690e311e420b842e90231a743ac46559a020e0e1c187711a522044636865510ce22ec55e8cbd279a0f2461993a1171d204668b8655870619546368abd102206440ca8b2b19be4aa2408c9d3070519561c18abd032e5f74663966f2afe33a21c1cabd1a560e0c6368811305234a455e838318da065c6958ca10b6e1954372920e90232af41c18c6d032e34ac4348867110623249738b831a420f843978be904725d74bbb8b8f18662d1c9d74655876a0f6c1ec8b8f275e30ca1c1c6551a562e0c46185ff256e34441c18d29194219546958b8311864adc68892d0870719546958b83157a0e0c43883c9032248445c746559a562af44fd89f90caa2fa41f286b51656542c5c788111a521a5c1e492871cc24b4c0c88cc70e3e1c843918bd921ea5ab46908ce9050e10d499985d50b3520461938be90d6a27ec4fc83a9281e0644bc08ce90e324cd232acd2b0caa20448f44ca18b7211c4a808ca090230f4468892c31a5119569e78c330caa2af42f28191032a4b349088b2b076a0f445c78d290d2e398493e871525ce331ca938d21102233a23f5c4730fd64c0c1c948c5918a1fec46387e310f21a4c1378319076e1c5c1059401052e0cf4c1983410c26113c12793169a271cdca7b86e92e3d0e0e6958b83070632f266fc5d70bb233a4bef8cc68cab2af432a8b2b027a34046898c6d0332337c3ba8d2907824f72689cd13186619547c3c3cd27f6476c8fa812928d1344e55e92631a52344c6368cdf0caa2cac680969f10ce3e1a931c77502793e1e32a8b2b19be22ec46493f717d234448f44d1399be19545958d01077616f2688c3b507a20f341e78d2918662e3c34b87150e8d343e23c851309dd337e66f813c8cab04f432a8abc9a1b0efc13783e11a171ad437346558caa337e3b98d2a8cab34046858c6d032e343c5c78cdf194211c43ba8d2907821a5432a8be92f4e4654663465587c21954b484cdf9a1a343c5c78d011a1631b40cb83c119be0f845f496d12eba331c69086b30e424b4a66fcd0b18da337c4348867110622ec1ce839b0cb25d1a66fcd011a1631b4aa88cc72f4e2fa41398cdf0739343e6808d0b18da065c3ba8d290d2e5e444339551198e343c65096d117d20f849f793449a1f5e4443392629a1734043b98d2b1a16331c686950b1f0e2e3a685c5cf0ee634ac1938d011a16503cc07971103c234a46198ce917b21c549cb4d0d8eea34a2685c1910ee634ac6858be90d6a3404a7c978119d1342e3b98d2b1a0247a4957819107a24f3ca858d2918662e3c8fb88b125722134aa88ce92fee331a67cc3c52a49337e42f8cbda7de1d2264bc5ff2aa131860db8f069853070c7d04bd99a561c8c0b48ce897074ad43b0929525561ad43918d21198e2fa49588ce8955f22c495c96d493a716dc2dc852d08e633a4b378cc693a314b4b6e49cf8d161aac17c97092dc5223622c843a90171c8c3bc47f985ee0baa09ec13d19f10e4e392888c862f1ae411b943c827b343c4e88c610726344418b83db170609bc1da8aaf032e0f646148319073e202c3fd880d0fc621e44e989cf0d1a342c38b820b28021fe419e983304a218fc09e9270862f0e4c6889501192e2abc23889d118c2065c18b4b1d832e4eb24eac2f925192186300975a900f065cad7474d900e0e7a32ac6e90db61b8c3758654862f5aa418b4393872621845578d0b13a23184300868f0e2655344ea8cbd19be1d34b9b8bd890c32abc4e88c6107820c5c4338b1d1a161a3c389874711624864430984d1a25275618b88673095124e1399824891b124c32b848c8dcf49d437386df28ad1b9e3bc86d924e90e4e3a08776862f274463083171a22608468783171a22) (q (ReplayFast.packedGroup 6 0x189e0da8e3302f261640da8e330f961f343fa82291bd24cf41988626a67b06d4719813b06ba38641268179007a181c30586092b0a087c1b1821d1cde0a2c701808d2ca20c0c73282cd087213646b44627836a38cc09d82291bd20d7470c824d0f9620040bc838084531f2c40081790c4d06d630381b526b608a470c8177299a616c3e59851267a39bac2dc10b30b307b472781cb30af39b4acc8d68b0a308a470c824f021605dcc28803d30b61e4ac12c24f2ca108a611494cda6b606d40db8d4528ea39aa114d35b04521ec430594cd1a8a010c04f94292fde37a471f833902ee04fc08f8121247e015c6d754cd84524bc408294cd1ad2024c05c828b2bd260946f454cd820a5334114985d1bd205dca399825852a617aa66c3312b3a37a419c985ea6b7372411493178f6252b20dac229244e00f473394cd262e380cc2581b51c3205dc727824100a20b2cc2b935a836b61646b481b51a8a024c1149227262e380cc258051299a399c978803d02ee60940db8de9025a08fc3c987cb0f5261840e58e4eb0c3036c27c81ee836b0fbc30594291bd24c5c7018229244e1ec471f8339102a0a2ca9c809f1b92048c0da8177027d61661149227262e380cc2587b100aa61746f4817730b2010c04e923f023e60f471f8339037204fac2cd3171c0608a4913984b30ba37a46a2985930bf0fbc71f585d80aa098411492f10c16011cace821b28520d34198828b1a8a38fc0de94732bee05bc6e48aab1b5d616614a8814b097399c305810f0206042470c8d691a8a60f4a14984b1c7e37a41458814a62f5334733825725164c5c08781031c320b846b454cd8882616298bd31706d236bc0b78e4f30a200f496f87c130b94c5e12b928b058a393c1b48daf0c16617c3e087ab299a38641708d6903a65fc406f8d45097e1314a148e651bd24c5c1258e6ea99b181c12794cc84531ef4114985f86d236bc727985d839250d2c2dc6070c121104c2c920f1cde1124732843909ae39b2907c265241d6166303936d2625615e30386cb299b191c73742299c0661541148e6ca43b07549b7422982ee393c3ed803d0c16615cc2c921d1cde5b74c29822903ee37a4023959d04ba086c1a693a11c7e53346b4810101fa616aa66c0570c0e18245558dc9072e31ac30b8e6509ce163421f4229a99a08a41128d690c2e0b140ed80f709ce399290ed8571c9e061402b80510fb60994c2e8de903ee53341128d69058a0b2c0ed80f11c32007404e83531a8a110490e878eb0bb09943058047011e483c2208e670f1e0424087985b9a8a50a470c5859848a57cc73758578c0e021cc2c824530ad616607d808700a2181c3c796dd30af4db473758558dfa1c2c1be585380a209143c7585180a2013c70183691b5d487608480fd1cce35a402a921cadbb1104b6e8449309b4e5c732435d8e161bd4153835d28a5612e04e9538b07b02740645825854e57a471f828b037602e2c10ce3d1bf20ccc726580f81fe042c6b0580d8c721952be6c1c103863562be4c1ad25c15e1e02a805905e95c96022860b0c12029409480389a331a2468c5701ae4a5c04514433f835a0cfabbdc1b71a715da63e381eca5a31c2c30586f5302e0d6c1ae942925a129be53783c7077231da537cac7077629ba716cda71b76185c6d84dab9c5a06e46d595551b0d5d9eaaa80731c2d5d6eaa292beae8f36746a894b31b715cd6b848e70ae5b12fc934543ba87611542298e7aa87750ec74457118892111c744557d8c1255f2b84ce830c2e381ab6ec44f08aa39a2b6ac19d033e48fab68c17f25f95aa61a99228abdf06dc0d78d7c9977098c65d55e98c164b0aad7cdef1a7212246f455ad8c0e09948f155ab9a8238fc2448e42ab53086c1a682beaa5b368c0e38d5aa9f7096411d54f3a80220bc45b91f6a8b7095494554579c4a37d41488d4ca75b09241268de0a72f181c30485810875377e6ef860d1c054b8e94583749b8316fc20d4a118caa4b8c50895f31b820cc437e870b06ee0dd41b195452aed3706af98a1125de1bf43858dc1272e0f645308377275a57ba9cbcdc1272e1954338867b18760f5c5cc83f31c520be45f982ed05e24934b168df9052235526e0ca11272e1bf438586070c161bd4a2d8c3b06b653cc10b95e9272e19ec8fa8c771c9a28449778dc128ad53ce508870b0dfa53caa2dce4d0cf647d450886fd0e160304a2d94f398160dd2a2dc0c118025ce45304a11a72e1954303838b2b3a191c9718df9142230ec0608b4d07e2393414783f51c5128461f886070c8e1954971838b2b3a37e49cb867b23ea3934a138a1107ea48dc7318e291bb60a3c1cb8b569423393433d866901820b045088c772aaa515e73183971bb54fbe19b94bea7bb076cb0d53ad8c1618240d681b71bb6355404f812f008600e29cbd3970e821954303864725c61ddc74492e30bee3a429cbc7410c0e16749d693970c8e1ddc562860927ba021c20d85bf1d214f769f793dd1b3d4fbe38486f502764fbc2df8560a7df06b46ed946b036e35529eec5571d214ee61eb821a998b1a943548cc4a75f167438486f50ac54e5e9d68741272e1dda9d6d2e30ca94e5e30386470b3a1c2437a855d0bda3a4a9a2c111011d0cf618c83bb06794ca6ad48e908c97021c042864aa62f181c304983ca6071a943898e2aa5c7181c68e86391a49) (ReplayFast.packedGroup 6 0x57dcae4821d1a7e0cc4b1a4e1b80a639d24cdc17f021a561c97648d1897e178a446c0150f7222340868e7c911b1c2437a888d0ac1233e6e981ad1b312236af980150f7219c433c9275036a00a4aaa805b1ad257342778485111a35e4a5f922b1335223602d80292dba50ecac3888d1076213c2d38e7b1ae239cc262850a911b19e4338805b09de016402580292dba50ecac38607111a37ec03888cf11a6234470d9734911b00a4b6e860b2852223293ad725002a1ee4af992752b924c04aa2814d023e569ca1d9587002a3a44a668e851bea36dcb0881c12cf553363038dd11b7a368c01f824b009e49b42b4856b23d6372a980d275069e4c04a31cdd30362391a980d5f32b9649d4ae480150f7257ccac39575260136be02b8daea60300543dc943b0092182c3048e89260205fc02b81272bea00e404e8d78a4eb00543dc95f32876561c02486070c161824b119463299a55d402b81271bb600e404e8d792b6a57d416294291c525d2c93a5463802a1ee4af98dd3036239f472383f328c55336ae59575260300543038dbb299a4c042b491eaae4b00543dc95f32876561c02487090c16182437a808b011201d4041816d0836052c2b09545043a3a44446ce851bea22346db52e988a2142c97485a282b7070c0ad544da89a0c0a070c607002a117cac591eb2e0e5b74ac887b91a9a00543dc95f701fe182422f841b090a0124338860b025a1e7c3c9823d1aca577402c8039011e046c07042618c0e005422f958b23d65c1cac886090836121438486f50ac21ee4024860b2b9257dc6b98055022a00e49288091047a0984b8897158216041469e5711adba1e3c97880bb1a995c1eb888e7308aa39e2b6ec17f02e236d2b3ec56b24d9386e3658d61098a386a702c05300a23812736ce6d1ce9588e0bf817d1c7157de01f803b1a7157d602680150c0e070cada81ef058a1f1c3e687a5288612fc93495dd25be00fc6f7815b1bd5577611e928b1ac956d60e1971528cd569608695dc9ccf35e47268df92456399aacbc03d007e35faa66cddb1d0636ecb8394bf9d1257d473c5463a65219529eecdbb089236c29dfc3f52af14ebe4709854a6b7155c1ae533780aa012433c86690c1211842a4818d08364d1425c52d786aa561294ac4d924d1370622b8dc0a4573a0c2628e789cd312fc2934a87951239a45434cc3998660346604e6f82de5f62736ce850ad636da735c3bf0e8d39a631c8a8a9ccf0ce45fa8c11077e2cfa732c7090c121bd494a841a9c9f55f402486710cf21c24385860700b649a48f5933109e2155c2c681389c7f15ac98247b98c12117c3dc4e3387c2284270cce81098a39da701c609013e12b49df96768053015c09780289bd317b46e4c7570b893636a3180b8802b00546c685f11cd9363610680150bda39b26b4c6fd0e12015c02d85969a8b04940a9488dac2256923f7c2cf0fdd0c160c584650b65005609e8e6b1c9e223400a8d8d0c0e0c142e2854d094e39a46a2803b020a191c737957503ce06bc0dd8dc91c7e06d41f883f31ad238cc70c804d059e533cbfe488d911a39a473385e702790c163b883049b5f049c91f4a498966595427743058c0e191c73795750eee0c14735488d802a36342a68e6a86af049c9ee4305818200546c683051a8a5d9c1ab8dc88c4f129cb23430583760c121abc1b1060b1d5c71f420d8e121bd42ae41b580aa5c9209dc6070c122232087c38b2a8900567368305002a56d43138d451cd651d41ab8e19021606d4719820d02f204ec73496391b5e04840878142827704ec9d74627860a06dc00a4357860a00541ab81b71a890d5e18280152b6a06e4bf78e3e860b06d4719813b049a092470c835d1bd100560da80152af108360da8e330c160cc419b83351bd238fc158821e821f04840278e67036a38cc0bc803d0c0e18243d787b50f764b7c22084451cca59f421d4015836a38cc0bc810f100600541ab8de88053182c3048043305500560148e67021a00f491581b51c6605e400a8d69009a1e3c978810f0f6a015c09d86710cf6182c304804706ba38641068331027e047c00781230072372404f8d4501720a2c12f924d1cde380c17786cb059a2922106c1b502760d7470c804d1c6605e401e860b06c6561410f8e031cde0a2c18240158052399c086810f0f6a48ac02b81b51c6605e401e860b0c4e386400a8de9008e2aac6e48123027e0cc419a83632b0a087c71f8e031cde0a2c15898531a8a4bc40834015821e1ed43138e190052399c086922b00ae06d47198179007a0cdcb11813f1b92002400a8aab0f1e010c9138d4505220832313c1b51c6604ec1ae8de92c4637240ea92d72939043e0148e670faa189c0878103309638646b48e0311c30954170928a8c4f00f40148e67245606d4719817925be01447018009036a38cc31383631bd20cdc470522b88821144222984d1cd1189e19894be8053189c6e48123036a38cc0148331245652fa014c6271b92048c0da8e3302f200a409f87b7100a48ac1c04107812a041c05c40298c4e37240da8e33245605e409d803d0dfa1c2438587030c0e182c30486f5066e0cd46f48e3f008e0d7410e95850052087c1b182b11c320234737828b1c06351408380512bee1e7c3c996512dba3994acb9336a67b0a5451546278c4e03fcc2b522b8c0e08f4128922b1cdd))) (q (ReplayFast.packedGroup 6 0x56e42f395b706da35220bdc17f0b464ba44278d491b2600ec0db88ed00e102e60bf8015002255f430386091d06571c08680b924d2115c8f584bf083615a424292e8817305fc00a80112afa571c05c8d5502f63a0c086943b1cf2014c01d87930f9607bc0df878f0f6202542ab926d1b3e15a4a5f94af030a047c0b540b99cf2014c00a80112afa3a0c08695c702fe50ec2ab8d9f007a0e2204ac015002255f4a1d86092c46098405c80951d123a0c6aa95c7021a155c2568d9f083600f422b8e7900a60e26936878f297e1ec401494ad1bb5025600a801104c202e4b11957d287618242ab80951c7238dc69f8d870bce0434256803d0836115c71a805324da1e3c2b587b11b5252b40148dc4812b0054008957d012a098405c96232876169400880150aae55f43cd8e7b1b2e352c0868e0307121e3c98b95de8f37004400a85572afa1e6c2f395b71a9212b470196552b66577cad287f182460f2a3cdc011002a155cabe8389027a0434ad285bf2caa352204ac6070129169630389e7301a27d21c4c011002a1e3c03887b1109e530c6cb8d4b295a380c6e8426184c2093c128824b1c224d6c6f142619c7a09341248e2926b637e20bdc015036e155c6cf40b98172588c00a80112afa50ec0bd82610aae365a130c10500760054304813d1b82155c97680531b1d05ee05c81050076588c00a80112afa50ec0db88fb25f902e6b118015002255f4a1d86072b72571c07095b704c238e412880b91ce647ac2c694b31b6902e612881b7020a00ec30580532ca21e3c3cf87b1295e0514a3c800f066237cc0bd80b884c30054008957d2b8e0384adb81b72b721794082803b2c4650ec02485e71c6e0944130836d1ce2014c3c780710f62213c3388679019a16946d9856900ae075c55584ef0bb90db600a860723d61634a598db284c306dc00a80112afa56e408280b10c0e577c0a58e7124d2139c727414b82460db2070c0150aae004638486f5111a15840088d4d035e06ec6e98e472c76052c00880e103d207ac0f387090dea00542b08607007606bc7428e911c76374c22a8251036a35cc0268093299e01c496f87a9109e200cb3185a5071212fc19892692a8a39b2070c0110e121bd42b080e1007604140d781bb1d0a374c723817f036a58ec6b98e3b009a052c748845504a24bb20a5c0110e121bd400a899b08be15840d78dd3036a35cc04981bb1c8e58ec71d81050c12106c2428cbb1c124b5c7128e0b275a37d416682910fe25882070c88d1a9902564f8980d13c5004638486f5002a266c22f8561111a012437e870b0f36038404a8d4d020a0044712825524a2023c0c18376812b046c7124011802a01244cd845f0c12106c915814b01c228cc0bf888d0c0e353401d8095252a23bc008927525fd0256446899b0c12005422f841b146648ac02480e11a9a00ec0a5817f2e0e381404a87930f3e0042070d22b0e121bd44cd856100ae009c03a92ef04c257240704011a45628cc0bf8609002a266c22f841b090a223402486071a9a004405d91eb0122562c0b3923e82971c2437a85610c1608f46b28dfb2b920874abc80570236052a008c03b017604b40088d791abe58546b54095a45628cc0bf8609002a266c22f841b090a1c2437a8561111a01243058055022a35340828095047a35940a5821c8f3748ac519817f0c1200544cd845f0836121438486f50ac22234024860702164c043cd8115252a5c1c4608e051a9a02560da803b0f261e0c3cf80bb0122003c00880951b5e36fca5d8da2918348ac303801513361e6c94a97070e121bd422f8561036a4c040858a3302fe182420d8485111a353447d803b11821e4c14582910f3e4934b388dbc8f371c2437a80151336117c2b0922b2602042c519817f0c12106c242888d0f3623bc6a69275286d23c633486072dda2aa2477c607009a23bc4788d790c7223d2a1bc03b0f2623043cf828b052204b49268d5ca603093c123824d1bf2572471e5275802a181cb83845524d2135c749479b82160bdc9158a3302fe182400a899b08be106c242888d1bf657046a6803b0f36383c6af84552e451e6e446899b0c12005422f841b146648ac6a695c105ee37ec085817f090a35cc01d8607025a0b343cf879b0f261e94b83972d01b948ae00a899b1c121bf438595ad06e928ceaf98a329c13117c9e34a338e121bd400a899b08be1584304841b090a22346a5810526024bc4915803b1d1249d4b8394371c1228ccc295301817604b404a8d71036a3742519cd4b0cf619a430395a72c460d3cae482c11c8a37cc14a8a32a4eb266c4468d4b24565c1c7448e7300a6041401d8609002a117c20d84850e121bd42b0804900b24c046b88115036a23846e88e23012a093c05d97110f3e551493a814aa603041401d86070c1604b43cf879b0f4a49d411d82c52fe239660e58e58a4eb08f412b96232ca148ae00a860724d2135c743499b9d0a39f408680150c1219a444686790972106c22b84411cca561c0bf899b0b46216497b87cb245649d46a68e75007606bc0dd80531ba6391c96f963b04a238ea93ac10d03e948ae00a86090cd219e425c841b08c63a424cdce7d002a1824334888d0cf212e420d845708c611040468e651d22266c128824b1c7657246b28deb0ad60da46d24e1b9a72572469f499b9c36561c305899b0076) (q (ReplayFast.packedGroup 6 0x38400a800508c219a42a485511cca19e404a84b91976046c02488e32c7207bc6988d791ad6356422494b304a209146b1965f1abd07be07085e5002a001423086690a9215447328679012a12e408d8017090a07bc1318e6928c9098e0ac8d3483df071c0e58dac81c317943348015000a15242a88e650cf2025425c811b002e12142308d331b3a149c25f84dd1aae51940e381c31af658e46be4095802a00142a485511b320384bf78015000a152404a81ef1ae6374c74694ad11c61ebc73a87a502b507be00a87b9012a56940bb80e12fde182ca1480050a9211846f78d6f1b9a013474088e3197639d4741824b08920e2204ac17701c25fbc08b80150f72005c002854908c2154402487090e16015404e88e1247e047c09c8187272e023c7028e75047a098c04a83cb088a1124741409582ee005c00a800500aa012404e923f023e05043db88052fd6182ca1487b9021a02546f783371c6d038608b860b285200543dc8017000a1184024806b01c25fac0f781a684c3005400285491cf907be33c867100b613bc02c804b00ae56940bb8015000a154437a870b06c215243038e7503de37bc7218d6f1b660ce40e3946112e6107c4b541ef802a00142a484451bea36dc705823f1cdd03860358177002a00142a8860b2852565c00b85491b1205143da87b7100a02540708df51c763a3412488e31cea014c0bdc44525bd038603581770c1650a400a80050aa2362400b81450f6e20143dc8e372c1a37ba05cc44925bd025600a87b900ce04341c08e3680d7005400285510a92366200bc015000a15242a8956300225fbc6cc8015000a15240dc8e468023005400285490aa2233a002c015000a118c303936d2bd600540028463278d0016305800501c200447448017049e092c7119429017100460708005047a025400a80112afa50ec338867b0cd2181c305860900d6092c0bd84ad0836115c0f7823b06d20984ace821b28520d34b5b42619afe37bc6f38da51bd6179c09081c91c7d07be3058dfb285235920bdc0e1000a01ac1258095047a093c03880b9aaea573c153977b1afd01c633d86690c163784ad4959c80d70384002806b00ce08f404a8015002255f430595c71b3e01c4ace821b06620d341458e4d037202e46aa94732cb102e60708d9f0022025400280152afa571c038959d069a39340dc860b0c1212b4a14841b1bf6115c42b8369297d01c603380151aca57746fc82c5048e0da47318e291b76072447094351af21f0455b87ab1bb65fc47018d54802f3a241258df2800b00540088557000a365c3ec809500e20db400a80112afa39ec086943b0712374400b8e031a95005e0028015002255f4a1d87d91b2e39ec086809500e20db41c48dd1007a3a2473996510f96005c02481b7296607bc6da8057155639646b84071802e0054008957d000a39ec086809506fe50ec303860924d2115c25f841b0aae16fc24284ad0fb2365c2858d4b0b4e06dc42588ed0f25005e0028015002255f4a1d86072b7202e46a5801723d616342ab8db5296656da00bc09506fe02e42d380051a960054008957d1cf60434a1d836d1ce6005c2428015002255f42ab87d92b6e1e3c0db92f10176003c1e54017802a0044abe95b91cf60434304841b0aae022c3ec95b70f1e01c40db94b307124bc441383cb1b6a577c00780172c4e02ec2b484f92cd902e600a80112afa001473d810d012a50ec3048557095a1f64adb841b010e115c1b6838928d6577a002c015002255f413080050bce025400a80112afa50ec0bd836d02fe182405c803d0f1e01c497887b1104e20ec20d8087084e0e24aef884f28d63522427ce71295e52cc00b8db3084a0da4b9a483b802a0044abe85e7090a12b46a481b70b4b4a0405d40b9800a0054008957d0aae56da002c095002a0044abe943b02f60db405c817f06fe182400284850836155c045883b0b4a169c3c9926d0f9615a44278d332b623674b1395ef1afa07bc0e28d8a909f0db40bf837f0b4e49b404583890ad2213caba81b71a8e15ac69a96271aa1213e69b95ef2ae9169600880152afa50ec04a817b0c12001424285571076213c20d808b010e0db40bf8e032caa032c01680910b4a00f41c4879324da372c6ad87a90ad215acb198da3037e05aa2d2c17f1b1e35f46ab815b0b4a1ea2427c36d02fe0054abe84271b2600f4936483b802a55f4ad296552bad001600a80112afa098400880152afa50ec04a80b902f600141b6817f06fe214c44685a7109e1e3c03892f110761e6c46085571b1d2306abe8557097e364c6be850f098a1b2c6ab8d9d1b06044cac1484f86da05fc1bf85a700e220ec427488d802a55f42ab84ad1b26363c26296551aad214e00880152afa50ec04a817b06da05fc01e92ec909f0054abe8d490a1e1b2c1fa8d3c8f3706bcb3845a7807a00fc01d8e1b1a650db670283692b2100160bf80152afa00141b684270a16212c2d2d2f70b4d109e2b4817f002a55f473880530ad63a046d981852c4e37341c485571b250e260d687f086db0054abe826181f65694aeb809d2ced00160bf85a310a64894002810d021656947388e1f084e2384b8440058b46216497480051ce105ee00a80112afa181c304926908ae47ac25f841b0ad2155c24284ad0b7e0984aeb817a84c3004400a860908ae106c25685572afa) (ReplayFast.packedGroup 6 0x44035860b285212fc26e84d9012903266cf860b285237e419c957707de393205fc0050082181c0fb860d0ef6066c67d40958e160044470805f000a010433d86071c1a37dc6eb8e771d2607dc1fd860d0c2e108c67d88330ef64a140cd8c6480d7119c65d4015802a06fc0e0945d09ba375a00ac011013a0154021923f11c203ec00a80f5097e137426c8e0d023e01940a8801100d21f0441a8e77029e00141fd84210846555c74984651975005e1fd8420802b182c0089429013a0154021923f11c2019c16280170f8600543ee8dbf0f8a36f200bc11f00ca054200ac011058a027406488e10c1650a403387c310321f7400b80151bce1f1470040179bfe1f146f24015872e0f9a008c10b021a603cb8a8e1f013a52e47124005802a005c00297150f720252002c015000a15442a480112ac601ac0bb80170c16048405f823d00e205043cf87b3028a0334198821d2be63594abb83691b7501c611e824f04a2092c0388e10824300440358015000a15242a88e65090a04840f78d5111c6351a090c015000a15442a480112ac6052c3de86691cca19e425c806b090a181c1318143024203340e387b52b2a1e842b4812d23d6351a0a1c015000a11840a18e77272e36e20a1c8e31b6258e46e540bf802a00142a885490022558c0a58e6500d605dc01e848500a610743c78449017e07bc0a0879f0f660334af98ddb1d2658e49ee4141802a00142a485511cca121403586690cf212e405f81ef2ac604b4af98140817f181c3238d5480230054002806b0f7202fc01481f5295a1ed4008814b0f4e152423093971cea014c0c3805702ee00f40248e7d088a056c96f8d73047a4d1205fc0150f7201ac0bb803d002e00142a480bf0f6a39f47128db7009e3a344718e75088a4b7c127824d1d2256b471d40bf817e01ac0bb803d002e005400285491cfa38946db804f02420334746814303ce238c1988e75088a098496f87c128690986305823d048e08746fa414b802a001403587b1295a15242a88e65090a0384066814b03ea00a46db41f5802a00142a48dd28297001469b8d352c72354205fc06b02ee00f400b8015000a15242a88e65090a02fc3dc97152ac609840a581f50f921f2c0708d3d304a351a0fac015000a15442a480bf0f72558c00b971500d605dc0fa414b817e005400285490aa2052c7324261802a00142a88549017e1ee4ab180172e2a01ac0bb834d04c2596400a80050aa21524ab180172e2a01ac0bb8e65090a1ec407081451a7e0cc419b95851a71098600a80050aa2152405f87b92ac6005cb8a806b02ee39942428260869b005400285510a9202fc3dc9563002e5c5403581771cca121490782619aaa5964070d2f10f62169205fd5f301c202fc00b8261069a09441278e1084c3114c130434d869a0254b1b806a869b57cc04a8669002a00142a485511cca19e425c806b02ee00f400b8485002239f401484531c4a4ca46db824f0a1e013c4f740bf802e57cc04a8015000a15242a88e6500d605dc01e84850c0e098405f80e108a604f42d491eb26520db497540e1802a00142a48e90817f005c00280150ce219ec303860b047a37ec99b82f10475025600b810d0216387a00bc015000a15242a88e6508c2012433c8669012a12e408d8cbb017e367c1a68d8f002e09441228d872cbe360200bc0bf002a00142a884271b0e05f404a8d33020a00ec2308cbb1b3e038400b805308924bf2213c095002a00142a880bf1a66041401d84610cd215247328679097232ec6cf811b002e121402497eb034e355c02b804b00b604b46bd8d8f0f3e05c4a4540bf802a00142308551012a32ec38586f5017e041407f8d551a625fac1ae835f1a7e34e419b856e817f005c05f817701c21e721a6c0e1002a001433485490aa2399433c80950972052e30392690a2604f205fc0e1002a00142a485511cca025400b8607029602fc1a68d4711e249a21a6c14b017e005400286690a9215447328679012a12e400b848503de04b4131c005002a181c1a6929504c6372a1a6cd6b11c635da131c607252a566473b414b802a001423086690a9215447328679012a12e465d8017090a35540f7812d0283376c6bc95991d2502fe0298177007a19a400a80050a9215447328679012a12e408d8017090a11840248449017e39bc3c783cb0f62003c0a280bb066234d4a2980571a72069ca3c8d3e817f19a400a80050a9215447328679012a12e408d8461009209441258245017e34fcb2f8d3a817f005400284610a9215447328cbb002e121409680bf051657a46b288e11ab9038600a800508c219a42a485511cca19e404a84b919760124303814100aa4a5447097eb06ba3594070959915563a4c73b84492e8d038600a800508c219a42a485511cca19e404a84b91976050447097eb06ba3594303929501c205dc2f2811b002e149c26e8e931bae354473b81050892052a0a0c0e1012a005400285490aa23994242834d11c6098c0a08d311ab607be08294ad281a1e6a0a0c0150cd200142a485511cca19e404a84b9002e118465d88ef01c205dc08d8485009203fc0f78057030e4cc4047811f047a05041e587b50f4204b46aa84491a8d0d3607085e50cd2005400285490aa2399433c80950972046c00b848508c219c46bb8d51025a149c3cf84f50f664e5c0668db884c7)))) (q (q (ReplayFast.packedGroup 6 0x26f43cec47126f11e3e2d38045008601243c789968acf0a049578327256208e439796830acd169e4f285a707de04f44cb879d140a1c4c9d288b123ae1e8427c89a3137a4d2497389af256227ca3d0c3ef0b4e279409e879d140a265c9d288b123ae4ae43898691137a46549a49245198e4aec9a393e725ce268c4d7859d0a5627cc0e297af12551e762d3899707de04f438c89bd08e21954353850526f226bc299930d10de21b42ff91d725761e6e37292c68b4f0fbc3ad85a70eed1e3e2df855f0ef717ec25a45a780fa0114021804901021c642e1855f0aca12d4299947a87df0fbc5044227844e12ea231c20b1dc50fbe23185a70ee60fbcb9d892a87df01f4022804901021bc41f745a78ee61dc450285a70a6626bc4d189bd2fbe219c45d93a513c9169e2d3846300fa011402480810ac616ccb9b892a8b4f1dc450284630e2224acb9b89af134627944de852d303116962ee96f089e714b4a7b4463884e079c47c44278ee604f2211c04500864a221f7c6ff0e520f9e2d9856287671e343318cbe869b1a549b042a78e1a1592131c6f10dfe1592130c24b089e52ca113c4790a4d083e75981af1fad08360be900a83eb20641f641ef812603f46c697f0837b011402485a90abd069e18f838b302d018602c80550d0219d417a405f82265d5202ed44d03e5002e22b97c080130174006800b0012001c02f8339037a0184a81419b81ea00c401780a70152493cb8c843882b70674197940a82970214044958d2451051e0818146828707040b8959e828315042a9870e827f0a7c9ce413b866e406a064d1ad098a469a035c06b000902fe3b68776812b57c46b081031c3d01ae20486f5012901a626b812080cb0014204820c802b568c002401180d203ec002810501fe004400a95d71a6201ac4708d551a7602fc6a383fb0c2e019469a80c91a6e04940e0813b084a52a4aca413b817e351c2b58d511a9613742f79270819356646a84065820a005400895d700d6355407f8d3111c234ec05f8d470c2e032402a8aab00c903260028607008e03244ef4065802a041400880ff1a62238469d95d700d6355405f8d470c2e19ec38586071a6e01946a083b118d60e5c6a140c98c1a34e2032c065008a36bc00a8105002203fc69888e11a76575c0358d55017e351c30b8005054e34e43068d370dfa19c433d870b0c0e350c94281c518d62c840ed80e90eda38cc5ee4065820a005469b801101fe34c4aeb8065054e0054082801101fe34c44708d3b1a720014aeb806b1aaa183405f8d470c2e181c6a181c51642076c6a840659a6e34cc0d688e11a7601ac6aa867b0e1635041d880651a86181c1cb81c518d6285430b80eb0242351a032c8e11a7601ac6aa80550c0e350c1cb81c511ca31ac50a923f0c2e059409d8d46802b00440868065000a19ec38586070c161bd40219429002a5694c1e8def00aa02744708e43247e381c08f80c90c1a3a0c0a0814b1b9a0ec40a18daf027e0d846c98e550f6e0ce41cb81c5100a2274571961f03b638dca5595b88297182ca148def2aaa364c40a828b294d050e00a8011275e56920a0c10d002a182c00894291bde56944708e0703ee0154021809d247e047cc1e806500ce03ec3e787d50f6a04fca5d8db2827f390c021813e819304343058011285200546f795a511c2381c0fb80550086027491f811f307a390c03280c90f9e1f543da81411b6604fe0148daf2bb6364c19c813e8283019403380fb297503260fb8067041e0a2ca9c40158c160044a1480ff000a01ac00a8d791aba18340a08d6b029603240ad80591ace066c0148d5b028607146608b25083e05a4671419b9ace35c46b580050dfa1c246ac85970ad6564c0e48d57161655540ee415b81fe00540a08d6b000a00440358d790c1650a46ae860d1abe185c0a1c6071a29032607f8015028235ac002801100d635e430594291aba183402180fb0c0e11940ad81431abe185c4f080c882b7119400280ff002a05046b583fb002201ac6bc860b28523574306804300d203ec02b8187011e09546af861702b620b4207415b83ee019cb09414b800a03fc00a81411ad60fec008806b1af2182ca148d5d0c1a010c03480fb097e052c02b815b08ca061c047840f04aa20946af92250845056e02180150c160044a1480ff1aba05040a58057097e35ac002806b1af201a407d84090e121bd40cd815b1abe0954047818309e6355a0adc00507f618340ad84228337145c07f8015000a00440358d790c1650a46ae860d027a07ac55a414b897e03fc6b58005002201ac6bc860d0dfa1c246ac814b08ca145c6b885970ad6336c0f58a94829703fc6ac800507f600440358d790c1a01a40a58d710ad610840adc8331026103a0a5c0ff000a004403380fb0286357c211861710721f74a1c414380b203220a0c0ff002a048426b8d768193069cabc40bf89b2048200ac0150dea51d4002840900aa555404ac7090ac9005602a8043013a48fc00888e100d6182ca14805f01f61c2c00a809525ca03d416283b3019204840b1811f000a181c6d18da51b4e36c471681f707f6089c63580bf0fb50486303860922790326008809d01f6025407a82c5002a0154021923f023e2384035860b285201940338dbb1c1e376c6fc8daf1b3e06b4064813f0f5e1e5c3e2409580aa010c04e923f023e) (q (ReplayFast.packedGroup 6 0x5a3c17b81bd1291008600f89a2803b007c4d183ef003a256c27d86a9105a258c34a846f00f6020400f84850a46209c4bb8021008e01fc02293e91172212442e84c90d9a107431b8023114e08ec4ac861721c501160248977008e442c0229027066e458419c83f122f5008e1f7860d12ad007606b8827003a13ec27c87731395007603d83ef00fe008c18a8081003e1214291801d01ea010c16882f909960a440648e9e85a31a64135807b07de01fc01183150d6e11bc040801f090a148c4bb882d008a011c7108ffd21da387419d833923b25b7c44b88b90da61d1c4fe40d7804620b44a28423129903260218ef9059e3c4a011c82712ee20b424389fd0e2a0b4427c89cb0b4e035c01185c913564d244db402380f6020400f84850a46209c00e83ef01ea010c01180492d0a10e406484891d49035e413801f07de0084011807f0102035c26282d312461744b42823b087244822d3c48705a213e44e58827008601242d380d71246174478c84892321169e00e807b07de007c07a804300923e5c2448e9c85a3121c4bb807b0102007c2428523003a0fbc07a804509960b4479e8339066e3e3c1f88f8885a3121c265882d13fa1a544bb87150e6601ec040801f090a148c2d382cf05a2187cbb988b12699187e4bb80451b22387419c83f31c81169e41689fd0d2a01ec040801f090a148c4bb9689131223cc1e383cf22e1132e41689fd12ee1c5439986b700f6020400f84850a4600741f780f5008e37b47b8934d11725c841689106890f01ec040801f090a148c00e83ef01ea011c27d8423090e37b46f88f71220e1a2c16782d1251a5dcc44a4487803a01ec1f7801f01ea25dc0228043008e121c79e84cb0572404c1fa83332011132e1f9901d059e3ff2243c977066e121c0218f01105a06dc47f44878086011c1f883f50571108e34589770e661c543a284fb0d161adc237807b0102007c2428523104e00741f780f5004201fc45c88b11092217436986cd0c6e108c2658d6d083a5dcc45382c704763de2211c4fb0d160b3c1648e532ee506f634f87d483571a0425b407d85f25a6a00fc1bd07de007c4b2807d131e09cc4168a0f12ee0eec18c89ff0d12240441c94da80fb06f400f89ff00fa06f41f7896505ee0be4211894e80fb20b40de801f141e0fbc4b2897700fa01ec03f8081035626643e7894f078a09ac8fb968d13d906ae0de801f13fe25dc0d5950b037a27fc4168a0f0d121ccc1f789650d5625dc03d8043009201fc18a894f078a09ac8fb8e1322623bcc24388b8835720b40de8a0f07de25941e7894f0ef6240200fd54d035659bc00f807d02d60074395832706ee0fc40d191da8847010c02385a687cf1a24bab41abaa9a06ac41688ff12621dcc0f389d68357553432a87db05ee25dc1f7807d00f6007c00e807f01021a243b9966f07ce06ac1f896f50c3e108c46a88e52eae236a3edd66f0e565534b7c83e707e20fd43ed892b2dea25dc427898d0c3e5d62427c01f23ea51a48ed43e78e56007c03e816b06ee1be4386807d008a012404083e690771cac9854839916248641cf81971389187e416861f12fa253230fc3c50c3d20ce0db81ad1d9920b63b88827837a2822412c899105e184409dc13b22b20ce480740c981923ea240cc71d29e1199639b866485ab3fe40db8ef4837b06f440c81a712ee0f6c34e897104f6263416a83b911f10b563ed81bd10320f6c34e897104f626341f089e50caa1a1c33b82692dea0bdc0d389770d6a1f6443b871f0e42203416a89f2903325243ed881905f2195240cc1a712ee25244f2807b07de01fc18a820b008e010c76f80451fca06dc47c4815866a3fc2409c88311966072402c69f096d06f60de8a048fb30c64a2c413b866604ea3ead71b096d1f3e021804704f60f3ca98477ba3ee5a2cbca474187c21f622d3c3cf057106f63a081bd0eb61dda0dec045008601240de855f0ef61f544cb41bd837a169c3ea86550d121a9c2df88e713262644943872325a6065c1e389810f9e259a0dec7d5037a16fc4cb41bd8e3a1c443ea86550086011c0de8805309e0ed44cb897713a647dca988948900b22c48eb86550d4e3e144d747d58caa1f54402871129b920163ea86550d4e20143ce94dd0e2626d2402c5a7135d1f563ea88050b4e26bc32a86a70f3a069c4b648058e3a25da3eac80511f21954353879d10261bdc45892b907de5a7c3ea8951120e16a444847d58caa22c495c969f0d4e1e7440986f90dee486445c87e30faa5e5440a85a910322244485481991ba24aa40ac983182a24f2409c8b1243222e43f186550d4e0fbc2d388050f3a25443ea89832a1623a4bca893c900b22c490c88b90fc619541f789530faa2614a8588eb2f2a24fa3edc3ef12bd1f661398d0a8dcf0efc37347d587c24fe23e7c045008e1c741e692048f7b19bc25b4487890e21aa3dcd21923ae0f8ca2247b782d20dca3d9c8c710ba5eea3d0c6a70d9d108e211804500865c3a3c7c04f1cdd187e1e388d88b4f011402485330b52158a1f7c78f0b4e0fbc39a804500921e842e089bd140a23e423891950d2a268c3d789af0a6616a4bd085c70ac627cc37887110c061ab42c8934d083a22e4458868510d64ae430f82692d3e088cb41892a8f5f1e7435386548f43169c0de89af0f1e1e841f747a78d4e1e723d0c6550d4e) (ReplayFast.packedGroup 6 0x19542828ca4939f11c44e7469183763ad22b3d50b0ee234742b385c30ee23294348820b06620ea4142821f07a21a443b8950d1dc62b12348c5670ee22e2c3008b8107a20ea4a0791e904d2064459d89e10b862d84348847113be1aac5c949e1942214b4bc18b7693bf1cdc94149cf8d1a1cdc13586ab05f21b4c44b85ff2f3e47622b3c3d1075219bc8ea440f84d6273a00dc01b081d0bd635e828104724abc2b396b3014a0bd24eec08b2765276e34a94f52621275e5c78681120e08ccb4149d3a72a22c24d1c23913452736bd685609397135c2ed46ad8d5a1a9c5f149c9869e55124e2d1db14d5048e09193ee937b108caa249b7835e5f4a457c603083e22ba1ccc3bb073126d6b37973b02d526563918721132926ce9c8899a91d31b6437288e8935f2194434888310ad26ae18f835a93471aeca1e843101de0bd4141827f12aa00e40b193f4933723244ccd81d0ca9265e51b8a5d29da29aa4cacb29135233924c9c4712a424d324c8c2532e2d263e1ed9500931b057490a80eb12a92626c248954930f1cbc35d971d2522501c11b825912b224f4240939b08ce19424acd4072522096411b84350e5e1aecb8e89590b225e6c0b38187120e258c27a443382d2474c11c86bd27ea10cc4aa80e92ee9261698881972ce5260e17c96ca93031cdcbeb497d88f6101a4bbc903080d25d601d803f008200f47f78ead095a3faa4b9cf211de2185c797448d8076010424649718d5a3e124b6c85f309d251e197890690f71c549ed46138c26278a249c3c10925184e3ba8a030d1e184c41788b7262a1dd4501868f0c2621ec3f2882f116e25b44a3950b13160f0447b496d8eea280c01d803f23ee25d44b6829b079223da4b6c26f04d6262c9e7895c891b1414246496b8dda0e7a4b3c97b2785184e01f80410e26184a0e7c1cf02e62374b339238913b0b3c44e49658216050a00ec01d1b5d258e00e91bc92c30074555495f803a5b52115c01d0455256e00e8d1092b30074a0f4957803a4ed24aac01d184d254e00e933492a30074b62451d803a14724a7c01d242d253600e93c4929300745d34945803a4e7a4a1c01d28a124fe00e9430927b00749994939803a4d3a498c01d264524ae00e933092470074933491b803a4aca485c01d22b5241e00e9296898700742614903803a4a8a480c01d247923fe00e92328073007401c408f803a023a47cc73f034923ce0ba967c91ab1ad446a48f19dfa451c244914489070904126911c815b02b424148ef8e125ea400248eb8e7a5d4a474d34b0b6d239e179947e91cb1b0435c823a917f007423288be91bb05cc0a8450d88a2143246dc729308523662e797fa90a71aac429417b80a605ea070c10501c1050e092814291ab1c8cb3548cf8e6e4e3a41ac67f10690116029804480ff13ec03f48cb8e7e4eaa0a3c04d028d230634b8e6a917b182c55e48b58e2a2e0a3e2c4792b110cee08a833a802f110c00b40438902010a02fc2e100bd002614a8008847f08fc3e2489d81fe519a448c72b1f7110be29c842e90e314e4438488d8d4e602a43bc32b2e6121be38e935690db1c748dd435b8e3a0d6a1b0c71d06c1215e39c96e690a71a34a7e484f848e586241cc6752f19197e39b865e906b19bc9b945038d52140a416c7332e41209e39b971e82ab05d40aa480f808259123fdc68b23851d8e13b87628f3f0d54bf6401f849a496a009c489296a1e7c05d80070026007a0bdc10d02f51fc61e483c514c11d168fc96e887334adc8f7831929b619641cc438380aa016c3a284ed0706177a249c19309251fb692b8140870724bc1c181e711f91e361e891d48ecb070c7aa464d83324ff43c6448783325d349fe93d5090d0e0e1c187450fe2246c4ca89cd00aa016c32680612a1119364d9805912aa193494889c88c9b0f9434586a708e21cd43018765118e1fb4bd8886b13b6261c13597e912850e0e3a2847900b6015427786bb0d4654243f8892f0706258403c80770c9a27dc9fb88c710ba1a1402a872113d21a1c31c88b50d9e0b347df4383870626e23f8c93913ba079c48147db8cce19b427747d582de523a37bc6f10dee165a208c56b08211d162f087448f9f4224262908c8ef7072c0e48f568e8b1d1402a805712221d867de909303a6467a3a2c05b00aa3402324d31126821922349c2a10566187e27484e30d050d7e38e835e8b4f00f408581c52f910d9e0c2960f06cd148e00e8c272531132e00e926b2591121e1f186e50dda4ffc3b04423863e1cc49ec4045889201120a9c1c102a510860bc81b7045249821f7c7ab106a036c009842086831224b10433d807604243c840fd807603f43c1433b89b203ca169d64701960abc05142d18e6216442cb81690bc10a5e1b98ab306ed06f607786c326e1069e3908cfe81af1194a4f40c98896114c8d440818d52217442484fb272501fe23786a9099101ee346826b05f20a5a024c3b704de0c6410587170d2622e445b88b110f21f8c3fd921923ce0a5cc19829b067a0d041cf844f049a06cc0bc87f0808f00c401a81a8808b00fca084043850603b40574023901e220c43388bd0b76195c3a5402185020bb200fc0410912112c9ba401d834e1954010807b0102007c41387730a4e00744bb882d07de010c02380490d5228144af813d132e1c5434484ff0e8a22e442e89e50da6))) (q (ReplayFast.packedGroup 6 0x149a732c66f306939660b8817d20cd395639582969a1b0ccc40b416f812e362a033c067021a03fc6868f891ee23d4479e833902dd394e5088bb90b6536366c68f689c9f5bc43958d912a9a57f2723cda30f921ec406694ad20953646088809d1b21390e86a81c121193906088809d2cf203d20a3c1471e85051606681449c0f013c7034e3fa19e1b2c8654e3b840600e271ccf51039641ea71bc6bf09e213b423f843a9c3b01040868e1c82f71b2c0bd91be9be7042c086914a9b7b042c6de4d0d821a3432688cd111a6307040e490c6828b37cc0a24d119a2234c40e58f449b8305dc6e04e3382e24bcc0f64e2dacde16ca6a1c24f048e09346a190fc9c4b350c70f4e2393e6087c710c60b0e1d350e1b18d429c3f092412890f09c3b112c97e4e1b848e43f2709c04d01f938367fa86cb201d0986833900922d2458487c82611e012086201843681fb00fc306844f1041037607e87a501b938268b1824b21ed381e028804d1e8d380e87d824b22d93806a29825b28be08726f9cdf3209e0ce48314dff9bfe403c1258fe69bff09241288ff09be70cd419b90509a7734ec2cb420d82fe0832284c509027937c663f813c8c83190431e8d14802705f40094def9a2234c40e581c91e8900ae2b289cd0056023a6f6c105021a3be26f3c90724352bd628284ff15e93736082810d01fe3a7a6e2c1c71f0537060be81711f8936fe02a8111011d36f607f810d1f0135764758d5c9b0305dcbed81ec9ae336046b88f309b73041407f8e9a9a2740146898efe974f34445d346d788d216ca36ac6d70ca61b525edcbdb05f22e12113c2270a5136d6335867d097136ce7e581c71e7936be35e971c9b5b01540538bb383fa240a5d7cfdb038a4072177c28326720bba54acbaf152a2eca59dc78f208a05dc59d4107820e3b2c14890529b5323ac338876c9b4f3ae47e59027203a00ec0278171089e36960e492e086d740cc793908f2336072468943438e3a23bc02c81fb12060dac1a14da382ee07b26cec1d92ffd36660858fd11fe240a48168171048e203a6cbc04d1e9d28ce1488a329b274e1c21b84050ac936469f180f491e7013c4794d8d838e425a6c5c0db0f4a5da26c1c17102fe3f326c0c1c703963f226bfc1c91eb135f60e381cb210135ee305870b04360d7a689c1772fb6344a05cc053017135c60e48f389adf0b2c1678f349adb046429441cf824a073a083cecb020e412a6b3c72b063e0dd2415c3f106ed00360bb94ad07121ed4006882b081521ce2d9856910e650740664d6588b616040c385b29ac71c1c37d83769ac317943bb4d5f8bca1cf46aec73b0eed356e39e85de9ab30c7c0a04d578cd219e425b4d499a9244a412390fa9a93092412690ee9a87350c6a4824f0482447a6a4cd43222e09148964d4384860944126911a9a7f07b497a80d89a77075c2c84817849259a43fe87ff0f76489c40b815082df05bcb0b943492a74f4c01c43a987520c9c4a94889a256459c365916e841f083c0dd888898ff195428284ff18fd34d63968596928f02dca0448cba6c6232ca998946841f4b3c1074d31a086071c7af4d11838a070c0e08f4c9487070c0e08f569483021414b4a3f8896004a51ec417007128ee34b826b0e6611cc35b8a3b10d6219445c92730dba4f8251dc6e90db6547a1cac739151a19545518a990d521a2429684732a4653dc93986db072925ee27f86a908e613244bd94dc8c9329045218a3b147a28fc3248a469a1b03fc7c74d0b880e00e267dc52d26d25f7a326c4710c99336e38e86070e5e1f5a65fc4c310111b9e13786e6809322e443c804928010d1e38e834699771a5c6864c658a6616ac2b1496380aa258a630c45f293d315e22a825124d9309e37c870d0ab9303633c867109dd2f8e016816301e12f7605280ab05e12f5e01e95d4937b26f4b504bbb825e5a8a5dcc0892f150b667cc82d8974f3d740e3903e971f13ec31146ef8c020c6439c87250dde2782426c197073e487c4264b8b9fb206dc7694b83a04206b48624b578382071c7b24b3ba0b642148418fcb0216014c22183889643443c19b9166962318e486b4b0ba336441c306918e95db022c0a689cc930b09cc4c24abd8a0a188a54eca9d143e2c445764a9d953a29940ca8c56953b064c0cc8a9c956f1a9c6064ab3a22645ac19b9038955b3afc78283371dd52aae23c86bb09dd215e02b805906e51b1e43288690fa21f8c441848f2dc61b1c42b4aa980b20964047496b92d6230c973401f82fa007a4dbc7d10bfe26da4f9c1ff043d146635586a90d4a2eea28bc5190a2e023a348c9f303721a4254acbd709f62ee2542c50509f22a2a53acaad14ea13ec5424a619e1e06dc80c4a51852a28ce3068b88942b13fc5284a11810e023418a49fd877a27f2507c66f0cce5e1a504c041007e00ec7724a05832e5e024d9c197136527fe1a9964f035127f613786990cc927de812833722bd25ae8f785ff032e5a042db866312d50f4e38e832107a644ca4fac3b90fb127ce630901093e30f8c0cc937c936f11c43458505136e16e2191c323043527be102868293db49341af49e98e1e15744f3c4090009278631c9400939f0f0c5ab456787a254043ba8771194a12143b88567279e550c9d08191172e341c4f08655139e2fc22b3c56713cb1dc461c49e3865e06741d649e1827a) (q (ReplayFast.packedGroup 6 0x1cf40b5872b29953f2e1c280ca9f8b01ac39e96551b2256fc3b3826309365242775d45523a1383680981ad216d37ce0b580330a6e206410e47b5a31606e481d47858cce5dba0bdd6e1037606e475e40b58e7a3f142f8876905e649c405a85530aa2062c2d9808d07ae0534016925f0cd219e425980cb07e624c205acfc50be20bcc3b5873d00d602d415682b7054a0ac405180cb090a12bc74087b50f0a0f6c21e85f10bba06fc179927107ae0fc40bd8dff2ae637cc7238d989bff5b1c53a86cb10433f2c869417b887a17740df82f324e216740ed93ed0a1255cc0bd450994ea20846178ecc82f750fc091850922a23bac706817a90435b1c4108a75a1be06b481d48219d9a04f436588b3232e3ecc1678bbc8f6b4e0c410478580d63f143b5873d016a0a942f882f3056e028c06584af2c720a9c3b4882a816b0f6c05a445b8e7a5c12159ca75150a13fc53840b59f8a17c42ee8fc50be202d43b4876b07e20fcc7f582b303ba4e0c3b493812bfe3d1205acfc50be217747e285f10ed21dac1f883f31fd60acc0df81dd087a528c1799271028e0f5c1da828b0eb616747fa82c50f0a09dc1b1976b0d3e02d43da96c7263e0fb440e91ff0fea37fc18140b59d9a3f9c38a80b4887b116c21e4ff585e649c407a803101523e047fa42b3879e0aca150c2a12761402e0f3813c85670bcc03592710e7a011c80582a105661a0cbbe80ad026a403ea4084b4a0170bcc9388f0f1f02011c7facf4508c2106a7f5cfc50be20fcc1f883d705e649c41da859d030e3594b1c8ee50dae16cc4538f0f08c23e042ee88f1037e076c3b18c031d9a30bc7f34c03828e3fac60190d7206606b47564c0398062a5416789f69fd73da47a18f771d593f9e766813d1be24c64c274fe583164d727ebd6f12e913f163b982f307ae0f3cb4294a31f8a0adc1528fd71fca55140f0945d1f913f9639e806b1fb20784a64968529463f227ecc2f3030e16cc716846104c636443b681e30cea566c0b54fd78e7a027ca3581a5035204a4097806b2e921b049f184af04c53f163b9968529460f5c1798fc50316053491d9545005a07840798fc9980a473a7e2c77307e60fc41eb8fc90dfe3f127e4c77307ae0fc41f98fc9139a16cc04481871f9b1cacb4293e3052d3f2e0d6902e9f931bc47e2c76d0cce19dc15e83631dca0dca7d4c27727453e6e04f963c9f2f520425948218e7a5bf44538821249d3e2629f88189f031a7c25c4f79a63640ea478c4b52d8e23c453d4f77836e3a8a7b8c31f06bd3d76333930e985f1c4c38a8c2e89970ca42654f5984ce0bb40fe821e85df181c042825901e603dc35e82ee998b1a9c662427f85d60bc402c868104fe0a0c4bb4f519d025bca79dcf3b114d0a8e35f872b054647441bb8e5506524cb407689769e9f04f42828c069e9b5d7c07b4f478d7e13bc0058f45854e0dda79dc5792d0927de4fb91089e6b0cbc01c4f319caa0dcc12a825305713c3e336971a9e0b5bc472a4ef5807a05dc970497792ee00e2778c44f0892468a706c1771c1905ee8a881ed02f61f32091d111206645a48a5812321ad3bae6ff824d048e3ab484c4e0d82fa3832772c1870b6602341b1821d03fe539a71fd19b0596448a009ce3f1dba004c8594ead9b464994a564b4f969e3ab4809833722013606b29962f037e3602771d16922220cdc8194d819f6a03fc6c09030969f3ab419a83331fd9205640a813d1d9a13fc1dd83c5169d205609d881521f93b7e09d910496bf1a243468b5e9da71a24a8a8eb29d9b60246914eb797420be45a4438982ee0e22759c715309d3ab687c900906724552752c05300a201347bb4e6f805e51ba710c03d008200ec75b47a3843a1e8c7104d9d8bf6239a1b2c3650e1e19ec7374825904a03248db8443235d342e0e481c71f35041e07d80111b9a1c3c0e6805503b20294ad08d9d065a4cb4685400f8f8e1f243dd92f1020e5654007812501763b726cbc0531b2d3a6e2bc82f32469048e12681229d0b09341238fe69c37386c0e281c120b1386e85281c9207d2be657a8af89bdb014c0279084980b07746f78e729807301427f8c028f6b37b401f8e8506d61ed41268e1a86d740cc1b59169066e44423dac17b0f6a40ec06690949d0b344c8a181c920c13a06234865128e2022473846418c8e190272cc409000a59249c446419a861904712912c9bdb37b472c4e259a8638926f6c17102fa4154365906c828f042c6f641459b8237340f687c90f9a1ec40a28dff2066051c8144e778f6203840668eca9a27344c89690f1066e401201fc03d007e00ec7564e438c8e39cc6f98e471fc6050c7e84e379ce6473a6c6c0e10f912e9e87081c1212d290e5218ba71b1a38563658e42844f11941134de189da116c71b4d3d800a0ae469e8e151c5229446f0415982b236666cc90049ce7607c5924e7188b64cea3eac7d51ae105666c0815920f20ce48294e6f85e24a2a68ac18d29561b5c2bc86348193111406447d59afa1f52412c63f0c7634523eacf591f621f547d546d5964a1a1c573981f104a1b52736c1c920cd380e701824904a24452735d43f03da1f243e587b1100205146ff8e6b1cda3f2c80490131fda0cccb344e6d8a0e04f2735c1ed0f964b84a5a804d1e750f2e1e58fcf03924082734d5fd0bb256fa153c6f9054d38b623281191c5a) (ReplayFast.packedGroup 6 0x1c043b695fb24e212f245fcaed0d3e1e141fa80130bee299c0ff85491a2e015c0c38ee5117e60fa68bc0130bee299c3c2830b07ea3952663d6d71e2206dc80d4aed802629962fb87710b891e160ff82150f0a4742192c1b903763ae210ac0130a9217dc0ff853d0a96153439e87690ed61dc457683f514ca1a7c66393a106b2492c1ae8215064a0a7422d847909865e242ee4cc78d3e0c2c1fa87690e7a56f470096f7096e55c4b258f3095db1da40ff80130a7a152c2fb873d20220ae43878a67063e1e8a533c08d294129962fb85c483ff0fcc0ff4a53800a363c6c3817d101d293e0d681af1d8107fe1eb81fe900b14f440c41ff8026152c2fb853d03fe293c2d9808d1009293e009854b0a7a07fc04488058e561cf43b687a31eb907fe00987570a9214f42a585f70e7a1da40ff808d08ca0f5c1f987a31e1e20142e241ff87e607fc00985f70eae171423c85490d3e12dc26e876b27da0fc42d98089030e39520ffc0130bee55b43b480130a921cf4523869f096e0fcc29e854b0cf21c3c340869f0bee0af41a381ff29420872524d5ef1a6606b469b4a47802617dc6e4494f929e3f924fbc14106923f92009c773002527363da88efa01639ca473c1bb1db100de76481b71f9d004e0099517006d1a9652a8ab107762992284cac314d60eec52e43518d7e534cc034013806e1afc00983510dea19a433c800511c623bc204830514910d462ec86bf0e7a53241a884790d3e1a0c152829f07ee06347388e2d09dd0d4617988e70196120405184ef056e0abcbdc8e70802700dc2ec87690e7a004c23c869f1f0212ec2328e9b060a13742a785b3270201ac3b1964b0112063414b40138ee200dc2ec87690e7a004c2a9818b0b660234352850906a11a960c58e710dae239c17983f3061620d435280f1005a0534a4e89318b3a3564417d5d92aea0dfc73181c51bb51a9628c87db06960b02284c3d712623f92009c771002606341f883f50dae39c40bd82b9114e55cc1038123956a4c245614013806e17644e6806b11ce1dc43b4859d0a12061c6b28fe702d6583c36b85b32e4e206437c854f006602342208649043a0dd411d830b028e402cab981231e9e27dc0e290b3215a09340094509806e1afc2ec89cd242201ac3b8873d0b3a14240bd83f706fe0bdc1858def09c6139c14e83591d02229cab9882f0d561a9452349cd8422069413d8c1527320cbc37c870d054e2bb420d450980d6239c3b880370bb21cf42ce83d7079e069428484e70d263d444538649201655cc1b58f4f13ee27160e281c9209519261bf8e731ef1142601b85d9079e06941f9859d0ee237bc1bf88e70a123c3c3b48f468a1301ac35f873d054213847a888a7180a3de21bfc50906fd14664718c0c8a13285c2828a1e86ff287450f8a17198e289a1abc1b71e410d4615c901106950d160be926e868758e41ab892a855719a433d82c0816b3fb40db8ee6806f00dc2f880b505e649c43b4873d0556154c2a08551031616cc046834306fe0fdc1a88345028219a4201c67b05750dfe0a687a3005a0ae4a438fca868700dc2f885dd006e17c405a830b07ea0aac0c585b3011a01e47408e71114e1504179834306fe39541cac35725a220621bfc14d2a8a00b468b4343831616cc0468e811ce2229c7a642ab806e17c405a82ab06864e0c2014343855600dc2f88e81016a0bcc938876b0b3a0fdc0c685b308c23fd41a185dd054e30543b5851906fe07721a1c73d1cd20274720827711360d0c1b1437f87ee0dfcbe881db27da4fec66183690a1219240628385290e081c4e28a5d1586292c1ca90fe8c930acc3248e3f22951466046809f1f363f2c0d489cd290e00cc38e821c855701ac01b85f1016a5f4417992710ed61cf42ce83f506161464734960102f60aac34f835905662d3c52f8a4f14aa331c5294519806e17c405a97d106160c441fa82f71d021da46c992110a324e0c9c08d65113307742ee45198a3222640ee8c051bde1ed4512489985e6167402b8187011e1184153924b1dca330c417c7b514ce1a1c3678899105e3b7c38b8a5c9dbf184409d8a5c99873b346178cc294cf295c5338ede99873b3409e88b31985364eb1c8fc527064e047be8d929fd70a7c15786829f8b0c441858f4dac72395201bc0b5006e15040c58df31fd61dcc17983050dae16cc9c18fc5204207844488f4ca043224491d4fc59f8a38da808c6690cf60afa1a5c18b24be0d2c0a04feb806e15040c58df30ee60bcc36b85b327060c2cbe780f71f923f167e2923a9fb3495c9184fc583ca4e840d24df3b08a5512201d7b90b6500de3b982f324e202d47ec8df327064e042d98d93270e10dc044871d006200dc201821d1f960ae26f9cfd9016a5ee43b98fd9016a16cc23082631be63f147f54ff5896a05ec775d573056647226f9c7730b6611841318fd905e649c405a8feb05e616cc23082631fea528c0358df31c6f077c5218e369be716cc0468eeb03c637ca7f5c7850ed93f66b4287731fb216cc044818d030e0c2c72a4fd9816a1dcc17983f508c20a9c13194a3202249c47f582af1fb20dda808d6850ee60bcc938806b016a528c80884610a9e16cc0c390210e7a027c14f946b095e1d9c36081cd2e92068a810c17b2ae6473a808c2631fd63fd604f8fcb0cea1db27f5c17b096a0accab991ca9fcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c4c224221816a0e2c0ac80b50a826114006815904420fdc72986c10ee2062c2d98079016a150438e873d0ed209841ad870b08b60e5492c4261abd20d2a110c0b502b21504c2280b50e3a05640c5834f069216cc03c81490a821cf43b4870f068655e20acc773016a4fec0ac80b507e2299c395876d2eee0c7c320835e82b302d49fd8769016a00346f483f114ce0bcc38e9259030e00ac386810793da5dda05ac773016a55142a085530316053409592310dae15442a6813b096a041c01682f301e648ec2ee8fc8827717ec1824107820e02d4aa2818b24760782083cd9d016a15042a9818b029a04ac918854d0e7a17c43b486d71fca558415995731d0502d600684210ee60bcc93880b5020e22fc0ac813b030e16ccb788a1107ed05663b9818d0b662a548e8413b844204ec0ac81a5041d0886533940282b304ec0d29685144a0516ab98ba682774af472983f6820f02d43b985dc816b1dcc1799271084202d40c38d650b66118425e91d1096a14f42a58d5700ae1cf43b4963903b61c3ca6583290986285425b866f015d02d63b982f3016a350c8e840b5917e06fc3b982f324e2299c3b88421090a003439e8769016a041c2a5853d0a92355c387938b1d0204ec0c683f50b6608ac0a393832ae6056209dce8114ce1cf417992711aae1c3c9c583f71ca608840a2836b00aa560c02f87bd021a0d6472396fd027620547f44221a91255ca083c00d08421dc43b981bf117e1da405a82f324e2299c24284b51c0211849c38dc11b0251c4110957306d61ef4086813b03da3bb46c68ff0816b0bcc9388a67090a1cf43ad859d02f61a44107854b0a7a1524ac181071c42355c387938b1d02331c6619383270216ccb2e816d031a0fe402383f70722394c16283eb103620743cc880110521eac3e381f3016a114c49d840b04a2382205accc7169e02d41308325081a59a4838493b88a613fc20587831276037c7b689690416267a45fc77305e649c43b88421001a0f7445f81870b66118425a8d57097a152c29e91f90ed2474245fc3f10ee6299c7e683f1001a1dc445f83dc952b118425e4a4f809e421a419ca4f152a3f8a3c2c785106606bc7574d81a70e4e0254ac1b71db909fe72a926b04fd22662fb85fb0be2364a210c773084222646ce968529462a540c685b30ee211842e28ff4952b2264210800d07ee5bc472944219b9222645338d9d001a1dc41f883f307ba5a14a5184211f9a58bc9544421ad0a0bcc0df92a91fae075477296f1152a1084ab98ee31b0122663b885c511323674006817b056638041fb92a5169e2972700c18d0dae16cc23093831fe9372e02f837291331dc42e28898948f291c75c81af1fb5291e0d681b71da922661f8800d0ee20f7444c85dd03b622fe3b4941291330fc4006877107ba1da445f8898884302d4523902f08423c8a54ac2b3152a4c7c47882cf18073ddc7a048f19dfa06dc800489987e60fc4006877107ba299c6ce859d2d5a086444c82a72816177474081bf03ba359445388f11986300a44cc4610b66061c44c4db18cd219e42594d978cd219e425d43238646492a6c9d49323a1363eb6386cb14e928f610f8e23005e58f250ac4c3147a25da4a9d53313c6254a1acc35907591ef650a8a5486b3246c3de83ae86470c8c1ac4b03a2fe06ec791445b90de1a8422d4af9aa764e2c1ba4af595ea2be427d8b029b0f2a7485d4d59809e365a6a1c6c10d7e5d2269bcb57208d2bb65d38e150add291e80481b71e01239677c81b71ff919060fd88e48adf417c0e090aa844f089c25a42ad9c4a350c873824b225907fe79181ef1f65048e27e85071605004e98d8fdf035e3af2006c0130bee15342a5853d0a9207fc1798a67001a048c04f946b0d3e0ab4303867b294657142b783f505764fecace42ad802617dc17981ff024651ac24e869f013e00342a4854b0c8219dc35c86bf0ed6291c21e81a9034654ccb5a89768247003400985f714ce0bcc2a5854d0a7a07fc2a48aed018a1a7c2e182ad0c0e19eca5195c50ade0fd415d95db040e55d4091456faba21bf4338867b0e161cf492587a311363624185945b0ade1db473495dd2b82367c71e81771a2f004493742ad95da1a7c00680130a7a152c39e86410cee1d9c38782ad07ea587415d42ad802607fc32086b90d7e17dc15687671b22152c3608a671a2d200e15483f68c834744156c01303fe2bb424e80c50bee299c17985490a7a152c39e87690ed61c3ca608279055a063419585b3045601e44bb42ad83fe0a7c1fb800d802617dc53382f30a96153429e81ff0a920ab415882a5056e50fca0183d707e20f3c006809f28d6121424e947d035248c409786411b82291c33886fd2b8a1db44718802948f1cf40e687670d05003600985f707e20f5c53385490a9607fca0182b7054a0ab42a68a47090a127469986070ce21bf400295c50c821db400888e314a605dc006880f1b9534ce533873d0d061d9c36086b90d7e1dac6c88d1783c60a5c532c1871fcd22feb1c941290070044ac8800525be203c52988031bd638d46d883372cd107fe0ff9685002607fc53285f7270616cc0c6853d0a9648c42a4869f117e12dc74d9380917f1a7c35c8be90e4e181c39e868109951e164198fd2842b3b3c0db8fd483ff004c2a4854d0bee07fc10a82f30f0a0fd457688bf2496) (ReplayFast.packedGroup 6 0x318c1dc8c2a8fa719c4a40854b064518ee31d8aba84271f4c10948058d121a2c53e47ed836e3b823dac10b1b7117d62fa851e8ecb371482f46d583863f0210ac215035e06b475846499f1e071c839453f801659242774519836e3a9a1e5ce03079512be70192e0865b067c19680388343027c1d281a088c31a7c152868288b75f34a96440d8d3e0afa1bfd7f510710d4634f827905790c8e33397b285cb573449196ce85bf06c40d6901a84ff437c0d78f2e84c3154c4fb422b89c627ea09dc4650a5102d60498d8a80cf34dc5ab8764801b0034a8b80b4801b1dcc03384650b6606340c3840d0ed2201403380b509ba135c3b984650b6606340c3813b09ee1034533800d1bde08ac1fb82f71d02229c592832315ce1c5c36a422b8ee63a041f9840d0ee6019c23285b3030e02d426e8def09ae1da40c682f30276299c35f800d0e7a229c6028a25045657942a58549149209fa115c06b102a3de2033c40d0ee6299c17980b50d7e019c0c5854d0b6608ac9c1826117b20b9433c835084c31dcc033818b0b6601e405a854d05e6299c11586d71132154c20687710d7e003439e859d0ed21464b16826105be24c44178fe485bf0fcc96089f6840743740e0909280cf02d4a8b840d0ee60bcc3b880b5001a1cf43b480671c2e069410182df064e0a8a1a3cd710d2206e40e481cb1e950b7e90481a505e6299c2e2806b05be06341fb83150d42232a16fca6705e616cc1158461054e0eac9b1883485470a8c2a5853d0a92355c38742a380d6403a101c40d00ce0694b17876907e2504a033c7731d02080c006877305e6299c2068347031a0fdc0c3816d016a1dc435f873d054615242e2848506464a9416f84e711c637bc0338e6b08b6083a16fc4790d7e229c4a742a3840600343b982f314ce10341a3818d07ee0c540c3816d016a1dc435f84bf0e7a01ac151848508f20c8c95282df09ce37bc1bf939d245212bc048943f00ce39ac3da8e03072e574c31f8b24872f3e440d88f6486ff083c51242df8d7e13bc1708372854701ac1798a67062a1674068820f06fe37bc27186a105bd080e3b98e8107e60d1c0c6818700ea022c3b480b5081a1dcc53382f30ee21afc006873d0546139c47192430406152c29e85490b8a1c3c1cb845ba73a53021cbc40d1bde02d40d580af127610c44aa4203a486238c273859d072e080c9ce84af1e89080e25a84b92962153c29f948107fa5904aa380af040653a401c42a3868e061c03a80b5081a1dcc53382f3114e116c2a482a288b7239c4778a74872f03443f6842108b6386a1a3c769016a10343b98a6705e61dc4006873d0b661b5c115938308c21924b0d960f006600b40989229117e0d1c9fd820f043255cc55a813d072e152c2e28d5714c90e5e25a8a6b14f614148c18b0b072e435a1a3c3f107ba35ec1a3835e8c931dcc2d98461270601e41798a6704561b5c05a840d0ee21afc006873d0b3a0a8c32485c508f2253e277962d041e239eab9842114491926473806b08820344107864906fe138c4a786a113f5253e0a384211c36093c3658b3b1b4d0a8e3b487730ee21afc1f88f450a7a171423c82a309dd24ee0ac8e4291cf11e4b9584b48fdb1fb46c7837e8c9337bc32448bfa81620d4942445b8d96116a44cc0b50a82154c0c5840d0d7e04a491d81a524125a4c10881a30642241c0529231300a13ba28cc51909de253c0a04351ade21afc39e8de1115203c4336803117b260141a84815a73a525a402d41303491fb61bf87bda05e06dc791445ba1a607048454421938a43240e09080881b553405a43eb9e2606dc80e43af90be2e721acc3591d5e06ec7fb439588f21a6c25c4359836e06e477941ab8cde06aa1a1c47d015d02d600680b52c5a0d0c2a083591be60e5404f812903ca068a1cac3430316154c2a08fd9068615041ac8df3001a02d4b16854d0c8e3f221acc343031615342a8800d016a0d6439e85f10ed20bcc0688db10fd90d0e3b9834286d71cf433386750ece3e5a1a1c36b2d0a003405a836b05e648a40688359006259741a1839509621034729802d075e5af42a4802f090a385c533962d2946086c5218a251ce60faa206c73d0d824f8c37e80a287d736640d681b9217d0ebe05a800d05e60dac70b96e4872b02d400682f306b20dac91480312cba0d0c0168e1714ce58b4a0188a703c65af44e68d1114490d0e00682f301a2385c533962d03c60e542a5853d0b8612c41f88343001a0bcc91480a101a211f470b83dd1a6619c4ba7439594ce01aca0188a70ee20e541f9871d14ca38da1cac00d25520f721b5c00d016a58b41ac873d0b3a17c43b582f314ce03449148e17006200bc050965d0bba0daca8083af072a5304303870b2946086c1b08cc31cce367a1cac5f1016a003417980d10e7a0d643b58e170bba0daca80922901420ebc018965d005e299c2ce806b095e3a0410d82a7114e0d8466187b50a12462a1b5c2f324520284068847d005e385c533962d03ba061c2d9846121ea086c1b585c329820f741f88d7a86d712cc153869b07ba0fc41af43598bf655ba130c55104c10d2e1a58f0d035e42ea1a5c1b111cd0d0e6bd881884c304ec25a41598f0a291c3658832816b056444c8159016a0bcc9388261096a355c4024261816a10240028f88844340ec0db8f2e82b302d40ac85410442)) (q (ReplayFast.packedGroup 6 0x1cec2f0837f0c8e500c177982c83a307447a881d1001e05143bb89cd0e761d541ed83d907a20fc40d2853306de15941538a250026330c32386bb086a2aacb94436f93ee1cb432342a78bc2159459d96070bc2287c50c8a1309fe2c8481841d1801e05140e8873d0e520fc45128261129e37fc04f81a50346099e0978bb083a3003c0a28777139a1cec1e881a503a237fc51241d18e6227da0a2c00f028a099c7a886470e5a16b42998777139a1cec06681d12522369ca65836e84cf05140078f510c8e1cb42998777139a1cec4fb80cd1b0628920e8d48d280505160078ba50a6616b40a281d12cde3cec71692710452147c03982670aa623bc11041d187e21ddc4e6873b0eaa0f6c1ec83d1034a07446c1414587e216b45d2800f028a1cf4394966f1c5a49c4114851f00e6099c37c87d326561db2133c7290e7a14cc47589f7019a0a9c6f784171b3905161f88ba5001e1ddc4e683db07b20f440d2814483a326f40a68def005a08a408a84d4828b1ddc39d8633280e07442bd858302890746a0385330b5a369ca65836f117a087cab9826712c607426d3cdef09ba1364b1546338b5a14cc11485e11bde160c6b294cb06de18ccab986d521c136762be876d1aff256c33b8342974b003c2d68a25174a1ddc39e87291e7638b46bf4ba5974a28926bfce7304c208825d2c5ad0a6611943a8877107b60f641e881a51afe501c6c1814d005a39cc5d2827e9b071594ab480129aff52642f08b0a947f042451f450d8bce14323d8c6f90f612a5638c8a94865b0674196420d82ee083239bc7372e65260e346898282a705c40a94d5d8d125f1a69bc1d5300133760538cdc9a27114c7784bb18e56504a527c24d1c3d29060bb8d8281af17ec06b464184a619024b0c05512c110be23f842e867f1c5419f4a3d87c64e124e2c05725a124ae736915c90ff397c0e28dd890273dfc0e581c91e91137e442824722110e6e1f1839a83431c3c0e681a0819b03340d244d589be258c26a88a919ba3d622c0cd7d1afd118605184608737204c1cd400f87e2003a1abc1e52d6a04bc01c40b987b60342022c053009a3eba007c00f008a160405c87770d821afcadf83568b03003c02285808ecf042c08691468b030f6cb168356844f02740888dbf2b7e58b491794bd04cd003e022800f044e154c2c080b90eee19cc338876713ed160639d85530b0227dc3038647258121ce0298a4e8b0315ec6c04227801e0114113813b0a3e01cc08a85d503be160c09385811256154c4fb86730cfa13d2113c00f0aa20c8c02280b90d361544113811506ad003e00785d5008a4a7a007c00f008a27140df80130566051c00985ab0b5a21cc69b903090e7004c2be902f10e6422a007c045138a524c00780b9ae7e1dda007c533008a271425a854f29620d5c0a380131b6a524c24285ab037e15a43aa948507b612e423e887f176215ec2bc857d1c4618b46e095730172003c0f649c5938a175494f49c584520d5a1bfd1c7229e1b2c8e7435783ba15f40f140f5859e040406f92fb0605011602281d903aa029407a8045139a1ddc1e883d90b5a48ec03587770e7614cc0528055008e256a114c11524e103d6394973b27c65a1452080f4808b01140c5923b0e3a0d24299818b045227142eb8da8808b0114983835700d608a4022837f0df227342eb96850eda3d440f2836b025e3bac4a7809f2d4e0f3c0d4437f80d608a4299856506fe51f46ae948086ff14cc0358565008a04741148d9d0a66033402385ab0bae1ddc39d8755039a5df41bf841a934f19e433884f086af175427642298af6160c0f240fba8fa0352022cdb9008a3672066c73f27d502e647895731a250116a46851f2806121493880fb00e61194a4c806b037e15a4b1c85d70af615e46e089cd0eee369c39d948507b6073451e803f04520114110824f06ae00dc05c89a6808b06a40488dc103da011471987c90f96093497880cd01763aa2114cdc111e238cc0f680451f8608a48264db98baa3672022c1ed1c661f34832906d008a413a6d3c73f074a257c9294003800656526d0c69f1e1e12ea6cec16903c9366e924820103e136661668eee9b273cdc7bd83371ed5118623092289b1f11e41c247b18e0e1c2c4fb40e188a6190a066c03d1cee59443d880cd01c23b1266ec2e7248121fe3288647010a0964a6280f486af0d5c81547a1a8ba57f4b2a962d08f233723bec77d10fe1e826c0c3d92a8a0782661c409000a15440098d7b29912ec659d8d811986473c8a786cb1a6d290e52190d296b32d6417c8bb09b1b2554b974d81821a042c8a44d7b9b3606b46ea4d719b0a36543658da09a6f3ab486a4d339a6634dc0d88fde9a6f06e4699d017035a42ea661d003207a1b2c8184ba7a2764634365918096af05f40b8906a967743740d6903896173cb40d790dc952b5404408941494eb39240d88dd494cb04a4a9783210351290e85486cb21bd27eea53817a8667405c80683331fdd27363a88776938b1ddc1ec923b133f55140ee4969a3f2251487a4499890212624a7c8f104421b2c3de494da04e40cc79e8e131fd924ee4a683dd2d5a3cd2498c05b2c7e10c471d48e7a9b21b4a465c6870d1a2e2245fd25706ed22664f19543029920e6a0d8c9a906b04a40d441d19f7e46840e890de88d311a4949482f8186031c4a683dc902b) (q (ReplayFast.packedGroup 6 0x493418a81fd2d0502d66ac8761020a35643b0803b03da02d43e58fbb1f5a1d9c7c540b5816a1d823b3c2512ca105be2ed84bf0bbe06fc44494330ece30140ed8dbd174a0fdc452810f059e34cc06f87a50f8e368c0b790348ecf1ddc44485df037e176c44f81d909ce1d9c54a834a8ecf50cc3b38d6f0f8e1eec4b285e72116434c66191b2913f177c0ee88891afe22243e981b90376227c2f38b03168e40ba44fd035168e3ca2444c77707ee222408795010abe4a9c200957a8953046425496469113176c26e85df0eee07741fb85df2a022224023957b113e157a6bfd4330bb612fc2ef81bf1b7a2e9445282cf01be1e943e38d6f967a07b26acc17d02e241a25d2cba51f6d353e7f5962c99bb3c8c869908b020a050a169c2d31fd612a69ce84a892cb42444b290d899870494b124c0583ae177a5d7d46923e902ee59081ed0f924bc46c580bb1d452d1e094809f03522d1c09496a728d64e84bf14b478bbe06a4a998b471216285420b83ab139639925d2c5e71f652d1ea9989e30071237e1fb818f12451d867508ec701fe44dcbb44093a39a05fc082878f0ec23ef446f8093052634fc8a782c512f1237e8e68fbd020a05fc04988df03d91d860df96a10ec12cf60bf817121212cee5ab8dcd03da1f1c3d28b3b0bce422c89b8fb296773ca4b328fb69643041407f8ea2963f1bfc2ae4aed87c2481a51cca6d14be0edc51c42cb8a2a14441c742b385660b2a542cb4714d129e63788f7c94df1a243468a38949b0ee46244a1f94de30041e08c3a8f671eccc0e4a19823251aa509c0872fa9284611c83728faf1c743eb49898392072c7a949799422527a257c17f095d1e1e0dd878692c7117c22c840692bf1a0c0519838871f0e3c1c6808e92b30f2459e48bd877e0f1452648a5a33a179c8cb489f871648da444d201033e06748ea87192a02176c0ec871b2a6600e448192db0ac21f6c4ee923a852b5f448c4878f105e3cb41498295229e4a94889482fa3aa540428f866d0cce2a54aad8d6c904b1a9cbc047d58d1e54923e9d1850bce45fa3c7d1c70bce47320b7c17f0bce434c0b78fb28f0f3ca4b5390d88f032fbc1f08c7281fb001407e880f1bd51d7e33d870b12be4a1236ad1991c2e2cea0acc159097a5c1233ec1af1a9d19ae2eb973f02d21ae478242cb950a29e20d9c1b305950906127824704824392165c66b05960b3c74c466b9b323a720d9c66b036619f416582cf1eb519f67af82cd213d19ae6b78ff3059a3ce231dc63b1fc206bc75f463b836e06b476d4633822a149a224c449089e469230fc61f0392071c7cf461fa0fa072c7aa45f58bea07240e090c48beb411c0e2907c8aef042c0828efc8a4311942904443800a113c2218e788aeb220c874454f80aa016c27644d5846e00e224fcfbd038643721d1c3a30e1d10964c4837687971cd439088a525cd0e263c087870e910dfe359869904de53b43af88830dc649ea1b7c1692f9d0dae344874086a716ac2d6835285df1a2496a42279f7e519479741d18d1225e4a6f400f87e6003a0d0c6f906e900f636a8dda801f0fc401e86fd0e160ddc01e800f0eae1bf4338857d017d0566335867d096d00f600787570eee3d4401e4123836e3bda066d225084900f6007803d08ca526c27b87570eee59bc79d85f50a4e08a424b849f0a9614cc039953d0eee59bc394873d076a167406681230afa35943b684071afd048e6f78c05160a2c9435486870d9a225c44f92b70f16537c2f48b1e807b003c6e4800f0eae1ddc394803d0aee15f46b2876d0cea152425e84070aee015c394873d0a961c3c193842312b603141ee403d801e1d5c3bb87290e7a00f42b985790ed6048c25684b1093a530423084070a9601cc38783a3105d048e00787570eee00f42eb85790ae61ca4091800f0eae1ddc79d87290a961534066815905dd048e2a5854d144a03340ac403d801e1d5c3bb966f0e521cf40e88d9103ca58ac2ba854b03422bb400787570eee3cecb37872903a23644b15857503ca1cf42a581a1180a153481e800f0eae1ddcb37872903a236440f2962b0aea3cec39e854b034230148a9803d001e1d5c3bb966f0e5207446c881e51e762c1439e83f10aea152c0d08c05144a089c02682a7024613fc00f8888854f06b486b4227835a3da20e8c00f0eae1ddc39497f50ed9054e0928152828b04bca0c400f801e1bf433883f1028a1db42be9578828b01ac1f886fd0e161ddc1ec929a815b25541bb400f828a003c153873d0e5202b413081d1034a0e947a883cf129e3cecb53809f2992385c1b581a3098e021445141d1854e02b439e872904c205147a88dfe815b0a9c7a882a703a2003c0a2837f0ee20fc479d966f0e7a1ca413085ad0a6616ac2be85790ed637041779693034a03341e7886f074a0e9c2a788252ae6087c056866d0d420a8c04f8227034636f46ac811f079502b6177821128561a0c0d180ad023e121415194c90fa90bbe70d84210216093c365863b175e37b43c7838920890a9e0e8800f028a1ddc4e6873b07b60f440d282a70a660bbc1b78565198637bc2be8b3a85df003c6ff89bd13ee37bc39688ef2c5a09fa153c00f0eee0f440d283f107b61d5439d81d1028a14cc15382ef09aa256432344d58afa37bc30f8cdd06e50bbe1bf94070afa55cc21042a7801e05140e887770eaa) (ReplayFast.packedGroup 6 0x10c4216898d1b1a08c404744578ae21aec2e7921503c613c427a8047247617ec2fc84568ae31cbc2e796b5063e5ddc7dc815d046e08c42b846618caa1cbc2b683c10d121a9c3a0863d940a2f422b8c51702c6241c4ab456d9b5e268a1cec3c10a5a065c011839c89a31ba437186eb0cc10b6e09e877305b633c416d868f09a232bc6738c5325ce2f0466b44d185b613441e08cad0a070e2466a44d1989e31144f58c4c85b71a3c0df82db1736349c6688a0d18ee34b46848275883e1abc39286030a5a11cc4e8886510c62124342885109a2132428186190ada15c436484fd0c7a580c46787370f5209d406c4b9b85b61a3c32a8bcb189631ac62f97df10ca1a14c0d8c6894231a245df42db94222e6c66486b318de340c16d89d097372844639868f142233145fa8a05196d28463478655198a2e6c344872307822814a92871319f91a3e3478cf1142233ba5e0c8c30bfe5f72508ca1119a6313c65583c1071128463448a11189a39846224a118d120f043a08bb504721cbcbbb8a10976b1a245da8e61178130069e58c38956f230c95b8a448d1f1a3c55b8c0119a231dc696872f2eee08e45f982731a121aa439c847313a221944308d1e980331cc6668bf5a67e230c2ff89d11a092f3661b89f517dd2ade3478d2f0e462adc62486b30eba3174461852d0bfe49ca55bcbcd19921acc55b4bcd8d4e2ade391875d118617fc66689d1184a27d45088bd28d1f1a3c55b8c75156e19545e5c3c10d12333c5dfc4f31a0d2ade55b8b9b988e4cfc46185ff2fbe316a55bc65507821a243538741140a2adc99f88c3256e2bb45224ab795da2eda347c68f156e30046258c710e2a1a24a918c5e956f1a3c5088d190782341c296819709e6008c6099763177d1a3e34787d598b6549c38a8bfc8d1f1f543478a11ad325224bae970b142200c40238a1307ba5514914820e8fab1c8c0cb8a0523c22ada347c3c10e461f544fa87410d1e307a3eac723179e2e6c5e686a70fa92de61e383c117e91f561e087150fa9277e296847113bd1f8667b8bcb183a2de43f08cf48caf065c3a386570b7130a69cc894510dd1d1e3a388b12572065c2dc85b70cc61bb43a646618cc216ea602c6e10fa222e4a6f434d8e2a0d325fcc535276d2e2e35a879c87ab0f548fa4b85ad860df25a8c7152a4d2d1e8f483f30c3902063458080968b13ec619484d9346275a32ec197109a1974bc046618e7219824e8c19713a1117639791d3291236bc4d1845d25b610da59dc3db2fa12c86296979c902b1bf440a4aed8e5e08e4bbb49c3883e270a558c6892a4929e618f837c94c3077426e81e08dab176c36a49cb836206e47f142df85be42fa05cc9cb01725404a4283db03c2078caa2962d13d102e617989cb0172078cb2a8d81069502e669980b913d1272e2a687571396083a52ad0d3035e3c8a518d56104c127a60098757041d08be11794c48443088436588f08ca7194c3a549e7a3e22bb24e5c5c32caa078a4bed7ef022e5404a354979a31215344b24977971606bc0d68eb492cb29840dd81b91d7d1096b5a84248a7b1c3ca40853d0975237e4838976913f4a141ee488990ae02b2417c0050812355a40ac6f50e161c244f4478790ae0ddc056870d12f91d9e04580830a4d0cd68179165066a45fa3b0c69f2922279c25b46a5800a10246cb466d84ee557a241c247049a120ca9d90f883e324040f84457a77a115c2af428385060d0a26dc33b00620b0a257c4af038a30a2257d0c703963d9a1cac3951a624122209c413038a070483d4413a18207248224395838a070483f436b86d6430c0e18f9c86d707140e58f62844f019400040bb92064edc01c40b5816a089c05d42d39f42071c83f4295813e20d2000c0010279096e0cb90ba844f02d41e383c9168905be0b7822707920f045a84227970a0ef463141fd8d4a205435283c1078e2fe20f6cbb907ed05be55890571461050e250980281bb0f043a040bb94aa0f1451840b5970a2ac41e18c2a81270eec1b5405f8e2a0c643a640018eee00048c4878f016a03741a58f2d2a025f4438c80bb0aba28dc2af86ff052a0a4c049914f00be5dda06ec82f0f1d02d60008777016a3cb40a1918903761e3ca8097d123aa157c6138a370cda19bc094829301ba453a0a1c0bb0f1d037628f949f12f20eac22c921b01de5ffa05dc45f2a02475428f85290016592433394d0816b00043c7882f0eed00063bb873b0bbe176c0b78001016a07640ed84e909c6353c1a58cdd0bce0434848814321b102d6000816f07ea176c2ef8777016a0774a8097d123aa1c64b67866d0cde1f6c057800b0abe157461395450dfe240c1ad81fb06e902d6000816f07ea1f4c2ed84bf0bbe06fc3bb819103ae02d41ca8b3b1606475434e85e70f0d02d62ef81d7000205bc1fa85db0eee027c5a381171c2e032c40888df1b1e104c022c6f1015900060b785df0bb61ddc39d84d309b6137408d81ed04b61cec2ef85db09a6136c08d81ed09ba272c25f81bf03ae0fd439d81fd008a595c05a800102f654044ee8c612476309c1ad4001acae380c5ab873b03fa2c846b787cd2bf20b4c06e84850176089c0008455095d0376a4f8c6112f2110478f8fa7058a0372169ca79102102d68c297970169096e0ee83f52a0231842af8c2706b655120fec11b05a507b612d829d2586)))) (q (q (ReplayFast.packedGroup 6 0x16fc05d80b10be225e2110c0232a1608841318b91080e10ac23986a90a064de420a450398760f0c5cc442b98220f0c5b5440787920f1c3448b4d1cc22cfa131c0232a1608841318cef195a0e2467842638caa098c697977f118617fcbef8ccc84c7195434494df09e622c48eb977f199d0886110823116fe0f0c612423187920f1c5a142218442335c654850319b1088632a8d07196a4cfc46192b71a0a22d4611415d8046542c0ae9399279e550c134819104421f541314221844214b4118840708e616ec432886710ba232499f842b1a5a2e645f989d5194d10ae1e48b96880f101c1e48cc9081f2094668440796ce20945b642318caa2d7c4128ccf09e62e642078ca6844308841188407267e34241e48b80880f231c42e82e316fe2f4c64889d51a050b8e1e48b7c846332dc1e48b648443195444686e1080e2d7c3918bd104424cfca9288c70db620b4647422196be31ec5b2874b2d165e4a0aec0232a160574ba88221259a083c44c818903d90886a8583b5044208c46798cb119da306c6458b7710fa3aca118c2630f024abc2d7422187e60ed4110823105c634b46658b5b09e50b8e2968b5f199e13cc5cc8b8f194d08c632a87230a5a1a9c7c292d3118617fc95d97df1901088632a82310d7a6054362415d827a008ca85815d0442098c35b8b9116be0b8c20a83c91cc22dda20acc1907862dd2171ccaf07922d8a131ccd716de0f2420a4221aa165a9c0c8826304422e4441282e3085617b42f98b0309f6329c3f88b60885725948f4883485c733443f88b6c844314b432a8b5f104a08844284263aa66542cb53819f033a1cfc2158b9116be218c39186a70e921d742f685f10be6231c0bd8b0310ba48ec91b808b00ea0fdc01c82f717721b3c14093630c6e1be43808c2725b639649c682e319fe20e44b984fb04c5218e68487f117011d2639186a712ca1d74aa29237106a231c0f283f705024d8c42e82e105ee1c0436794eb19fe18e467e442baa16195421586bd9a1232e46498c05170110ae8f486c482bb008c0c8950b076a0fcc1f883a702ba075c0ec86b70e9219542968b5f044210ac35e888d2f0221465cc8ca7171e33423a4c6552a6e08c235ec6bd05e1057601183a707e60ed4a85819102ba1d2435b478199d632ac5ad8e608e9319543a48b5f044210aca63888d2f022e646538cd1081f103c5f947498caa08c4a6386c50dc32f5465c8c93081e2e02362c40716be1c8c35395250e2a308a0aec023027a0ed4a85815d0d6f1f5420a45af96be16bc6578bc71912103c5ba45af8e9622e43f185af1792322cbc98b768b5f0e245da8c792f262d8a20accd719522dbc6428c0519a50576b5a875f07e6542c0ae84150b5e1952350ccc91a5a1accbc045af876a06445af822108561af429683a703221cfc350868308da16ec43287d1104a2e6465386e119a110ae66297811a5d088627982210e2a303a20ac655074e0ed4b5d823084c731ec05b8b64846333fc1188d09196e2d1464842318462284465c4231996a2d14647415d833e5ad43af83a707e20ed4a8596a7033a064441a815d04c61c4410f823118fa10545f58cc91a5a1adc9bc4415970e0882118c88d16be0884bc08b99194e08c461d42218a5a13cca9389931905057641a819f2d6a240c0ce80390ebe0e9c1d283f107e60ed4a8596a704c61bc41bb837502ba087c0ea822116f632346108231816e2ab2110c2212332101c38885f90aaa0474118440796fe2f4c65b840f192108c65af888d04464c9c3a488b910ba08c43c08cfe846308c4047842b08d6101c31b846d0d9e1b345ac84fb18122edc65991ed16c908862fd85af0bee1ef408e8aa90441098e48180390e7e47e439786c504c6158c20a8e58906b551491d80832e91098e2d785f72a5e396413147d599de33c46569195190d1f1661c87151a5d1e0665a89c31a0d1bae11b8c6a8d934ae490c888e8d8f1a341378197164211c405b86c68d230be45be42998d1a0be4135829889a322b443543cb8c060f2a22bc6a91a0e33c45cb819708e626bc4e84023827a1dd401142db832e11c416d9690881f13ec20742db8db61342011c02318e60b6caa684568d1f3c1c34881af106a42d222bc13d05b6008c22b466183ca078c0b1970c81d75b6c9a887c501d515c67668d288a1b44bc8b9917122f21b2c286456d87720ef45a5445788ae173cb5597712d6a5fcc023812f120e268c46c40eb885a0e3c075439d87c20e7222bccef1a5e2fbc6828781073b065c46a402385b6553401140e58e463142011c02305b604f463a80e50ca908de397856c81cb03946358237274a319a11bc7211162475c96340e598a215c43ea4023827a0b6c072813d046e115c678865517e21aac13983c11a0e34942968197073a1c94a6f80232ec222e436f86851a3a18e4c0944f58782300461c8d0711620c640cb92192ec1115e27a84570ca913d635683c1140a1954344874117a108de2e796b52d565dc4023812f13ad039627a86550e5e15b45f88571078230e435582730d121aec2e796b50e2a0c643a6819103c607840728237071e0da4216943c89eb198432a872f0ada115e1e086890e822f1211bc72f0b9e5ad422b847f090210946c68163046e241a22bc6bb0b9e5ad427a80eb2db6115a27ac6bb2e4e13ac31b84f71da503ae07280eb0e5e) (q (ReplayFast.packedGroup 6 0x1954bef88691106219442e884908e61aa427f84c918e610741dc88a7163a18dc32c97c688eb02ec68297df10ca212423a84c18caa11cc35484ff0992107c69144758caa217442484730d5213fc264841d114e18dcbe3868d2a162e52024c0930176123403e84750caa4f3445892b92fbe486445c885d10921c540df86a90d1213fc6ae88b30da618dc2cf85a1049e07ac62d89bf13760b343c9879119fe1fcc40f88a70c86107402484cf06060b3c9fc42cd85ee1a14424841f07261304267805104461ea406982cd0f260bac4ae4475a79a22c495c97df11721c5432a885d109202ec0df86a90d1213fc6ae88b30da618dc22a85a1049e07ac4e089bf13761d7c3c187a5098233fc35c87270102229c647841d099e1324236847510121a4406c44c18d0a212420f83930992133c23a963080fb024c666809300fa4f3445892b9078e1c5465a8657188d01f632a93cd11624ae445c87e3078e32d4abf819124224abc5b48bbd00fa3302246c0931ac202ea231c3e10aea5f0a20ac3b9082901febbf88c90f16231c42e88490fa21acc24694ef0ff601fc990928d23ca484c2278053049e04042d09366880f13fc266431b85f2074214dc6a90981024eaa68093053613c460b8cf106362dcc1e192a119aa31440cb896b2416339411b8bc4863733c45b9831b19aa19546288c87032e1a9c23889af0b710c6e5b983d12ea254cc10f8c8708c6338a14dc093063613c414d80eb09aa101c61184d587860ed45be95010f5e2d7214dc29b01d6024c18d84f11846101e2968b490caa2af43538c07254216ea14dc093063613c414d86550d4e5dfc46388790fc6101c5028b5318ce01f44f086eb1755101e4df89bb16fa316c4628cfc85370f44a99821f0caa1a9cbbf88cb118e1f8ca809751080e20943ce9379035e2d7464d866304160a6a203cb7d19fa118c64743d5986e0f245a4439d89aa14b44e9431d8782256218dc09309e230e42b3831b1a0e31d42038b9686375ce44e742db98b627d45e840e5acaa004a049c0e5131e0b6ca8597a70636024c60b431b8caa5dfc46185ff06361c8c5fe85033052308a18dd77f11864adc39188b50a050b6e072898f2a16287cbd3831d063631d427a8d2e81cb03ac1ea856d2f4e0e7432a80e5182e0ee466a8c87178a1a2c16d40e581ca313461e840f258d0e762d7861d0c7a30841ce8b9e8c7b1c8c1dc831913ea19745e7461d98b230fc5c58ba88b5f1a9c2d785bb97fa281461145af8d4e1c8c2d789f50c7916be62d879d188115b643a8d60812719546288cef01262f12281cbcd18e50f561ea97a719e230e46528c7506320ee4683898517e10f5613d83d509e3358407544d58ca64b4a20ac3190cb9098e131841488ef10ac2b68bfe88570f0c1dc83c716a9103e46389b71185101e18c826f032e0e7c90f957e86af140c3f883c716990c8691d8562863b31546798c1b19b22f2467682730d120c6438a81970e990c6e50f8bad17e62f545d18bed29be065c29688e906321c5432f42e3835a3d020b1c04710ae06a40b180ac846b101421f4231a55e2f0a110c0cf2fca03420ded0a9035e3bf20ced00d036e3c0a075c13d0eea03aa0adc1e12a8a27a2075c0b32a9a02ea059c02301d602ca084c0b708e2214a075c32127320f3460a8285071654ac96183f6816704f405d8023016634bca858b4701d6195461b8cef2efe231c43c810917ce2ce44f08be082135dfc463885d172a3b344c140eb8caa33bc2e796b5033a18dc5a3950b2efe231c42e8bef13062e52059c655027a008c05d80b301d63354084815b0442305a084d50b0b9e5ad411b823481d704f401180bb0166542c075840f0462056c0848c2282b7173cb5a815a816702ec0598cf101d61952059c023027a173cb5a80b302b7056c077861d0d86275c186921508fe145c27840eb8176008c09e81bd01d50b76557937684431c54a93950b178a19545b9968f19c5042635681a705ba0882059c13d0046341ca858c3919e22fc429693cd116e1c5439984bf1a4a5bfc18e831b0d624f3445c885d0fc622c41e387330caa184c5058b970d1209ac17c97930532260c89a86d3016604242298477085508d66788bc5182e2dcc353871505f238ac31b819c837b173cb5a815b01de06f4b558235033e0d5c2188de681d704f405d80232a1603aa0cec78905c606740b181e085c71cbcb93963f08621352075c5cf2d6a1aec25f80eb05c6101a215c77f2b75103e6179526880f2fc45a88ba085c71cbc3038391037e1aac17195272f021c440c8896885c71aac397868918721f145cb83c7116a4f4413582f903a222e41f48e2b0fc62074229979530625de2075c5cf2d6a1aec5e88c23116a22e43f1950b16fa5e540758c8e817704f43b980ba84c70f1c1e48b40844347dc7598b7a82bb508c9f28b5c8177008c09e950b02ba08849cc83cd279e550c13489e3032202ec13182e30792101c20786890e862e4ca938b70881f39845cb440787922da2131d39904d24f3c13182e385c61a8467542e3a64e22341718cef08e614b42dd886510ce2184464977f1a3d0b8e2078cae84c719549e79327111a1a24a6f88b12572098c239979f1115098e34493cf111a4a1c66740bb81760b8c68240bba7320a1414393cf079a195438e8cb51a0e335499f8bd1118e1f8c5be89c10532) (ReplayFast.packedGroup 6 0x2ec02480fb02f6551491d8777011614ccbe895010e322ee42ae841b0016011c2cb870126c5066e16f832502b605ec35b834a82b70c9435882df017601242b2819b139a54bc0c595610eee053439d812b24a6056a370d0c509eb06bc78b419b8aca551435882df017601243bb83f10e761d443aa83d10a66157427a81dd13f2066a36dd0d90dab06bc794419b8e6222fc1b982d10106066c96c948924d113d6299855d102a551409481a909ea61222b2c3250d620b7c05d804900261b544e695610eee0fc439d875507a2011c29985650b5610942bd97052926106a212c013008e109236ac6b105be02ec0248d2b0eed0c9635882df017603ec1928d330eee11d6a8097d104410c9607d8049064a0f6cb1684748d8b1b1441043258d620c92362c5e7206a06b486c46bd88a211148dc46b7a46e0fda07dc2df0d6202ec3bb80fb2fa21ac405d877701f6197a212c42500911ac602485cb05be16a42fe4003809e1f1c3e587bb00061e4a350d02b035a434230ed7b720e903ee02483f101f510ae2538d6d297255a44ee802d029a319216fc2df009210ac35886a107ea056c30e8047084b05a439884248d431ac421582df02b61874358842b0e9e1d5c39d82df0092011cbf986a1246e5ad40b49849127a573c4ad46b188561d3c39d82df009226a42ed962d02d203040f0970d0e620732350c42b0d231d5c1fb465faa025a9a2edc1e503c60594b8645758bb615d48e2844f235516ee029804d1ede3e94a9f8fb084bb0fc412e9533043903267108793019216ec68991c48cbb4ea418a442b8c3a10aa32ccecb036e3f42329d2f70f26168c02684d48683091c742824d0fd9001e0f987cd106e1f2497885db24b6143c02680070d963eac7b983411d4d190e3218ebb035e3f72321c1b7035a3b5a31ecdc3035a3612315cdcf035a36522edc4510bb511de2c9805b0e5a18ac0f0442b809205a431e431d88ee10ac18e44d189a242e231ec0bb0eee17dc16f80490adb164c02d984903c21cc42b640d58e6203522cdc59b01d7136407545af8e6216ba315c09f0ad918764d4804889ab135475045db8896114c8d845bb888e11348d145af813e26a42b64575889a11548d7456dafe624fc0b281a88a07013c0268f4a89ab06dc79f40d582d250b406a445d80a201347ba441582fe05dc80a432581761dda16fc0490b9611742e28de90e761d3c299841503b20b7c04f96a72b9a25f443a83f7008e135216fc0490b9611742ea851f1bd20c942a682de864b01242e585d508ba17146f4874f082a0c941fa85330ea61cec05d85032476022c0eb85d50b961cc44d483732af20b44b8280470c5610e2281c0490b96175419283f50a661cec05d80150ac613d60eb85d50b961cc44d4837305a25c143159268864b147c1fb923705bf37c419282de882b117420a965508ea012220ac0490b96175422e8de9082913c60b98156882b147c6f884148603093c520830108aa4b7c3e081571f8e06dc76144d58e620e344ad85230ce20d92268c1af1e15133e0d88fd488bb01242e580bb08ba1d5c3bb44c1ac5a0c2cadf448d8bce42e223ac16903b9117602480bb0b96115ea80877685bf0b7c80942ff85fe383220ac415036206ec76a44159e1206bc85b4159808e10e422c926902b20486090882e860340540db8f0a85ff06c40dc8fda85bf06dc78442db93960b7a166c75902f61be404f93c8846311449364163a15e06b4803413f96f23042075c4590a4d02ee02485d72d6a05a4c2481e12c8626a4b9b87292fe6011c0b196c30a4502e62ab84b6812755142ac855706ee06ac265407f822e04fca6040498092498c2f2804900fe024c66a8c17195a195423986a901721dc4a8085c30bb60ed41ed83d11d162dcc628868d04de0c6440340b98092195403f80930bca147c1188cad09fe17942ed91c70eae46040d881bb03724354792903128d6020c91d407f80fe012405d865518465f7c43388c92efe279203fc0490ee203ac2f280930bb6012405d865509fe01fc2b38c750772115c1ed8b3b274e460203fc0bb01d6012432a84ff0d52511c2f280930bb61c640df87230eba231c46185ff2fbe01fca8085c301720fcc1ed83d10b3a167c2d0914f16fa0b6c18082ff059a117467f407f8e461954354875d118617fcbef88c710ba212427f85e50a3e323c73f846f00fe1a2c26840b981d6179404985db009254042e183db07a2473434d85db05e602e493886d502525ae40d443d5a36615ac84540bb817608c63b880488177024c607809301d6179405d85db0092333c1188415188d08c62f283d110ea3304a999501043e2da4105851f18fe443a05dc093196901f681a81b71e5101260248c17009230dc024848d012602ec03e823118465f7c43288490caa11cc35484ff0992107c61842318d721c9c5f48c232fbe219c45d93a5185a5f7c43388bb10ca181c34494df01022e741da83d5180e2ff4a9989e3197d02662f3918080fb024c6078049809233bc0498049195a02ec66a81bf01324f3445892b92aa20644bee807d0462313a04cc473078e1c5439986a90d1222d427f897b29ee22e476981d10dd207ac0f4884910ba093c43584cd115a026406c87a9135a594203ed3cd147622c45b892b92aa25f740c89211189d0126246809300fa012405d84751a0a5f7c43288490982))) (q (ReplayFast.packedGroup 6 0x1524929842f02ae028c4aa4157ac3a5152062c04506ce14cc2f0856302ae011406285e0819701140d280930ee2178438c80eb0b861d4c3ab85330f4215a40b1815b022e5b3c065849b062200c435d83530ac6191c20d82db088209440d9954b06d506ce022818d9ce619520adc6910125055eb6980870a7d03ae2e182210182155c217854d0ea61c64299873b2a8a573406280a312b5031627290a2812701140d28533018a024c1f8834b041e1714aa293650a9a156409587770e52174c47581210b2d024e06285330ad201140d280eb07e60d2c10785c52a8a15342ab85590eee1d6c39e87290ba61dac2cb805b02424d74475808b0112020c0b6876701260c7418a89f3141259342ba8dcb058a01140d2820f2a8a37346f782830a061a3c1f6881b0f7e1e4c0ab824b20f1024e34f809281d703142998569008a069407596d90696004c1ee954505161ddc39e87292cde1dac0c686a504c2056c2cb418d8a3e17d41848af514a9056e40a815b291a1d9c0a6935d0066156c10e8da082b73e0425a8f0f24d254d4b1440eb818a14cc02281a50b8a0fdc1ee869f0eee1cf4394876b01d615e42be854d0a92152c52488eb10ae1e1c13e84ca81d701140d280c507ee0f743bb876b2cde1cf42e280eb00ae55142c682150c861e1400a820d049a063431281b302b6125c150835110ee28520adc7b50f0a291c228815a8367015c39e85330aaa105c4ad415b8d3e0a2c71084b71e1e0d8c75281b326cd03ae02281a5018a0fdc1ee87770ed659bc394873d0b8a14cc2cb812101d6056c0c6c69f1f520af4341836308fa5acc07c415b8eee1ca4299859707ba18940ad83fd1111056e299815b0ac503ae090805b0d3e15649ae8767012503162998045034a03ac1f880c50af615e42be85ab0eee1cf42e9876b28ba37bc0c68d330aa6518c22b418d808a06942e2854d0a9612c40c695db29821c3c051939d040a01cc1958a14831b063402280c71202345431a8229124e0e3a062c0eb07e20fd42998045034a1ddc39e87290ba61daca2e80c51a662054aa2936524be165c6f78033005a156caac81fd0806032c28f8a1308c2290c57a81b122fd11860228bfb0fa62c6a0fec045034a0c7425481fc8807031ca4392351f95031602281a50b8a0314aa2858d06d218d41ffc64706cb1954114c8ef05b5031629985972d4a0114a2e81a51bde14cc2cb84ad096208a40629229063a021c042808305520b6ca9488770df21c441be897f12a239cc5978aef16262e1c3a342a98ab2495c13cc36506f9031606380c4845300b49b28228818b14cc2cb805b0962031415480152a52530437c8279027200e4214838e85534d942ac803302561c3caac840281d703ac15482e5801e1952154c7770ed603ac1ee966f0e521cf415b82a9102a02ec05183ff0abe309caa2882a85530f7415b8de9093a031c06284610c1235a400a9545098103ae02281a501d615ec2be85ad0b561ddc39e85d30ed652641fb82e50b3634cc2a985511b624d72075c045034a1ddc39e87290ba61dac1fb80eb2a8a01fe699801500fe1712075c1170a66165c91a859b008a069407581fd8fa6361a075c04528ba06946f7831d03fa2fec075828b055213fc8b2910d21162d5c686459b8b8a55e403f419f92a6067c01c412382463fea2b2ceff036e401229dc1b72045146e0b4873113525fcc02444f180161c042cb44cfa60238a216fc1eb03d25cf2072c5c501c9058e16f816289831cc4056427b84f64e7225ccb7d05f22f4219bcff9224e0cdc875449b8e76030408b849a8497094412590f2893701fcb6944778d6e05ea22fd1dd22e90ffe24d83fe88af15ec7f24425a96212e448d9284861306f4126857706121fcc3df84f1065b3b240d7904680bb042c02e4325a9f2171216fc1b9099d0b360dc8fff0bce3ff214fc731052d08a600a85630de6028a0cec455089a45f204cc099230d066e39f974282cb0014529880f036e351a0adc6f9105504fe2a689e90eed03ee7ff81b71df503ae5bc8a4d027d035686d81ad206d02ee15282b70d0501262c9805b127d011616f8049008a03540ad80bb2a8a03ac0ee8a61045103aeaa2899f022a03acaf087670a4e053422f853b0b2e1bc42ae40bb82b6035402282df017601246998013023203ec93887770baa0f6cb7240fb808a0b7c06a815b002655a42af40d5808a02ec06a80fb2476056c22b89dc82b753e402440fb81aa011416f80bb009205ecb5f811902b6066c07d85d5246a52649388d3b00f214e429d819d2e1903ee02480bb05be0354022817b2d7e056c0cd8a190946046407d9271085e0464b5f96b5033a5c342ed81650a76166a0cec32d1829066e37888110eed056e2e585fb01f75ad42d740d5808a02ec02480d50eee0f4407d9545247604a43b381a90baa612207dc0bb01aa1ddc1e887510e76012402280fb07e20fcc16f81bf11e2067498f824d02b6003cab0842503b2494c09a81a901221fbc601415b817603543bb80490ea20b7c9dd40d5809201141f885fb0b96035207dca192d7e0f6c1e7970d008e05943bb85cb0bf6144c28d859308ee10e2022c2df0092066c0ad8045069634ccaa281dd13f21302022c15b05be03eca97817b033627ec157829f013e0fd435880bb00921ddc1668811006a009c0b2804481f7066c0ad86b105be) (q (ReplayFast.packedGroup 6 0x61436581cb0a323d0a0c2c2d50d963c6a0b5c8130d963c6c0e48658829708341f5814b1299058e00f95411075056e703820d028e00fc0ab816302b626220b1c20d007e3c540adc45103ce5b220abc3eb1b66052e0e581b71d3d050e2528497033504fe9e084ee80fb007c1e8877707e60fc43b5813f00fa045e133978e80fb23c400f931f0eee01141d38c0305e20b3c08b931f18060b3c3de804500fa072c2f38ada827f23c400f931f0eee01141d3959918060bc416781170abe007c09f851f094212540cd413f808a007c3bb9599074e1cfc2e984d302862774b13861f15bd045e08b804315b9045e98f81cb180503d608b80f48273065c57841319afa3e8a065c409000a032c17941178392071482040f5a0de070485a40eb81f25f9407b40e5878e0f0457140cb8af65202063c0c7036206e47e940c7a9063fda062c5e7214e3ffa05dc5ad031d02b604280892b1d01fe41c8505027900be0178af08087003c00640339ba206bc6a5402f832e2c5200fc045005e177c019801f07ea0fcc022802f0bbe1dac3b487710eb6356c2ee81a500fe0d2c10785c50aae55149e0804309ba5d0434f8dca8087121402281a5041e55141a585450aae15646f780ad063a1344aec935d24be1c3c045807517720b14021868f2e06067405d84d7094a27bc50a40bb897e13bc6e6893108760fe41f6881b103a20a43d5840b01be3e32056d5bd0d3e18949ae925f0e1e0a74160974100ea081426b88de80ff007c1f98045005e177c3b587711ab6069403f801f07ea0fcc022802f0bbe1dac3b88d5b2a8a02b42cd957903f902b60229579055e045c6ad96d327823faa00fc045005e177c00f8033801a195200fc045005e177c3b587690ee2356c2ee81a5018a0fc41ee8033003e02b4aa280ba815b138c26e87851492039434f8761115202b450980c6817701142ee84e709ba177c3b480cb017622fcb81972681971bd43848005105e10246f4855c817701142ee84dd028e138c27383dd0516177c3b587691ab6069434988bf017605b43b08de9037a21cc2fa8a5502961af4490922d2e060ab200fc033008a00bc2ef8771018a0f741f8876b0ed2356c2ee81a50932007c02b954500261e1452485c50d3e02b40638a132e0605acb3080350aaa3634ba085111551031e419862d09ae19543658a46815b191c41988ef0ca9007e022802f0bbe1dc406283dd0ec600cc1f885dd0ed61da46ad81a51bde031c30380ad042a004c3c286430b8a4f04150803f003e291c26b85112701007e22885e71232007a056c045005e177c3b887690ed603141f8803307ba1d8c0638be9034a177424c80ad06e622fcaa0808b28e102b631684310159031e02281a51bde177c05d8647031a20ca05dc0c71ca900ce022802f0bbe03141f887691ab600cc02a809d2992182400a9545015900ce022802f0bbe1dc406283dd07e21dac3b48d5b0bba1d8c06580f5002a02ec0758087010a020c01984e1270100ce0b580330262541a07ac0c507e200bc02285df0ee21da43b583dd0ec6032c15b82b1054a0a2c2ee84bf1ab606946f781390c0e0ad405d8de909a65b1c5c18d4901ea1b1454e8f648273177c3b883dd0ec60fc43b58769052e021407581118e1620aa075c2b71ab603ac05d40cb87ba0adc0228d5b0bba177caa280cb0c0e2fa405d80a308fe02b2075d3c12da5032eaa28297018f022445f40c5808a00bc2ef87691ab606941fb80c50696083c2ac81892bb24d72062c045005e177c3b580c52c5a027408895fd0cda09dc44d40c5808a00bc2ef83f70ed61dc46ad85dd034a0314aa2818506d234cc0b582eb071a171425884a7093a00cc01680150d0636f42779559051225d414580c72c9e23fc220842d04522fec20a801908ba090491640c5808a00bc2ef83f70ed61da43b88d5b0bba06946f780c50c0e2fa40658d330b8a12c42538aab014610b421880eb2d3a366a075c903007254a437c81388197181c0228d5b0bba177c9b2818926ba00d4019802d0ab2156c0fe9559290e032c046808504ca07c49c040cb8196194450984671f95032e02281a52e4e135c2308a43153a06c43e940c5818a01140d283fe818b0fdc1c683f726ca04ac29b803303120aa41be88152d861d8c0fe40a18cda54ea049c4351a6900be02281a5012600bc05089e90ee20fc41a5813f26ca04ac38c873b019657642c240a1808a0694049802f13d21dc439d80c50eae1d543a880a10af628c2050c0452a8a14cc2f0855d014203aa0a5c6471ce609fa075c0450bc25bac00580cb8a66551485140c581261dc40178045034a0d2c09f875313d214ccaa285e10e760fdc062811309ce13a411586fd0b2d03161fb8045034a024c01789e92a8a1dc42f0834b0aae10bc09f8533018a428c02d858b0196010c26040cb977222fa062c0450bc206941a58557085e14ccaa28499224a0c44062805b0981031669a829e8143135c851402f808a024c3b885e1034a00bc062847507e20282062cd3305ca34aa050cb3b0e321dc439d954508ea08840a58755014215ec2d688be814321c4299855d102a128c20c83830ca2501c14f86c301461302017c093008a1dc42f0873b034a1d5c3a985c32b9a03ac06583f5018a03440678087005e00b4050894326da0d92062c5c32b9a1c6421580450f42178439d80c1018a) (ReplayFast.packedGroup 6 0x41ec871d0966051c3bb81dd0ed21f5cbbb94cb0802080401c4147803e00041ec8146817b0fcc0a5867f00020f6438e80bd069204862a2870f0ed21dda05ec3f100020f640a5801f0286054418f8785042a09343b485c5090a1d6c4bb9789037e1a0433f866f00021c74198835f0a7a1c3c090820d1b5a02443da83810ffa1ffc3cc92f107da0b3c32a82f9017a3a5c0d68e9482a300040a3c1470eed052e00f81430bb21a0433f866f0002051c00983490ed258a425d851f1be229520a3c1d71121050e000812387b21dda090c76901f319fc38e835f17661c3a06ac6810cee19fc337831f0fae0dc41af82eb12bd02e6c1b8000803f19fc000801f0172032e4de88908173006400f83f1000202d618f89ed1acd007e33f80010846177a00cc3d70001001e2e2869f0171000600f80190e1619ec1d58019016a000433d870b003e4a14b1686fd0ce21c2c303860b00525fbc2638006816b0f3c00f4019803e00648ed80b507a2007a05ac0b5019503161e18ae8816b1ddc05a8001003e1cfc1e780c5044215142ac876b0ed20e8ca6040c587e6007c000873f008a53243bb876b098e1da41f880192d5a43d45d8883b04f6021411d80f9008a0fc400f87770002006487a827b010620ec1f9873f29921dac05a83cf0cde5ca42568485010e54ec34086271b7a174c27785b32a821954156813d0242035436580c481ab179c06a4121841a25340d682a721963d84709909a81f3284c316858d0bb902d605a80cb8032476c00f40b58032000400f873f079e1ddc1f8876b07e612a45d89545016a021404386511bfe195205ac01f000200641e7939d21e902ae38087b08033006400f83d10002197ca85801e8033000404f801f0e7e0114a6483912a160c9cb5394a71c2e5afc041923b0eee1d6c3b4876b098e49e4415837d23ea54ec0559419095a25d40e6854b1426290405a813d019615a4b378b05003203e45c840198aea047c6de80450a060064090824f05be1e4c0c7906e8243052c27f91828197011400f80b5027a15d452083910bba12fc32a80cb01f30b3402280f915c1032e08f8dbd0a06006428683e910361efc3c98151049e41e205aca971026079c05a86490d9635f47ca40ab803e0114000809f1c2e020c93c875b24765afcb5383270e7e0e4473280cb148251a408f845f0c3e0fa440d87bf02a21872000c0ab0e16000400f867b250902ae000801f24221cfc05592cd041e0eb437c8701065e4d749b281ec8157007c1e8877707e202ec1f88001042a0fcc3c2824d12ee007c1e887770eb602ac1c883e91036200432a8043041a0e1a055c001003e476c0559545003e04841f88bb08243007c1e8877681f30f1c75b40ab8002007c10783d10eee1da41f8876b12ee083c1e880130e7e011495790f5176219bc14381212c0a03e445485d30106171405596608243072c0e28e97036e3cca03ec3270e6220aa01fc4dd2685001e5c2837680030004385867b003e0eac1e8873f000e171441795990ce21bf402284850eee0fcc17886f50e12305471186070c8e0fc415692090f6a00fc0908767247600540b296391b8100feacc8485000a102438486f50ba6135c28a8511007e02245338320807f0014047928b02da570440780fd1cf1001eab08814800301140009209003e048c00f8007007e01148fa9469025e0fd403e403f808a007c0009209007e048e3b8874f0752177a01fc007003e000439f87770b8a1da401f95992f1e0cbc0e683ab015715540d5403f800e011400f80010eee1dac26387b50b8a0fdc12e8769246e0d6401f82b90422482439f91f5064e0e340559469128a1d1409788a30a9615541be81ab059617742b48d350c52331c0918b911d6e0f1c1e18b948247140c1a38300822f02ac93c40fb878e0f2456440c986e654dc11d4001800e007c0bd9545247654bc03a847701921dc4bf495010e3200045dc937f0a6613c49b140c9803e001c0bd92370eee02eeaa28bb0800f001c91b9545003e0f4403ecbb10eed001e022801f074a0e9c1e883cf076a1cfc03e85c507e60fc43bb87690ed6050c15180070bba14cc47581170aaa1c4402285dd0b8a121400f839105e202ec58280c90b1a2ec2064c569041a051c0229693043e03ec15685bb031a03243e5865509fe07ca07dc75b008a5a4c10f803f0c6e51c422080fb0246052e5728b23159e53cc59640fb841a051c02283eb11ca0fa4241881b0f26194c0298933124a25ec48a40bb8aaa01142ee8569028e5a4c2e2821f090a064454b80bb0b1a03ec156814b031a048e27f813c81f7232c31b9471088203ec354812309fe1f84aa8886510ce217445d86cf29be2f6a091c6a911ca1b3444b85ff256e5544a6f8b7f05f22f4a07dc20d028e00fc0ab81230682079c97480fa8247079c0914157841a051c1f588e50906072c0f384d5133a49b205dc11d0ad208340a3803f0dee02ec0ab816b11fe550411e8e0702b613f427f926d13123c52003c01f0b8a050c23c819b022e001a091d6c913b2271c4b794f31281001e2e284ab097e08340a3875b008a5a4c10f8485003e0e443ed865502c60ab42ba814b031a061400386cb024652d40c7c81b07d1001e2b2803f000e179c795418d841a25340db8e9f1dce3c9c7098f1c829715d4156820d028e052c0c68123296a212c0f3850a831b))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec33482bb1a7a052c00880c3037617140bf8d55090a03f2031c015003a19ec38583ab00c60354aba8e4d2b8e05ba031c01d2aaa018a06ad5ed027902be1c58000809b0074026801480c720bc2e2404d8032001420486070c8e55d4714930107e2398c71e817d009a4c4c0348442809b0044002804100c636ecaa283cd2bce376c0e292e1009a235c0ed8d7880c7013c6d24015802a007405780c10c0e191c0288062815f1d5c00a40518e16182c028821e802b00541fb801d002a57cc04ed5c300c719ec385866906c20aec00095751c5239346fc9427051e28aa00ac0150dfa1c2c1f880632c720dda031c01d002a57cc1f888e30886006403187772aea05440218d9f1c5238f46ed8e63047a23d40bc85a680c7007400c80150e160d7c3bb9575008655dc52d401d8bf217dc00e4051828e492a00ec5c102861c2c031809d01aa17b400a9545003a03644b08dcd1c96014407c95450e16182c057835b04be0592057c14301b225846e685e5000a01041b495c12be63a1c6fd96d080a32584aa280c3015e0fd402840af86621c2c305835b04be02ba028d545024e179437e86712b920da43b68091016657cc2b48dfb02fe014207cd5e907ea0d6a06cd5d92a8a1c2c305810f2c460d6c605825f01b10076aa283310c0e0aac32395c92c4600744b08e4b02ca02be0028409248e36aa00ec2ab2b92181c8088647003a19e433d95d9015e238406cc1632aea00147418a3f1aa9035604e80630dfa1c2430386090bda16540c2818d036a269c21f955701aa044454040d58bda0614031809d01f206342f295f3277e182430387090dfa16540da89a7087e0014204846b2aae5b7406a92b50e1603641ad826281ab06d408e814303124944480823d01a906362f695d92be6059207cc0f9055506162f6809d00c657ccae78165aaea3a4a06cc82f000a102430395ab02ca393441c8c98813b018c00a95550bda036400e95450b7e02740c283f51389061600e809d134e0fdc00e809d0dfa1c2433d86690c0e1824ae482bb031903669df8063002a55542f680d90cf619a415d80f9ab9255e206cc7090dfa1654385867b0762181c304962d08b6269c0ef843f2aae2b3450d8b0915d601c40cb8dc681971bf433887090cf61c2c38186690dea567415d889b2c5a021413c40638bda063c00a80cb1392551403183f3036a37341aa89c92c46050c2f280050082102406c95f3079a06940df81f30f961e4ca5a804d2b5e54fc6bc4063803a1bf433c867b0e1602bc07c88e106e901460028041081249b4028818500c503e6aa283550bca0044af980d92a8a0cc407c957525ba38f20c7c0152aaa17b437e87090c0e1824065801d2a8a16fc04e89a707ae06360f180d12d42021c21c8590830b377c707416d800a3a4c6a88a511bed05ae33d8669057a515c5c44165800a37943068e4c82c7058c12882451bf9058e71e82431c1d056e3038a5714b2297cab5930314b5055e14782931a71054637e87090e06182c37a93b90f45014e02988e11c09041e1ad8106829700146a08de5146639320a3c60b289d036606c93ad048e378a029c053009a35aa0a1c0050896113473d4123838e07ca090c005081204a42a68db12aa5044670c8d76820f5514abc40f99bae06bc6a840d9a75a384206ad5c1000a0104008926d1d0d030e6a581bb1c8902f62f285cb0045028e03c80730a51025692c89ab06e61cbcba54091834a51a492e4071877a0f245794033871626aa00cc3f301220064303864700020f5c1ec8005081219c433c867b0c120fc43bb80330bb2075c0ed85d705e210fc09e80a3010a08f4533948d002a02541aa801d0b7602bc068848500e1028e37e870b25c500ce00083d90eee1d6c1f880910032181c32383cd07ae001420486fd0e0602f42b485d30afa16340d28443002a0d5400e81832eee20542e28485027a00cc235882f2c5a030cb5485bb012a08f4038c1e901fa571a019c005291a189c9458033058a00440bf80a303ce0fb440d94b500e2133a065c6fd0221028e71780a32a9502f6b5083d70dfa1c2c083409180321bf404840b98e621f5c2c392588147221426f8a4f2259007e39592588033007c00c40919f72000200fc73d0285006600080a306920f6400c80010e3a048200cc3f3012202e400080a306aa0d241a7801f07b2006438e8331019606fcbc487770eb61dac3b489f70e1e04f405e81db2c52035425488a5286636f46a48ba5059e0fb440e87f50f560c1c75580df09fe434a06ac5352db21ed41a184b5120651b418b86470b7628240de817d04fe1124aa440bd83ba58b405e40cb8002028c1ec89bd11221dda048c00107b2024439e8776812300041ec85c507e602e400080a300321c740a1875b0ed227dc06581bf0bb204f428f9433114a0354b1680cf1b7a2e9404882cf01b207d43d640d58db6179c52a40bd837a5b6437085f5065a05cc0e78ed9213a0a4440b40b9800202e40eb812311220002051c00100320f643bb83f10169007e00083d90e3a19fc00f83490242051a00fc019017a4e7433b867f0cde5ca400f8001028e12b40a586770cfe19bcb1696fb079a0fc40ee831f0cee19fc337939d00e658b405180f90dfe03520a5c001079a1c74b86947d2892494c1794147803202f49ce80730cee19fc3379729095258b4051801f0d02) (q (ReplayFast.packedGroup 6 0x2dc41f94088277023432a80c10d4e4b4c58a41238bca172c05940cd824606fc06641238036048c2f68557037e069425796550c75049e1e08a3d0db21b7cab341238036049c2aa85430caa001409188b123ae341cbbf942119a9049e0938655032a0bbc6524127832a102423886950b72219443387d1117650240dd93e482474e9467e4121832a5bbc62e411d8a8a0d7a06cc3c901b1046653d8aa326222a62088c8bd145a0eec5154109a7ca329207cd533033d03360668d0481b30f0456540d787c60f945d540cb98e60ef45ca401b8caa1dcc06c801b01ae2b1c3538325019503663b980f91546036407cc77301af035c00dc65500362b0c551877301b329ec0288ac480371dcc00d8d05165e03360ca8d2f194611c42dc886727fa232463992e727ee348c17a8bee8037006c58a801b0ee61a2468386a7019a316c1e08a3d07c6537c36c86df29fd0336a858f8719fa2df4611820b2d1e4c245e8863905ea33fa00dc773264e17b406c80cd0a661a243b98afd166246543538b05085e5444594860300362bc41e0874113fa199456f8ad104d21b0c18597a50e620bb407692bf0466059c01c401b8a662bf48ca8b052a222ca4301801b032203e49088ae715a20f1c08492af15bd006e30186a7125224b457e868901f22b9c45a82dd117214c429788790fa2260400d950b15a103363b9819505de06540668ca5032a03e461c83c70699043ea858b96803711c405b97e713c209c4136801b0921036606c8afd16621e9c58640d9832a0bbc06c8ca481832ccc35380c0820f1b0418580d327d903f6a8c955081f351241e680912a85033606683c1188603669118d1c81af179406ac3250165033634494df11624ae42dc85b708e21b743a38c4281972a9453e879d1535030e50e8a17144e014451440c1962e2c3c3ce8afe817f0f5c9fd40af97e20f7c63a40ad849e4d9a04fca6b07c2292a04ecafd09f62c12046c723161901b629d8f1880d71a9c3598a8a80d305c4091405f8776017a032c3bd0d8d018e35a8462809b05c402640538bde1482028c7e9268e4b1a026c1c9102d00f607f8d3e80531c5c377401d888e23ca00ac3c7067d00464fd8d3280131dac6a140078d2e1b9a002c009002a1c0c0038815194215a4ab2805b0886015c00880590096001c00280411b6e382c73a8e9102e209141fd8617019a1e0a004c009002a001c002804108120044035818b2be63a44227801d1b62365c2328305023255542b4808f1ba608f40148db7009e05c49aa81528053001c2be8e8c803b001c004806b031657cc7488015003a119406b803d000e007400495f31d220054014804d010a04ea026c00700d619a43058609043a086c0a48355129100f60088007000a102408c8a192aba5954b23808f1ba612fc6b9828b047a02b410b81c328860cc495582131be900a6003800508124aac0b5401d800e002403580071cfa57cc7488015000a181c09e8e8d11c6007427c84891a9a0484b2a8029181a2a1a00ec007003a3a42014c0070032518a00ec60710723264c068c9c802b002400385f11d1900260328007800e005400e805b00ae1bf43848b2b1942002200ec01d000e009401494b9002a001c03a807300ee01e433d870b003257641d589fe8053005400395650e1600a42a688fd0002006492580af013900a6003801500ea01cc03b80790cf600740008019273227fc06a401d91fa001a00ac00700b617b438486fd1656015c2fb8009aaae26c2003c007009a0304af4805300121c2c08383f5000f01343ab80c10052189caf98007003a182c00a821b011a02142e18528805300a4003801d2b7204f2014c54d0011005669e816d0295002600a80292b9e0024385803d06ba492c061403d87ea002200ac0090c1650a4014870b06c20054a5395db01b1005600e800701820052014c3f3001319ec33495f300a600a415f95cf0022014469e814b02ae018c0ab8df91b3e3554a138247001205dc0368bd68053014c1fb8053000e007437e86710052014406080be8053014caf980070cf61c2c33482bb06c258b400880292bb655d47268d9f1bb600f4a13967e805300a404f80ca80a71d5c026c01d000e005637e8671017d001e02695f3002a1c2c003811d00a60304af4862707ea0d6caba8e4d1bf2608499e8d5480a7047400a800701f20134af980fd021e57a42a6806900a6043ca2983312c46110c00280412aea0c2c0888e3c821f0bdc087411dabe6001c0348443002a014c07c801d0a9a013400280410e16182c000833101fa0d6cb1194292bd257646d5830b0223516c0b18d16800f03e402680150e16001c06095e901fa041a003c0f9009a005400e86790c1603f40889429000e57a2088c70b020d043e385835b2aea60840ad40fd87ea005207cc01d002a013407c83f506b903e6057870b06c203661fa80c39b122972057c70b0c160004ae7942906c101361f98015809a0054af980af0182189c3ab83f72b9234f40a5815700c635540dd8a36815f007400a804d2be61d5c2a680050812181c05780c301aa00046d59555036a0cc4923882f2b563934af18839192902be05780c3800a55d47148e831d12571c980817f11da3872031c607171260345c6404d802a153402683f72be6013400a801d0cf619a4ae482bb00c601a4313836d1a7a4c040a58157146e) (ReplayFast.packedGroup 6 0x1cc03b80790146052c49388cd122624dc5f4823d00c1052e2f2805311fa17440a540a38bca014c47e875b0146052e2f681888147014c012822100b6015449389130d4e1c8c0518911122e1d743ce88c7121e21e468785bf2d9a2aac204891f123a183c38987751269028e029875b11a10166120804480a70884497808d11f9009e39f8152804b0164106814b00e601e42938027004a028c2ea81a300a5028e02c820d01461a6c0a5871904425ad40e38927001e543a0a5c14b041b1dd402c414b80b2028c2e180a300b21a6c3c68221041a244c493807500ee01cc03c814b126e23f4bbf88c30bfe2434ac08916841b016447e8045041a028ca42825d00b1083602285e5004617e438d414b80b2052c3b7807300f2149c2ec807300f2084c293414b844224ba030c91f1222245c13a821f1219016602c85f30296088449a806100ea01dc0398079041a24dc3538059122e27ac4888513121e1e741148912841b1dcc02c414b80b223f409196b480c3016411088fd124e0184091c5d10245018611096b5124d0166110807500e601dc03c806100b2249c4ff978880b3018402c8027004a06a4bc4405980e601e42938061029613dc11088fd00ea016402a8077126a24dc48686890d4e0f043a081d10ff224220a5c22111fa553410985d3124e24d4486891712261a24ac0927717390186051807300f2149c27b822111fa1ddc030954d0d7e249c49a890902960834482425d8b86028a0d5c1970355088602a8057044237ba12dc0530bbd094602d805707aa4702125c38b10ad091e35388e6848b1a1cbe2424180b2015c3958a7882930b64463406180c2283c0a4423d8b9a153a09fc05b00aa04fc2ee404b883e1c94357847300961facbef8cfb10ca219c2d0859f10921a1445d84c90c324e9427f8501048a234c32241d3922e01540e98fb509fe26e20e9c05500b6015c0f681d3232508ce20891b484571c5467c42298b52071a110c1bf2411087e193872b25f1087634b87411495086e98c874a842f1aa4bdf42158e1a1c14019838b02ca0d7a014c52d0051084e02a805b0a9e33a4051420d879205da0dbc6b5101501c60db813d0eea29740228ae7184630dc03892c4836f297402281e715cd03ee43288c70f3616d2049cd0b1c7101fe36184c680a7054402985c300fe024c3b88a7b154629ac3268ac481271cec0db407f8e7606dc51240538e3201fc9dd80530ee21784299873b00320fc40ad80930bea28a4510873106e6088c8fd407f85ca014e3b885e1041a15e42d580530e321d6433786670e762a5407d4053841a1dc42f0857d2a0205441a5807f00a637bc512407f8b5616b403f9291280e284c554407f86961c6440895010e76054c3238a25082603d4542807f0841083638c95010a661cec9bf93bb0016056c85140fb81f61f6a0ddc865118e47f20dcd0bd037206ec7f08edb02b6042468842058de22c7a100c045149507f60bf97a283eb04bca0b41f182765c320f6c7cf1ead06060c08c5683bf43742f990d2839b065c4d9899b0dca1bb443396810cc6196c1d04111863a044200bc4450912208c00b401b8bd6006a0e3c057264907062b9800c836f054c0004189831202ca0dac27310c106ce0b785fc83570f04910826f2f220e7c4339840833f006486e419d87ae066e9fd815b1121032e1f183bb0f720e6445888c323e502561c58094813b0274065418f95422b0451185bd14d10636c138ac4831301141e98022830b0f0412d4111822228e2081c103098a0fba0bcc5eb02dd05de355831a82df170400d4139832a04e20b6c0a5288102e60ca819715e5001600280b882d700146144167800a1f5a0b2c00504c1058e002972882bb001465f415b800a26f20abc0052ef9054e0028422828300140a04151800a5e0a0a5c005251d052600292ca828f0014b144143800a21ba09dc0050399046600291f882130014a6440fb800a525a06cc00529790356002949081a3001440c40cd800a22a2063c00524d5031600285848187001434140c1800a1c3a00dc5f90b7e006a05fc3b523b50236c23804480e31954028c19505dd006e3b98071003602fc562805114da2afc19280c32dde0232028c325011a030455180510332298a05fc071017d006e002801b0aaa150c0389421017d03060618a2280a3014432a40bf958a609c32a80bf11864b1a05fc5ff02310236561865505de2a8a038c7730bda033400d85e50aae150c04680d500e102761e083c916a501c603880bf018101c603883b507820f1c9fd8ae280e301c404e80bf8e62002c2c8409d817e03ea038c409013a2c5c57f8ad315e602dc34c807104de5024364883c813b036406288b90fa210240d285e516b605240a183dd041e0bfc06896cf010a031c36582db23c60424a88809c8213036409d81088287001420480d9018a22e43e88b5b029222c48eb8109034a0cc40a184230e624fec2c8977707e6550431e8d71021618ac80f86cb1bb9050e5ad81492efe051a046d50b011903ee57e8ae7162a21ec58640c5a7ca2bf2046c01b0aaa150c06684090286011404680fb018a2b4a07dc04501f5023600280450212508404680c116b6057445c88b10fa2475c963814995f62b3c4a38b12828f2c2457b89471599050e2f280d51f0d04265808b331632042456a8695028503060608b2c8287))) (q (ReplayFast.packedGroup 6 0x92412690a1213a1e7c854401781563b6408280131baa056c823803b002e4d940a690b10106062c07980f121b20314121824d21420b8485440c5818a033e86984dd21b903162f3801d017b434427390dc802f02ac062911921a6033c86c85e708a2004c08f8dd502b6411c00b84e721a215ac2fa9304802f02ac00b90cd018a446486980cf21b2179c009812b006a3b640828dd502b6411c01d80f30282021c2ad801d017a434200bc0ab018a446486980cf21b2179c22880131db204146ea815b208e00ec244801702460504b01884a802f12fc27390d10ad6005a0a0c34b01564b940de83f1024b09348584123a1a64364228850f0a1612fc97280f31426290a067c0c5069617c400c40c58156437205ec0c52c1502ae00980ab0cfa033c0ad40ab869617d4136812501561b540ba83f12db206bc46e87bb0f8e02f40f983f30aed02f62f280191e5902ae05e834b00260fc4b6c8123017a0d2c009867d04da13d41f98577037a02ac0a086f10a82062c09285f52db223740e787c30f820cc43fb8045029a053c16282e905ce0c1c181828b113e54ec3aa877504e2030c09e801906f60a4499785071e49053e016983b29d1048e124824d04e21e7c0de40bd82e609e41a580bd04da033e0ed8b0a817b053c0f08019017a033c0914173802609e41a5834f2db20d5413882490cfa0cc40ad85f502e609b213cc013069655146364271835e3ba2136c1af1d9105ce0928173305d02e605c8b16820711140814265a5e2221a131c0831c2d097e39e801903360002060c72f06560302113c07b166a260a040c081158a2a341138ac3232a2a8a040c2271586098c54686a904be0204525826d153209c442285ff04c909c623786a90992107420f91d3157509b656184850b92175c51285c5154632f442291de8103020454c85c90bae04f45128aa3278632f442240818e6611bc354868b01022aec457841f0992211c421927f112a0e4c16386d281031c9c35c808110ca09969888aa284c7098c29987290ee6089c39e8a8d158604f49f18a4b04ca16540a9816900e228944b394d684cb089c3b98a8d027a2b0c2ce8cdf1545098e3b9813d2d0a2a3454c8abb2ae62202130d7371495089e3b881bb83762a3412f8ac5156a089c51b860108de1aa4551805301f65e1453542278e6a11bc354869d154603ec1138861156906ee1ec83db07a21dc41da8a8d08de1a2c5358a3700e22b1439c826f06fe027c1f18a2504c2074c55d8aa32e2606ea130cac500e223ec47b8a370d5206343ae88c51569089e23786a91092217411388ad1495097e27d8a8c8427336ca4491d3042608dc202969681f3278c07c422587c6001a0a8c2250fba0cf208cd5450b065252067c1ed07a5014e2b383d10ee21dd4a80826102a204642ef825f1a42542ca0791f503220a1c06792e7034604a44b280531541097e2b387750d4e04640a8826107a2540412f813d04c61a1c1328505190e2bf453d8195104909963538265190e20e464f94d512e10996353847126f203ec672885d2f89098e671879d1935097e3ba8119027a2c540f38aa2823309841e895010eea159c0df8875132a04f408c865511962a8c64780450a0a091c9e784b88233054413083d113c603e429a871923d2097c08c426187a21c6403b405380a6230a03bd1f50e5e01dc08c425f8e3e159c1e895010d5a1d74a0788c30322014e2ff805284bb0654abf4251956e5dfa125c52d079509064f3820c847b31045028c8e84671b0c18597aa845309f424080c2844f21743e8868b091e1b4c05882f727e10886a7d8372843f1cacbbb421382d24fd2066c6770cde0454066420d8d6a608a0f6c5ed0bf217dc0d9419d8e7a06720bcc05901a90096012817883a7009421941b3804a06ca00dc025003505be012816e81f3009407c41c7804a10920b5c02502d50626012822682bb00941c7414b804a24ea0a3c025142904fe012815c8277009428b4091804a2132047c0250a4501e6012851c80ef00944a24075804a24e2039c02512450186012890a80b700944834059804a130a01cc0250071015e012808e80ab04ec0484053aafe16e42388c8680971cacafd8b050e7a0114aa696850ee6611c39596f101a2474418f838b001a04f4bbb981113220d7c0a385450f1e147c1918d910cc10096025877100a626c402b805500b6009403084ed1349015e025877500b2015c5004059a67e230c2ff80592fbe26e202cc04b0eea015e029807500f204f42d9814a8097015402d802500c213b4029822111fa01d4039807700f204fc02580570166244449a893713d6245a02bc05304420154030805700b206240f2891280b323f4110805500b6009403084ed00b224420c4c13f17d20884025813d00c2009402d80550312247c20f8d01236a13ec2df890e80973584025818980b223f20a5c061004a016c02a805709fe08cc0f6404b80a635845f4805500b6009403084ed0442244c4888935123e012c0e9413f827e17943bb88fd04420164493413f91fa0884493804500a60904059406191fa0184125804480c304fc3b88060827f04fc030c05300c2177a09fc76b029601840298025027e17120a5c0530442018409e8927122600941c1800d04a21dac282813f121d018647e80610147011409180bd0bda1c6a030d20900a6009411088fd00ea) (q (ReplayFast.packedGroup 6 0x252a017caa3001719543ba813d0e76040403883d90272019409d802f00a605040a780b7303a1a7446388c929ca1e2c20780df0a0a2174a77863719fa091467f863f137e1a9cbde824f05161cd42f481eb03d207f42ce80ad280a1ea4bda8723013632d441886bb044608a4318800b0862512401c414f991e073462040b7805e019432a8775027a607420786550eea04f401785050276040403883d901be2df405b83bd1e0e591c8b8402f80ca04e408080710caa1cec029814f005e2c5441281531619053e029813b0caa0194353810100e21dd409e873b02a2053c345850508e21e7420780fb258e1f4442e86e50dc65f4cbde8623130202c417b8269241a054c5b9415182760194080807107b219543ba813d0e76037c64783e10d1614145e8838b017a069c6708246829f08f4c238c868277040409d80708283262c0e689ba80cb040403880650277170ca4240658ee2159c63a8065032e341a032c6550eea04f43b88ca50a0a1a2c2b38c7502722cc4080807107b21cec032984719e204ec34e8d1d028218045f886ab04e6277c68341419a3a195409e8ca50a0a02f469282330c8e147c588413b994a2e5c1de80b7216e591c76840658ee232943b88d0708e2159c63a873902722cc4080807107b2195439d93fb308e0a540948cf103524c4403280a510ca2e5c34e912502ae34745f886a3036904e63b88775037e014c0d2802f020201c41ec873b04b606fc0dc41018eea04f419880450002014c01781a521ba1d5c85e83b903ce2bc206fc05318b5036e2d481b28137040406f80db0592026c430412b856604f2037ca7301022a82027c7270e7a474c11c94892e160dcc0279703018e01ba090c25704a60d6a03cc13b00f22b040408a7e815304843ba804500e204840958af1034a2cbc05483dd03da0612095c053165e1c541e38389279a549c58288b1161a475cbd08123a5ce2ca2054cb2f279a22c495c87150152542c578412180e201140008121165e1c541e383892a4e49f49738b05161a261c594412180a606940178af121ba0ee43ab90bc823f11c4282848b01f5044e194976c8223440c87d833922ad03ce0f6877681e348dc9b2812b075903aea998e6e81af52143bb40bf82d25414022409794d60efc561403d954602fc56280e52eca02fc56280d700e21c542df813d146e47dc45c88b110924ae432a803d01d62a34b378a98807b11cc27f8a3b1166546c35485b9099a025c0bf803c81d7035c03891f711624ae4072957f03224abc55a968f149503962e18ac3017e2b1453580eb146e1a5c1df80e5153213cc54640e581ca2894b9b8a4b14762a32075ca6b017e28dc0728a252a9a2b12072c26f077e066491083b3073e219c36f88bb1181033e45892b9076502fe06b80cf146e02fc5258aa314d64abc0c882ef0ca902fe55186b50d2e4a1c0c88a6b01ca1b6405f86d081cb549c9f08a99116226a48eb93f71449035e2e18ac2819f170c56180cf01ae27c451280cf0722170c0728111077e611c54c95270e262e22072c0e5153203ac45891d7041a4b9c52597f703a62a22075d42329be28d2072c7230739035e5178a83077e0874a1188b123ae1ee4512823725ce2a7a067c5c30d66033c51783bf044a08743688a250e421c8c54f81d31525033e1c897f9071227c454c8111308e2892066ca7d01022afa016c3d70059031639e819a8187005c1cb40bd863e084a05cc04501c901a607f8068815f11eca7140ab8cfe0332001c171000502a61e0865681235fdc04840a1aa6647a4064405d8caa280c6398d2319de333413a8d04809f1bc40d0404d81ae02ba017c02f0272064c62d403b802e375453a8d75038619fc339873f07e639741788e27059e2b5c0cb8ad8802f013400b81090076013c1f88d62809f005c02681092c5a00ec1eb95451af5013600b962d00760f5c022403b802e58b453a8109008a00b6019838b1005007609080b8802f02ac0098017008a0d2c1a790b102fa0d5484e82491db2041419881bf070220043e581f30bca067a00bc0ab002637540ad90471db20d2c00b833106aa0d3c84e90b1005a0074026803b037901361709202803b00b405580130696005c1a790b106aa427412483311baa056c8238ed9003a43640b2803b2152044c12a82e10e5e582201dc291009a4312016c0ab00260d2c00b834f21620d5484e83311db237540ad904702e2013c850805d21b2059401680cf0076112c2a890cc80770924082803b24dd00b60fb9047049204140b8804f0142434c016844508964344866857f270d028623285fb0c65017682390a104923b640828171009e00ec00e805d21a604549a182c5047e1e5c3c1844101e64d0c01880a9014e028202ec1f704921144016c151109e0b1490190a8803b3b640829047097e055405e401781563b64082834b002637540ad90470076005c018802d0152029c9b2814d2162022c0c590d901e201740628dd502b6411c0b8804f01d6028486985e7046200742b4843721a102860278dd50c66179400e90d1058610e42b497990c4249b4061844d296e433202ec01301560d2c00b802d26ca42c4078814d03164364041808b1db204146ea815b208e05c401d811f037a048c07582c505d217d4050909d052201742f285e70c66434a091ced9020a00ec062411f85c2031407b40f18486) (ReplayFast.packedGroup 6 0x8940038015013e023412880bc80bb049401b8a4517e100de3b9805d00f600dc0008a4a806f0174092807b00e20f1475988b910f2474401b89e117bd01ee092872b02d62eac52581ab17a10176395828b05f2017403d816b013a025a03dc071076e0f140b8405d8ee60174063807100f608241059685000204f40708983112e4adc8fb817c81c301c430a826b0d560be434686372dfa088c0bf8eb311721f8c7cc885d05320b5c36997bd025a0994070407b8ee60174063807105f204f4346822700f618dc3ef87e30fca5bf43f388b91142088c30291f7042e05c40b983df2a9a0052063d6850d721cac39e828b19b60704317838b05f204f40198f7100320fcc2a2817f229a179c0bb405d8e56031cbbb805d132254aa063c0c705f21dcc09e868d00e205c4b478eb3117221744c182170e561dcc66095fb000255ca0b8c77302ae05fc0228001002a4aa494e96af07e64d7c04d40c78ee604f41c8805d00e2031c0b3801507be53b4406885d033a260a0b3c04502fd031e17c868d10aa5a3c1f388b9002a2174aa682171981017617c872b0ee604f439e871d07163ee40b39777018e26440198f71042a060c0ad8533136a15140df805d02ee13dc1f9943280bb01740bf40bd953205c405e954d195a0114068852b19aa54740e84171961a05c432a81df039e33c20efc42703ce2c320edc3af0925049e3538126839f014466a40bd82e233c405e8c5103a222c495c982919a902f60228171017a230c95b81ce817b1cfc67892e719ca076c05e8bc483b71ad43ae871f02d507460b881cfa74a338a0e4d05d039244fa00ac0150ca907360d6935f2509070e05981bb8bca01020dcc01700ce004a0dbc0d1008106d62f294f9016506c66ec81b8835b0a049d1406d837e01b40ad82d280cf06fc0ad806681e754a4061400b801603ca04bc00b012d0176005805c803b002c00e40cd8016033204ec00b0139069e00587c48343002c402419f8016227a059c00b0165067600585708337002c1ab4197801629ba0a5c00b0295064600596ee8317002c50141858016281a0bfc00b158505f60058d1a82eb002c5ca4173801633320b8c00b19dd05960058b2e82af002c639415580162a920a8c00b151d053e0058d048283002c563412580162fba091c00b1a5d047e00583dc820b0e540df887f02b604149fd91db10fe12bc0df8109072a056c107811180161422082d177038a42f2081c46929560fda07fc00b0b8a16a40b740c380161712034c0a5007704a40d140378d821ae45f2401b82220cca001c5cb006e2c540018191006e041408f4003801600dc2f8801b0b9615a42f2813b00060ed40d880c31a6643640ad817f208e4bcc03440038016172c00d80370be617c42f2803b001615a42e5801b0be217cc01b80ff021a179459e81230006040c86c4123802e411c7aa907503e60fcc3e3905d20fa1e9444e400388a22cf408680170bca048c7b290bb00d20fcc1f88003024a42a2091c10d0bca040a07fc13b002e17940ef91c11f6620840bf80ff02b6422c081d6751a8900ee09d80170ad216340ad86a11042111408181ad206a00ec7a04103888a43647b2803b82fe168c0818858806f002c01b801b002e002c01b801b0b9600ec033812302b6050201bc00b0b9623e400d8037028a04bc0ad978f263e072c09140378016172c00d85c70c3e5174bc78129263e072401b41238276052430f815b0245052609d80671eca056c171414183962e0a09dc8f9007504e600b806682470514601411f8016172c59741058b92171c2e58105248a0bbc43388bb274a172c5914105960e11cc2dc886711764e945934101a9ba22e442e88490d1213fca8f88ad0dd2209a07dca7101022a2a072c001255102e605c81ef174902e679485e703fd0126b4981a3025e012202fc05f0ca902a60cc88ab1162537436e86df27e616da027c04f2de1017e0408a7a80535ac411040158152289400a8001005200640624015802a00a60548040802b02a409e800b165e289400a8ad1284a22e442e872b2de257ec0144015815204f40058b2f144a1a24494892d23a2012cb78950b033a1a8c27f8adf15e202e4038821b063209cc0e88ed308aa07ac0f4805f255a0052054c0a90eea2cba054c0a90e262c92054c0e5144a1dcc5988f8701510396512877316622bc41e0984f1162475c05487730d122bc45988a2507821d0456f8aed024502a60548b1481bf0f940a481b681af06549ac957e816f0f044b6849281631b0426340ad815a24ac365915f039241b2056d0550392449a04dd14103963e0a029d6a127f501060058776805f002c01e85c480531a3456f829b1609002e0058aa3008200bc029800b0caa1dc4535809f07c6289404d898f005228da04dc6a714f611c40dd93792fee2a62014c00b0ee21dd402980410caa00bc04f8a6b07c62894346826f0e320a2c07280d700522a340328abb03a652248e996992e061b5c96d40658e6e231c973402980e229acbfb823715322aec0148ab48083002c3b88ac4805f1dc40058ac500a6002c0178aa3001601044c78a7a80831954c0e88c323de002c4cb8a7b01ca5212017c6550d4e1dd409e868b0a0a00bc4cd811f08e24f5c3d9886710820104227937901f6123c2da85e910ba02c4374810502fe5ef44c082f7049e09a41469405241a)))) (q (q (ReplayFast.packedGroup 6 0x6c1f8866a80374604213801b09fe195200dc7290eda1b04b37801b0ee600ac01e813c80574d7c0158b04807b59bc394876d0d820dbcb3780992d0a040c8c081bf231204342a68ba72032463489d89a1049e114c0468ef480573e4c0e591768037006c0f081690036078c015803d1c9e01ea01ec01b03c25a14b78872b2a8a5ddc4c8803280571cac9b5401b820a0052004c01b0ee6553401e953301f2278c018802b0092030c0178059028e14d420b8313182a04fc03e86f90d7212f421e876b001237cc0794049807a278c07c9533003655343b9804900b2018408d948d00fa1c349b1865c80c300f4a9989e30092016407c8031082e5f841c24049807a278c00d954d0ee6147c095872b2a6605ac038804926ca02ea024d17f205e0cd419c9559221900ae01e89e301f254cc00d8773027a55342eb97372e7e236c29c815f07ea19d4038814d00fa01843c7931d00e6596c015804880c3030c017809d00e500f600d954d009e175cb9b836e8037006c03b804e8037010400d80a901f2278c01580ff0a6a54cc1fa85a90b9606cc01e83fd24aa16442c992c306b6046201ec535085e5f2c059402b806254e4a99803d10e2016420b809d096a12ecaa7866f0b5201841d5401b815203e40189539003600ac01e8417096a17ec020402b803603e429a8031015e292c187830d259a4d8c37c8a650082002c2d8802a815f02a41628a37000e195200dc9e32a6602a41fa80af03da47a45dc92c3003502ce102855f0286053200dc01b29c205aa00dc071029a006a057c02f031102a6020852529f2013a04fc59905a102762998429015d024638a810080fb258caa7407b841e013a035cdd9035e354a02fc1d503e901260958b4e80432b140108003017a028c598809d02464e9468e402180d607b456285e50246341c0288b31032a3e1ca8581a70caa01ec0cd80fd0d12024466780d723d21b0c02f80bd07e60fc403e8731098e2f7401080488123001c087406b83da02445628003017a19540358b31024631d41e094df013b22c495c825d1a0d02460358b31158a069403dc017095d01ae0da8ac480bf0c3c073807e80b7097c8e84051935202ca027c02d153100860c381d526f604bcb1c921d26a6512c089805b17b234dc02b822d004100b60278ac500f61c8c535802d14960f8435a8779118e3e64048805107ae0e2c0f683f705ee394411197770e5e191cab991a080a31c8c535802d149601c408887d8805b05fc5358091005a0c2c032805100e100b60488a6b00be0f8c51297a700d65d740168071063205fc1dd8715013a2ae41258aa0813b1c8c558402d84ee0c2c1eb802d0819017e0488a6b07c62894bd3805e812305fc03d809d146e02a45358cbb077e1c8c027818f012201ac04f40a9813a29ac39186a7013f0efc3684091949603bc2e796ab03ca011c0978090813b013c562407b8082013e213865500f62894535817f009e292c0548aa2809f01ec2f285690b4a01ec53581a502fe02743608a250e7a013c04f409d834a28942f2856914d6030c5518a7b13b602742fa409f8bca11e406a802f2ae6191c86f8199154502761da83bb00a601c203dd54d151a19545518773027a05fc03d87131569025e017917480f71a24a91810104c22a6203bd4f9008101961cc88c30776511442f91f2804f542c013404d80ca005403b802700ca01eca858015009a027c04b8c751a3a1c4c05b409780ca005403d80272a16013404e809f01ba025a04fc00b0082005404e950b05fa0bec355818b030a048c0ab8193013e01c41c5886d02fa081c06380bd1016090446386df10f21844365863f068a45ac2f99164818f055c0c98003034a431a04fc3b9018d0276344868702f901ee03280272a1604943448015175601ec0938bf080f7005403bc77320150196013804505ee01461eb803787160fda013c00702ea2cdc3448a3700a22e5c01b801500ca009c0224037800e01445cb8175006e28da028c051027a001c51b80770e5605ac02281e7002901de0038a3702ea1a2459b809d16a61d2c0ed88b1002a4ae4aa68b692fba12e2028c77300a1019604e874116a501460038b970bca28dc04a8007146e05d400a803780a212e2003c0370516001c17c806500ee048c1e4807b0bca025400a809f01be0fcc012800303925a8447896c704c6589a06fc025000644e45dc83f50022495cb5088bf01ea0dcc39780eb2476048411d409f851600dc032807b00ee048c1e4800705f207b48c481ed0bca025400a83f3013658b40de806911e101de0328007006e0a2c3468077013a027c3a080410bca025400a80c78b7a053a04fc06500ee00dc0ab807b0bca025400a809780a2316a04ac08d016501ee01b804080ef00dc0208007006e019401380710786011400a83e500ee02f417c800322820fcc8bb4077808a00541f2807104d60be434680df0e465a543be879502e618dc11194770339009e01381c31f0d0196003826b0d5600dc346807b012e05fc65d8a6b135202f40c6809f00e21c749cc9543079a01dc33b828515462aec02080950f3a01940eb81d514f65b6c546409f82fe1a341154097806e2b1203dcac5002a05fc65d969500e201767c38a6a800f292c01b80071756017445891d717e21a9c092807b002a01445e8407b93523e1405e4007806e2fc435381250722) (q (ReplayFast.packedGroup 6 0x47a4957873f02b604a40d180a507e6001e9e78045002a003403f80270ef5001632a8005001a013c39e8153000d00160048007000a00e2004c005009e001c1e68009006d00160039847000e017402085a9000e179400a856907222b140d283e3003617cc4cc88c70d0a00d4525838b0e622bb4bbb80051576184c1118e5b1c62395c47d861b021a060201acac504e60f8c4cc88c323de00d44498aa2806b05fc56283e31332230c95b86df29b9001e007950b146e001c007800d158a003c0bf80710d4e0a0401a8eb31162475c45c885d032e07e49738aba807f00340204035801e01c40bf950b078a28da017d4c310b65a1a015c1a5003700ac00d81ed1d1d00ae00a84af002a00ac0ad8035003500ae084802f0056006c00a85a9001e05bc00987730caa29ac56286a727f60ed401685bd145e08940aa402b805600fc01783272a16010c2c4858f0676050c053819f076100fe01780db003500be017802a806b07b4101402f808e00bc007801b002a06ccb5e96ad020a43d490892af006a04cc01f8be3300a021406082190a960fc45598070808f00bc00784db008500be0178109002600e67c3804e805f07b400dc015095e00bc015804702b6006a017c02f008e013c0a9800e805f005425791db005a00ac023815b021218ec09e802f21ea4abc01c80ab1aca1e3a023c73f1abe2a746ec40398cee1a0401c93a280870c9c942803f8cee1a040d68281007302ac27540318ef60b4a016c3d7079e003a015c39503c2005200dc1090c75003e00781a5003500763b980188037003c00a801d003621fc08484ae8037003c00d802b004a04ec00e800f0212006c0158025002a37bcaa28b83004300540e58148803b007400d800f004204ec03580250031008600d800f002a008431d95450729008600d801d00420062015c01b00320072010c00f002a006c01281b8803b007400d800f002a03d408295451a6607b4000401d80360ed40078015003a06c40108000804f178400185e28043006c0078015003a0ed40d88025069634cc53a810900cd007600a8193032a00741e38bf68037195400d8071009e003c00a80270b92008453583e300ca05fa013c04f00e229ac007802b0e62009a015c01514960f9c0bf4027809e006c2d4800f0ee600ac2c885390e0a14ac2c9816124aa5d6c0d288770366009c9978a6b002a041408f83f102260dd401c80d9045a03b403c974d00dd00ae02785a90366009c08a8459005613640ae9745285e0de49a1402b809e16a40d9845902c2009c08a84d9067603dc02b8031014e01d4117913c804f013c2d4816f034a127c00a401b80e229ac027800f002a006c01383bb01963acc1f388b114964ae490c83b3154e1ca49f14027801e005453581a50322055401384870281009e535804f0e524f8c52583df218d006e0078a6b00e200b401581a5027a29ac02780150036174c07a857d007e009c04b802f038a42ea01fc1a514d600540c8815102aa42d424681cb0d5211cc01f84cc805b04f45358071009e003c00a83b5023e006c2e98027032205440aa802d007f325c422402d88e613fc3548c35080e041c525402781021cf475983e7117222c45258849257248643b186c10766034c5418a730d52035423684068037005400d970102822a9c91080cf1d65006e18c80cb03220e6a007c04500e2013c5358027076a006c01685d50b9604f432a803f001e292a01fc31900c605045488091154d003e0138045009e1cc40b4802d023e195400d882b009e074c39881690b96003c2ea808107e60a2c37c87070e1a0ca4195809f007e010c04380e30872011c0ee40438cce013c0e982c50e6205a42e5800f246a010c07482e9011e1edc214815c8087013c2e5813d0baa06fc0ee81f102b2030c05c403f84ee0bb40bc822314fe47ec53b402d808a013c013816903c2612428d85a905c9006e1da801a804f00fc0168045009e0024013813d0b5205a42b6403f805a011402785cb027a0024013402d808a0442015c3bb02fd009e0138045005a013c0df913b021638cc0b49076804f011402785d7037500360158773004e292c006954301c9003601580270caa00341e78007166d00363958773001a00ac0138a4b2d5e1cfc00c80010e3a0152015d1e90e561b0400683f307e202c49578bdd0422017c444400d8ee6195402186c12d824f3cb9b8045001a00ac05880e903b24b34908940b076a00bc37c814b17f200fa015c3f30055010e013872b02d6080201fc6552a9a0114b9f806f019a03ec0d0808109e6321a013c03f004e0fcc8ed403f804e0fcc0158baf004e0fd4133403d8b0204c2015c0092eca0112013c65500560b14013402b8ee60b143958655005606fc01e80431026386c9af85d32f1e003409a813702863054000803e808700f401581bf058a1cac2b787652a264d7a01ec02b058a00f40df8327253a073404d403d8e5600ac0df80590112583c0a1876b0e7e056c3b982c50caa016ca85803d071a01c4021883b007e094c02440598ed600ac0df873f02b61dcc162872b0caa016ca85976500e200f41f88043007e2be4024c3370396364a01fc13d005e00fca19403da3ea045c8ed402b80560054bb28773027a553432a8689008a01c4a6b88b910ba085c546402b82ca5d940b3401bae6e175cb3781692a7a0784ba4816d010a) (ReplayFast.packedGroup 4 0x117a004c009037e3e1ca8580072a6e0dcc32a81ed001a00bc0148259004d00be002873f021201a498f402985a6204c01e85f30d96024a013c0050c96193c70b808b24764c7a006c37307e609540504009837e00240a2873f02b6001400381ed263d00260df8f87000e1cfc002800100be05140364007807e00347c38009000d00461e68038801b179400680510009001e0038005008a006c00a81ed002200c40a29545233100460028045003657f401d400980123e1ca8585f10be619540f685e5000e00140018027005200bcaa28bbb00220fda017c005005e03c491d8089014100be00a817b2bfa187a014d50b004e00147c38015000e0fcc1f8802f005257f40268812805f0014aa293df011602240418e170ca2253a014c0051f0e001ca9b802f0052253a017c0152476022c04480830c9e4dbc056803d005e2622013c005002a001c39f96ad21ea476c3378677050e0fc40138163002600d60ad80c9307637ba013d0f50cde001400381c72bfa0082004c655001a028c0044007a55e00140068043000e009c01f802523d20c9c01a83f300fe017c2f894951055001e01f91e903da0fcc00292af2a16010c39f8037007646640ad800680770294002803b2331010e9e78039808a001201bd3cf000a0114b168145000d00d69e78005008a))) (q (ReplayFast.packedGroup 3 0x6940098b832c5a0082005c019001617c40d28017034a1bfc37d800f0e3a00546f7815b0ac100360048015000200aa004c00d001200441f880bf00461794022831f005a006c013804123a2034410f86410239009e2f2804123a2034405a85470645006eb168660801b00441f880bf0046179400c400980220fc405f80230bca19540048045037e006402080d10e56545ca52804b0186147c11a8d00801301140618017014a06a409b81b6800f003c0228015000306fc7c38009003600140008009037e006c01290f5050e476c00383f1000a4abcb5681bf0e7e00d45c14009807e06fc7c38009246e001400383f103da) (q (ReplayFast.packedGroup 2 0x42f28773012a3e1c01580010bca1dcc04a8f87001207b40018053034a04e400a40018012002c00a8001001e0314020400b801201141c593fb00660fdc005804101a2007c10f854503ae07eca14834a801700cc02091d10c82087a004c00d003a002400a8001001e0c7c016800b1056006401280032d42) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39181 : (runProg 6 (evenMask 217) (s39181,get4 s39181 0) p39181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h60 h64 h78 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39181 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,(R Z7114 u46 46),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4720 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5339,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6414 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z167 68),Z3787,(R Z7263 u95 95),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z4850 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z5661,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),(R Z6662 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4046 u78 78),Z7525,(R u4 Z340 4)⟩,⟨Z1198,Z5001,Z1198,Z1198⟩,⟨Z2039,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z2039,Z2039⟩,⟨(R u121 Z2938 121),Z6833,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4374,(R Z7756 u47 47),(R u4 Z566 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5171 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7141 u46 46) u95 95),(R u65 Z22 65)⟩,⟨(R Z916 u114 114),(R Z4746 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1787,(R (R Z5393 u109 109) u120 120),Z1787,Z1787⟩,⟨Z2645,Z6471,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z207 65),Z3832,(R Z7328 u46 46),(R u65 Z207 65)⟩,⟨Z1107,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1107,Z1107⟩,⟨Z1962,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1962,Z1962⟩,⟨(R (R Z2805 u114 114) u120 120),Z6726,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4105 u120 120),(R Z7615 u47 47),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5042 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2078,Z2078⟩,⟨(R u57 Z3010 57),(R Z6865 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4539 u120 120),(R (R Z7792 u46 46) u95 95),(R Z646 u78 78)⟩,⟨Z1473,(R (R Z5205 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2249,Z6164,Z2249,Z2249⟩,⟨Z3376,(R (R Z7006 u47 47) u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,Z7178,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4776 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R (R Z5529 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2679,Z6545,Z2679,Z2679⟩⟩,⟨⟨Z257,Z3881,(R Z7364 u95 95),Z257⟩,⟨Z1127,(R (R Z4900 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1978,(R (R (R Z5740 u60 60) u114 114) u124 124),Z1978,Z1978⟩,⟨(R u117 Z2847 117),Z6746,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4163,(R (R Z7657 u47 47) u95 95),(R Z462 u42 42)⟩,⟨Z1313,Z5079,Z1313,Z1313⟩,⟨(R u106 Z2166 106),Z5990,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3158,(R Z6897 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z706 16),(R (R (R Z4640 u60 60) u109 109) u124 124),(R Z7833 u46 46),(R u16 Z706 16)⟩,⟨Z1510,(R Z5277 u109 109),Z1510,Z1510⟩,⟨(R u106 Z2386 106),Z6246,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3427,(R Z7034 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,Z7236,(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4798 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R (R Z5569 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6593 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,(R Z3987 u78 78),(R Z7395 u47 47),Z310⟩,⟨Z1161,Z4935,Z1161,Z1161⟩,⟨Z2014,(R (R Z5803 u114 114) u120 120),Z2014,Z2014⟩,⟨(R u57 Z2919 57),Z6795,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4244 u60 60) u124 124),Z7706,(R u91 Z529 91)⟩,⟨Z1339,Z5137,Z1339,Z1339⟩,⟨(R u106 Z2185 106),Z6054,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6926,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z4676 u114 114),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1568,(R Z5301 u114 114),Z1568,Z1568⟩,⟨(R Z2451 u109 109),Z6354,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3530,(R Z7065 u47 47),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7122,(R u1 Z9 1)⟩,⟨Z875,(R (R Z4726 u60 60) u124 124),Z875,Z875⟩,⟨Z1712,(R Z5365 u109 109),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6430,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3799,(R Z7275 u47 47),(R u68 Z171 68)⟩,⟨Z1070,(R Z4854 u78 78),Z1070,Z1070⟩,⟨Z1937,Z5678,Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6682,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4056,(R Z7537 u95 95),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R Z5021 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2050,(R Z5837 u109 109),Z2050,Z2050⟩,⟨(R u121 Z2942 121),Z6842,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4406 u120 120),(R (R Z7763 u46 46) u47 47),(R u68 Z586 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5180 u60 60) u114 114) u124 124),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨Z3335,Z6986,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7150,(R u65 Z26 65)⟩,⟨(R Z941 u27 27),(R Z4750 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1793,(R (R Z5400 u60 60) u124 124),Z1793,Z1793⟩,⟨Z2649,Z6486,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R Z7339 u46 46),(R u65 Z214 65)⟩,⟨Z1114,(R (R Z4883 u78 78) u114 114),Z1114,Z1114⟩,⟨Z1966,(R Z5717 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2809 53),Z6731,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4109 u60 60) u124 124),(R Z7639 u46 46),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5048 u60 60) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2082 u120 120),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3037 121),(R Z6874 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4550,Z7801,(R (R Z650 u78 78) u109 109)⟩,⟨Z1490,(R Z5231 u120 120),Z1490,Z1490⟩,⟨(R u106 Z2269 106),Z6190,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3385,(R Z7013 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R Z7185 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4780 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5540,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6556 u46 46),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3885,(R Z7368 u95 95),(R Z275 u78 78)⟩,⟨Z1132,Z4905,Z1132,Z1132⟩,⟨(R Z1998 u47 47),(R Z5748 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2871,(R Z6760 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4178 u60 60) u124 124),(R Z7675 u47 47),(R u106 Z476 106)⟩,⟨Z1320,(R (R Z5085 u60 60) u124 124),Z1320,Z1320⟩,⟨(R u106 Z2173 106),Z6006,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6905,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z711 16),Z4656,(R Z7838 u46 46),(R u16 Z711 16)⟩,⟨Z1520,Z5284,Z1520,Z1520⟩,⟨Z2433,Z6262,Z2433,Z2433⟩,⟨Z3470,(R Z7044 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,Z7243,(R u4 Z154 4)⟩,⟨Z1023,(R (R Z4822 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5576 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6610,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z321,(R Z4014 u78 78),Z7502,Z321⟩,⟨Z1174,Z4950,Z1174,Z1174⟩,⟨Z2023,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2023,Z2023⟩,⟨(R u57 Z2926 57),(R Z6802 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4271,Z7721,(R u91 Z538 91)⟩,⟨(R u91 Z1375 91),(R (R Z5145 u60 60) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R u128 Z3243 128),Z6930,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u16 Z771 16),(R (R (R Z4684 u60 60) u114 114) u124 124),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R (R Z5307 u60 60) u120 120) u124 124),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6370,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3538,Z7085,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7128 u95 95),(R u1 Z13 1)⟩,⟨Z888,Z4732,Z888,Z888⟩,⟨(R Z1738 u42 42),Z5371,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2582,Z6450,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3809,(R Z7283 u46 46),Z175⟩,⟨Z1088,(R Z4858 u78 78),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R Z5685 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6694 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4080,Z7555,(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R Z5029 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2057,(R (R Z5850 u60 60) u124 124),Z2057,Z2057⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨Z599,Z4478,(R (R Z7773 u47 47) u95 95),Z599⟩,⟨Z1447,(R Z5188 u120 120),Z1447,Z1447⟩,⟨Z2236,Z6145,Z2236,Z2236⟩,⟨Z3352,(R Z6997 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7160 u47 47),(R u65 Z30 65)⟩,⟨(R u91 Z952 91),(R Z4761 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1803,(R (R Z5409 u60 60) u124 124),Z1803,Z1803⟩,⟨Z2662,(R Z6500 u95 95),Z2662,Z2662⟩⟩,⟨⟨Z228,Z3873,(R Z7349 u46 46),Z228⟩,⟨Z1119,(R Z4887 u78 78),Z1119,Z1119⟩,⟨Z1970,Z5724,Z1970,Z1970⟩,⟨(R u53 Z2819 53),Z6737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4114,Z7644,(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5055 u60 60) u124 124),Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6884,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4612 u60 60) u124 124),Z7810,(R u16 Z655 16)⟩,⟨Z1498,(R Z5250 u109 109),Z1498,Z1498⟩,⟨(R u106 Z2281 106),Z6206,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3413,Z7020,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,Z7205,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4788 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R (R Z5556 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6573 u95 95),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3954,(R Z7379 u46 46),(R Z280 u78 78)⟩,⟨Z1143,(R (R Z4918 u60 60) u124 124),Z1143,Z1143⟩,⟨(R Z2003 u47 47),Z5752,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2882,Z6769,Z2882,Z2882⟩⟩,⟨⟨(R Z514 u27 27),Z4218,(R Z7683 u46 46),(R Z514 u27 27)⟩,⟨Z1328,Z5108,Z1328,Z1328⟩,⟨(R u106 Z2177 106),(R Z6018 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z3197 128),Z6911,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z719,(R (R Z4662 u60 60) u124 124),Z719,Z719⟩,⟨(R u96 Z1530 96),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2437,Z6274,Z2437,Z2437⟩,⟨Z3489,Z7051,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,Z7249,(R u4 Z158 4)⟩,⟨(R u53 Z1033 53),(R Z4838 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),(R Z5583 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6630,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z328,(R Z4031 u78 78),Z7510,Z328⟩,⟨(R Z1179 u95 95),(R (R Z4976 u60 60) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2027,(R (R Z5815 u60 60) u124 124),Z2027,Z2027⟩,⟨(R u121 Z2930 121),(R Z6814 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4291 u114 114),(R Z7735 u95 95),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1387 91),(R Z5161 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6953,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R u16 Z781 16) u32 32),(R (R Z4697 u60 60) u124 124),(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5311 u60 60) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2486 128),Z6379,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3546,Z7093,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R Z7134 u47 47),(R u1 Z17 1)⟩,⟨Z911,(R Z4740 u78 78),Z911,Z911⟩,⟨(R u106 Z1749 106),Z5388,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2634,Z6462,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z187 1),Z3828,Z7309,(R u1 Z187 1)⟩,⟨Z1100,(R (R (R Z4873 u60 60) u78 78) u124 124),Z1100,Z1100⟩,⟨Z1954,(R (R Z5694 u114 114) u120 120),Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z6718,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4095,Z7568,(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5035 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2065,(R (R Z5859 u114 114) u120 120),Z2065,Z2065⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6853 u47 47) u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z615,Z4510,(R (R Z7784 u47 47) u95 95),Z615⟩,⟨Z1469,Z5192,Z1469,Z1469⟩,⟨Z2240,(R Z6154 u46 46),Z2240,Z2240⟩,⟨Z3359,(R Z7002 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R (R Z7167 u46 46) u47 47),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z4766 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,(R (R Z5416 u60 60) u124 124),Z1814,Z1814⟩,⟨Z2667,Z6514,Z2667,Z2667⟩⟩,⟨⟨Z249,Z3877,Z7357,Z249⟩,⟨Z1123,(R (R Z4894 u78 78) u120 120),Z1123,Z1123⟩,⟨Z1974,(R Z5731 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2843 117),Z6742,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,Z4120,(R Z7648 u46 46),Z436⟩,⟨Z1305,Z5071,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6892 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 Z664 16),(R (R Z4636 u109 109) u120 120),(R Z7823 u46 46),(R u16 Z664 16)⟩,⟨Z1506,Z5261,Z1506,Z1506⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6222 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3420,(R Z7028 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R Z7229 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4794 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R Z6582 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,(R Z3978 u78 78),(R Z7388 u46 46),Z302⟩,⟨Z1153,(R Z4929 u109 109),Z1153,Z1153⟩,⟨Z2010,(R Z5795 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2914 57),(R Z6775 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4234,Z7695,(R u91 Z522 91)⟩,⟨Z1335,(R Z5130 u109 109),Z1335,Z1335⟩,⟨(R u106 Z2181 106),Z6034,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3209,Z6915,Z3209,Z3209⟩⟩,⟨⟨Z746,Z4667,Z746,Z746⟩,⟨(R u96 Z1539 96),(R (R Z5295 u60 60) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2447,(R Z6284 u47 47),Z2447,Z2447⟩,⟨Z3498,(R Z7059 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,Z7255,(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z5654,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z6646,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z333,(R (R (R Z4038 u60 60) u78 78) u124 124),Z7516,Z333⟩,⟨Z1186,Z4995,Z1186,Z1186⟩,⟨Z2032,(R (R (R Z5820 u60 60) u109 109) u124 124),Z2032,Z2032⟩,⟨(R u121 Z2934 121),Z6823,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4303 u60 60) u124 124),(R Z7739 u95 95),(R u4 Z560 4)⟩,⟨(R u91 Z1391 91),(R Z5165 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2220,Z6094,Z2220,Z2220⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,Z5333,Z1659,Z1659⟩,⟨(R u128 Z2494 128),Z6394,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3563,(R Z7109 u95 95),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7115 u47 47),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z4721 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5352,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3789,Z7266,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1919 u109 109),Z5662,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4048 u78 78),(R Z7527 u46 46),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),Z5005,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,(R (R Z5833 u109 109) u120 120),Z2040,Z2040⟩,⟨(R u121 Z2939 121),(R Z6835 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4386,Z7757,(R u68 Z574 68)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R Z5175 u60 60) u124 124),(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨Z2225,Z6122,Z2225,Z2225⟩,⟨Z3327,(R Z6979 u47 47),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7142 u47 47) u95 95),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4747 u78 78) u120 120),Z917,Z917⟩,⟨Z1788,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1788,Z1788⟩,⟨Z2646,Z6474,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3833,Z7333,(R u65 Z208 65)⟩,⟨Z1108,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z1108,Z1108⟩,⟨Z1963,(R (R Z5705 u60 60) u124 124),Z1963,Z1963⟩,⟨Z2806,(R Z6727 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),(R Z4106 u120 120),Z7621,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5043 u114 114) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u120 120),(R (R Z5866 u60 60) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3011 57),(R Z6870 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4542 u60 60) u124 124),Z7797,(R (R Z647 u78 78) u109 109)⟩,⟨Z1478,Z5207,Z1478,Z1478⟩,⟨(R Z2264 u42 42),Z6170,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3378,(R Z7007 u95 95),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3680,(R Z7179 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4777 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5531,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2690 u60 60),Z6546,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z258,Z3882,(R Z7365 u95 95),Z258⟩,⟨Z1128,(R (R (R Z4901 u60 60) u78 78) u124 124),Z1128,Z1128⟩,⟨Z1981,(R (R Z5744 u60 60) u124 124),Z1981,Z1981⟩,⟨(R u117 Z2848 117),Z6754,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4164,(R Z7658 u95 95),(R Z464 u42 42)⟩,⟨Z1316,(R Z5080 u109 109),Z1316,Z1316⟩,⟨(R u106 Z2167 106),(R Z5994 u95 95),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3176,Z6899,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z707 16),(R Z4642 u109 109),(R Z7834 u47 47),(R u16 Z707 16)⟩,⟨Z1517,(R Z5281 u120 120),Z1517,Z1517⟩,⟨(R u106 Z2391 106),Z6248,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3428,Z7041,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3737,Z7238,(R u4 Z147 4)⟩,⟨(R u68 Z1015 68),(R Z4814 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5570,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6594 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z315,(R Z3988 u78 78),Z7495,Z315⟩,⟨Z1162,Z4938,Z1162,Z1162⟩,⟨Z2018,(R (R (R Z5804 u60 60) u114 114) u124 124),Z2018,Z2018⟩,⟨(R u57 Z2920 57),Z6796,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4246,Z7710,(R u91 Z531 91)⟩,⟨Z1340,Z5139,Z1340,Z1340⟩,⟨(R u106 Z2186 106),Z6058,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6927,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R (R (R Z4681 u60 60) u114 114) u124 124),(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,⟨Z1569,(R Z5303 u120 120),Z1569,Z1569⟩,⟨(R Z2453 u109 109),Z6358,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3531,Z7066,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7123,(R u1 Z10 1)⟩,⟨Z882,(R (R Z4727 u60 60) u124 124),Z882,Z882⟩,⟨(R Z1734 u42 42),Z5366,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6434 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3801,(R Z7279 u46 46),(R u68 Z172 68)⟩,⟨Z1076,(R (R Z4855 u78 78) u120 120),Z1076,Z1076⟩,⟨(R Z1945 u46 46),Z5679,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),(R (R Z6689 u46 46) u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4066,Z7540,(R u16 (R u4 Z351 4) 16)⟩,⟨(R u96 Z1210 96),(R Z5023 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2052,(R (R (R Z5840 u60 60) u114 114) u124 124),Z2052,Z2052⟩,⟨(R u121 Z2943 121),Z6843,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4409 u60 60) u124 124),(R Z7764 u46 46),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5182 u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2232,(R Z6134 u95 95),Z2232,Z2232⟩,⟨Z3337,Z6987,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7154 u46 46),(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R Z4752 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1794,Z5401,Z1794,Z1794⟩,⟨Z2658,Z6487,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R Z7340 u47 47),(R u65 Z218 65)⟩,⟨Z1115,(R Z4884 u78 78),Z1115,Z1115⟩,⟨Z1967,(R Z5721 u120 120),Z1967,Z1967⟩,⟨(R u53 Z2810 53),Z6732,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4110 u60 60) u124 124),(R Z7640 u47 47),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2083,Z2083⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6876,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4606 u120 120),Z7803,(R Z651 u109 109)⟩,⟨(R Z1495 u95 95),(R (R Z5232 u60 60) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2270 106),Z6194,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3386,Z7014,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7186,Z88⟩,⟨(R u4 Z986 4),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5541,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6558 u47 47),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3886,Z7371,(R Z276 u78 78)⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨Z2000,(R Z5749 u120 120),Z2000,Z2000⟩,⟨Z2878,Z6762,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4179 u60 60) u124 124),Z7676,(R u106 Z482 106)⟩,⟨Z1322,Z5086,Z1322,Z1322⟩,⟨(R u106 Z2174 106),Z6010,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6907,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4658 u120 120),(R Z7840 u47 47),(R u16 Z713 16)⟩,⟨(R Z1526 u32 32),(R Z5285 u109 109),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2434,Z6266,Z2434,Z2434⟩,⟨Z3471,Z7047,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3756,(R Z7244 u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,(R (R Z5578 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u117 Z2739 117),(R Z6614 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z322,(R (R Z4018 u78 78) u109 109),(R Z7503 u95 95),Z322⟩,⟨(R Z1176 u95 95),Z4970,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2024,(R Z5812 u120 120),Z2024,Z2024⟩,⟨(R u57 Z2927 57),(R Z6803 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z541,Z4272,(R (R Z7727 u46 46) u47 47),Z541⟩,⟨(R u91 Z1376 91),Z5146,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨(R u128 Z3245 128),Z6947,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u16 Z773 16),(R Z4686 u114 114),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R Z1577 u32 32),(R Z5308 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2481,Z6374,Z2481,Z2481⟩,⟨Z3539,Z7087,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3599,Z7131,(R u1 Z14 1)⟩,⟨Z890,(R Z4735 u78 78),Z890,Z890⟩,⟨Z1739,Z5372,Z1739,Z1739⟩,⟨Z2585,Z6453,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3823,(R (R Z7287 u46 46) u47 47),(R u1 Z176 1)⟩,⟨Z1090,(R (R Z4868 u78 78) u109 109),Z1090,Z1090⟩,⟨(R Z1950 u46 46),(R Z5686 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6702 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4088,(R (R Z7561 u46 46) u47 47),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R (R Z5032 u109 109) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2058,(R (R Z5851 u60 60) u124 124),Z2058,Z2058⟩,⟨(R u57 Z2951 57),(R Z6850 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,(R Z4482 u109 109),(R (R Z7779 u47 47) u95 95),Z602⟩,⟨Z1448,(R Z5189 u120 120),Z1448,Z1448⟩,⟨Z2237,Z6146,Z2237,Z2237⟩,⟨Z3353,(R Z6998 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7161,(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z4763 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1805,Z1805⟩,⟨Z2663,Z6502,Z2663,Z2663⟩⟩,⟨⟨Z236,Z3874,Z7351,Z236⟩,⟨Z1120,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1120,Z1120⟩,⟨Z1971,(R (R Z5726 u109 109) u114 114),Z1971,Z1971⟩,⟨(R u53 Z2820 53),Z6738,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4115,Z7645,(R u65 Z428 65)⟩,⟨Z1299,Z5056,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5958,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6885,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z657,(R Z4624 u109 109),(R Z7819 u46 46),Z657⟩,⟨(R Z1499 u95 95),Z5251,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2293 u124 124),Z6210,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3415,(R Z7023 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,Z7213,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4791 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R Z6577 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,(R Z3958 u120 120),(R Z7384 u46 46),Z281⟩,⟨Z1146,Z4919,Z1146,Z1146⟩,⟨Z2005,(R (R Z5792 u109 109) u120 120),Z2005,Z2005⟩,⟨(R Z2883 u64 64),(R Z6770 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z515,(R Z4222 u109 109),(R Z7685 u47 47),Z515⟩,⟨Z1329,(R (R Z5112 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u106 Z2178 106),(R Z6020 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z3198 128),Z6912,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z722,(R (R Z4663 u60 60) u124 124),Z722,Z722⟩,⟨Z1533,(R Z5290 u109 109),Z1533,Z1533⟩,⟨Z2444,(R Z6278 u46 46),Z2444,Z2444⟩,⟨Z3491,Z7056,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,Z7251,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z4841 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R (R Z5584 u60 60) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6634,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z329,(R (R Z4034 u78 78) u120 120),Z7512,Z329⟩,⟨(R Z1180 u95 95),Z4977,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2028,Z5816,Z2028,Z2028⟩,⟨(R u121 Z2931 121),Z6819,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4296,(R Z7736 u95 95),(R u4 Z554 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5162 u60 60) u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2216,(R Z6086 u46 46),Z2216,Z2216⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6957,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R (R Z4698 u60 60) u124 124),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5312,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2488 128),Z6382,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3547,(R Z7098 u95 95),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,Z7135,(R u1 Z18 1)⟩,⟨(R Z913 u114 114),(R Z4742 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1761 u114 114),Z5389,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2635,Z6466,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z188 1),Z3829,Z7314,(R u1 Z188 1)⟩,⟨Z1101,(R Z4874 u78 78),Z1101,Z1101⟩,⟨Z1957,(R (R (R Z5695 u60 60) u114 114) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z6719,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4096,Z7576,(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R Z5038 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,(R (R (R Z5860 u60 60) u114 114) u124 124),Z2067,Z2067⟩,⟨(R u121 Z2979 121),(R Z6854 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z619,Z4520,(R Z7785 u95 95),Z619⟩,⟨Z1470,(R Z5200 u109 109),Z1470,Z1470⟩,⟨Z2241,(R Z6156 u46 46),Z2241,Z2241⟩,⟨Z3372,(R Z7003 u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R Z7168 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R Z4772 u78 78),Z966,Z966⟩,⟨Z1815,Z5417,Z1815,Z1815⟩,⟨Z2672,(R Z6518 u46 46),Z2672,Z2672⟩⟩,⟨⟨Z250,Z3878,(R Z7358 u46 46),Z250⟩,⟨Z1124,(R (R (R Z4895 u60 60) u78 78) u124 124),Z1124,Z1124⟩,⟨Z1975,(R Z5734 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6743,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,Z4147,(R Z7649 u47 47),Z440⟩,⟨Z1308,Z5072,Z1308,Z1308⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6893,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u16 Z666 16),(R (R (R Z4637 u60 60) u109 109) u124 124),(R Z7824 u47 47),(R u16 Z666 16)⟩,⟨Z1507,Z5263,Z1507,Z1507⟩,⟨(R Z2320 u46 46),Z6226,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,Z7029,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,Z7232,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4795 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z6584 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z303,(R Z3982 u78 78),Z7390,Z303⟩,⟨Z1154,Z4930,Z1154,Z1154⟩,⟨Z2011,(R Z5796 u114 114),Z2011,Z2011⟩,⟨(R u57 Z2916 57),(R Z6776 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,(R Z4238 u120 120),(R Z7698 u95 95),Z523⟩,⟨Z1336,(R Z5134 u120 120),Z1336,Z1336⟩,⟨(R u106 Z2182 106),Z6038,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3211,Z6919,Z3211,Z3211⟩⟩,⟨⟨Z749,Z4668,Z749,Z749⟩,⟨(R u96 Z1541 96),Z5296,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2448 u109 109),Z6286,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3500,Z7062,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R Z7259 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R Z5655 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6654,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7518 u46 46),Z334⟩,⟨Z1189,(R Z4998 u120 120),Z1189,Z1189⟩,⟨Z2033,(R (R Z5823 u109 109) u114 114),Z2033,Z2033⟩,⟨(R u121 Z2935 121),Z6824,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4304 u60 60) u124 124),Z7742,(R u4 Z561 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5168 u109 109) u120 120),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2221,Z6102,Z2221,Z2221⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5336 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2497 128),Z6402,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3566,Z7110,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,Z7116,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4722 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5356,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6422,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3793,Z7272,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4852 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5672 u109 109),Z1924,Z1924⟩,⟨Z2753,(R Z6674 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4052,Z7529,(R u16 (R u4 Z345 4) 16)⟩,⟨Z1205,(R (R Z5009 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2044,(R (R (R Z5835 u60 60) u109 109) u124 124),Z2044,Z2044⟩,⟨(R u121 Z2940 121),(R Z6836 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4390 u109 109),(R Z7759 u46 46),(R u68 Z580 68)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5176,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2226,Z6124,Z2226,Z2226⟩,⟨Z3331,Z6980,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7143 u95 95),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),(R (R (R Z4748 u60 60) u78 78) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R Z5395 u109 109),Z1789,Z1789⟩,⟨Z2647,(R Z6478 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z212 65),Z3835,(R Z7334 u95 95),(R u65 Z212 65)⟩,⟨Z1110,(R (R Z4881 u78 78) u109 109),Z1110,Z1110⟩,⟨Z1964,(R (R Z5706 u60 60) u124 124),Z1964,Z1964⟩,⟨(R u53 Z2807 53),(R Z6728 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4107 u120 120),Z7633,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5044 u60 60) u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u120 120),(R (R Z5867 u60 60) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3013 57),(R Z6871 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4544 u60 60) u124 124),(R Z7799 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨Z1479,(R Z5227 u109 109),Z1479,Z1479⟩,⟨(R (R Z2266 u42 42) u60 60),Z6178,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,Z7182,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4778 u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5533,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u60 60),Z6550,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z264,Z3883,(R (R Z7366 u46 46) u95 95),Z264⟩,⟨Z1129,(R (R (R Z4902 u60 60) u78 78) u124 124),Z1129,Z1129⟩,⟨Z1984,Z5746,Z1984,Z1984⟩,⟨(R Z2857 u120 120),Z6757,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4174 u120 120),(R Z7663 u46 46),(R Z466 u42 42)⟩,⟨Z1317,Z5081,Z1317,Z1317⟩,⟨(R u106 Z2169 106),Z5998,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6901,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4646 u109 109),Z7835,(R u16 Z708 16)⟩,⟨Z1518,(R (R Z5282 u60 60) u124 124),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),Z6250,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,Z7241,(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z4819 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z5572 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6602,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z316,(R Z3994 u78 78),Z7499,Z316⟩,⟨Z1165,(R Z4948 u120 120),Z1165,Z1165⟩,⟨Z2020,(R (R Z5808 u60 60) u124 124),Z2020,Z2020⟩,⟨(R u57 Z2921 57),Z6798,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z532,Z4250,(R Z7719 u46 46),Z532⟩,⟨(R u91 Z1369 91),(R Z5140 u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2187 106),Z6062,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3237 u47 47),(R Z6928 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R (R (R Z4682 u60 60) u114 114) u124 124),(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,⟨Z1573,(R (R Z5304 u60 60) u124 124),Z1573,Z1573⟩,⟨Z2454,Z6362,Z2454,Z2454⟩,⟨Z3534,Z7083,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7124 u46 46),(R u1 Z11 1)⟩,⟨Z885,Z4729,Z885,Z885⟩,⟨Z1735,(R Z5369 u120 120),Z1735,Z1735⟩,⟨Z2576,(R Z6438 u47 47),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3803,(R Z7280 u47 47),(R u68 Z173 68)⟩,⟨Z1079,(R (R (R Z4856 u60 60) u78 78) u124 124),Z1079,Z1079⟩,⟨(R Z1946 u46 46),(R (R Z5683 u109 109) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2757 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4068,(R Z7553 u46 46),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u96 Z1213 96),(R (R Z5026 u60 60) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2055,(R (R Z5844 u60 60) u124 124),Z2055,Z2055⟩,⟨(R u121 Z2944 121),(R Z6844 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4410 u60 60) u124 124),(R Z7766 u47 47),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5184 u60 60) u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2233,Z6138,Z2233,Z2233⟩,⟨Z3341,Z6993,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,Z7156,(R u65 Z28 65)⟩,⟨(R u91 Z948 91),(R Z4754 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1797,(R (R Z5404 u114 114) u120 120),Z1797,Z1797⟩,⟨Z2660,Z6494,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3866,Z7341,(R u65 Z219 65)⟩,⟨Z1116,(R (R Z4885 u78 78) u120 120),Z1116,Z1116⟩,⟨Z1968,(R (R Z5722 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z6734,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4111 u60 60) u124 124),Z7641,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5052 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5871 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),(R (R Z6878 u46 46) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4609 u60 60) u124 124),(R Z7805 u47 47),(R u16 Z653 16)⟩,⟨(R Z1496 u95 95),Z5234,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2272 106),(R Z6198 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3388,Z7017,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,Z7203,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4785 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5551 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6562,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z277,Z3898,(R Z7373 u46 46),Z277⟩,⟨Z1135,Z4912,Z1135,Z1135⟩,⟨(R Z2001 u47 47),(R (R Z5750 u60 60) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2880 u64 64),Z6767,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4182,(R Z7678 u46 46),(R Z487 u78 78)⟩,⟨Z1325,Z5087,Z1325,Z1325⟩,⟨(R u106 Z2175 106),(R Z6014 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3183 u46 46),(R Z6908 u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z716,(R Z4660 u120 120),(R (R Z7843 u46 46) u47 47),Z716⟩,⟨(R u96 Z1527 96),(R (R Z5286 u109 109) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3472,Z7048,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,Z7246,(R u4 Z156 4)⟩,⟨(R u53 Z1030 53),(R Z4824 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R Z6618 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z323,(R Z4023 u78 78),Z7506,Z323⟩,⟨(R Z1177 u95 95),Z4972,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2025,(R Z5813 u120 120),Z2025,Z2025⟩,⟨(R u57 Z2928 57),Z6804,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4282 u109 109),(R Z7728 u46 46),Z546⟩,⟨(R u91 Z1377 91),Z5147,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2210 u47 47),Z6077,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3263 u95 95),Z6951,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R Z4690 u114 114),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5309 u120 120),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u128 Z2483 128),Z6377,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3540,Z7089,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3601,Z7132,(R u1 Z15 1)⟩,⟨Z895,(R Z4737 u78 78),Z895,Z895⟩,⟨(R u106 Z1740 106),(R Z5386 u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2613,Z6454,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R Z7288 u46 46),(R u1 Z180 1)⟩,⟨Z1093,(R (R Z4870 u78 78) u114 114),Z1093,Z1093⟩,⟨Z1951,(R Z5689 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z6713,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4091 u109 109),(R Z7562 u46 46),(R u68 Z367 68)⟩,⟨(R Z1231 u120 120),(R (R (R Z5033 u60 60) u109 109) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2060,(R (R (R Z5854 u60 60) u114 114) u124 124),Z2060,Z2060⟩,⟨(R u57 Z2953 57),(R Z6851 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z603,Z4488,(R Z7780 u95 95),Z603⟩,⟨Z1449,(R (R Z5190 u60 60) u124 124),Z1449,Z1449⟩,⟨Z2238,Z6148,Z2238,Z2238⟩,⟨Z3355,Z6999,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7163 u46 46),(R u65 Z32 65)⟩,⟨Z956,(R (R Z4764 u78 78) u120 120),Z956,Z956⟩,⟨Z1808,(R Z5413 u120 120),Z1808,Z1808⟩,⟨Z2665,Z6506,Z2665,Z2665⟩⟩,⟨⟨Z242,Z3875,(R Z7353 u95 95),Z242⟩,⟨Z1121,(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),Z1121,Z1121⟩,⟨Z1972,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z6739 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,Z7646,(R u65 Z430 65)⟩,⟨Z1300,(R Z5065 u109 109),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5962,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6888,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z658,(R (R Z4626 u109 109) u114 114),(R Z7820 u47 47),Z658⟩,⟨Z1500,Z5259,Z1500,Z1500⟩,⟨(R (R Z2316 u46 46) u47 47),Z6214,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3417,(R Z7024 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,Z7227,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4792 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z5558,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z6578 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z291,(R Z3974 u78 78),(R Z7385 u47 47),Z291⟩,⟨Z1151,Z4920,Z1151,Z1151⟩,⟨Z2007,(R (R (R Z5793 u60 60) u109 109) u124 124),Z2007,Z2007⟩,⟨(R Z2884 u64 64),Z6773,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4228,Z7691,(R Z517 u27 27)⟩,⟨Z1331,Z5113,Z1331,Z1331⟩,⟨(R u106 Z2179 106),Z6022,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z3199 128),(R Z6913 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z742,(R (R Z4664 u60 60) u124 124),Z742,Z742⟩,⟨Z1535,(R Z5291 u109 109),Z1535,Z1535⟩,⟨Z2445,(R Z6280 u46 46),Z2445,Z2445⟩,⟨Z3493,Z7057,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,(R Z7253 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R Z4842 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1887 53),(R (R Z5585 u60 60) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2744 117),(R Z6638 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,(R (R Z4035 u78 78) u120 120),(R Z7513 u95 95),Z330⟩,⟨(R Z1181 u95 95),Z4991,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2029,(R (R Z5817 u109 109) u114 114),Z2029,Z2029⟩,⟨(R u121 Z2932 121),(R Z6820 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4301 u60 60) u124 124),(R (R Z7737 u46 46) u95 95),(R u4 Z555 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5163,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2217,(R Z6088 u46 46),Z2217,Z2217⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6961,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R (R Z4699 u60 60) u124 124),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5329,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2491,(R Z6386 u46 46),Z2491,Z2491⟩,⟨Z3548,Z7107,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R Z7139 u95 95),(R u65 Z20 65)⟩,⟨(R Z914 u114 114),(R (R Z4743 u78 78) u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1765,(R Z5390 u109 109),Z1765,Z1765⟩,⟨Z2636,Z6469,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R Z7316 u46 46),(R u65 Z202 65)⟩,⟨Z1103,(R (R Z4876 u78 78) u109 109),Z1103,Z1103⟩,⟨Z1959,(R Z5698 u120 120),Z1959,Z1959⟩,⟨(R u117 Z2788 117),(R Z6722 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4100 u114 114),Z7582,(R Z384 u80 80)⟩,⟨(R u57 Z1245 57),(R (R Z5039 u60 60) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,(R (R (R Z5861 u60 60) u114 114) u124 124),Z2071,Z2071⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6857,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z637,Z4527,(R (R Z7787 u46 46) u95 95),Z637⟩,⟨Z1471,(R Z5202 u114 114),Z1471,Z1471⟩,⟨Z2242,(R Z6158 u47 47),Z2242,Z2242⟩,⟨Z3373,(R Z7004 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R Z7170 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4773 u78 78),Z970,Z970⟩,⟨Z1816,Z5523,Z1816,Z1816⟩,⟨Z2673,Z6526,Z2673,Z2673⟩⟩,⟨⟨Z251,Z3879,(R Z7359 u47 47),Z251⟩,⟨Z1125,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z1125,Z1125⟩,⟨Z1976,(R (R Z5735 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u117 Z2845 117),(R Z6744 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z452,Z4154,Z7650,Z452⟩,⟨Z1310,Z5074,Z1310,Z1310⟩,⟨(R u106 Z2163 106),Z5982,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6895,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z669,(R (R (R Z4638 u60 60) u109 109) u124 124),(R (R Z7827 u46 46) u47 47),Z669⟩,⟨Z1508,(R (R Z5265 u60 60) u124 124),Z1508,Z1508⟩,⟨(R Z2321 u47 47),Z6238,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3424,(R (R Z7031 u46 46) u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3732,(R Z7234 u46 46),(R u4 Z143 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5564 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z6588 u46 46) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,(R Z3984 u78 78),(R (R Z7392 u46 46) u47 47),Z304⟩,⟨Z1155,(R Z4933 u120 120),Z1155,Z1155⟩,⟨Z2012,(R Z5798 u120 120),Z2012,Z2012⟩,⟨(R u57 Z2917 57),Z6777,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4241 u60 60) u124 124),(R Z7699 u95 95),(R u91 Z525 91)⟩,⟨Z1337,(R (R Z5135 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u106 Z2183 106),Z6046,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6920,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),Z4672,(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨(R Z1551 u78 78),(R Z5298 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2449 u109 109),Z6288,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3505,Z7063,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R (R Z7261 u46 46) u95 95),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z4847 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),(R Z5659 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R Z6658 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4040 u60 60) u78 78) u124 124),Z7520,(R u4 Z335 4)⟩,⟨Z1192,(R (R Z4999 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2036,(R (R (R (R Z5825 u60 60) u109 109) u114 114) u124 124),Z2036,Z2036⟩,⟨(R u121 Z2936 121),(R Z6825 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4306,Z7746,(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R (R Z5169 u60 60) u109 109) u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2222,Z6106,Z2222,Z2222⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z843 65),(R Z4714 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5337 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u80 80),Z6406,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3581,Z7112,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7118,(R u1 Z8 1)⟩,⟨Z864,(R (R Z4723 u60 60) u124 124),Z864,Z864⟩,⟨Z1706,(R (R Z5360 u60 60) u124 124),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3794,(R Z7274 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R (R Z4853 u78 78) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R (R Z5677 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u53 Z2754 53),(R Z6678 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4054,(R Z7533 u95 95),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),Z5011,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2047,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2047,Z2047⟩,⟨(R u121 Z2941 121),(R Z6839 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4396,(R Z7760 u47 47),(R u68 Z581 68)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R Z5179 u114 114) u120 120),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2228,Z6126,Z2228,Z2228⟩,⟨Z3333,(R Z6983 u95 95),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,Z7146,(R u65 Z25 65)⟩,⟨Z940,(R Z4749 u78 78),Z940,Z940⟩,⟨Z1790,(R Z5399 u120 120),Z1790,Z1790⟩,⟨Z2648,(R Z6480 u46 46),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z213 65),Z3837,Z7338,(R u65 Z213 65)⟩,⟨Z1113,(R (R Z4882 u78 78) u109 109),Z1113,Z1113⟩,⟨Z1965,Z5707,Z1965,Z1965⟩,⟨(R u53 Z2808 53),Z6729,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4108 u120 120),(R Z7634 u95 95),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5046 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2081 u120 120),Z5868,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3036 121),Z6872,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4546,(R Z7800 u47 47),(R (R Z649 u78 78) u109 109)⟩,⟨Z1481,(R Z5229 u114 114),Z1481,Z1481⟩,⟨(R (R Z2268 u42 42) u60 60),Z6182,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3384,(R Z7012 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R Z7184 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z4779 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R Z5539 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6554 u46 46),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z270,Z3884,(R (R Z7367 u47 47) u95 95),Z270⟩,⟨Z1130,(R Z4903 u78 78),Z1130,Z1130⟩,⟨Z1990,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1990,Z1990⟩,⟨Z2869,Z6759,Z2869,Z2869⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4177 u60 60) u124 124),(R Z7674 u46 46),(R u106 Z470 106)⟩,⟨Z1319,(R Z5084 u120 120),Z1319,Z1319⟩,⟨(R u106 Z2171 106),Z6002,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3180 u64 64),Z6904,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4651 u114 114),(R (R Z7837 u46 46) u47 47),(R u16 Z710 16)⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨Z2432,Z6254,Z2432,Z2432⟩,⟨Z3469,Z7043,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,Z7242,(R u4 Z153 4)⟩,⟨Z1018,(R (R Z4820 u78 78) u114 114),Z1018,Z1018⟩,⟨(R u68 Z1863 68),(R (R (R Z5574 u60 60) u114 114) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6606,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,(R Z4002 u78 78),Z7501,Z317⟩,⟨Z1167,(R (R Z4949 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2021,Z5809,Z2021,Z2021⟩,⟨(R u57 Z2922 57),Z6800,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4266,(R Z7720 u47 47),(R u91 Z535 91)⟩,⟨(R u91 Z1370 91),(R Z5144 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2188 106),(R Z6066 u95 95),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u128 Z3242 128),(R Z6929 u47 47),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u16 Z762 16),(R (R (R Z4683 u60 60) u114 114) u124 124),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5305,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u16 Z2472 16),(R Z6366 u95 95),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3536,Z7084,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7126,(R u1 Z12 1)⟩,⟨Z887,Z4730,Z887,Z887⟩,⟨(R Z1736 u42 42),(R (R Z5370 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2581,Z6442,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3806,Z7281,(R u68 Z174 68)⟩,⟨Z1087,(R Z4857 u78 78),Z1087,Z1087⟩,⟨(R Z1948 u46 46),(R (R (R Z5684 u60 60) u109 109) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2758 53),(R (R Z6692 u46 46) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4076,(R Z7554 u47 47),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5027,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2056,Z2056⟩,⟨(R u121 Z2945 121),(R Z6845 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4418,(R Z7770 u95 95),(R Z595 u80 80)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,⟨Z3351,Z6995,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7159 u46 46),(R u65 Z29 65)⟩,⟨Z950,(R (R Z4760 u78 78) u109 109),Z950,Z950⟩,⟨Z1802,(R (R (R Z5405 u60 60) u114 114) u124 124),Z1802,Z1802⟩,⟨Z2661,(R Z6498 u95 95),Z2661,Z2661⟩⟩,⟨⟨Z225,Z3868,Z7343,Z225⟩,⟨Z1118,(R (R (R Z4886 u60 60) u78 78) u124 124),Z1118,Z1118⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u53 Z2818 53),Z6736,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4112 u60 60) u124 124),(R Z7643 u95 95),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5054 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R (R Z5872 u60 60) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6879 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4610 u60 60) u124 124),Z7806,(R u16 Z654 16)⟩,⟨(R Z1497 u95 95),Z5247,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2279 106),Z6202,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3412,(R Z7018 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,Z7204,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4787 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5555 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6570 u95 95),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3930,Z7375,(R Z279 u78 78)⟩,⟨Z1137,(R Z4917 u120 120),Z1137,Z1137⟩,⟨(R Z2002 u47 47),(R (R Z5751 u60 60) u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2881 u64 64),Z6768,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,Z4186,(R (R Z7682 u46 46) u47 47),Z493⟩,⟨Z1326,Z5104,Z1326,Z1326⟩,⟨(R u106 Z2176 106),(R Z6016 u46 46),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z3196 128),Z6910,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z717,(R (R Z4661 u60 60) u124 124),(R (R Z7849 u46 46) u47 47),Z717⟩,⟨(R u96 Z1528 96),(R (R Z5288 u109 109) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2436,Z6272,Z2436,Z2436⟩,⟨Z3488,(R Z7049 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,(R Z7248 u95 95),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R Z4825 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5582 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6622,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z327,(R (R Z4027 u78 78) u114 114),(R Z7508 u46 46),Z327⟩,⟨Z1178,(R Z4975 u120 120),Z1178,Z1178⟩,⟨Z2026,(R (R Z5814 u60 60) u124 124),Z2026,Z2026⟩,⟨(R u57 Z2929 57),(R Z6809 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4287,(R Z7730 u47 47),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),(R Z5157 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2214 u47 47),Z6078,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u128 Z3293 128),Z6952,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4692 u114 114),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u96 Z1643 96),(R (R Z5310 u60 60) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2485,Z6378,Z2485,Z2485⟩,⟨Z3545,(R Z7091 u46 46),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R Z7133 u46 46),(R u1 Z16 1)⟩,⟨Z901,(R Z4739 u78 78),Z901,Z901⟩,⟨(R u106 Z1743 106),(R (R Z5387 u60 60) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z6456,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z186 1),Z3827,(R Z7290 u47 47),(R u1 Z186 1)⟩,⟨Z1098,(R (R Z4872 u78 78) u120 120),Z1098,Z1098⟩,⟨Z1952,(R (R Z5690 u60 60) u124 124),Z1952,Z1952⟩,⟨(R u53 Z2762 53),Z6715,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4092 u109 109),Z7567,(R u68 Z372 68)⟩,⟨Z1235,(R Z5034 u109 109),Z1235,Z1235⟩,⟨Z2061,(R (R (R (R Z5857 u60 60) u114 114) u120 120) u124 124),Z2061,Z2061⟩,⟨(R u57 Z2955 57),(R (R Z6852 u46 46) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z609,(R (R Z4502 u60 60) u124 124),(R (R Z7783 u46 46) u95 95),Z609⟩,⟨Z1450,(R (R Z5191 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2239,Z6150,Z2239,Z2239⟩,⟨Z3357,(R Z7001 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z7165,(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,(R (R Z5415 u60 60) u124 124),Z1813,Z1813⟩,⟨Z2666,Z6510,Z2666,Z2666⟩⟩,⟨⟨Z248,Z3876,Z7356,Z248⟩,⟨Z1122,(R (R Z4892 u78 78) u114 114),Z1122,Z1122⟩,⟨Z1973,(R Z5730 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2822 53),Z6740,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4118,Z7647,(R u65 Z431 65)⟩,⟨Z1302,(R (R Z5070 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5966,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6889,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4634 u109 109) u120 120),Z7821,(R u16 Z663 16)⟩,⟨Z1505,(R Z5260 u109 109),Z1505,Z1505⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6218 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3418,(R Z7027 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,Z7228,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4793 u78 78) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R Z5559 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z6580 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z301,(R Z3975 u78 78),Z7386,Z301⟩,⟨Z1152,Z4923,Z1152,Z1152⟩,⟨Z2008,(R Z5794 u109 109),Z2008,Z2008⟩,⟨(R Z2885 u64 64),Z6774,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4230 u114 114),(R Z7693 u46 46),(R Z518 u27 27)⟩,⟨Z1334,Z5114,Z1334,Z1334⟩,⟨(R u106 Z2180 106),Z6030,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 Z3200 128),(R Z6914 u47 47),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z744,Z4666,Z744,Z744⟩,⟨(R u96 Z1537 96),(R Z5294 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2446,(R Z6282 u47 47),Z2446,Z2446⟩,⟨Z3495,Z7058,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R Z7254 u47 47),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z4844 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z5586,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),(R Z6642 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z332,(R (R (R Z4037 u60 60) u78 78) u124 124),Z7514,Z332⟩,⟨Z1182,Z4993,Z1182,Z1182⟩,⟨Z2030,(R (R Z5819 u109 109) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2933 121),Z6821,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4302 u60 60) u124 124),(R (R Z7738 u47 47) u95 95),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5164,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2219,(R Z6090 u47 47),Z2219,Z2219⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6964,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4700 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z5332 u109 109),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u128 Z2492 128),(R Z6390 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3550,Z7108,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R Z7140 u95 95),(R u65 Z21 65)⟩,⟨(R Z915 u114 114),(R Z4744 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1782,(R (R Z5391 u109 109) u114 114),Z1782,Z1782⟩,⟨Z2639,Z6470,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3831,(R Z7323 u95 95),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z4878 u78 78) u109 109),Z1105,Z1105⟩,⟨Z1961,(R (R Z5699 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u117 Z2789 117),Z6725,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,Z4104,Z7586,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5040,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2077 u120 120),(R Z5862 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2999,(R Z6859 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z639,(R Z4531 u114 114),(R (R (R Z7791 u46 46) u47 47) u95 95),Z639⟩,⟨Z1472,(R Z5204 u120 120),Z1472,Z1472⟩,⟨Z2247,Z6162,Z2247,Z2247⟩,⟨Z3375,(R (R Z7005 u46 46) u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,Z7176,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4775 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5528 u120 120),Z1817,Z1817⟩,⟨Z2678,Z6538,Z2678,Z2678⟩⟩,⟨⟨Z254,Z3880,Z7360,Z254⟩,⟨Z1126,(R (R Z4899 u78 78) u120 120),Z1126,Z1126⟩,⟨Z1977,(R (R Z5739 u114 114) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2846 117),(R Z6745 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z461,(R Z4158 u109 109),(R (R Z7656 u46 46) u95 95),Z461⟩,⟨Z1311,Z5077,Z1311,Z1311⟩,⟨(R u106 Z2164 106),Z5986,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6896,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z705,(R (R (R Z4639 u60 60) u109 109) u124 124),(R Z7828 u46 46),Z705⟩,⟨Z1509,Z5267,Z1509,Z1509⟩,⟨(R u106 Z2385 106),Z6242,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3425,(R Z7032 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R Z7235 u47 47),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z4797 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z5565 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R (R Z6592 u47 47) u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z306,(R Z3986 u78 78),(R Z7393 u46 46),Z306⟩,⟨Z1158,(R (R Z4934 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2013,(R (R Z5799 u60 60) u124 124),Z2013,Z2013⟩,⟨(R u57 Z2918 57),Z6794,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z526,(R (R Z4242 u60 60) u124 124),(R Z7703 u95 95),Z526⟩,⟨Z1338,Z5136,Z1338,Z1338⟩,⟨(R u106 Z2184 106),Z6050,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3233 u64 64),(R Z6923 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4674 u114 114),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1567,(R (R (R Z5300 u60 60) u114 114) u124 124),Z1567,Z1567⟩,⟨(R Z2450 u109 109),Z6350,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3527,(R Z7064 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R (R Z7262 u47 47) u95 95),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z4848 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),(R (R Z5660 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),(R Z6661 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4042 u78 78),(R Z7522 u95 95),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1195,Z5000,Z1195,Z1195⟩,⟨Z2038,(R (R (R Z5829 u60 60) u109 109) u124 124),Z2038,Z2038⟩,⟨(R u121 Z2937 121),Z6827,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4310,(R Z7755 u46 46),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1394,(R Z5170 u109 109),Z1394,Z1394⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨Z3321,(R Z6973 u95 95),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),(R Z4718 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5338,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6410,Z2507,Z2507⟩,⟨Z3582,Z7113,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39181 ok39181)
